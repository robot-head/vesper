//! A Kafka consumer-group source whose rebalances are tied to Flux
//! checkpoints.
//!
//! A [`KafkaGroupSource`] is one member of a classic consumer group (the
//! `consumer` protocol type with a round-robin assignor of its own, so
//! standard tools can describe the group). It cuts epochs, like
//! [`super::KafkaSource`], only from the partitions assigned to it, into a
//! durable local epoch index that also records which bindings each epoch
//! owned, so every cut epoch replays identically after a fault.
//!
//! Input offsets reach the group only at checkpoints: a [`super::KafkaSink`]
//! built with `with_group_offsets` commits the offsets at the end of each
//! published epoch *inside that epoch's output transaction*
//! (`TxnOffsetCommit` carrying the member's generation, so a member the
//! group has already replaced is rejected). Input offsets and output
//! records therefore commit together.
//!
//! Rebalances are cooperative at checkpoint boundaries: when a heartbeat
//! reports a rebalance, [`KafkaGroupSource::poll`] stops cutting epochs and
//! returns [`GroupPoll::Rebalancing`] until every epoch it cut is
//! published, and only then rejoins. A partition therefore changes owner
//! exactly at a published checkpoint, and its new owner starts from the
//! offset (and CDC LSN) committed with that checkpoint's output.
//!
//! Scope: the Flux state of a member is not moved between members, so the
//! end-to-end guarantee across a rebalance holds for circuits whose output
//! for a binding depends only on that binding's records (per-partition
//! pipelines); with shared state, use static membership (`instance_id`).
//! A member restarted after a crash between its sink's local commit and the
//! Kafka publication refuses (typed error) to publish epochs whose
//! partitions the group gave away meanwhile.
use super::cdc::CdcPolicy;
use super::epochs::{EpochLog, Span};
use super::kafka::{
    GroupOffsetSource, GroupOffsets, KafkaBinding, KafkaConnection, KafkaSourceLimits,
    MAX_RECORDS_PER_EPOCH,
};
use super::membership::{GroupAction, Membership};
use super::wire::Fail;
use super::{Circuit, EpochSource, TickInput};
#[cfg(test)]
use crate::CELL_BYTES;
use crate::zset::Accumulator;
use crate::{Budget, CdcHeader, DIGEST_BYTES, Error, Limits, Row};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::path::Path;
use std::time::{Duration, Instant};

/// The hash domain of the source fingerprint.
const SOURCE_DOMAIN: &[u8] = b"vesper.flux.kafka-group-source/1";

/// Group membership settings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KafkaGroupConfig {
    pub group_id: String,
    /// Static membership (KIP-345): the same member across restarts.
    pub instance_id: Option<String>,
    pub session_timeout: Duration,
    pub rebalance_timeout: Duration,
    pub heartbeat_interval: Duration,
}
impl KafkaGroupConfig {
    pub fn new(group_id: impl Into<String>) -> Self {
        Self {
            group_id: group_id.into(),
            instance_id: None,
            session_timeout: Duration::from_secs(10),
            rebalance_timeout: Duration::from_secs(30),
            heartbeat_interval: Duration::from_secs(1),
        }
    }
}

/// What [`KafkaGroupSource::poll`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupPoll {
    /// Cut this epoch.
    Epoch(u64),
    /// Nothing new in the assigned partitions.
    Idle,
    /// A rebalance waits for the cut epochs to be published.
    Rebalancing,
}

/// Mutable membership state: the member itself, and what it has read.
struct Member {
    group: Membership,
    /// Current position of each owned binding.
    position: BTreeMap<usize, (i64, u64)>,
    last_heartbeat: Instant,
    published: Option<u64>,
}

/// A consumer-group member cutting replayable epochs (see the module docs).
pub struct KafkaGroupSource {
    conn: KafkaConnection,
    policy: CdcPolicy,
    topics: Vec<KafkaBinding>,
    widths: Vec<usize>,
    limits: Limits,
    source_limits: KafkaSourceLimits,
    group: KafkaGroupConfig,
    index: RefCell<EpochLog>,
    member: RefCell<Member>,
    cache: RefCell<BTreeMap<u64, TickInput>>,
    decoded: Cell<u64>,
}
impl std::fmt::Debug for KafkaGroupSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KafkaGroupSource")
            .field("group", &self.group.group_id)
            .field("owned", &self.member.borrow().group.owned())
            .finish_non_exhaustive()
    }
}

fn fingerprint(
    policy: &CdcPolicy,
    topics: &[KafkaBinding],
    widths: &[usize],
    group: &str,
) -> [u8; DIGEST_BYTES] {
    let mut h = blake3::Hasher::new();
    h.update(SOURCE_DOMAIN);
    h.update(&(group.len() as u64).to_le_bytes());
    h.update(group.as_bytes());
    for w in widths {
        h.update(&(*w as u64).to_le_bytes());
    }
    for (b, t) in policy.bindings.iter().zip(topics) {
        h.update(&(t.topic.len() as u64).to_le_bytes());
        h.update(t.topic.as_bytes());
        h.update(&t.partition.to_le_bytes());
        h.update(&b.partition_id.to_le_bytes());
        h.update(&b.schema_id.to_le_bytes());
        h.update(&(b.input as u64).to_le_bytes());
        h.update(&b.first_lsn.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn input_metadata(lsn: u64) -> String {
    crate::port::kg_input_metadata(lsn)
}
fn parse_input_metadata(m: &str) -> Result<u64, Error> {
    crate::port::kg_parse_input_metadata(m)
}

#[cfg(test)]
fn input_metadata_ref(lsn: u64) -> String {
    format!("vflux/1 l={lsn}")
}
#[cfg(test)]
fn parse_input_metadata_ref(m: &str) -> Result<u64, Error> {
    m.strip_prefix("vflux/1 l=")
        .and_then(|s| s.parse().ok())
        .ok_or(Error::Kafka("group offset metadata"))
}

impl KafkaGroupSource {
    /// Open (or create) the local index and join the group (blocking until
    /// the group has an assignment).
    pub fn join(
        conn: KafkaConnection,
        circuit: &Circuit,
        policy: CdcPolicy,
        topics: Vec<KafkaBinding>,
        index: impl AsRef<Path>,
        source_limits: KafkaSourceLimits,
        group: KafkaGroupConfig,
    ) -> Result<Self, Error> {
        policy.validate(circuit)?;
        if topics.len() != policy.bindings.len()
            || source_limits.max_records_per_epoch == 0
            || source_limits.max_records_per_epoch > MAX_RECORDS_PER_EPOCH
            || source_limits.max_records_per_epoch > circuit.limits.max_input_entries
            || source_limits.max_epochs == 0
            || source_limits.dead_letter.is_some()
            || group.group_id.is_empty()
            || group.heartbeat_interval >= group.session_timeout
        {
            return Err(Error::Limit("kafka group source"));
        }
        for (i, t) in topics.iter().enumerate() {
            if t.partition < 0 || topics[..i].contains(t) {
                return Err(Error::Kafka("bindings"));
            }
        }
        let widths = circuit.inputs.clone();
        let fp = fingerprint(&policy, &topics, &widths, &group.group_id);
        let index = EpochLog::open(index.as_ref(), &fp, topics.len(), source_limits.max_epochs)?;
        let member = Member {
            group: Membership::new(
                &group.group_id,
                group.instance_id.as_deref(),
                group.session_timeout,
                group.rebalance_timeout,
                &topics,
            )
            .map_err(|e| e.error())?,
            position: BTreeMap::new(),
            last_heartbeat: Instant::now(),
            published: None,
        };
        let source = Self {
            conn,
            policy,
            topics,
            widths,
            limits: circuit.limits,
            source_limits,
            group,
            index: RefCell::new(index),
            member: RefCell::new(member),
            cache: RefCell::new(BTreeMap::new()),
            decoded: Cell::new(0),
        };
        source.rejoin()?;
        Ok(source)
    }

    pub fn connection(&self) -> &KafkaConnection {
        &self.conn
    }
    pub fn generation(&self) -> i32 {
        self.member.borrow().group.generation()
    }
    /// Completed joins (the first one included).
    pub fn joins(&self) -> u64 {
        self.member.borrow().group.joins()
    }
    /// The bindings currently assigned to this member.
    pub fn assignment(&self) -> Vec<KafkaBinding> {
        let owned = self.member.borrow().group.owned();
        owned.into_iter().map(|i| self.topics[i].clone()).collect()
    }
    /// The last epoch the sink reported published.
    pub fn published(&self) -> Option<u64> {
        self.member.borrow().published
    }

    /// Join (or rejoin) the group and take up the new assignment.
    fn rejoin(&self) -> Result<(), Error> {
        let offered = self
            .conn
            .raw(|c| self.member.borrow_mut().group.join(c))
            .map_err(|e| e.error())
            .and_then(|owned| Ok((self.positions(&owned)?, owned)));
        let mut m = self.member.borrow_mut();
        match offered {
            Ok((position, _)) => {
                m.group.adopt().map_err(|e| e.error())?;
                m.position = position;
                m.last_heartbeat = Instant::now();
                Ok(())
            }
            Err(e) => {
                m.group.abandon();
                Err(e)
            }
        }
    }

    /// Where to read each offered binding from.
    fn positions(&self, owned: &[usize]) -> Result<BTreeMap<usize, (i64, u64)>, Error> {
        let g = &self.group;
        let mut by_topic: BTreeMap<&str, Vec<i32>> = BTreeMap::new();
        for i in owned {
            by_topic
                .entry(self.topics[*i].topic.as_str())
                .or_default()
                .push(self.topics[*i].partition);
        }
        let mut committed: BTreeMap<(String, i32), (i64, String)> = BTreeMap::new();
        for (t, ps) in &by_topic {
            for (p, v) in self.conn.group_offsets(&g.group_id, t, ps)? {
                committed.insert((t.to_string(), p), v);
            }
        }
        // Positions: our own end where we cut beyond the group's offset (the
        // sink publishes those epochs with their offsets), else the group's
        // committed offset, else the start of the partition.
        let mut position = BTreeMap::new();
        for i in owned {
            let b = &self.topics[*i];
            let group = match committed.get(&(b.topic.clone(), b.partition)) {
                Some((offset, meta)) => Some((*offset, parse_input_metadata(meta)?)),
                None => None,
            };
            let pos = self.index.borrow().resume(*i, group, || {
                let (earliest, _) = self.conn.offsets(&b.topic, b.partition)?;
                Ok((earliest, self.policy.bindings[*i].first_lsn))
            })?;
            position.insert(*i, pos);
        }
        Ok(position)
    }

    fn heartbeat(&self) -> Result<(), Error> {
        let mut m = self.member.borrow_mut();
        if m.last_heartbeat.elapsed() < self.group.heartbeat_interval {
            return Ok(());
        }
        let r = self.conn.raw(|c| m.group.heartbeat(c));
        m.last_heartbeat = Instant::now();
        r.map_err(|e| e.error())
    }

    /// Heartbeat now if the interval has passed. Call this from long
    /// processing between polls: a member whose session expires while it
    /// holds unpublished epochs cannot commit their input offsets any more.
    /// The sink also calls it before each transaction.
    pub fn keep_alive(&self) -> Result<(), Error> {
        self.heartbeat()
    }

    /// Heartbeat; rejoin when a rebalance is pending and everything cut is
    /// published; otherwise cut the next epoch from the owned partitions.
    pub fn poll(&self) -> Result<GroupPoll, Error> {
        self.heartbeat()?;
        let cut = self.epochs();
        let action = {
            let m = self.member.borrow();
            m.group
                .poll(cut, m.published)
                .map_err(|e: Fail| e.error())?
        };
        match action {
            GroupAction::PollRecords => {}
            GroupAction::WaitForPublish => return Ok(GroupPoll::Rebalancing),
            GroupAction::Rejoin => self.rejoin()?,
        }
        if cut >= self.source_limits.max_epochs {
            return Err(Error::Limit("kafka epochs"));
        }
        let m = self.member.borrow();
        let generation = m.group.generation();
        let cap = self.source_limits.max_records_per_epoch as i64;
        let mut spans = Vec::with_capacity(self.topics.len());
        let mut any = false;
        for (i, t) in self.topics.iter().enumerate() {
            let owned = match m.position.get(&i) {
                Some(&start) => Some((start, self.conn.offsets(&t.topic, t.partition)?)),
                None => None,
            };
            let span = self.index.borrow().cut(i, owned, cap)?;
            any |= span.owned && span.end > span.start;
            spans.push(span);
        }
        drop(m);
        if !any {
            return Ok(GroupPoll::Idle);
        }
        let (input, lsns) = self.decode(&spans)?;
        for (s, l) in spans.iter_mut().zip(&lsns) {
            s.end_lsn = *l;
        }
        let e = self.index.borrow_mut().append(generation, &spans)?;
        let mut m = self.member.borrow_mut();
        for (i, s) in spans.iter().enumerate() {
            if s.owned {
                m.position.insert(i, (s.end, s.end_lsn));
            }
        }
        drop(m);
        self.remember(e, input);
        Ok(GroupPoll::Epoch(e))
    }

    /// Leave the group (other members take the partitions at once).
    pub fn leave(&self) -> Result<(), Error> {
        let m = self.member.borrow();
        self.conn.run(|c| m.group.leave(c))
    }

    fn remember(&self, epoch: u64, input: TickInput) {
        let mut cache = self.cache.borrow_mut();
        cache.insert(epoch, input);
        while cache.len() > self.source_limits.cache_epochs.max(1) {
            cache.pop_first();
        }
    }

    fn decode(&self, spans: &[Span]) -> Result<(TickInput, Vec<u64>), Error> {
        let mut acc = Accumulator::new(&self.widths, self.limits)?;
        let mut budget = Budget::new(self.limits);
        let mut lsns = Vec::with_capacity(spans.len());
        for (i, (t, s)) in self.topics.iter().zip(spans).enumerate() {
            let binding = &self.policy.bindings[i];
            let width = self.widths[binding.input];
            let mut next = s.start_lsn;
            if s.owned {
                for (_, record) in self.conn.fetch(&t.topic, t.partition, s.start, s.end)? {
                    budget.charge(1)?;
                    let (header, row) = decode(record.value.as_ref(), width)?;
                    if self.policy.binding(header)? != i {
                        return Err(Error::Cdc("partition"));
                    }
                    if header.source_lsn < next {
                        continue;
                    }
                    if header.source_lsn != next {
                        return Err(Error::Cdc("source offset"));
                    }
                    next = next.checked_add(1).ok_or(Error::Overflow)?;
                    acc.add(
                        binding.input,
                        &row,
                        i128::from(header.z_weight),
                        &mut budget,
                    )?;
                }
            }
            lsns.push(next);
        }
        self.decoded.set(self.decoded.get() + 1);
        let deltas = acc.finish()?;
        Ok((TickInput { deltas }, lsns))
    }
}

fn decode(value: Option<&Vec<u8>>, width: usize) -> Result<(CdcHeader, Row), Error> {
    let bytes = value.ok_or(Error::Cdc("record without value"))?;
    crate::port::kg_decode_record(bytes, width)
}

#[cfg(test)]
fn decode_ref(value: Option<&Vec<u8>>, width: usize) -> Result<(CdcHeader, Row), Error> {
    let bytes = value.ok_or(Error::Cdc("record without value"))?;
    if bytes.len() != CdcHeader::BYTES + CELL_BYTES * width {
        return Err(Error::Cdc("record length"));
    }
    let header = CdcHeader::decode(&bytes[..CdcHeader::BYTES])?;
    let row = bytes[CdcHeader::BYTES..]
        .as_chunks::<CELL_BYTES>()
        .0
        .iter()
        .map(|c| i64::from_le_bytes(*c))
        .collect();
    Ok((header, row))
}

impl EpochSource for KafkaGroupSource {
    fn epochs(&self) -> u64 {
        self.index.borrow().epochs()
    }
    fn read(&self, epoch: u64) -> Result<TickInput, Error> {
        if let Some(t) = self.cache.borrow().get(&epoch) {
            return Ok(t.clone());
        }
        let spans = self.index.borrow().spans(epoch)?;
        let (input, lsns) = self.decode(&spans)?;
        if lsns.iter().zip(&spans).any(|(l, s)| *l != s.end_lsn) {
            return Err(Error::Kafka("replay differs from the indexed epoch"));
        }
        self.remember(epoch, input.clone());
        Ok(input)
    }
}

impl GroupOffsetSource for KafkaGroupSource {
    fn offsets_after(&self, epoch: u64) -> Result<Option<GroupOffsets>, Error> {
        // Publication can take long: keep the session alive.
        self.heartbeat()?;
        let spans = self.index.borrow().spans(epoch)?;
        let (generation, member_id, owned) = {
            let m = self.member.borrow();
            (m.group.generation(), m.group.member_id(), m.group.owned())
        };
        let mut offsets = Vec::new();
        for (i, s) in spans.iter().enumerate() {
            if !s.owned {
                continue;
            }
            let t = &self.topics[i];
            // The epoch must continue exactly where the group's offset is: a
            // partition another member read meanwhile, or one the group gave
            // away, would deliver its records twice.
            let committed =
                self.conn
                    .group_offsets(&self.group.group_id, &t.topic, &[t.partition])?;
            let committed = committed.get(&t.partition).map(|(offset, _)| *offset);
            if let Some((offset, lsn)) =
                self.index
                    .borrow()
                    .publish(epoch, i, owned.contains(&i), committed)?
            {
                offsets.push((t.topic.clone(), t.partition, offset, input_metadata(lsn)));
            }
        }
        if offsets.is_empty() {
            return Ok(None);
        }
        Ok(Some(GroupOffsets {
            group: self.group.group_id.clone(),
            generation,
            member_id,
            instance_id: self.group.instance_id.clone(),
            offsets,
        }))
    }
    fn published(&self, epoch: u64) {
        let mut m = self.member.borrow_mut();
        m.published = Some(m.published.map_or(epoch, |p| p.max(epoch)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn group_metadata_and_decode_match_reference() {
        for lsn in [0, 1, 9, 10, 42, 123_456_789, u64::MAX] {
            let meta = input_metadata(lsn);
            assert_eq!(meta, input_metadata_ref(lsn));
            assert_eq!(parse_input_metadata(&meta), parse_input_metadata_ref(&meta));
        }
        for bad in [
            "",
            "vflux/1 l=",
            "vflux/2 l=1",
            "vflux/1 l=abc",
            "vflux/1 l=-1",
            "vflux/1 l=18446744073709551616",
        ] {
            assert_eq!(parse_input_metadata(bad), parse_input_metadata_ref(bad));
        }

        let header = CdcHeader {
            source_lsn: 77,
            event_ts_ms: -5,
            z_weight: 2,
            partition_id: 3,
            schema_id: 9,
            flags: 0,
        };
        let mut payload = header.encode().to_vec();
        payload.extend_from_slice(&42i64.to_le_bytes());
        payload.extend_from_slice(&(-99i64).to_le_bytes());
        assert_eq!(decode(Some(&payload), 2), decode_ref(Some(&payload), 2));
        assert_eq!(decode(Some(&payload), 1), decode_ref(Some(&payload), 1));
        assert_eq!(decode(None, 2), decode_ref(None, 2));
    }
}
