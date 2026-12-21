//! The group member state the Vesper member replaced, kept as the test
//! reference: both drive one scripted broker and must send the same frames,
//! return the same results and reach the same state.
use super::super::codec::Joined;
use super::super::wire::{VERSIONS, code};
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use std::hint::black_box;
use std::time::Instant;

const ASSIGNOR: &str = "vesper-flux-roundrobin";

type Offer = (String, i32, BTreeSet<usize>);

pub(super) struct Reference {
    group: String,
    instance: Option<String>,
    session: Duration,
    rebalance_timeout: Duration,
    topics: Vec<KafkaBinding>,
    member_id: String,
    generation: i32,
    owned: BTreeSet<usize>,
    rebalance: bool,
    lost: bool,
    joins: u64,
    staged: Option<Offer>,
}

impl Reference {
    fn new(
        group: &str,
        instance: Option<&str>,
        session: Duration,
        rebalance_timeout: Duration,
        topics: &[KafkaBinding],
    ) -> Self {
        Self {
            group: group.into(),
            instance: instance.map(Into::into),
            session,
            rebalance_timeout,
            topics: topics.to_vec(),
            member_id: String::new(),
            generation: -1,
            owned: BTreeSet::new(),
            rebalance: false,
            lost: false,
            joins: 0,
            staged: None,
        }
    }

    fn join(&mut self, link: &mut impl GroupLink) -> KResult<Vec<usize>> {
        let meta = codec::subscription(&self.topics)?;
        let (st, rt) = (millis(self.session)?, millis(self.rebalance_timeout)?);
        let wait = self.rebalance_timeout + JOIN_SLACK;
        let mut member_id = self.member_id.clone();
        let joined = loop {
            let mut out: Option<Joined> = None;
            let r = link.join(
                &mut out,
                &self.group,
                wait,
                |_, h| {
                    codec::join_group_request(
                        h,
                        &self.group,
                        st as i32,
                        rt as i32,
                        &member_id,
                        self.instance.as_deref(),
                        ASSIGNOR,
                        &meta,
                    )
                },
                |out, body| {
                    *out = Some(codec::join_group(body)?);
                    Ok(())
                },
            );
            match r {
                Ok(()) => {
                    let j = out.expect("accepted reply");
                    if j.retry {
                        member_id = j.member_id;
                    } else {
                        break j;
                    }
                }
                Err(Fail::Code(code::UNKNOWN_MEMBER_ID, _)) if !member_id.is_empty() => {
                    member_id.clear();
                }
                Err(e) => return Err(e),
            }
        };
        if joined.protocol != ASSIGNOR {
            return Err(Fail::Local(Error::Kafka("group assignor")));
        }
        let assignments = if joined.leader == joined.member_id {
            self.assign(&joined.members)?
        } else {
            Vec::new()
        };
        let mine = link.once(&mut (), &self.group, api::SYNC_GROUP, |_, h| {
            codec::sync_group_request(
                h,
                &self.group,
                joined.generation,
                &joined.member_id,
                self.instance.as_deref(),
                &assignments,
            )
        })?;
        let mine = codec::sync_group(&mine)?;
        let mut owned = BTreeSet::new();
        for (t, p) in codec::parse_assignment(&mine)? {
            let i = self
                .topics
                .iter()
                .position(|b| b.topic == t && b.partition == p)
                .ok_or(Fail::Local(Error::Kafka("assignment outside the bindings")))?;
            owned.insert(i);
        }
        let offered = owned.iter().copied().collect();
        self.staged = Some((joined.member_id, joined.generation, owned));
        Ok(offered)
    }

    fn assign(&self, members: &[(String, Vec<u8>)]) -> KResult<Vec<(String, Vec<u8>)>> {
        let own = codec::subscription(&self.topics)?;
        if members.iter().any(|(_, meta)| *meta != own) {
            return Err(Fail::Local(Error::Kafka(
                "group members subscribe to different bindings",
            )));
        }
        let mut ids: Vec<&str> = members.iter().map(|(m, _)| m.as_str()).collect();
        ids.sort_unstable();
        let mut per: BTreeMap<&str, BTreeMap<String, Vec<i32>>> =
            ids.iter().map(|m| (*m, BTreeMap::new())).collect();
        for (i, b) in self.topics.iter().enumerate() {
            let m = ids[i % ids.len().max(1)];
            per.entry(m)
                .or_default()
                .entry(b.topic.clone())
                .or_default()
                .push(b.partition);
        }
        per.into_iter()
            .map(|(m, parts)| Ok((m.to_string(), codec::assignment(&parts)?)))
            .collect()
    }

    fn adopt(&mut self) {
        let (member_id, generation, owned) = self.staged.take().expect("offered");
        self.member_id = member_id;
        self.generation = generation;
        self.owned = owned;
        self.rebalance = false;
        self.lost = false;
        self.joins += 1;
    }

    fn abandon(&mut self) {
        self.staged = None;
    }

    fn heartbeat(&mut self, link: &mut impl GroupLink) -> KResult<()> {
        let (generation, id) = (self.generation, self.member_id.clone());
        let mut flags = (false, false);
        let r = link.coordinated(
            &mut flags,
            GROUP,
            &self.group,
            api::HEARTBEAT,
            |_, h| {
                codec::heartbeat_request(h, &self.group, generation, &id, self.instance.as_deref())
            },
            |flags, body| match codec::code(body, "heartbeat") {
                Err(Fail::Code(code::REBALANCE_IN_PROGRESS, _)) => {
                    *flags = (true, false);
                    Ok(())
                }
                Err(Fail::Code(code::ILLEGAL_GENERATION | code::UNKNOWN_MEMBER_ID, _)) => {
                    *flags = (true, true);
                    Ok(())
                }
                other => other,
            },
        );
        if r.is_ok() {
            self.rebalance |= flags.0;
            self.lost |= flags.1;
        }
        r
    }

    fn leave(&self, link: &mut impl GroupLink) -> KResult<()> {
        let body = link.once(&mut (), &self.group, api::LEAVE_GROUP, |_, h| {
            codec::leave_group_request(h, &self.group, &self.member_id, self.instance.as_deref())
        })?;
        codec::code(&body, "leave group")
    }

    fn poll(&self, cut: u64, published: Option<u64>) -> KResult<GroupAction> {
        if !self.rebalance {
            return Ok(GroupAction::PollRecords);
        }
        let all_published = cut == 0 || published.is_some_and(|p| p + 1 >= cut);
        if !all_published && self.lost {
            return Err(Fail::Local(Error::Kafka(
                "group membership lost with unpublished epochs",
            )));
        }
        Ok(if all_published {
            GroupAction::Rejoin
        } else {
            GroupAction::WaitForPublish
        })
    }
}

/// A seeded xorshift generator: the same script for both members.
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }
}

/// The attempts the scripted broker allows a retriable failure.
const ATTEMPTS: usize = 3;
const ERROR_ONE_IN: u64 = 5;
const TRUNCATED_ONE_IN: u64 = 29;
const CHALLENGE_ONE_IN: u64 = 6;
const FOREIGN_PROTOCOL_ONE_IN: u64 = 31;
const FOREIGN_METADATA_ONE_IN: u64 = 19;
const OUTSIDE_ONE_IN: u64 = 23;
const ERRORS: &[i16] = &[
    code::COORDINATOR_NOT_AVAILABLE,
    code::NOT_COORDINATOR,
    code::ILLEGAL_GENERATION,
    code::UNKNOWN_MEMBER_ID,
    code::REBALANCE_IN_PROGRESS,
    code::FENCED_INSTANCE_ID,
    code::CORRUPT_MESSAGE,
];
const CLIENT_ID: &str = "member";
/// The member ids a broker hands out; the script's member is the one asked for.
const IDS: &[&str] = &["m-b", "m-a", "m-c", "m-aa"];

/// A broker that answers from a seeded script and records every frame.
struct Script {
    rng: Rng,
    corr: i32,
    errors: bool,
    topics: Vec<KafkaBinding>,
    log: Vec<Vec<u8>>,
    /// The leader's assignments, as sent in the last SyncGroup.
    sent: Vec<Vec<u8>>,
}

fn put_string(out: &mut Vec<u8>, text: &str) {
    out.extend_from_slice(&(text.len() as i16).to_be_bytes());
    out.extend_from_slice(text.as_bytes());
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as i32).to_be_bytes());
    out.extend_from_slice(bytes);
}

impl Script {
    fn new(seed: u64, errors: bool, topics: &[KafkaBinding]) -> Self {
        Self {
            rng: Rng::new(seed),
            corr: 0,
            errors,
            topics: topics.to_vec(),
            log: Vec::new(),
            sent: Vec::new(),
        }
    }

    fn head(&mut self, api_key: i16) -> Head<'static> {
        self.corr += 1;
        let version = VERSIONS
            .iter()
            .find(|(k, _, _)| *k == api_key)
            .expect("spoken API")
            .1;
        Head {
            version,
            corr: self.corr,
            cid: CLIENT_ID,
        }
    }

    fn error(&mut self) -> i16 {
        if self.errors && self.rng.one_in(ERROR_ONE_IN) {
            ERRORS[self.rng.below(ERRORS.len() as u64) as usize]
        } else {
            code::NONE
        }
    }

    fn join_reply(&mut self) -> Vec<u8> {
        let me = IDS[self.rng.below(IDS.len() as u64) as usize];
        let mut error = self.error();
        if error == code::NONE && self.rng.one_in(CHALLENGE_ONE_IN) {
            error = code::MEMBER_ID_REQUIRED;
        }
        let protocol = if self.errors && self.rng.one_in(FOREIGN_PROTOCOL_ONE_IN) {
            "range"
        } else {
            ASSIGNOR
        };
        let others = self.rng.below(IDS.len() as u64) as usize;
        let mut ids = vec![me];
        ids.extend(IDS.iter().filter(|i| **i != me).take(others));
        let leading = self.rng.one_in(2);
        let leader = if leading { me } else { "m-z" };
        let mut out = Vec::new();
        out.extend_from_slice(&0i32.to_be_bytes());
        out.extend_from_slice(&error.to_be_bytes());
        out.extend_from_slice(&(self.corr % 97).to_be_bytes());
        put_string(&mut out, protocol);
        put_string(&mut out, leader);
        put_string(&mut out, me);
        let members: &[&str] = if leading { &ids } else { &[] };
        out.extend_from_slice(&(members.len() as i32).to_be_bytes());
        for id in members {
            put_string(&mut out, id);
            out.extend_from_slice(&(-1i16).to_be_bytes());
            let mut meta = codec::subscription(&self.topics).expect("subscription");
            if self.errors && self.rng.one_in(FOREIGN_METADATA_ONE_IN) {
                meta.push(0);
            }
            put_bytes(&mut out, &meta);
        }
        out
    }

    fn sync_reply(&mut self) -> Vec<u8> {
        let error = self.error();
        let mut parts: BTreeMap<String, Vec<i32>> = BTreeMap::new();
        for b in &self.topics {
            if self.rng.one_in(2) {
                parts.entry(b.topic.clone()).or_default().push(b.partition);
            }
        }
        if self.errors && self.rng.one_in(OUTSIDE_ONE_IN) {
            parts.entry("elsewhere".into()).or_default().push(0);
        }
        let assignment = codec::assignment(&parts).expect("assignment");
        let mut out = Vec::new();
        out.extend_from_slice(&0i32.to_be_bytes());
        out.extend_from_slice(&error.to_be_bytes());
        put_bytes(&mut out, &assignment);
        out
    }

    fn reply(&mut self, api_key: i16) -> Vec<u8> {
        let mut out = match api_key {
            api::JOIN_GROUP => self.join_reply(),
            api::SYNC_GROUP => self.sync_reply(),
            _ => {
                let mut out = 0i32.to_be_bytes().to_vec();
                out.extend_from_slice(&self.error().to_be_bytes());
                if api_key == api::LEAVE_GROUP {
                    out.extend_from_slice(&0i32.to_be_bytes());
                }
                out
            }
        };
        if self.errors && self.rng.one_in(TRUNCATED_ONE_IN) {
            let keep = self.rng.below(out.len() as u64) as usize;
            out.truncate(keep);
        }
        out
    }

    fn send<S>(
        &mut self,
        state: &mut S,
        api_key: i16,
        encode: &impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
    ) -> KResult<Vec<u8>> {
        let head = self.head(api_key);
        let frame = encode(state, &head)?;
        if api_key == api::SYNC_GROUP {
            self.sent.push(frame.clone());
        }
        self.log.push(frame);
        Ok(self.reply(api_key))
    }

    fn exchange<S>(
        &mut self,
        state: &mut S,
        api_key: i16,
        encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
        accept: impl Fn(&mut S, &[u8]) -> KResult<()>,
    ) -> KResult<()> {
        let mut attempt = 0;
        loop {
            attempt += 1;
            let body = self.send(state, api_key, &encode)?;
            match accept(state, &body) {
                Err(e) if e.retriable() && attempt < ATTEMPTS => {}
                other => return other,
            }
        }
    }
}

impl ProducerLink for Script {
    fn init_producer(
        &mut self,
        _txn: Option<&str>,
        _timeout: Duration,
    ) -> KResult<((i64, i16), Vec<u8>)> {
        unreachable!("a group member has no producer")
    }

    fn coordinated<S>(
        &mut self,
        state: &mut S,
        _kind: i8,
        _key: &str,
        api_key: i16,
        encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
        accept: impl Fn(&mut S, &[u8]) -> KResult<()>,
    ) -> KResult<()> {
        self.exchange(state, api_key, encode, accept)
    }

    fn to_leader<S>(
        &mut self,
        _state: &mut S,
        _topic: &str,
        _partition: i32,
        _api_key: i16,
        _encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
        _accept: impl Fn(&mut S, &[u8]) -> KResult<i64>,
    ) -> KResult<i64> {
        unreachable!("a group member has no partition leader")
    }
}

impl GroupLink for Script {
    fn join<S>(
        &mut self,
        state: &mut S,
        _group: &str,
        _wait: Duration,
        encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
        accept: impl Fn(&mut S, &[u8]) -> KResult<()>,
    ) -> KResult<()> {
        self.exchange(state, api::JOIN_GROUP, encode, accept)
    }

    fn once<S>(
        &mut self,
        state: &mut S,
        _group: &str,
        api_key: i16,
        encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
    ) -> KResult<Vec<u8>> {
        self.send(state, api_key, &encode)
    }
}

#[derive(Debug)]
enum Op {
    /// Join; the flag says whether the positions are then found.
    Join(bool),
    Heartbeat,
    Poll(u64, Option<u64>),
    Leave,
}

fn next_op(rng: &mut Rng) -> Op {
    const EPOCHS: u64 = 4;
    match rng.below(10) {
        0 | 1 => Op::Join(!rng.one_in(4)),
        2..=5 => Op::Heartbeat,
        6..=8 => {
            let cut = rng.below(EPOCHS);
            let published = (!rng.one_in(3)).then(|| rng.below(EPOCHS));
            Op::Poll(cut, published)
        }
        _ => Op::Leave,
    }
}

fn shown<T: std::fmt::Debug>(r: KResult<T>) -> String {
    format!("{r:?}")
}

fn binding(topic: &str, partition: i32) -> KafkaBinding {
    KafkaBinding {
        topic: topic.into(),
        partition,
    }
}

fn bindings(seed: u64) -> Vec<KafkaBinding> {
    let all = [
        binding("orders", 0),
        binding("orders", 1),
        binding("events", 0),
        binding("events", 3),
        binding("a", 2),
    ];
    let n = 1 + seed as usize % all.len();
    all[..n].to_vec()
}

fn state(r: &Reference) -> (i32, String, Vec<usize>, bool, bool, u64) {
    (
        r.generation,
        r.member_id.clone(),
        r.owned.iter().copied().collect(),
        r.rebalance,
        r.lost,
        r.joins,
    )
}

fn vesper_state(v: &Membership) -> (i32, String, Vec<usize>, bool, bool, u64) {
    (
        v.generation(),
        v.member_id(),
        v.owned(),
        v.rebalancing(),
        v.lost(),
        v.joins(),
    )
}

/// Run one join on both members; `keep` is whether the positions are found.
fn join_both(
    rust: &mut Reference,
    a: &mut Script,
    vesper: &mut Membership,
    b: &mut Script,
    keep: bool,
) -> bool {
    let (x, y) = (rust.join(a), vesper.join(b));
    let joined = x.is_ok();
    assert_eq!(shown(x), shown(y));
    if joined && keep {
        rust.adopt();
        vesper.adopt().expect("adopt");
    } else {
        rust.abandon();
        vesper.abandon();
    }
    joined && keep
}

#[test]
fn vesper_member_matches_the_rust_member() {
    const SCRIPTS: u64 = 1_500;
    const OPS: usize = 40;
    /// Joins tried before a script gives up on becoming a member.
    const FIRST_JOINS: usize = 8;
    let (mut cases, mut joins, mut failures) = (0u64, 0u64, 0u64);
    for seed in 0..SCRIPTS {
        let topics = bindings(seed);
        let errors = seed % 8 != 1;
        let instance = (seed % 3 == 0).then_some("static-1");
        let (session, rebalance) = (Duration::from_secs(10), Duration::from_secs(30));
        let mut a = Script::new(seed, errors, &topics);
        let mut b = Script::new(seed, errors, &topics);
        let mut rust = Reference::new("g", instance, session, rebalance, &topics);
        let mut vesper =
            Membership::new("g", instance, session, rebalance, &topics).expect("member");
        // Like the source, a member joins before anything else.
        let joined =
            (0..FIRST_JOINS).any(|_| join_both(&mut rust, &mut a, &mut vesper, &mut b, true));
        assert_eq!(a.log, b.log, "seed {seed}: join frames");
        if !joined {
            failures += 1;
            continue;
        }
        joins += 1;
        let mut ops = Rng::new(seed ^ 0xABCD);
        for step in 0..OPS {
            let op = next_op(&mut ops);
            match op {
                Op::Join(keep) => {
                    joins += u64::from(join_both(&mut rust, &mut a, &mut vesper, &mut b, keep));
                }
                Op::Heartbeat => {
                    assert_eq!(
                        shown(rust.heartbeat(&mut a)),
                        shown(vesper.heartbeat(&mut b)),
                        "seed {seed} step {step}"
                    );
                }
                Op::Poll(cut, published) => {
                    assert_eq!(
                        shown(rust.poll(cut, published)),
                        shown(vesper.poll(cut, published)),
                        "seed {seed} step {step}: {op:?}"
                    );
                }
                Op::Leave => {
                    assert_eq!(
                        shown(rust.leave(&mut a)),
                        shown(vesper.leave(&mut b)),
                        "seed {seed} step {step}"
                    );
                }
            }
            cases += 1;
            assert_eq!(a.log, b.log, "seed {seed} step {step}: frames after {op:?}");
            assert_eq!(
                state(&rust),
                vesper_state(&vesper),
                "seed {seed} step {step}: {op:?}"
            );
        }
    }
    println!("flip-gate differential differences=0 cases={cases}");
    assert!(joins > SCRIPTS, "{joins} joins");
    assert!(failures < SCRIPTS / 10, "{failures} scripts never joined");
}

/// ABBA of the member's share of group traffic: joins (the leader
/// assigning) and heartbeats against a broker that always agrees.
#[test]
#[ignore = "benchmark"]
fn member_abba() {
    const SAMPLES: usize = 9;
    const ROUNDS: usize = 300;
    const HEARTBEATS: usize = 20;
    let topics = bindings(4);
    let (session, rebalance) = (Duration::from_secs(10), Duration::from_secs(30));
    let round_rust = |a: &mut Script, rust: &mut Reference| {
        if rust.join(a).is_ok() {
            rust.adopt();
        }
        for _ in 0..HEARTBEATS {
            black_box(rust.heartbeat(a).is_ok());
            black_box(rust.poll(1, Some(0)).is_ok());
        }
    };
    let round_vesper = |b: &mut Script, vesper: &mut Membership| {
        if vesper.join(b).is_ok() {
            vesper.adopt().expect("adopt");
        }
        for _ in 0..HEARTBEATS {
            black_box(vesper.heartbeat(b).is_ok());
            black_box(vesper.poll(1, Some(0)).is_ok());
        }
    };
    let time = |vesper_arm: bool| {
        let mut script = Script::new(1, false, &topics);
        let mut rust = Reference::new("g", None, session, rebalance, &topics);
        let mut member = Membership::new("g", None, session, rebalance, &topics).expect("member");
        let start = Instant::now();
        for _ in 0..ROUNDS {
            if vesper_arm {
                round_vesper(&mut script, &mut member);
            } else {
                round_rust(&mut script, &mut rust);
            }
            script.log.clear();
            script.sent.clear();
        }
        start.elapsed().as_nanos() as u64
    };
    let pairs: Vec<String> = (0..SAMPLES)
        .map(|i| {
            let first = i % 2 == 1;
            let (x, y) = (time(first), time(!first));
            let (rust, vesper) = if first { (y, x) } else { (x, y) };
            format!("{rust}:{vesper}")
        })
        .collect();
    println!("flip-gate pairs member {}", pairs.join(" "));
}
