//! One member of a classic consumer group. Its member id, generation,
//! assignment and rebalance state are a `@vesper/flux-client` member;
//! [`GroupLink`] carries the requests.
use super::client::GROUP;
use super::codec::{self, Head};
use super::kafka::KafkaBinding;
use super::producer::ProducerLink;
use super::wire::{Fail, KResult, api};
use crate::Error;
use crate::port::channel_binding as channel;
use std::time::Duration;

pub(crate) use channel::vesper__flux_2client__GroupAction as GroupAction;

#[cfg(test)]
#[path = "kafka_membership_reference.rs"]
mod reference;

/// How much longer than the rebalance timeout a group join may block.
const JOIN_SLACK: Duration = Duration::from_secs(5);

/// The coordinator requests a group member makes, beyond the retried
/// [`ProducerLink::coordinated`].
pub(crate) trait GroupLink: ProducerLink {
    /// JoinGroup, waiting up to `wait` for the reply, retried while its
    /// failure allows.
    fn join<S>(
        &mut self,
        state: &mut S,
        group: &str,
        wait: Duration,
        encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
        accept: impl Fn(&mut S, &[u8]) -> KResult<()>,
    ) -> KResult<()>;

    /// A request to the group's coordinator, sent once.
    fn once<S>(
        &mut self,
        state: &mut S,
        group: &str,
        api_key: i16,
        encode: impl Fn(&mut S, &Head) -> KResult<Vec<u8>>,
    ) -> KResult<Vec<u8>>;
}

pub(crate) struct Membership {
    core: channel::vesper__flux_2client__Member,
    group: String,
    rebalance_timeout: Duration,
}

fn millis(d: Duration) -> KResult<i64> {
    i32::try_from(d.as_millis())
        .map(i64::from)
        .map_err(|_| Fail::Local(Error::Overflow))
}

fn refused(what: &'static str) -> impl Fn(channel::vesper__flux_2wire__KwErr) -> Fail {
    move |e| codec::group_fail(e, &[], what)
}

impl Membership {
    /// A member that has not joined: `topics` are the bindings, in the
    /// configured order that assignments index.
    pub(crate) fn new(
        group: &str,
        instance: Option<&str>,
        session_timeout: Duration,
        rebalance_timeout: Duration,
        topics: &[KafkaBinding],
    ) -> KResult<Self> {
        let names: Vec<u8> = topics.iter().flat_map(|t| t.topic.bytes()).collect();
        let lengths: Vec<u64> = topics.iter().map(|t| t.topic.len() as u64).collect();
        let partitions: Vec<i64> = topics.iter().map(|t| i64::from(t.partition)).collect();
        let core = channel::membership_new(
            group.as_bytes(),
            instance.is_some(),
            instance.unwrap_or("").as_bytes(),
            millis(session_timeout)?,
            millis(rebalance_timeout)?,
            &names,
            &lengths,
            &partitions,
        )
        .map_err(refused("join group"))?;
        Ok(Self {
            core,
            group: group.to_string(),
            rebalance_timeout,
        })
    }

    /// Join the group (answering its member-id challenges) and synchronize.
    /// Returns the indices of the offered bindings; they are the member's
    /// only after [`Membership::adopt`]. On failure, call
    /// [`Membership::abandon`].
    pub(crate) fn join(&mut self, link: &mut impl GroupLink) -> KResult<Vec<usize>> {
        let wait = self.rebalance_timeout + JOIN_SLACK;
        loop {
            let mut state = (&mut self.core, false);
            link.join(
                &mut state,
                &self.group,
                wait,
                |(core, _), h| {
                    channel::membership_join(core, i64::from(h.corr), h.cid.as_bytes())
                        .map_err(refused("join group"))
                },
                |(core, again), body| {
                    *again = channel::membership_join_reply(core, body)
                        .map_err(|e| codec::group_fail(e, body, "join group"))?;
                    Ok(())
                },
            )?;
            if !state.1 {
                break;
            }
        }
        let body = link.once(&mut self.core, &self.group, api::SYNC_GROUP, |core, h| {
            channel::membership_sync(core, i64::from(h.corr), h.cid.as_bytes())
                .map_err(refused("sync group"))
        })?;
        channel::membership_sync_reply(&mut self.core, &body)
            .map_err(|e| codec::group_fail(e, &body, "sync group"))?;
        Ok(indices(channel::membership_staged(&self.core)))
    }

    /// Take up the membership [`Membership::join`] offered.
    pub(crate) fn adopt(&mut self) -> KResult<()> {
        channel::membership_adopt(&mut self.core).map_err(refused("sync group"))
    }

    /// Forget a join that failed.
    pub(crate) fn abandon(&mut self) {
        channel::membership_abandon(&mut self.core);
    }

    /// Heartbeat: a pending rebalance or a lost membership is recorded.
    pub(crate) fn heartbeat(&mut self, link: &mut impl GroupLink) -> KResult<()> {
        link.coordinated(
            &mut self.core,
            GROUP,
            &self.group,
            api::HEARTBEAT,
            |core, h| {
                channel::membership_heartbeat(core, i64::from(h.corr), h.cid.as_bytes())
                    .map_err(refused("heartbeat"))
            },
            |core, body| {
                channel::membership_heartbeat_ack(core, body)
                    .map_err(|e| codec::group_fail(e, body, "heartbeat"))
            },
        )
    }

    /// Leave the group.
    pub(crate) fn leave(&self, link: &mut impl GroupLink) -> KResult<()> {
        let mut core = &self.core;
        let body = link.once(&mut core, &self.group, api::LEAVE_GROUP, |core, h| {
            channel::membership_leave(core, i64::from(h.corr), h.cid.as_bytes())
                .map_err(refused("leave group"))
        })?;
        codec::code(&body, "leave group")
    }

    /// Whether to read records, wait for the sink to publish, or rejoin,
    /// given the epochs cut and the last one published.
    pub(crate) fn poll(&self, cut: u64, published: Option<u64>) -> KResult<GroupAction> {
        channel::membership_poll(&self.core, cut, published).map_err(refused("poll"))
    }

    pub(crate) fn generation(&self) -> i32 {
        // Generations are the broker's i32.
        channel::membership_generation(&self.core) as i32
    }

    pub(crate) fn member_id(&self) -> String {
        String::from_utf8_lossy(&channel::membership_id(&self.core)).into_owned()
    }

    /// The indices of the bindings the member owns, ascending.
    pub(crate) fn owned(&self) -> Vec<usize> {
        indices(channel::membership_owned(&self.core))
    }

    #[cfg(test)]
    pub(crate) fn rebalancing(&self) -> bool {
        channel::membership_rebalance(&self.core)
    }

    #[cfg(test)]
    pub(crate) fn lost(&self) -> bool {
        channel::membership_lost(&self.core)
    }

    /// Completed joins.
    pub(crate) fn joins(&self) -> u64 {
        channel::membership_joins(&self.core)
    }
}

fn indices(words: Vec<u64>) -> Vec<usize> {
    words.into_iter().map(|i| i as usize).collect()
}
