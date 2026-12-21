//! PTO lease table and EDT launch queue behaviour.

pub mod observe;
use observe::{Trace, debug};
use std::collections::BTreeSet;

use vesper_warp_wheel::{
    Clock, EdtLaunchQueue, LeaseKey, MAX_PACKET_NUMBER, PacketNumberSpace as Space,
    RetransmitLeases, VirtualClock, WheelConfig,
};

/// A linear stand-in for an in-flight packet: dropping it un-consumed panics.
#[derive(Debug, PartialEq, Eq)]
struct Lease(u64);
impl Lease {
    fn consume(self) -> u64 {
        let pn = self.0;
        std::mem::forget(self);
        pn
    }
}
impl Drop for Lease {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            panic!("lease {} dropped without being consumed", self.0);
        }
    }
}

fn cfg(capacity: u32) -> WheelConfig {
    WheelConfig {
        tick_ns: 1_000,
        slot_bits: 5,
        levels: 3,
        capacity,
        start_ns: 0,
    }
}

#[test]
fn ack_removes_lease_and_pto_fires_the_rest() {
    let mut trace = Trace::default();
    let mut t = RetransmitLeases::new(cfg(64)).unwrap();
    let mut clock = VirtualClock::default();
    for pn in 0..10 {
        t.park(Space::ApplicationData, pn, 1_000_000 + pn * 10, Lease(pn))
            .unwrap();
    }
    t.park(Space::Handshake, 3, 2_000_000, Lease(1003)).unwrap();
    for pn in [1, 4, 7] {
        trace.words(&[t.on_ack(Space::ApplicationData, pn).unwrap().consume()]);
    }
    // Duplicate ACK and ACK for a never-sent packet are typed errors.
    debug(&mut trace, t.on_ack(Space::ApplicationData, 4).unwrap_err());
    debug(&mut trace, t.on_ack(Space::Initial, 3).unwrap_err());
    trace.words(&[t.contains(LeaseKey {
        space: Space::Handshake,
        pn: 3,
    }) as u64]);

    clock.advance_to(999_999).unwrap();
    trace.words(&[t.poll_pto(clock.now_ns()).unwrap().is_none() as u64]);
    clock.advance_to(1_000_050).unwrap();
    trace.words(&[clock.now_ns()]);
    while let Some(f) = t.poll_pto(clock.now_ns()).unwrap() {
        trace.words(&[f.deadline_ns, f.key.pn, f.lease.consume()]);
    }
    // Fired leases are no longer ACKable.
    debug(&mut trace, t.on_ack(Space::ApplicationData, 2).unwrap_err());
    // Rearm moves the PTO.
    t.rearm(Space::ApplicationData, 6, 5_000_000).unwrap();
    debug(
        &mut trace,
        t.rearm(Space::ApplicationData, 2, 1).unwrap_err(),
    );
    while let Some(f) = t.poll_pto(3_000_000).unwrap() {
        trace.words(&[f.lease.consume()]);
    }
    trace.words(&[
        t.on_ack(Space::ApplicationData, 6).unwrap().consume(),
        t.is_empty() as u64,
    ]);
    trace.verdict("ack");
}

#[test]
fn park_refusals_return_the_lease() {
    let mut trace = Trace::default();
    let mut t = RetransmitLeases::new(cfg(2)).unwrap();
    t.park(Space::Initial, 0, 10, Lease(0)).unwrap();
    let e = t.park(Space::Initial, 0, 10, Lease(100)).unwrap_err();
    debug(&mut trace, e.kind);
    trace.words(&[e.into_lease().consume()]);
    let e = t
        .park(Space::Initial, MAX_PACKET_NUMBER, 10, Lease(101))
        .unwrap_err();
    debug(&mut trace, e.kind);
    trace.words(&[e.into_lease().consume()]);
    t.park(Space::Initial, 1, 10, Lease(1)).unwrap();
    let e = t.park(Space::Initial, 2, 10, Lease(102)).unwrap_err();
    debug(&mut trace, e.kind);
    trace.words(&[e.into_lease().consume()]);
    let mut out = Vec::new();
    t.drain(|_, l| out.push(l.consume()));
    out.sort();
    trace.words(&out);
    trace.verdict("park");
}

#[test]
fn discard_space_and_index_stay_consistent_under_churn() {
    let mut trace = Trace::default();
    let mut t: RetransmitLeases<Lease> = RetransmitLeases::new(cfg(256)).unwrap();
    let mut model = BTreeSet::new();
    let spaces = [Space::Initial, Space::Handshake, Space::ApplicationData];
    let mut x = 1u64;
    const ACK: u64 = 0;
    const PARK: u64 = 1;
    const REFUSED: u64 = 2;
    for round in 0..2_000u64 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        let space = spaces[(x >> 33) as usize % 3];
        let pn = (x >> 40) % 300;
        let key = LeaseKey { space, pn };
        if model.contains(&key) {
            trace.words(&[ACK, pn, t.on_ack(space, pn).unwrap().consume()]);
            model.remove(&key);
        } else {
            match t.park(space, pn, u64::MAX / 4, Lease(pn)) {
                Ok(()) => {
                    trace.words(&[PARK]);
                    model.insert(key);
                }
                Err(e) => trace.words(&[REFUSED, pn, e.into_lease().consume()]),
            }
        }
        if round % 500 == 499 {
            let mut gone = Vec::new();
            t.discard_space(Space::Handshake, |k, l| {
                gone.push((k, l.consume()));
            });
            trace.words(&[gone.len() as u64]);
            for (k, lease) in gone {
                trace.words(&[k.pn, lease, model.remove(&k) as u64]);
            }
            trace.words(&[model.iter().filter(|k| k.space == Space::Handshake).count() as u64]);
        }
        trace.words(&[t.len() as u64, model.len() as u64]);
        for k in &model {
            trace.words(&[t.contains(*k) as u64]);
        }
    }
    t.drain(|_, l| {
        l.consume();
    });
    trace.verdict("churn");
}

#[test]
fn edt_queue_releases_in_order_and_never_early() {
    let mut trace = Trace::default();
    let mut q = EdtLaunchQueue::new(cfg(128), 1_000_000).unwrap();
    let mut x = 9u64;
    let mut now = 0u64;
    let mut last = 0u64;
    const SUBMIT: u64 = 0;
    const REJECT: u64 = 1;
    const POLL: u64 = 2;
    for _ in 0..5_000 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        if (x >> 60) < 10 {
            let edt = now + (x >> 20) % 1_200_000;
            let edt = edt.max(last);
            match q.submit(now, edt, Lease(edt)) {
                Ok(()) => trace.words(&[SUBMIT]),
                Err(e) => {
                    trace.words(&[REJECT, now, edt]);
                    debug(&mut trace, e.kind);
                    trace.words(&[e.into_packet().consume()]);
                }
            }
        } else {
            now += (x >> 30) % 50_000;
            let mut releases = Vec::new();
            while let Some(l) = q.poll_release(now).unwrap() {
                last = l.edt_ns;
                releases.push((last, l.packet.consume()));
            }
            trace.words(&[POLL, now, releases.len() as u64]);
            for (edt, lease) in releases {
                trace.words(&[edt, lease]);
            }
            let hint = q.next_wake_hint_ns();
            trace.words(&[hint.is_some() as u64]);
            if let Some(hint) = hint {
                trace.words(&[hint]);
            }
        }
        trace.words(&[q.len() as u64]);
    }
    q.drain(|_, p| {
        p.consume();
    });
    trace.verdict("release");
}

#[test]
fn edt_horizon_and_order_rejections_return_packet() {
    let mut trace = Trace::default();
    let mut q = EdtLaunchQueue::new(cfg(8), 500).unwrap();
    let e = q.submit(1_000, 1_501, Lease(1)).unwrap_err();
    debug(&mut trace, e.kind);
    trace.words(&[e.into_packet().consume()]);
    q.submit(1_000, 1_500, Lease(2)).unwrap();
    q.submit(1_000, 1_200, Lease(3)).unwrap();
    q.submit(1_000, 1_200, Lease(4)).unwrap();
    trace.words(&[q.poll_release(1_199).unwrap().is_none() as u64]);
    // Equal EDTs leave FIFO.
    trace.words(&[q.poll_release(1_300).unwrap().unwrap().packet.consume()]);
    trace.words(&[q.poll_release(1_300).unwrap().unwrap().packet.consume()]);
    let e = q.submit(1_300, 1_100, Lease(5)).unwrap_err();
    debug(&mut trace, e.kind);
    trace.words(&[e.into_packet().consume()]);
    let e = q.submit(1_299, 1_400, Lease(6)).unwrap_err();
    debug(&mut trace, e.kind);
    trace.words(&[e.into_packet().consume()]);
    // A past-but-not-behind EDT departs on the next poll.
    q.submit(1_300, 1_250, Lease(7)).unwrap();
    trace.words(&[q.poll_release(1_300).unwrap().unwrap().packet.consume()]);
    trace.words(&[q.poll_release(1_500).unwrap().unwrap().packet.consume()]);
    trace.words(&[q.is_empty() as u64]);
    trace.verdict("horizon");
}
