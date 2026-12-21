//! Handle, capacity, clock and leak behaviour of the wheel.

pub mod observe;
use observe::{Trace, debug};
use vesper_warp_wheel::{MAX_TIME_NS, VirtualClock, Wheel, WheelConfig, leaked_timer_entries};

const FAR_DEADLINE: u64 = 1 << 60;
fn small(capacity: u32) -> Wheel<String> {
    Wheel::new(WheelConfig::with_capacity(capacity)).unwrap()
}

#[test]
fn stale_handles_after_cancel_and_fire_are_rejected() {
    let mut t = Trace::default();
    let mut w = small(2);
    let a = w.insert(10_000, "a".into()).unwrap();
    let b = w.insert(20_000, "b".into()).unwrap();
    t.bytes(w.cancel(a).unwrap().as_bytes());
    let c = w.insert(5_000, "c".into()).unwrap();
    t.bytes(w.poll(30_000).unwrap().unwrap().payload.as_bytes());
    t.bytes(w.poll(30_000).unwrap().unwrap().payload.as_bytes());
    debug(&mut t, w.cancel(b));
    debug(&mut t, w.deadline(&c));
    debug(&mut t, w.cancel(c));
    t.words(&[w.is_empty() as u64]);
    t.verdict("stale");
}

#[test]
fn foreign_handles_are_rejected() {
    let mut t = Trace::default();
    let mut w1 = small(4);
    let mut w2 = small(4);
    let h1 = w1.insert(1, "one".into()).unwrap();
    let h2 = w2.insert(1, "two".into()).unwrap();
    debug(&mut t, w2.cancel(h1));
    t.bytes(w2.cancel(h2).unwrap().as_bytes());
    t.words(&[w1.len() as u64]);
    w1.drain(|_, _| {});
    t.verdict("foreign");
}

#[test]
fn capacity_exhaustion_returns_payload() {
    let mut t = Trace::default();
    let mut w = small(1);
    let _h = w.insert(1, "kept".into()).unwrap();
    let err = w.insert(2, "refused".into()).unwrap_err();
    debug(&mut t, err.kind);
    t.bytes(err.into_payload().as_bytes());
    let err = small(1).insert(MAX_TIME_NS + 1, "far".into()).unwrap_err();
    debug(&mut t, err.kind);
    w.drain(|_, _| {});
    t.verdict("capacity");
}

#[test]
fn clock_never_moves_backwards() {
    let mut t = Trace::default();
    let mut w = small(1);
    w.advance(100).unwrap();
    debug(&mut t, w.advance(99));
    debug(&mut t, w.advance(u64::MAX));
    w.advance(MAX_TIME_NS).unwrap();
    let mut clock = VirtualClock::starting_at(5);
    t.words(&[clock.advance_to(4).is_err() as u64]);
    debug(&mut t, clock.advance_by(10));
    t.words(&[clock.advance_by(u64::MAX).is_err() as u64]);
    t.verdict("clock");
}

#[test]
fn invalid_configs_are_rejected() {
    let mut t = Trace::default();
    let base = WheelConfig::with_capacity(4);
    for c in [
        WheelConfig { tick_ns: 0, ..base },
        WheelConfig {
            slot_bits: 7,
            ..base
        },
        WheelConfig { levels: 11, ..base },
        WheelConfig {
            capacity: 0,
            ..base
        },
        WheelConfig {
            start_ns: u64::MAX,
            ..base
        },
    ] {
        debug(&mut t, Wheel::<u8>::new(c).unwrap_err());
    }
    t.verdict("config");
}

#[test]
fn far_jump_with_overflow_entry_is_cheap_and_exact() {
    let mut t = Trace::default();
    let mut w: Wheel<u8> = Wheel::new(WheelConfig {
        tick_ns: 1,
        slot_bits: 6,
        levels: 2,
        capacity: 2,
        start_ns: 0,
    })
    .unwrap();
    let _h = w.insert(FAR_DEADLINE, 1).unwrap();
    t.words(&[
        w.poll(FAR_DEADLINE - 1).unwrap().is_some() as u64,
        w.next_wake_hint_ns().unwrap(),
        w.poll(FAR_DEADLINE).unwrap().unwrap().deadline_ns,
    ]);
    t.verdict("far");
}

#[test]
fn leak_reporting_on_drop() {
    // Keep both drops in this test because the live counter is process-global.
    let mut t = Trace::default();
    let before = leaked_timer_entries();
    let mut w = small(4);
    let _ = w.insert(1, "x".into()).unwrap();
    let mut got = Vec::new();
    w.drain(|d, p| got.push((d, p)));
    drop(w);
    t.words(&[before, leaked_timer_entries(), got.len() as u64]);
    for (deadline, payload) in got {
        t.words(&[deadline]);
        t.bytes(payload.as_bytes());
    }
    let mut w = small(4);
    let _ = w.insert(1, "leak".into()).unwrap();
    let _ = w.insert(2, "leak".into()).unwrap();
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || drop(w)));
    t.words(&[
        leaked_timer_entries(),
        cfg!(debug_assertions) as u64,
        outcome.is_err() as u64,
    ]);
    if let Err(err) = outcome {
        t.bytes(
            err.downcast_ref::<String>()
                .map_or("", String::as_str)
                .as_bytes(),
        );
    }
    t.verdict("drop");
}
