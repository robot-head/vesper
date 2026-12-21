//! `.vchrono` parsing: limits, structural validation behind a valid MAC, and
//! no panics on arbitrary authenticated bytes.

pub mod verdict;
use verdict::observe;
use vesper_chrono::wire::{EFFECT_INOUT_WRITE, EFFECT_OBLIGATION};
use vesper_chrono::{
    Bundle, BundleError, BundleKey, BundleLimits, FlightRecorder, HopKind, RecorderConfig,
    RedactionPolicy,
};

fn key() -> BundleKey {
    BundleKey::new([5; 32])
}

fn sample() -> Bundle {
    let mut rec = FlightRecorder::new(RecorderConfig::small()).unwrap();
    rec.record_effect(1, 1, 3, 4, b"hello").unwrap();
    rec.record_inout_write(1, 2, 0xAB, 9).unwrap();
    let id = rec.mint_obligation(1, 3, 1, None).unwrap();
    rec.capture_snapshot(4, b"img").unwrap();
    rec.record_obligation_hop(1, 5, id, HopKind::UnpackDischarge, 2)
        .unwrap();
    rec.record_effect_digest(1, 6, 3, 4, b"digest me").unwrap();
    Bundle::capture(&rec, &RedactionPolicy::new(), b"meta")
}

fn reseal_err(mutate: impl FnOnce(&mut Bundle)) -> BundleError {
    let mut b = sample();
    mutate(&mut b);
    let bytes = b.seal(&key()).unwrap();
    Bundle::open(&bytes, &key(), &BundleLimits::default()).unwrap_err()
}

observe!(roundtrip, trace, {
    let b = sample();
    let bytes = b.seal(&key()).unwrap();
    trace.push(Bundle::open(&bytes, &key(), &BundleLimits::default()).unwrap());
    trace.push(b);
});

observe!(
    structurally_invalid_bundles_are_rejected_even_when_authenticated,
    trace,
    {
        trace.push(reseal_err(|b| b.records.swap(0, 1)));
        trace.push(reseal_err(|b| b.records[2].time_ns = 0));
        trace.push(reseal_err(|b| {
            b.records.remove(0);
        }));
        trace.push(reseal_err(|b| b.evicted_records = 1));
        trace.push(reseal_err(|b| b.records[1].payload.push(0)));
        trace.push(reseal_err(|b| {
            let r = b
                .records
                .iter_mut()
                .find(|r| r.effect_id == EFFECT_OBLIGATION)
                .unwrap();
            r.payload[16 + 4] = 9; // hop kind tag
        }));
        trace.push(reseal_err(|b| {
            let r = b
                .records
                .iter_mut()
                .find(|r| r.effect_id == EFFECT_INOUT_WRITE)
                .unwrap();
            r.payload[15] = 1; // explicit padding
        }));
        trace.push(reseal_err(|b| {
            b.records[5].payload.pop().map(drop).unwrap()
        }));
        trace.push(reseal_err(|b| b.snapshots[0].epoch_id = 2));
        trace.push(reseal_err(|b| b.records[0].effect_id = 0xFFF9));
        trace.push(reseal_err(|b| b.snapshots[0].start_lamport_seq = 99));
        trace.push(reseal_err(|b| {
            b.redactions.push(vesper_chrono::RedactionEntry {
                target: vesper_chrono::RedactionTarget::Record { lamport_seq: 1 },
                offset: 3,
                len: 10,
            })
        }));
    }
);

observe!(limits_and_truncation, trace, {
    let bytes = sample().seal(&key()).unwrap();
    let tight = BundleLimits {
        max_bytes: bytes.len() - 1,
        ..BundleLimits::default()
    };
    trace.push(Bundle::open(&bytes, &key(), &tight).unwrap_err());
    let few = BundleLimits {
        max_records: 2,
        ..BundleLimits::default()
    };
    trace.push(Bundle::open(&bytes, &key(), &few).unwrap_err());
    trace.push(Bundle::open(&bytes[..10], &key(), &BundleLimits::default()).unwrap_err());
    let mut magic = bytes.clone();
    magic[0] = b'X';
    trace.push(Bundle::open(&magic, &key(), &BundleLimits::default()).unwrap_err());
});

// Arbitrary bytes sealed with the right key exercise every parser path;
// each must return (a value or a typed error), never panic.
observe!(authenticated_garbage_never_panics, trace, {
    let good = sample().seal(&key()).unwrap();
    let body = &good[..good.len() - 32];
    let mut state = 0x1234_5678_9abc_def0u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };

    for i in 0..3_000 {
        let mut b = body.to_vec();
        match i % 3 {
            0 => {
                let at = 8 + (next() as usize) % (b.len() - 8);
                b[at] = next() as u8;
            }
            1 => b.truncate(8 + (next() as usize) % (b.len() - 8)),
            _ => {
                let at = 8 + (next() as usize) % (b.len() - 8);
                let n = (next() % 4) as usize;
                for _ in 0..n {
                    b.insert(at, next() as u8);
                }
            }
        }
        let mac = blake3::keyed_hash(&[5; 32], &b);
        b.extend_from_slice(mac.as_bytes());
        trace.flag(Bundle::open(&b, &key(), &BundleLimits::default()).is_err());
    }
});
