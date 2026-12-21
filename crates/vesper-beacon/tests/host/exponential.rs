//! Samples from Beacon's public exponential histogram API. The independent
//! floating-point reference uses the host libm. Anvil checks intervals,
//! powers of two, exact integer bounds and count preservation.
pub mod observe;
use observe::Trace;
use vesper_beacon::*;

const SMALL_SCALES: i32 = 4;
const SAMPLES: usize = 20_000;
const RECORDS: usize = 5_000;
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;

fn xorshift(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn sample(state: &mut u64) -> u64 {
    xorshift(state) >> (xorshift(state) % u64::from(u64::BITS))
}

#[test]
fn bucket_index_is_exact_at_small_scales() {
    let mut t = Trace::default();
    for v in 1..=u64::from(u16::MAX) {
        for s in 0..SMALL_SCALES {
            t.words(&[crate::observe::signed(exp_bucket_index(v, s))]);
        }
    }
    t.verdict("exact");
}

#[test]
fn bucket_index_matches_floating_point_bounds_at_every_scale() {
    let mut t = Trace::default();
    let mut st = SEED;
    t.words(&[
        crate::observe::signed(EXP_HISTOGRAM_MIN_SCALE),
        crate::observe::signed(EXP_HISTOGRAM_MAX_SCALE),
    ]);
    for _ in 0..SAMPLES {
        let v = sample(&mut st).max(1);
        t.words(&[v]);
        for s in EXP_HISTOGRAM_MIN_SCALE..=EXP_HISTOGRAM_MAX_SCALE {
            let scaled = (v as f64).log2() * 2f64.powi(s);
            t.words(&[
                crate::observe::signed(exp_bucket_index(v, s)),
                scaled.to_bits(),
            ]);
        }
    }
    for s in EXP_HISTOGRAM_MIN_SCALE..=EXP_HISTOGRAM_MAX_SCALE {
        for k in 0..u64::BITS {
            t.words(&[crate::observe::signed(exp_bucket_index(1u64 << k, s))]);
        }
    }
    t.verdict("scaled");
}

#[test]
fn starts_at_the_finest_scale_and_downscales_to_fit() {
    let mut t = Trace::default();
    let mut h = ExponentialHistogram::default();
    t.words(&[crate::observe::signed(h.scale()), h.min().is_some() as u64]);
    h.record(0).unwrap();
    h.record(1000).unwrap();
    t.words(&[
        crate::observe::signed(h.scale()),
        h.zero_count(),
        crate::observe::signed(h.offset()),
        crate::observe::signed(exp_bucket_index(1000, EXP_HISTOGRAM_MAX_SCALE)),
        h.positive_counts().len() as u64,
    ]);
    t.words(h.positive_counts());
    h.record(1).unwrap();
    h.record(u64::MAX).unwrap();
    let s = h.scale();
    t.words(&[
        crate::observe::signed(s),
        crate::observe::signed(h.offset()),
        h.positive_counts().len() as u64,
    ]);
    t.words(h.positive_counts());
    for v in [1, 1000, u64::MAX] {
        t.words(&[crate::observe::signed(exp_bucket_index(v, s))]);
    }
    for v in [1, u64::MAX] {
        t.words(&[crate::observe::signed(exp_bucket_index(v, s + 1))]);
    }
    t.words(&[h.total_count(), h.min().unwrap(), h.max().unwrap()]);
    crate::observe::wide(&mut t, h.sum());
    t.verdict("downscale");
}

#[test]
fn random_observations_keep_every_count_within_the_bound() {
    let mut t = Trace::default();
    let mut st = 7;
    let mut h = ExponentialHistogram::default();
    for _ in 0..RECORDS {
        let v = sample(&mut st);
        let before = h.scale();
        h.record(v).unwrap();
        t.words(&[
            v,
            crate::observe::signed(before),
            crate::observe::signed(h.scale()),
            h.zero_count(),
            h.positive_counts().len() as u64,
        ]);
        t.words(h.positive_counts());
        if v != 0 {
            t.words(&[
                crate::observe::signed(exp_bucket_index(v, h.scale())),
                crate::observe::signed(h.offset()),
            ]);
        }
    }
    t.verdict("random");
}

#[test]
fn footprint_is_fixed() {
    let mut t = Trace::default();
    t.words(&[
        ExponentialHistogram::FOOTPRINT_BYTES as u64,
        size_of::<ExponentialHistogram>() as u64,
    ]);
    t.verdict("exponential-size");
}
