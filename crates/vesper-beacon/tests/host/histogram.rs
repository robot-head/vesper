//! Observe the public bounded histogram API, including the native struct layout.
pub mod observe;
use core::num::NonZeroU64;
use observe::Trace;
use vesper_beacon::*;

#[test]
fn all_ranges_partition_u64_and_bound_error() {
    let mut t = Trace::default();
    t.words(&[HISTOGRAM_BINS as u64]);
    for i in 0..HISTOGRAM_BINS {
        let r = FastLogHistogram::bin_range(i).unwrap();
        t.words(&[r.lower, r.upper, r.estimate()]);
        for value in [r.lower, r.lower + (r.upper - r.lower) / 2, r.upper] {
            t.words(&[FastLogHistogram::bucket_index(value) as u64]);
        }
    }
    t.words(&[
        FastLogHistogram::bin_range(HISTOGRAM_BINS).is_some() as u64,
        FastLogHistogram::bin_range(usize::MAX).is_some() as u64,
        FastLogHistogram::bucket_index(8) as u64,
        FastLogHistogram::bucket_index(16) as u64,
        FastLogHistogram::bucket_index(u64::MAX) as u64,
    ]);
    t.verdict("ranges");
}

#[test]
fn records_track_counts_exemplars_sum_min_and_max() {
    let mut t = Trace::default();
    let mut h = FastLogHistogram::default();
    crate::observe::wide(&mut t, h.sum());
    t.words(&[
        h.min().is_some() as u64,
        h.max().is_some() as u64,
        h.total_count(),
        h.count(HISTOGRAM_BINS).is_some() as u64,
        h.exemplar(HISTOGRAM_BINS).is_some() as u64,
    ]);
    let values = [0, 1, 15, 16, 17, 1_000, 1_000_000, u64::MAX, u64::MAX];
    for (n, v) in values.into_iter().enumerate() {
        let id = NonZeroU64::new(n as u64 + 1).unwrap();
        h.record_with_exemplar(v, id).unwrap();
        let i = FastLogHistogram::bucket_index(v);
        t.words(&[v, h.exemplar(i).unwrap().get()]);
    }
    crate::observe::wide(&mut t, h.sum());
    t.words(&[
        h.total_count(),
        h.min().unwrap(),
        h.max().unwrap(),
        h.exemplar(2).is_some() as u64,
    ]);
    for i in 0..HISTOGRAM_BINS {
        t.words(&[h.count(i).unwrap()]);
    }
    t.verdict("records");
}

#[test]
fn footprint_is_fixed() {
    let mut t = Trace::default();
    t.bytes(IMPLEMENTATION.as_bytes());
    t.words(&[
        FastLogHistogram::FOOTPRINT_BYTES as u64,
        size_of::<FastLogHistogram>() as u64,
    ]);
    t.verdict("linear-size");
}
