//! vesper-beacon-arrow depends on the `vesper-beacon` package, which is the
//! Vesper port in every build.
pub mod observe;
use observe::Trace;
use vesper_beacon::FastLogHistogram;

#[test]
fn arrow_links_the_vesper_beacon_build() {
    let mut trace = Trace::default();
    trace.bytes(vesper_beacon::IMPLEMENTATION.as_bytes());
    trace.words(&[
        FastLogHistogram::bucket_index(15) as u64,
        FastLogHistogram::bucket_index(16) as u64,
        FastLogHistogram::bucket_index(u64::MAX) as u64,
    ]);
    trace.verdict("linked");
}
