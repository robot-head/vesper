//! The default check submits the four actual Beacon workloads to Anvil.
//! `aspect crate beacon abba` also links the Rust reference, checks its
//! live results and runs the four opt-in release measurements.
pub mod observe;
use observe::Trace;
use std::hint::black_box;

const OPS: u64 = 4096;

fn values() -> Vec<u64> {
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    (0..OPS)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            // Latency-like spread: mostly small, some up to u64::MAX.
            x >> (x % 64)
        })
        .collect()
}

macro_rules! workloads {
    ($module:ident, $krate:ident) => {
        pub mod $module {
            use super::*;
            use ::$krate::*;
            use core::num::NonZeroU64;

            pub fn histogram(values: &[u64]) -> u128 {
                let mut h = Box::<FastLogHistogram>::default();
                let id = NonZeroU64::new(7).unwrap();
                for v in values {
                    h.record_with_exemplar(*v, id).unwrap();
                }
                black_box(h.sum() ^ u128::from(h.count(100).unwrap()))
            }

            pub fn exponential(values: &[u64]) -> u128 {
                let mut h = ExponentialHistogram::default();
                for v in values {
                    h.record(*v).unwrap();
                }
                black_box(h.sum() ^ h.positive_counts().len() as u128)
            }

            pub fn traceparent(values: &[u64]) -> u64 {
                let mut sum = 0u64;
                for v in values {
                    let ctx =
                        W3cSpanContext::new(u128::from(*v) << 64 | 1, *v | 1, *v as u8).unwrap();
                    let raw = ctx.to_traceparent();
                    let back = parse_traceparent_55(&raw).unwrap();
                    sum = sum.wrapping_add(back.span_id());
                }
                black_box(sum)
            }

            pub fn spans(values: &[u64]) -> u64 {
                let pool = SpanPool::<64>::new(99, NonZeroU64::new(1).unwrap(), 1).unwrap();
                let mut ring = TelemetryRing::<64>::default();
                let mut sum = 0u64;
                for chunk in values.chunks(64) {
                    let root = pool.start_span(None, SpanSchema::Request, 0, 0).unwrap();
                    let parent = root.context();
                    let mut open = Vec::with_capacity(64);
                    open.push(root);
                    for v in &chunk[1..] {
                        open.push(
                            pool.start_span(Some(parent), SpanSchema::StorageAppend, *v, 1)
                                .unwrap(),
                        );
                    }
                    for (i, span) in open.into_iter().enumerate() {
                        span.finish_ok(&mut ring, 2 + i as u64, PrimaryAttribute::ItemCount(1))
                            .unwrap();
                    }
                    sum = sum.wrapping_add(ring.records().map(|r| r.duration_ns).sum::<u64>());
                    let batch = ring.drain::<64>();
                    sum = sum.wrapping_add(batch.span_ids().iter().sum::<u64>());
                }
                black_box(sum)
            }
        }
    };
}
workloads!(port_build, vesper_beacon);

#[cfg(vesper_beacon_reference)]
include!("reference.rs");

macro_rules! observe_workloads {
    ($t:expr, $module:ident, $krate:ident, $values:expr) => {{
        $t.bytes($krate::IMPLEMENTATION.as_bytes());
        crate::observe::wide(&mut $t, $module::histogram($values));
        crate::observe::wide(&mut $t, $module::exponential($values));
        $t.words(&[$module::traceparent($values), $module::spans($values)]);
    }};
}

#[test]
fn both_builds_compute_the_same_workloads() {
    let input = values();
    let mut t = Trace::default();
    t.words(&[input.len() as u64]);
    observe_workloads!(t, port_build, vesper_beacon, &input);
    #[cfg(vesper_beacon_reference)]
    observe_workloads!(t, rust_build, vesper_beacon_rust, &input);
    t.verdict(if cfg!(vesper_beacon_reference) {
        "live"
    } else {
        "capture"
    });
}
