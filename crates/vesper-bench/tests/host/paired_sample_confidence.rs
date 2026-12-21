pub mod sample;

use vesper_bench::{
    MAX_SIGNED_RANK_CONFIDENCE_PAIRS, PairedSample, paired_samples_confidence_set,
    signed_rank_confidence_set,
};

fn pair(baseline: u64, candidate: u64, operations: u64) -> PairedSample {
    PairedSample::new(baseline, candidate, operations).unwrap()
}

#[test]
fn common_operations_preserve_fractional_endpoints_without_rounding() {
    crate::sample::collect(
        "paired_sample_confidence/common_operations_preserve_fractional_endpoints_without_rounding",
        || {
            let samples = [pair(100, 101, 2); 6];
            let before = samples;
            let result = paired_samples_confidence_set(&samples).unwrap();
            crate::sample::pair("input unchanged", &(samples), &(before));
            crate::sample::sample("operations", &(result.operations_per_arm()));
            crate::sample::sample("denominator", &(result.endpoint_denominator()));
            // The exact singleton is 2/4 = 1/2 per operation.
            crate::sample::sample("point interval", &(result.segments()));
            let raw = [1i64, 2, 4, 8, 16, 32];
            let samples = raw.map(|delta| pair(100, 100 + delta as u64, 3));
            let fractional = paired_samples_confidence_set(&samples).unwrap();
            crate::sample::sample(
                "fractional denominator",
                &(fractional.endpoint_denominator()),
            );
            crate::sample::pair(
                "signed rank equivalence",
                &(fractional.segments()),
                &(signed_rank_confidence_set(&raw).unwrap()),
            );
            crate::sample::sample(
                "fractional lower",
                &(fractional.segments()[0].lower_times_two),
            );
            crate::sample::sample(
                "fractional upper",
                &(fractional.segments()[0].upper_times_two),
            );
        },
    )
}

#[test]
fn mismatched_counts_and_unrepresentable_totals_fail_at_their_index() {
    crate::sample::collect(
        "paired_sample_confidence/mismatched_counts_and_unrepresentable_totals_fail_at_their_index",
        || {
            crate::sample::sample("empty evidence", &(paired_samples_confidence_set(&[])));
            let mismatch = [pair(100, 101, 2), pair(100, 101, 3)];
            crate::sample::sample(
                "different counts",
                &(paired_samples_confidence_set(&mismatch)),
            );
            let large_positive = [pair(1, (1u64 << 63) + 1, 1)];
            crate::sample::sample(
                "positive overflow",
                &(paired_samples_confidence_set(&large_positive)),
            );
            let large_negative = [pair((1u64 << 63) + 2, 1, 1)];
            crate::sample::sample(
                "negative overflow",
                &(paired_samples_confidence_set(&large_negative)),
            );
            let min = [pair((1u64 << 63) + 1, 1, 1)];
            crate::sample::sample(
                "minimum accepted",
                &(paired_samples_confidence_set(&min).is_ok()),
            );
        },
    )
}

#[test]
fn maximal_denominator_and_pair_count_are_bounded() {
    crate::sample::collect(
        "paired_sample_confidence/maximal_denominator_and_pair_count_are_bounded",
        || {
            let samples = [pair(100, 101, u64::MAX); MAX_SIGNED_RANK_CONFIDENCE_PAIRS];
            let result = paired_samples_confidence_set(&samples).unwrap();
            crate::sample::sample("maximum operations", &(result.operations_per_arm()));
            crate::sample::sample("twice maximum", &(result.endpoint_denominator()));
            crate::sample::sample("lower numerator", &(result.segments()[0].lower_times_two));
            crate::sample::sample("upper numerator", &(result.segments()[0].upper_times_two));
            crate::sample::sample(
                "excess samples",
                &(paired_samples_confidence_set(
                    &[pair(1, 2, 1); MAX_SIGNED_RANK_CONFIDENCE_PAIRS + 1],
                )),
            );
        },
    )
}

#[test]
fn paired_sample_gate_compares_fractional_endpoints_without_rounding() {
    crate::sample::collect(
        "paired_sample_confidence/paired_sample_gate_compares_fractional_endpoints_without_rounding",
        || {
            use vesper_bench::gate_paired_sample_confidence;
            let half = [pair(100, 101, 2); 6];
            let passing = gate_paired_sample_confidence(&half, 1).unwrap();
            crate::sample::sample("passing threshold", &(passing.decision));
            crate::sample::sample("passing reason", &(passing.reason));
            crate::sample::pair(
                "confidence set",
                &(passing.confidence),
                &(paired_samples_confidence_set(&half).unwrap()),
            );
            crate::sample::sample(
                "zero threshold",
                &(gate_paired_sample_confidence(&half, 0).unwrap().decision),
            );
            let integer = [pair(100, 102, 2); 6];
            crate::sample::sample(
                "integral threshold",
                &(gate_paired_sample_confidence(&integer, 1).unwrap().decision),
            );
            let samples = [1u64, 2, 4, 8, 16, 32].map(|delta| pair(100, 100 + delta, 3));
            crate::sample::sample(
                "below interval",
                &(gate_paired_sample_confidence(&samples, 0).unwrap().decision),
            );
            let overlap = gate_paired_sample_confidence(&samples, 10).unwrap();
            crate::sample::sample("overlap threshold", &(overlap.decision));
            crate::sample::sample("overlap reason", &(overlap.reason));
            crate::sample::sample(
                "at upper endpoint",
                &(gate_paired_sample_confidence(&samples, 11)
                    .unwrap()
                    .decision),
            );
        },
    )
}

#[test]
fn paired_sample_gate_handles_extreme_products_and_propagates_errors() {
    crate::sample::collect(
        "paired_sample_confidence/paired_sample_gate_handles_extreme_products_and_propagates_errors",
        || {
            use vesper_bench::gate_paired_sample_confidence;
            let tiny = [pair(100, 101, u64::MAX); 6];
            crate::sample::sample(
                "maximum positive threshold",
                &(gate_paired_sample_confidence(&tiny, i64::MAX)
                    .unwrap()
                    .decision),
            );
            crate::sample::sample(
                "minimum negative threshold",
                &(gate_paired_sample_confidence(&tiny, i64::MIN)
                    .unwrap()
                    .decision),
            );
            crate::sample::sample(
                "tiny positive difference",
                &(gate_paired_sample_confidence(&tiny, 0).unwrap().decision),
            );
            let unbounded = gate_paired_sample_confidence(&tiny[..1], i64::MAX).unwrap();
            crate::sample::sample("unbounded verdict", &(unbounded.decision));
            crate::sample::sample("unbounded reason", &(unbounded.reason));
            let mismatch = [pair(100, 101, 2), pair(100, 101, 3)];
            crate::sample::sample(
                "operation mismatch",
                &(gate_paired_sample_confidence(&mismatch, 0)),
            );
            crate::sample::sample("empty sample", &(gate_paired_sample_confidence(&[], 0)));
        },
    )
}
