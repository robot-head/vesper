pub mod sample;

use vesper_bench::{MAX_EXACT_DIFFERENCE_SAMPLES, PairedSample, exact_paired_differences};

fn pair(baseline: u64, candidate: u64, operations: u64) -> PairedSample {
    PairedSample::new(baseline, candidate, operations).unwrap()
}

#[test]
fn exact_per_operation_differences_preserve_sign_and_order() {
    crate::sample::collect(
        "paired_difference/exact_per_operation_differences_preserve_sign_and_order",
        || {
            let samples = [
                pair(100, 110, 5),
                pair(100, 85, 5),
                pair(19, 19, 7),
                pair(1, u64::MAX, 2),
            ];
            let before = samples;
            crate::sample::sample(
                "signed differences",
                &(exact_paired_differences(&samples).unwrap()),
            );
            crate::sample::pair("unchanged input", &(samples), &(before));
        },
    )
}

#[test]
fn fractional_and_out_of_range_differences_fail_at_their_index() {
    crate::sample::collect(
        "paired_difference/fractional_and_out_of_range_differences_fail_at_their_index",
        || {
            let fractional = [pair(1, 3, 2), pair(100, 95, 2)];
            crate::sample::sample("fractional index", &(exact_paired_differences(&fractional)));
            let too_large = [pair(1, 1u64 << 63, 1), pair(1, (1u64 << 63) + 1, 1)];
            crate::sample::sample("positive overflow", &(exact_paired_differences(&too_large)));
            let negative_min = [pair((1u64 << 63) + 1, 1, 1)];
            crate::sample::sample(
                "minimum difference",
                &(exact_paired_differences(&negative_min).unwrap()),
            );
            let negative_overflow = [pair(u64::MAX, 1, 1)];
            crate::sample::sample(
                "negative overflow",
                &(exact_paired_differences(&negative_overflow)),
            );
        },
    )
}

#[test]
fn sample_count_limits_fail_without_partial_output() {
    crate::sample::collect(
        "paired_difference/sample_count_limits_fail_without_partial_output",
        || {
            crate::sample::sample("empty input", &(exact_paired_differences(&[])));
            crate::sample::sample(
                "maximum sample count",
                &(exact_paired_differences(&[pair(1, 2, 1); MAX_EXACT_DIFFERENCE_SAMPLES])
                    .unwrap()),
            );
            crate::sample::sample(
                "too many samples",
                &(exact_paired_differences(&[pair(1, 2, 1); MAX_EXACT_DIFFERENCE_SAMPLES + 1])),
            );
        },
    )
}
