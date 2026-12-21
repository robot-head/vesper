//! Gate classification of exact confidence sets (translated from the
//! in-crate unit tests of src/signed_rank_confidence.rs, so they run against
//! both builds). The classifiers are `#[doc(hidden)]` public functions.
pub mod sample;

mod paired_gate_tests {
    use vesper_bench::*;

    fn segment(
        lower: Option<i128>,
        lower_inclusive: bool,
        upper: Option<i128>,
        upper_inclusive: bool,
    ) -> SignedRankConfidenceSegment {
        SignedRankConfidenceSegment {
            lower_times_two: lower,
            lower_inclusive,
            upper_times_two: upper,
            upper_inclusive,
        }
    }

    #[test]
    fn compare_thresholds_respects_fractional_open_and_disconnected_sets() {
        crate::sample::collect(
            "gate_classification/compare_thresholds_respects_fractional_open_and_disconnected_sets",
            || {
                crate::sample::sample("empty set", &(classify_paired_sample_set(&[], 2, 0)));
                let right_open = [segment(Some(0), false, Some(2), true)];
                crate::sample::sample(
                    "open lower",
                    &(classify_paired_sample_set(&right_open, 2, 0)),
                );
                let right_closed = [segment(Some(0), true, Some(2), true)];
                crate::sample::sample(
                    "closed lower",
                    &(classify_paired_sample_set(&right_closed, 2, 0)),
                );
                let left_open = [segment(None, false, Some(0), false)];
                crate::sample::sample(
                    "open upper",
                    &(classify_paired_sample_set(&left_open, 2, 0)),
                );
                let disconnected = [
                    segment(Some(-4), true, Some(-2), true),
                    segment(Some(2), true, Some(4), true),
                ];
                crate::sample::sample(
                    "disconnected",
                    &(classify_paired_sample_set(&disconnected, 2, 0)),
                );
                let all = [segment(None, false, None, false)];
                crate::sample::sample(
                    "minimum threshold",
                    &(classify_paired_sample_set(&all, u64::MAX, i64::MIN).0),
                );
                crate::sample::sample(
                    "maximum threshold",
                    &(classify_paired_sample_set(&all, u64::MAX, i64::MAX).0),
                );
                crate::sample::sample(
                    "minimum endpoint",
                    &(compare_paired_endpoint(i128::MIN, u64::MAX, i64::MIN)),
                );
                crate::sample::sample(
                    "maximum endpoint",
                    &(compare_paired_endpoint(i128::MAX, u64::MAX, i64::MAX)),
                );
            },
        )
    }
}

mod gate_tests {
    use vesper_bench::*;

    fn segment(
        lower: Option<i128>,
        lower_inclusive: bool,
        upper: Option<i128>,
        upper_inclusive: bool,
    ) -> SignedRankConfidenceSegment {
        SignedRankConfidenceSegment {
            lower_times_two: lower,
            lower_inclusive,
            upper_times_two: upper,
            upper_inclusive,
        }
    }

    #[test]
    fn threshold_classification_respects_open_closed_disconnected_and_empty_sets() {
        crate::sample::collect(
            "gate_classification/threshold_classification_respects_open_closed_disconnected_and_empty_sets",
            || {
                crate::sample::sample("empty set", &(classify_signed_rank_set(&[], 0)));
                let right_open = [segment(Some(0), false, Some(2), true)];
                crate::sample::sample("open lower", &(classify_signed_rank_set(&right_open, 0)));
                let right_closed = [segment(Some(0), true, Some(2), true)];
                crate::sample::sample(
                    "closed lower",
                    &(classify_signed_rank_set(&right_closed, 0)),
                );
                let left_open = [segment(None, false, Some(0), false)];
                crate::sample::sample("open upper", &(classify_signed_rank_set(&left_open, 0)));
                let disconnected = [
                    segment(Some(-4), true, Some(-2), true),
                    segment(Some(2), true, Some(4), true),
                ];
                crate::sample::sample(
                    "disconnected",
                    &(classify_signed_rank_set(&disconnected, 0)),
                );
                let unbounded_right = [segment(Some(2), true, None, false)];
                crate::sample::sample(
                    "unbounded upper",
                    &(classify_signed_rank_set(&unbounded_right, 0)),
                );
                let all = [segment(None, false, None, false)];
                crate::sample::sample(
                    "minimum threshold",
                    &(classify_signed_rank_set(&all, i64::MIN).0),
                );
                crate::sample::sample(
                    "maximum threshold",
                    &(classify_signed_rank_set(&all, i64::MAX).0),
                );
            },
        )
    }
}
