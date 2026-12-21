pub mod sample;

use vesper_bench::*;
fn pair(a: u64, b: u64) -> PairedSample {
    PairedSample::new(a, b, 1).unwrap()
}
#[test]
fn independent_binomial_rank_and_coverage_vectors() {
    crate::sample::collect(
        "statistics/independent_binomial_rank_and_coverage_vectors",
        || {
            for (n, rank, covered, total) in [
                (6, 1, 62, 64),
                (10, 2, 1002, 1024),
                (20, 6, 1_005_176, 1_048_576),
                (
                    64,
                    24,
                    17_842_322_501_232_739_958u128,
                    18_446_744_073_709_551_616u128,
                ),
            ] {
                let samples: Vec<_> = (100..100 + n as u64).map(|b| pair(100, b)).collect();
                let a = analyze_pairs(&samples, 0).unwrap();
                let interval = a.interval.unwrap();
                crate::sample::pair(
                    "ranks",
                    &(interval.lower_rank, interval.upper_rank),
                    &(rank, n - rank + 1),
                );
                crate::sample::pair(
                    "coverage",
                    &(interval.covered_outcomes, interval.total_outcomes),
                    &(covered, total),
                );
                crate::sample::pair(
                    "lower",
                    &(interval.lower.candidate_total()),
                    &(100 + rank as u64 - 1),
                );
                crate::sample::pair(
                    "upper",
                    &(interval.upper.candidate_total()),
                    &(100 + (n - rank) as u64),
                );
            }
        },
    )
}
#[test]
fn known_regression_improvement_ties_and_mixed_results() {
    crate::sample::collect(
        "statistics/known_regression_improvement_ties_and_mixed_results",
        || {
            crate::sample::sample(
                "slower",
                &(analyze_pairs(&[pair(100, 110); 6], 500).unwrap().decision),
            );
            crate::sample::sample(
                "faster",
                &(analyze_pairs(&[pair(100, 90); 6], 0).unwrap().decision),
            );
            crate::sample::sample(
                "tie",
                &(analyze_pairs(&[pair(100, 100); 6], 0).unwrap().decision),
            );
            let samples: Vec<_> = [90, 100, 110, 120, 130, 140].map(|b| pair(100, b)).into();
            let a = analyze_pairs(&samples, 0).unwrap();
            crate::sample::sample("decision", &(a.decision));
            crate::sample::sample("reason", &(a.reason));
            crate::sample::sample("median-low", &(a.median_lower.candidate_total()));
            crate::sample::sample("median-high", &(a.median_upper.candidate_total()));
            crate::sample::sample("loose", &(analyze_pairs(&samples, 4000).unwrap().decision));
            crate::sample::sample("tight", &(analyze_pairs(&samples, -1001).unwrap().decision));
            crate::sample::sample(
                "boundary",
                &(analyze_pairs(&samples, -1000).unwrap().decision),
            );
        },
    )
}
#[test]
fn empty_invalid_and_insufficient_evidence_never_pass_as_zero() {
    crate::sample::collect(
        "statistics/empty_invalid_and_insufficient_evidence_never_pass_as_zero",
        || {
            crate::sample::sample("empty", &(analyze_pairs(&[], 0)));
            for (a, b, n) in [(0, 1, 1), (1, 0, 1), (1, 1, 0)] {
                crate::sample::sample("nonpositive", &(PairedSample::new(a, b, n)));
            }
            for n in 1..6 {
                let a = analyze_pairs(&vec![pair(100, 1); n], 10000).unwrap();
                crate::sample::sample("insufficient", &(a.decision));
                crate::sample::sample("absent", &(a.interval.is_none()));
            }
            crate::sample::sample("threshold", &(analyze_pairs(&[pair(1, 1)], -10000)));
            crate::sample::sample("epochs", &(analyze_pairs(&[pair(1, 1); 65], 0)));
        },
    )
}
#[test]
fn gates_use_exact_ratios_instead_of_truncated_basis_points() {
    crate::sample::collect(
        "statistics/gates_use_exact_ratios_instead_of_truncated_basis_points",
        || {
            let third = pair(3, 4);
            crate::sample::sample("third", &(third.regression_bp_bounds()));
            crate::sample::sample(
                "below-third",
                &(analyze_pairs(&[third; 6], 3333).unwrap().decision),
            );
            crate::sample::sample(
                "above-third",
                &(analyze_pairs(&[third; 6], 3334).unwrap().decision),
            );
            let negative = pair(3, 2);
            crate::sample::sample("negative", &(negative.regression_bp_bounds()));
            crate::sample::sample(
                "below-negative",
                &(analyze_pairs(&[negative; 6], -3334).unwrap().decision),
            );
            crate::sample::sample(
                "above-negative",
                &(analyze_pairs(&[negative; 6], -3333).unwrap().decision),
            );
        },
    )
}
#[test]
fn maximal_evidence_ordering_scaling_and_thresholds_are_overflow_safe() {
    crate::sample::collect(
        "statistics/maximal_evidence_ordering_scaling_and_thresholds_are_overflow_safe",
        || {
            let same = pair(u64::MAX, u64::MAX);
            crate::sample::sample("same", &(same.regression_bp_bounds()));
            crate::sample::sample(
                "same-decision",
                &(analyze_pairs(&[same; 64], 0).unwrap().decision),
            );
            let large = pair(1, u64::MAX);
            crate::sample::sample("large", &(large.regression_bp_bounds().floor));
            crate::sample::sample(
                "large-decision",
                &(analyze_pairs(&[large; 6], i64::MAX).unwrap().decision),
            );
            let tiny = pair(u64::MAX, 1);
            crate::sample::sample("tiny", &(tiny.regression_bp_bounds()));
            crate::sample::sample(
                "tiny-decision",
                &(analyze_pairs(&[tiny; 6], -9999).unwrap().decision),
            );
            crate::sample::sample(
                "one-apart",
                &(analyze_pairs(&[pair(u64::MAX - 1, u64::MAX); 6], 0)
                    .unwrap()
                    .decision),
            );
            let mut reverse = vec![
                pair(u64::MAX - 1, u64::MAX),
                pair(u64::MAX, u64::MAX - 1),
                same,
                large,
                tiny,
                same,
            ];
            let a = analyze_pairs(&reverse, 0).unwrap();
            reverse.reverse();
            crate::sample::pair("reverse", &(a), &(analyze_pairs(&reverse, 0).unwrap()));
        },
    )
}
#[test]
fn width_specific_counter_model_has_explicit_wrap_and_range_limits() {
    crate::sample::collect(
        "statistics/width_specific_counter_model_has_explicit_wrap_and_range_limits",
        || {
            for width in 1..=64 {
                let max = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                crate::sample::sample("wrap", &(modular_counter_delta(max, 0, width).unwrap()));
                crate::sample::pair(
                    "max",
                    &(modular_counter_delta(0, max, width).unwrap()),
                    &(max),
                );
            }
            crate::sample::sample("narrow", &(modular_counter_delta(65530, 4, 16).unwrap()));
            crate::sample::sample("wide", &(modular_counter_delta(u64::MAX, 3, 64).unwrap()));
            crate::sample::sample("zero-width", &(modular_counter_delta(0, 0, 0)));
            crate::sample::sample("excess-width", &(modular_counter_delta(0, 0, 65)));
            crate::sample::sample("first-out-of-range", &(modular_counter_delta(256, 0, 8)));
            crate::sample::sample("second-out-of-range", &(modular_counter_delta(0, 256, 8)));
            // Endpoints cannot distinguish no progress from a full modulus of events.
            crate::sample::sample("unchanged", &(modular_counter_delta(7, 7, 8).unwrap()));
        },
    )
}
#[test]
fn deterministic_offsets_only_and_unavailable_metrics_never_pass() {
    crate::sample::collect(
        "statistics/deterministic_offsets_only_and_unavailable_metrics_never_pass",
        || {
            crate::sample::sample("zero", &(layout_offset_bytes(0, 0)));
            crate::sample::sample("one", &(layout_offset_bytes(0, 1)));
            crate::sample::sample("seeded", &(layout_offset_bytes(19, 3)));
            let first: Vec<_> = (0..1000).map(|i| layout_offset_bytes(19, i)).collect();
            crate::sample::pair(
                "repeat",
                &(first),
                &((0..1000)
                    .map(|i| layout_offset_bytes(19, i))
                    .collect::<Vec<_>>()),
            );
            crate::sample::ordering("offset-bound", &first.iter().copied().max().unwrap(), &4096);
            crate::sample::sample("alignment", &first.iter().map(|n| *n % 64).max().unwrap());
            for requirement in [
                EvidenceRequirement::HardwareCycles,
                EvidenceRequirement::RetiredInstructions,
                EvidenceRequirement::L1DataMisses,
                EvidenceRequirement::LlcMisses,
                EvidenceRequirement::BranchMispredicts,
                EvidenceRequirement::SimdVectorOperations,
                EvidenceRequirement::TmaBackendSlots,
                EvidenceRequirement::ZeroAllocation,
                EvidenceRequirement::Vectorization,
            ] {
                let gate = evaluate_evidence_requirement(requirement);
                crate::sample::sample("decision", &(gate.decision));
                crate::sample::pair(
                    "requirement",
                    &(gate.unavailable.requirement),
                    &(requirement),
                );
            }
        },
    )
}

#[test]
fn mann_whitney_known_rank_vectors_and_ties() {
    crate::sample::collect(
        "statistics/mann_whitney_known_rank_vectors_and_ties",
        || {
            let ranks = mann_whitney_ranks(&[1, 3, 5], &[2, 4, 6]).unwrap();
            crate::sample::sample("counts", &(ranks.first_count, ranks.second_count));
            crate::sample::sample(
                "ranks",
                &(ranks.twice_u_first, ranks.twice_u_second, ranks.tied_pairs),
            );
            let ties = mann_whitney_ranks(&[1, 2, 2], &[2, 2, 3]).unwrap();
            crate::sample::sample(
                "ties",
                &(ties.twice_u_first, ties.twice_u_second, ties.tied_pairs),
            );
            let all_equal = mann_whitney_ranks(&[7; 3], &[7; 4]).unwrap();
            crate::sample::sample(
                "all-equal",
                &(
                    all_equal.twice_u_first,
                    all_equal.twice_u_second,
                    all_equal.tied_pairs,
                ),
            );
        },
    )
}

#[test]
fn mann_whitney_reversal_permutation_bounds_and_extremes() {
    crate::sample::collect(
        "statistics/mann_whitney_reversal_permutation_bounds_and_extremes",
        || {
            let first = [u64::MAX, 0, 5, 5];
            let second = [u64::MAX, 5, 1];
            let forward = mann_whitney_ranks(&first, &second).unwrap();
            let reverse = mann_whitney_ranks(&second, &first).unwrap();
            crate::sample::pair("first", &(forward.twice_u_first), &(reverse.twice_u_second));
            crate::sample::pair(
                "second",
                &(forward.twice_u_second),
                &(reverse.twice_u_first),
            );
            crate::sample::pair("ties", &(forward.tied_pairs), &(reverse.tied_pairs));
            crate::sample::sample("sum", &(forward.twice_u_first + forward.twice_u_second));
            crate::sample::pair(
                "permutation",
                &(mann_whitney_ranks(&[5, 0, 5, u64::MAX], &second).unwrap()),
                &(forward),
            );
            let max = mann_whitney_ranks(&[u64::MAX; MAX_EPOCHS], &[0; MAX_EPOCHS]).unwrap();
            crate::sample::sample("upper", &(max.twice_u_first));
            crate::sample::sample("lower", &(max.twice_u_second));
            crate::sample::sample("empty-first", &(mann_whitney_ranks(&[], &[1])));
            crate::sample::sample("empty-second", &(mann_whitney_ranks(&[1], &[])));
            crate::sample::sample(
                "oversized-first",
                &(mann_whitney_ranks(&[0; MAX_EPOCHS + 1], &[0])),
            );
            crate::sample::sample(
                "oversized-second",
                &(mann_whitney_ranks(&[0], &[0; MAX_EPOCHS + 1])),
            );
        },
    )
}

#[test]
fn exact_mann_whitney_matches_independent_enumeration() {
    crate::sample::collect(
        "statistics/exact_mann_whitney_matches_independent_enumeration",
        || {
            // Enumerate every assignment of ordered distinct ranks to the first arm.
            for n in 1..=4usize {
                for m in 1..=4usize {
                    let size = n + m;
                    let mut cases = Vec::new();
                    let mut histogram = vec![0u128; n * m + 1];
                    for mask in 0u32..(1u32 << size) {
                        if mask.count_ones() as usize != n {
                            continue;
                        }
                        let first: Vec<u64> = (0..size)
                            .filter(|i| mask & (1 << i) != 0)
                            .map(|i| i as u64)
                            .collect();
                        let second: Vec<u64> = (0..size)
                            .filter(|i| mask & (1 << i) == 0)
                            .map(|i| i as u64)
                            .collect();
                        let u = first
                            .iter()
                            .flat_map(|x| second.iter().map(move |y| usize::from(x > y)))
                            .sum::<usize>();
                        histogram[u] += 1;
                        cases.push((first, second, u));
                    }
                    let total: u128 = histogram.iter().sum();
                    for (first, second, u) in cases {
                        let tail: u128 = histogram[..=u.min(n * m - u)].iter().sum();
                        let result = mann_whitney_exact(&first, &second).unwrap();
                        crate::sample::pair("rank", &(result.u_first), &(u as u64));
                        crate::sample::pair(
                            "fraction",
                            &(result.numerator, result.denominator),
                            &((2 * tail).min(total), total),
                        );
                        let reverse = mann_whitney_exact(&second, &first).unwrap();
                        crate::sample::pair(
                            "reverse",
                            &(reverse.numerator, reverse.denominator),
                            &(result.numerator, result.denominator),
                        );
                    }
                }
            }
        },
    )
}

#[test]
fn exact_mann_whitney_refuses_all_ties_and_bounds_work() {
    crate::sample::collect(
        "statistics/exact_mann_whitney_refuses_all_ties_and_bounds_work",
        || {
            crate::sample::sample("empty-first", &(mann_whitney_exact(&[], &[1])));
            crate::sample::sample("empty-second", &(mann_whitney_exact(&[1], &[])));
            crate::sample::sample("tied-first", &(mann_whitney_exact(&[1, 1], &[2])));
            crate::sample::sample("tied-second", &(mann_whitney_exact(&[1], &[2, 2])));
            crate::sample::sample("shared", &(mann_whitney_exact(&[1, 2], &[2, 3])));
            crate::sample::sample("oversized-first", &(mann_whitney_exact(&[0; 33], &[1])));
            crate::sample::sample("oversized-second", &(mann_whitney_exact(&[0], &[1; 33])));
            let first: Vec<u64> = (0..32).collect();
            let second: Vec<u64> = (32..64).collect();
            let result = mann_whitney_exact(&first, &second).unwrap();
            crate::sample::sample("rank", &(result.u_first));
            crate::sample::sample("numerator", &(result.numerator));
            crate::sample::sample("denominator", &(result.denominator));
            let extremes = mann_whitney_exact(&[u64::MAX], &[0]).unwrap();
            crate::sample::sample(
                "extremes",
                &(extremes.u_first, extremes.numerator, extremes.denominator),
            );
        },
    )
}

#[test]
fn tied_mann_whitney_matches_exhaustive_physical_assignments() {
    crate::sample::collect(
        "statistics/tied_mann_whitney_matches_exhaustive_physical_assignments",
        || {
            for values in [&[0u64, 0, 0, 1][..], &[0, 1, 1, 2, 2], &[0, 0, 1, 1, 2, 3]] {
                let size = values.len();
                for n in 1..size {
                    let m = size - n;
                    let mut cases = Vec::new();
                    let mut histogram = vec![0u128; 2 * n * m + 1];
                    for mask in 0u32..(1u32 << size) {
                        if mask.count_ones() as usize != n {
                            continue;
                        }
                        let first: Vec<u64> = values
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .map(|(_, &v)| v)
                            .collect();
                        let second: Vec<u64> = values
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) == 0)
                            .map(|(_, &v)| v)
                            .collect();
                        let twice_u: usize = first
                            .iter()
                            .flat_map(|x| {
                                second.iter().map(move |y| {
                                    if x > y {
                                        2
                                    } else if x == y {
                                        1
                                    } else {
                                        0
                                    }
                                })
                            })
                            .sum();
                        histogram[twice_u] += 1;
                        cases.push((first, second, twice_u));
                    }
                    let total: u128 = histogram.iter().sum();
                    for (first, second, twice_u) in cases {
                        let lower: u128 = histogram[..=twice_u].iter().sum();
                        let upper: u128 = histogram[twice_u..].iter().sum();
                        let actual = mann_whitney_exact_with_ties(&first, &second).unwrap();
                        crate::sample::pair("rank", &(actual.twice_u_first), &(twice_u as u64));
                        crate::sample::pair(
                            "fraction",
                            &(actual.numerator, actual.denominator),
                            &((2 * lower.min(upper)).min(total), total),
                        );
                        let reverse = mann_whitney_exact_with_ties(&second, &first).unwrap();
                        crate::sample::pair(
                            "reverse",
                            &(reverse.numerator, reverse.denominator),
                            &(actual.numerator, actual.denominator),
                        );
                    }
                }
            }
        },
    )
}

#[test]
fn tied_mann_whitney_handles_asymmetric_tails_limits_and_untied_inputs() {
    crate::sample::collect(
        "statistics/tied_mann_whitney_handles_asymmetric_tails_limits_and_untied_inputs",
        || {
            let low = mann_whitney_exact_with_ties(&[0], &[0, 0, 1]).unwrap();
            let high = mann_whitney_exact_with_ties(&[1], &[0, 0, 0]).unwrap();
            crate::sample::sample("low", &(low.numerator, low.denominator));
            crate::sample::sample("high", &(high.numerator, high.denominator));
            for (a, b) in [(&[1, 3][..], &[2, 4][..]), (&[1, 2, 4][..], &[3, 5][..])] {
                let untied = mann_whitney_exact(a, b).unwrap();
                let tied = mann_whitney_exact_with_ties(a, b).unwrap();
                crate::sample::pair("rank", &(tied.twice_u_first), &(untied.u_first * 2));
                crate::sample::pair(
                    "fraction",
                    &(tied.numerator, tied.denominator),
                    &(untied.numerator, untied.denominator),
                );
            }
            let all_tied = mann_whitney_exact_with_ties(&[7; 32], &[7; 32]).unwrap();
            crate::sample::sample("all-tied", &(all_tied.twice_u_first));
            crate::sample::sample(
                "all-tied-fraction",
                &(all_tied.numerator, all_tied.denominator),
            );
            crate::sample::sample("empty-first", &(mann_whitney_exact_with_ties(&[], &[0])));
            crate::sample::sample("empty-second", &(mann_whitney_exact_with_ties(&[0], &[])));
            crate::sample::sample(
                "oversized-first",
                &(mann_whitney_exact_with_ties(&[0; 33], &[0])),
            );
            crate::sample::sample(
                "oversized-second",
                &(mann_whitney_exact_with_ties(&[0], &[0; 33])),
            );
        },
    )
}

/// The basis-point bounds against `u128` arithmetic on the values where the
/// quotient and the remainder of `|candidate - baseline| * 10000 / baseline`
/// are exact or not: zero, ties, one apart and the largest words.
const BP_SCALE_CHECK: u128 = 10_000;
const BP_EDGE_WORDS: [u64; 8] = [1, 2, 3, 7, 10_000, u64::MAX - 1, u64::MAX, 1 << 63];

#[test]
fn regression_bp_bounds_match_exact_u128_division() {
    crate::sample::collect(
        "statistics/regression_bp_bounds_match_exact_u128_division",
        || {
            for baseline in BP_EDGE_WORDS {
                for candidate in [0u64].into_iter().chain(BP_EDGE_WORDS).chain([
                    baseline,
                    baseline.wrapping_add(1),
                    baseline.wrapping_sub(1),
                ]) {
                    // A sample the contract refuses (a zero word) has no bounds.
                    let Ok(sample) = PairedSample::new(baseline, candidate, 1) else {
                        continue;
                    };
                    let up = candidate >= baseline;
                    let magnitude = u128::from(candidate.abs_diff(baseline)) * BP_SCALE_CHECK;
                    let q = magnitude / u128::from(baseline);
                    let exact = magnitude.is_multiple_of(u128::from(baseline));
                    let down = q as i128;
                    let away = if exact { down } else { down + 1 };
                    let expected = if up {
                        BasisPointBounds {
                            floor: down,
                            ceil: away,
                        }
                    } else {
                        BasisPointBounds {
                            floor: -away,
                            ceil: -down,
                        }
                    };
                    crate::sample::pair("bounds", &(sample.regression_bp_bounds()), &(expected));
                }
            }
        },
    )
}
