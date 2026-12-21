pub mod sample;

use vesper_bench::contract::{BenchContract, Decimal, parse_attribute};
use vesper_bench::contract_gate::{Counts, evaluate};
use vesper_bench::wire::{PmuField as F, PmuSample};

fn sample(instructions: u64, misses: u64) -> PmuSample {
    let mut sample = PmuSample::new();
    sample.set(F::InstructionsRetired, instructions).unwrap();
    sample.set(F::L1dReadMisses, misses).unwrap();
    sample
}

#[test]
fn documented_numerical_gates_compare_exact_ratios() {
    crate::sample::collect(
        "contract_gate/documented_numerical_gates_compare_exact_ratios",
        || {
            let contract =
                parse_attribute("@bench(max_instructions_per_byte=2.2, max_l1d_misses_per_op=4)")
                    .unwrap();
            let counts = Counts {
                input_bytes: Some(10),
                operations: Some(3),
            };
            let equal = evaluate(&contract, &sample(22, 12), counts).unwrap();
            crate::sample::sample("equal instructions", &(equal.instructions_per_byte));
            crate::sample::sample("equal misses", &(equal.l1d_misses_per_op));
            crate::sample::sample("equal verdict", &(equal.overall));
            let above = evaluate(&contract, &sample(23, 13), counts).unwrap();
            crate::sample::sample("above instructions", &(above.instructions_per_byte));
            crate::sample::sample("above misses", &(above.l1d_misses_per_op));
            crate::sample::sample("above verdict", &(above.overall));
            let below = evaluate(&contract, &sample(21, 11), counts).unwrap();
            crate::sample::sample("below verdict", &(below.overall));
        },
    )
}

#[test]
fn unknown_zero_and_unsupported_evidence_are_never_passes() {
    crate::sample::collect(
        "contract_gate/unknown_zero_and_unsupported_evidence_are_never_passes",
        || {
            let contract = parse_attribute("@bench(zero_alloc=true, expect_vectorized=true, stabilizer_pages=16, max_instructions_per_byte=2.2, max_l1d_misses_per_op=4)").unwrap();
            let empty = evaluate(&contract, &PmuSample::new(), Counts::default()).unwrap();
            crate::sample::sample(
                "missing instruction counter",
                &(empty.instructions_per_byte),
            );
            crate::sample::sample("missing miss counter", &(empty.l1d_misses_per_op));
            crate::sample::sample("missing allocation record", &(empty.zero_alloc));
            crate::sample::sample("missing vectorization record", &(empty.expect_vectorized));
            crate::sample::sample("missing layout record", &(empty.stabilizer_pages));
            crate::sample::sample("empty verdict", &(empty.overall));
            let missing = evaluate(&contract, &sample(1, 1), Counts::default()).unwrap();
            crate::sample::sample("absent bytes", &(missing.instructions_per_byte));
            crate::sample::sample("absent operations", &(missing.l1d_misses_per_op));
            let zero = evaluate(
                &contract,
                &sample(0, 0),
                Counts {
                    input_bytes: Some(0),
                    operations: Some(0),
                },
            )
            .unwrap();
            crate::sample::sample("zero bytes", &(zero.instructions_per_byte));
            crate::sample::sample("zero operations", &(zero.l1d_misses_per_op));
            crate::sample::sample("zero verdict", &(zero.overall));
            let mixed = evaluate(
                &contract,
                &sample(23, 0),
                Counts {
                    input_bytes: Some(10),
                    operations: Some(1),
                },
            )
            .unwrap();
            crate::sample::sample("mixed verdict", &(mixed.overall));
            let no_gates =
                parse_attribute("@bench(zero_alloc=false, expect_vectorized=false)").unwrap();
            crate::sample::sample(
                "no gates",
                &(evaluate(&no_gates, &sample(0, 0), Counts::default())
                    .unwrap()
                    .overall),
            );
        },
    )
}

#[test]
fn extreme_values_are_exact_and_invalid_programmatic_scale_fails() {
    crate::sample::collect(
        "contract_gate/extreme_values_are_exact_and_invalid_programmatic_scale_fails",
        || {
            let contract = BenchContract {
                max_instructions_per_byte: Some(Decimal {
                    coefficient: 1,
                    scale: 0,
                }),
                max_l1d_misses_per_op: Some(u64::MAX),
                ..BenchContract::default()
            };
            let counts = Counts {
                input_bytes: Some(u64::MAX),
                operations: Some(u64::MAX),
            };
            crate::sample::sample(
                "full scale",
                &(evaluate(&contract, &sample(u64::MAX, u64::MAX), counts)
                    .unwrap()
                    .overall),
            );
            let tiny = BenchContract {
                max_instructions_per_byte: Some(Decimal {
                    coefficient: 1,
                    scale: 18,
                }),
                ..BenchContract::default()
            };
            crate::sample::sample(
                "decimal boundary",
                &(evaluate(
                    &tiny,
                    &sample(1, 0),
                    Counts {
                        input_bytes: Some(1_000_000_000_000_000_000),
                        operations: None,
                    },
                )
                .unwrap()
                .overall),
            );
            crate::sample::sample(
                "decimal exceeded",
                &(evaluate(
                    &tiny,
                    &sample(1, 0),
                    Counts {
                        input_bytes: Some(999_999_999_999_999_999),
                        operations: None,
                    },
                )
                .unwrap()
                .overall),
            );
            let invalid = BenchContract {
                max_instructions_per_byte: Some(Decimal {
                    coefficient: 0,
                    scale: 19,
                }),
                ..BenchContract::default()
            };
            crate::sample::sample(
                "invalid scale",
                &(evaluate(&invalid, &PmuSample::new(), Counts::default()).unwrap_err()),
            );
        },
    )
}
