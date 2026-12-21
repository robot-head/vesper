pub mod sample;

use vesper_bench::contract::parse_attribute;

#[test]
fn documented_contracts_preserve_exact_values() {
    crate::sample::collect(
        "contract/documented_contracts_preserve_exact_values",
        || {
            let contract = parse_attribute("@bench(\n zero_alloc = true, expect_vectorized = true,\n max_instructions_per_byte = 2.2, stabilizer_pages = 16,\n)").unwrap();
            crate::sample::sample("documented attribute", &(contract));
            let contract =
                parse_attribute("@bench(zero_alloc = true, max_l1d_misses_per_op = 4)").unwrap();
            crate::sample::sample("misses limit", &(contract.max_l1d_misses_per_op));
            crate::sample::sample("empty arguments", &(parse_attribute("@bench() ").unwrap()));
            crate::sample::sample("bare attribute", &(parse_attribute("@bench").unwrap()));
            crate::sample::sample(
                "smallest decimal",
                &(parse_attribute("@bench(max_instructions_per_byte=0.000000000000000001)")
                    .unwrap()
                    .max_instructions_per_byte),
            );
        },
    )
}

#[test]
fn malformed_unknown_duplicate_and_overflow_fail_closed() {
    crate::sample::collect(
        "contract/malformed_unknown_duplicate_and_overflow_fail_closed",
        || {
            for input in [
                "bench()",
                "@bench(,)",
                "@bench(zero_alloc=true,,)",
                "@bench(zero_alloc=truth)",
                "@bench(stabilizer_pages=1.2)",
                "@bench(max_instructions_per_byte=2.)",
                "@bench() trailing",
                "@bench(zero_alloc=true // comment\n)",
                "@bench(max_instructions_per_byte=-1)",
            ] {
                crate::sample::sample(
                    "invalid syntax",
                    &(parse_attribute(input).unwrap_err().kind),
                );
            }
            crate::sample::sample(
                "unknown field",
                &(parse_attribute("@bench(unknown=1)").unwrap_err().kind),
            );
            crate::sample::sample(
                "duplicate field",
                &(parse_attribute("@bench(zero_alloc=true, zero_alloc=false)")
                    .unwrap_err()
                    .kind),
            );
            crate::sample::sample(
                "integer overflow",
                &(parse_attribute("@bench(stabilizer_pages=18446744073709551616)")
                    .unwrap_err()
                    .kind),
            );
            crate::sample::sample(
                "decimal overflow",
                &(parse_attribute("@bench(max_instructions_per_byte=0.0000000000000000001)")
                    .unwrap_err()
                    .kind),
            );
            crate::sample::sample(
                "attribute too long",
                &(parse_attribute(&" ".repeat(4097)).unwrap_err().kind),
            );
        },
    )
}
