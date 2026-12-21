//! Which build ran the other tests, and that the port leaks nothing: the
//! port-backed package `vesper-bench` says "vesper", a Rust build says
//! "rust".
pub mod sample;

use vesper_bench::{
    IMPLEMENTATION, PairedSample, analyze_pairs, hodges_lehmann_paired, port_live_allocations,
    signed_rank_confidence_set,
};

// The port-backed package says "vesper"; a Rust build says "rust" and has no
// sequences to leak.
#[test]
fn the_package_names_its_build() {
    crate::sample::collect(&format!("implementation/{}", IMPLEMENTATION), || {
        crate::sample::sample("implementation", &(IMPLEMENTATION));
        if IMPLEMENTATION == "rust" {
            crate::sample::sample("initial live allocations", &(port_live_allocations()));
        }
    })
}

#[test]
fn statistics_free_every_sequence() {
    crate::sample::collect("implementation/statistics_free_every_sequence", || {
        let before = port_live_allocations();
        let differences: Vec<i64> = (1..=24).map(|i| i * 7 - 60).collect();
        crate::sample::sample(
            "empty set",
            &(signed_rank_confidence_set(&differences).unwrap().is_empty()),
        );
        // Distinct powers of two: no tied magnitudes or Walsh sums.
        let untied: Vec<i64> = (1..=20).map(|i| 1 << i).collect();
        crate::sample::sample(
            "interval present",
            &(hodges_lehmann_paired(&untied).unwrap().interval.is_some()),
        );
        let samples: Vec<PairedSample> = (1..=12)
            .map(|i| PairedSample::new(1000 + i, 1010 + 2 * i, 4).unwrap())
            .collect();
        analyze_pairs(&samples, 50).unwrap();
        crate::sample::pair("live allocations", &(port_live_allocations()), &(before));
    })
}
