//! Report the two interleaved timings from each ABBA epoch.
use super::observe;
use vesper_bench::{RunConfig, RunReport, analyze_pairs};

const MAX_REGRESSION_BP: i64 = 5_000;

pub const RUN: RunConfig = RunConfig {
    epochs: 30,
    warmup_epochs: 2,
    operations_per_window: 8,
    max_total_calls: 100_000,
    max_elapsed_nanos: 600_000_000_000,
    layout_seed: 1,
};

pub fn record(name: &str, report: &RunReport) {
    let pairs = report.pairs();
    let mut ratios: Vec<f64> = pairs
        .iter()
        .map(|p| p.candidate_total() as f64 / p.baseline_total() as f64)
        .collect();
    ratios.sort_by(f64::total_cmp);
    println!(
        "Vesper/Rust ratio median {:.3} (min {:.3}, max {:.3})",
        ratios[pairs.len() / 2],
        ratios[0],
        ratios[ratios.len() - 1]
    );
    let analysis = analyze_pairs(pairs, MAX_REGRESSION_BP).expect("analysis");
    println!(
        "1.5x gate (max regression 5000 bp): {:?}",
        analysis.decision
    );
    if let Some(i) = analysis.interval {
        println!(
            "95% median interval of Vesper/Rust: [{:.3}, {:.3}]",
            i.lower.candidate_total() as f64 / i.lower.baseline_total() as f64,
            i.upper.candidate_total() as f64 / i.upper.baseline_total() as f64
        );
    }

    let mut t = observe::start();
    t.words(&[pairs.len() as u64]);
    for pair in pairs {
        t.words(&[pair.baseline_total(), pair.candidate_total()]);
    }
    t.verdict(name);
}
