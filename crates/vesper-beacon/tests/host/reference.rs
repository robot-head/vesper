// Only the opt-in benchmark links the independent Rust implementation.
use vesper_bench::{BenchCase, Invocation, RunConfig};

workloads!(rust_build, vesper_beacon_rust);

/// One build's run of a workload over the shared input.
type Workload = fn(&[u64]) -> u128;

struct Case(Workload);

impl BenchCase for Case {
    type Input = Vec<u64>;
    type Output = u128;
    type Error = ();
    fn setup(&mut self, _: Invocation) -> Result<Self::Input, ()> {
        Ok(values())
    }
    fn run(&mut self, input: Self::Input) -> Result<Self::Output, ()> {
        Ok((self.0)(&input))
    }
}

fn workload(name: &str) -> (Workload, Workload) {
    match name {
        "histogram" => (rust_build::histogram, port_build::histogram),
        "exponential" => (rust_build::exponential, port_build::exponential),
        "traceparent" => (
            |v| u128::from(rust_build::traceparent(v)),
            |v| u128::from(port_build::traceparent(v)),
        ),
        "spans" => (
            |v| u128::from(rust_build::spans(v)),
            |v| u128::from(port_build::spans(v)),
        ),
        _ => unreachable!(),
    }
}

/// The distribution-free 95% interval of the median of `sorted`: the order
/// statistics `x(k)` and `x(n + 1 - k)` (1-based) for the largest `k` with
/// `P(Binomial(n, 1/2) <= k - 1) <= 0.025` (for 30 epochs, `x(10)..x(21)`).
fn median_interval(sorted: &[f64]) -> (f64, f64) {
    let n = sorted.len();
    let mut cdf = 0.0;
    let mut choose = 1.0;
    let mut k = 0;
    for j in 0..n {
        // P(X = j), then P(X <= j)
        cdf += choose * 0.5f64.powi(n as i32);
        if cdf > 0.025 {
            break;
        }
        k = j + 1;
        choose = choose * (n - j) as f64 / (j + 1) as f64;
    }
    // `k` is now that largest 1-based rank; with too few samples for a 95%
    // interval it is 0 and the interval is the whole range.
    let i = k.saturating_sub(1).min(n / 2);
    (sorted[i], sorted[n - 1 - i])
}

fn abba(name: &str) {
    let (rust, port) = workload(name);
    let run = RunConfig {
        epochs: 30,
        warmup_epochs: 2,
        operations_per_window: 16,
        max_total_calls: 100_000,
        max_elapsed_nanos: 600_000_000_000,
        layout_seed: 1,
    };
    let report = vesper_bench::run_abba(run, &mut Case(rust), &mut Case(port)).expect("ABBA run");
    let pairs = report.pairs();
    let mut ratios: Vec<f64> = pairs
        .iter()
        .map(|p| p.candidate_total() as f64 / p.baseline_total() as f64)
        .collect();
    ratios.sort_by(f64::total_cmp);
    let per_call = |total: u64, p: &vesper_bench::PairedSample| {
        total as f64 / p.operations_per_arm() as f64 / OPS as f64
    };
    let mut rust_ns: Vec<f64> = pairs
        .iter()
        .map(|p| per_call(p.baseline_total(), p))
        .collect();
    let mut port_ns: Vec<f64> = pairs
        .iter()
        .map(|p| per_call(p.candidate_total(), p))
        .collect();
    rust_ns.sort_by(f64::total_cmp);
    port_ns.sort_by(f64::total_cmp);
    let mid = pairs.len() / 2;
    println!(
        "ABBA {name}: {} epochs x {} ops per arm ({OPS} calls per op); median per call: \
         rust {:.1} ns, vesper {:.1} ns; Vesper/Rust median {:.2} (min {:.2}, max {:.2})",
        pairs.len(),
        pairs[0].operations_per_arm(),
        rust_ns[mid],
        port_ns[mid],
        ratios[mid],
        ratios[0],
        ratios[ratios.len() - 1]
    );
    let (lo, hi) = median_interval(&ratios);
    println!(
        "ABBA {name}: Vesper/Rust 95% interval of the median {lo:.2}..{hi:.2}; flip bar (upper end <= 1.50): {}",
        if hi <= 1.5 { "pass" } else { "fail" }
    );
    let analysis = vesper_bench::analyze_pairs(pairs, 10_000).expect("analysis");
    println!(
        "ABBA {name}: 2x gate (max regression 10000 bp): {:?}",
        analysis.decision
    );
}

#[test]
#[ignore = "benchmark; run in release with --ignored --nocapture"]
fn abba_histogram() {
    abba("histogram");
}

#[test]
#[ignore = "benchmark; run in release with --ignored --nocapture"]
fn abba_exponential() {
    abba("exponential");
}

#[test]
#[ignore = "benchmark; run in release with --ignored --nocapture"]
fn abba_traceparent() {
    abba("traceparent");
}

#[test]
#[ignore = "benchmark; run in release with --ignored --nocapture"]
fn abba_spans() {
    abba("spans");
}
