//! Native ABBA/BAAB paired benchmark harness and dashboard report generator
//! comparing Stage 2 native Vesper against maximally optimized Release Rust.
//!
//! Zero external crate dependencies; implements exact binomial order-statistic
//! confidence intervals matching `.aspect/lib/flip-statistics.axl`.

use std::env;
use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

use vesper_rust_parity::{WORKLOADS, WorkloadSpec};

const DEFAULT_EPOCHS: usize = 12;
const DEFAULT_WARMUP: usize = 2;
const DEFAULT_NOOPT_EPOCHS: usize = 3;
const DEFAULT_SEED: u64 = 20_261_230;
const DEFAULT_ITER_SCALE: u64 = 1;

// Auto-calibration target: keep each half-pair at least ~1.5 ms on the faster binary
// so microsecond clock jitter does not dominate, while capping calibration scale so
// heavy workloads complete briskly.
const MIN_TARGET_HALF_NS: u64 = 1_500_000;
const MAX_AUTO_SCALE: u64 = 32;

const BINOMIAL_ALPHA_RECIPROCAL: u128 = 40;
// From this many pairs on, the interval uses the normal approximation: the
// exact binomial coefficients overflow `u128` not far above it.
const NORMAL_APPROXIMATION_MIN_PAIRS: usize = 120;
// Two-sided 95% critical value of the standard normal distribution.
const NORMAL_95_CRITICAL_Z: f64 = 1.96;
const PARITY_TIER_AHEAD_UPPER: f64 = 1.05;
const PARITY_TIER_NEAR_UPPER: f64 = 1.50;
const PARITY_TIER_MODERATE_UPPER: f64 = 3.00;
const PERCENT_SCALE: f64 = 100.0;
const EPOCH_SEED_STEP: u64 = 0x517c_c1b7_2722_0a95;

const HTML_STAMP_START: &str = "/*__PARITY_DATA_START__*/";
const HTML_STAMP_END: &str = "/*__PARITY_DATA_END__*/";

const EXIT_USAGE: u8 = 2;
const EXIT_EXEC_FAIL: u8 = 3;
const EXIT_CHECKSUM_MISMATCH: u8 = 4;

struct RunnerConfig {
    vesper_bin: String,
    vesper_noopt_bin: Option<String>,
    rust_bin: String,
    epochs: usize,
    warmup: usize,
    seed: u64,
    iter_scale: u64,
    vesper_compile_ms: Option<u64>,
    vesper_noopt_compile_ms: Option<u64>,
    rust_compile_ms: Option<u64>,
    host_label: String,
    vesper_version: String,
    rust_version: String,
    json_out: Option<String>,
    html_template: Option<String>,
    html_out: Option<String>,
}

#[derive(Clone, Debug)]
struct EpochPair {
    epoch: usize,
    order: &'static str,
    rust_ns: u64,
    vesper_ns: u64,
    ratio: f64,
}

#[derive(Clone, Debug)]
struct WorkloadReport {
    spec: &'static WorkloadSpec,
    calibrated_iterations: u64,
    checksum: u64,
    rust_median_ns: u64,
    vesper_median_ns: u64,
    vesper_noopt_median_ns: Option<u64>,
    rust_ns_per_iter: f64,
    vesper_ns_per_iter: f64,
    vesper_noopt_ns_per_iter: Option<f64>,
    median_ratio: f64,
    ci_lower: Option<f64>,
    ci_upper: Option<f64>,
    parity_pct: f64,
    gap_pct: f64,
    opt_uplift: Option<f64>,
    tier: &'static str,
    epochs: Vec<EpochPair>,
}

#[derive(Clone, Debug)]
struct DomainSummary {
    domain_id: &'static str,
    domain_title: &'static str,
    workload_count: usize,
    geomean_ratio: f64,
    parity_pct: f64,
    geomean_opt_uplift: Option<f64>,
    best_workload: &'static str,
    best_ratio: f64,
    widest_workload: &'static str,
    widest_ratio: f64,
}

fn parse_args() -> Result<RunnerConfig, String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut vesper_bin: Option<String> = None;
    let mut vesper_noopt_bin: Option<String> = None;
    let mut rust_bin: Option<String> = None;
    let mut epochs = DEFAULT_EPOCHS;
    let mut warmup = DEFAULT_WARMUP;
    let mut seed = DEFAULT_SEED;
    let mut iter_scale = DEFAULT_ITER_SCALE;
    let mut vesper_compile_ms = None;
    let mut vesper_noopt_compile_ms = None;
    let mut rust_compile_ms = None;
    let mut host_label = format!("{} {}", env::consts::ARCH, env::consts::OS);
    let mut vesper_version = String::from("unknown");
    let mut rust_version = String::from("unknown");
    let mut json_out = None;
    let mut html_template = None;
    let mut html_out = None;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        let next_val = |idx: usize, name: &str| -> Result<String, String> {
            args.get(idx + 1)
                .cloned()
                .ok_or_else(|| format!("missing value for {name}"))
        };
        match flag {
            "--vesper-bin" => {
                vesper_bin = Some(next_val(i, flag)?);
                i += 2;
            }
            "--vesper-noopt-bin" => {
                vesper_noopt_bin = Some(next_val(i, flag)?);
                i += 2;
            }
            "--rust-bin" => {
                rust_bin = Some(next_val(i, flag)?);
                i += 2;
            }
            "--epochs" => {
                epochs = next_val(i, flag)?
                    .parse::<usize>()
                    .map_err(|_| String::from("invalid --epochs"))?;
                i += 2;
            }
            "--warmup" => {
                warmup = next_val(i, flag)?
                    .parse::<usize>()
                    .map_err(|_| String::from("invalid --warmup"))?;
                i += 2;
            }
            "--seed" => {
                seed = next_val(i, flag)?
                    .parse::<u64>()
                    .map_err(|_| String::from("invalid --seed"))?;
                i += 2;
            }
            "--iter-scale" => {
                iter_scale = next_val(i, flag)?
                    .parse::<u64>()
                    .map_err(|_| String::from("invalid --iter-scale"))?;
                i += 2;
            }
            "--vesper-compile-ms" => {
                vesper_compile_ms = Some(
                    next_val(i, flag)?
                        .parse::<u64>()
                        .map_err(|_| String::from("invalid --vesper-compile-ms"))?,
                );
                i += 2;
            }
            "--vesper-noopt-compile-ms" => {
                vesper_noopt_compile_ms = Some(
                    next_val(i, flag)?
                        .parse::<u64>()
                        .map_err(|_| String::from("invalid --vesper-noopt-compile-ms"))?,
                );
                i += 2;
            }
            "--rust-compile-ms" => {
                rust_compile_ms = Some(
                    next_val(i, flag)?
                        .parse::<u64>()
                        .map_err(|_| String::from("invalid --rust-compile-ms"))?,
                );
                i += 2;
            }
            "--host-label" => {
                host_label = next_val(i, flag)?;
                i += 2;
            }
            "--vesper-version" => {
                vesper_version = next_val(i, flag)?;
                i += 2;
            }
            "--rust-version" => {
                rust_version = next_val(i, flag)?;
                i += 2;
            }
            "--json-out" => {
                json_out = Some(next_val(i, flag)?);
                i += 2;
            }
            "--html-template" => {
                html_template = Some(next_val(i, flag)?);
                i += 2;
            }
            "--html-out" => {
                html_out = Some(next_val(i, flag)?);
                i += 2;
            }
            other => return Err(format!("unknown argument: {other}")),
        }
    }

    if epochs == 0 {
        return Err(String::from("--epochs must be >= 1"));
    }
    if iter_scale == 0 {
        return Err(String::from("--iter-scale must be >= 1"));
    }

    Ok(RunnerConfig {
        vesper_bin: vesper_bin.ok_or_else(|| String::from("--vesper-bin is required"))?,
        vesper_noopt_bin,
        rust_bin: rust_bin.ok_or_else(|| String::from("--rust-bin is required"))?,
        epochs,
        warmup,
        seed,
        iter_scale,
        vesper_compile_ms,
        vesper_noopt_compile_ms,
        rust_compile_ms,
        host_label,
        vesper_version,
        rust_version,
        json_out,
        html_template,
        html_out,
    })
}

fn invoke_bench(
    binary: &str,
    workload: &str,
    iterations: u64,
    seed: u64,
) -> Result<(u64, u64), String> {
    let output = Command::new(binary)
        .arg(workload)
        .arg(iterations.to_string())
        .arg(seed.to_string())
        .output()
        .map_err(|e| format!("failed to spawn {binary}: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "{binary} {workload} exited with {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut parts = stdout.split_whitespace();
    let elapsed_ns = parts
        .next()
        .ok_or_else(|| format!("missing elapsed_ns from {binary} {workload}"))?
        .parse::<u64>()
        .map_err(|e| format!("invalid elapsed_ns from {binary} {workload}: {e}"))?;
    let checksum = parts
        .next()
        .ok_or_else(|| format!("missing checksum from {binary} {workload}"))?
        .parse::<u64>()
        .map_err(|e| format!("invalid checksum from {binary} {workload}: {e}"))?;

    Ok((elapsed_ns.max(1), checksum))
}

fn median_u64(values: &[u64]) -> u64 {
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    let n = sorted.len();
    if n == 0 {
        return 0;
    }
    (sorted[(n - 1) / 2] + sorted[n / 2]) / 2
}

// Exact binomial order-statistic 95% confidence interval matching
// `.aspect/lib/flip-statistics.axl` (`tail * 40 <= 2^n`).
fn binomial_median_interval(pairs: &[(u64, u64)]) -> (f64, Option<f64>, Option<f64>) {
    let mut ordered: Vec<(u64, u64)> = pairs.iter().map(|&(rust, vesper)| (vesper, rust)).collect();
    ordered.sort_by(|a, b| {
        let lhs = u128::from(a.0) * u128::from(b.1);
        let rhs = u128::from(b.0) * u128::from(a.1);
        lhs.cmp(&rhs)
    });

    let n = ordered.len();
    let left = ordered[(n - 1) / 2];
    let right = ordered[n / 2];
    let median_num = (left.0 as f64) * (right.1 as f64) + (right.0 as f64) * (left.1 as f64);
    let median_den = 2.0 * (left.1 as f64) * (right.1 as f64);
    let median = median_num / median_den;

    if n >= NORMAL_APPROXIMATION_MIN_PAIRS {
        let z = NORMAL_95_CRITICAL_Z * ((n as f64).sqrt()) * 0.5;
        let lo_idx = (((n as f64) * 0.5 - z).floor().max(0.0)) as usize;
        let hi_idx = (((n as f64) * 0.5 + z).ceil() as usize).min(n - 1);
        let lower = (ordered[lo_idx].0 as f64) / (ordered[lo_idx].1 as f64);
        let upper = (ordered[hi_idx].0 as f64) / (ordered[hi_idx].1 as f64);
        return (median, Some(lower), Some(upper));
    }

    let total: u128 = 1u128 << n;
    let mut coefficient: u128 = 1;
    let mut tail: u128 = 0;
    let mut rank: usize = 0;
    for index in 0..(n / 2) {
        tail += coefficient;
        if tail * BINOMIAL_ALPHA_RECIPROCAL > total {
            break;
        }
        rank = index + 1;
        coefficient = coefficient * ((n - index) as u128) / ((index + 1) as u128);
    }

    if rank == 0 {
        (median, None, None)
    } else {
        let lo = ordered[rank - 1];
        let hi = ordered[n - rank];
        (
            median,
            Some((lo.0 as f64) / (lo.1 as f64)),
            Some((hi.0 as f64) / (hi.1 as f64)),
        )
    }
}

fn classify_tier(ratio: f64) -> &'static str {
    if ratio <= PARITY_TIER_AHEAD_UPPER {
        "ahead_or_parity"
    } else if ratio <= PARITY_TIER_NEAR_UPPER {
        "near_parity"
    } else if ratio <= PARITY_TIER_MODERATE_UPPER {
        "moderate_gap"
    } else {
        "optimization_target"
    }
}

fn measure_workload(
    cfg: &RunnerConfig,
    spec: &'static WorkloadSpec,
) -> Result<WorkloadReport, (u8, String)> {
    let base_iters = spec
        .default_iterations
        .saturating_mul(cfg.iter_scale)
        .max(1);

    // Probe single-scale run to verify checksum and calibrate iteration count.
    let (probe_r_ns, probe_r_cs) = invoke_bench(&cfg.rust_bin, spec.id, base_iters, cfg.seed)
        .map_err(|e| (EXIT_EXEC_FAIL, e))?;
    let (probe_v_ns, probe_v_cs) = invoke_bench(&cfg.vesper_bin, spec.id, base_iters, cfg.seed)
        .map_err(|e| (EXIT_EXEC_FAIL, e))?;

    if probe_r_cs != probe_v_cs {
        return Err((
            EXIT_CHECKSUM_MISMATCH,
            format!(
                "checksum mismatch on {}: vesper={} rust={}",
                spec.id, probe_v_cs, probe_r_cs
            ),
        ));
    }

    let min_probe = probe_r_ns.min(probe_v_ns).max(1);
    let auto_mult = if min_probe < MIN_TARGET_HALF_NS {
        (MIN_TARGET_HALF_NS.div_ceil(min_probe)).min(MAX_AUTO_SCALE)
    } else {
        1
    };
    let calibrated_iterations = base_iters.saturating_mul(auto_mult);

    // Warmup passes at calibrated iteration count.
    let mut canonical_checksum = probe_r_cs;
    for w in 0..cfg.warmup {
        let w_seed = cfg
            .seed
            .wrapping_add((w as u64).wrapping_mul(EPOCH_SEED_STEP));
        let (_, r_cs) = invoke_bench(&cfg.rust_bin, spec.id, calibrated_iterations, w_seed)
            .map_err(|e| (EXIT_EXEC_FAIL, e))?;
        let (_, v_cs) = invoke_bench(&cfg.vesper_bin, spec.id, calibrated_iterations, w_seed)
            .map_err(|e| (EXIT_EXEC_FAIL, e))?;
        if r_cs != v_cs {
            return Err((
                EXIT_CHECKSUM_MISMATCH,
                format!(
                    "warmup checksum mismatch on {}: vesper={} rust={}",
                    spec.id, v_cs, r_cs
                ),
            ));
        }
        if w == 0 {
            canonical_checksum = r_cs;
        }
    }

    // Interleaved ABBA / BAAB paired measurement epochs.
    let mut pairs = Vec::with_capacity(cfg.epochs);
    let mut rust_samples = Vec::with_capacity(cfg.epochs);
    let mut vesper_samples = Vec::with_capacity(cfg.epochs);
    let mut epoch_rows = Vec::with_capacity(cfg.epochs);

    let mut reference_checksums = Vec::with_capacity(cfg.epochs);

    for epoch in 0..cfg.epochs {
        let e_seed_a = cfg
            .seed
            .wrapping_add(((epoch * 2) as u64).wrapping_mul(EPOCH_SEED_STEP));
        let e_seed_b = cfg
            .seed
            .wrapping_add(((epoch * 2 + 1) as u64).wrapping_mul(EPOCH_SEED_STEP));

        let (order, rust_ns, vesper_ns) = if (epoch & 1) == 0 {
            // ABBA: Rust(a) -> Vesper(a) -> Vesper(b) -> Rust(b)
            let (ra_ns, ra_cs) =
                invoke_bench(&cfg.rust_bin, spec.id, calibrated_iterations, e_seed_a)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (va_ns, va_cs) =
                invoke_bench(&cfg.vesper_bin, spec.id, calibrated_iterations, e_seed_a)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (vb_ns, vb_cs) =
                invoke_bench(&cfg.vesper_bin, spec.id, calibrated_iterations, e_seed_b)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (rb_ns, rb_cs) =
                invoke_bench(&cfg.rust_bin, spec.id, calibrated_iterations, e_seed_b)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            if ra_cs != va_cs || rb_cs != vb_cs {
                return Err((
                    EXIT_CHECKSUM_MISMATCH,
                    format!("ABBA checksum mismatch on {} epoch {epoch}", spec.id),
                ));
            }
            if epoch == 0 {
                canonical_checksum = ra_cs;
            }
            reference_checksums.push((ra_cs, rb_cs));
            ("ABBA", ra_ns + rb_ns, va_ns + vb_ns)
        } else {
            // BAAB: Vesper(a) -> Rust(a) -> Rust(b) -> Vesper(b)
            let (va_ns, va_cs) =
                invoke_bench(&cfg.vesper_bin, spec.id, calibrated_iterations, e_seed_a)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (ra_ns, ra_cs) =
                invoke_bench(&cfg.rust_bin, spec.id, calibrated_iterations, e_seed_a)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (rb_ns, rb_cs) =
                invoke_bench(&cfg.rust_bin, spec.id, calibrated_iterations, e_seed_b)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (vb_ns, vb_cs) =
                invoke_bench(&cfg.vesper_bin, spec.id, calibrated_iterations, e_seed_b)
                    .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            if ra_cs != va_cs || rb_cs != vb_cs {
                return Err((
                    EXIT_CHECKSUM_MISMATCH,
                    format!("BAAB checksum mismatch on {} epoch {epoch}", spec.id),
                ));
            }
            reference_checksums.push((ra_cs, rb_cs));
            ("BAAB", ra_ns + rb_ns, va_ns + vb_ns)
        };

        pairs.push((rust_ns, vesper_ns));
        rust_samples.push(rust_ns);
        vesper_samples.push(vesper_ns);
        epoch_rows.push(EpochPair {
            epoch,
            order,
            rust_ns,
            vesper_ns,
            ratio: (vesper_ns as f64) / (rust_ns as f64),
        });
    }

    // Optional unoptimized Vesper (`--no-opt`) measurement to quantify Vesper's optimizer uplift.
    let mut vesper_noopt_median_ns = None;
    let mut vesper_noopt_ns_per_iter = None;
    if let Some(ref noopt_bin) = cfg.vesper_noopt_bin {
        let mut noopt_samples = Vec::with_capacity(DEFAULT_NOOPT_EPOCHS);
        for (k, &(reference_a, reference_b)) in reference_checksums
            .iter()
            .take(DEFAULT_NOOPT_EPOCHS)
            .enumerate()
        {
            let s_a = cfg
                .seed
                .wrapping_add(((k * 2) as u64).wrapping_mul(EPOCH_SEED_STEP));
            let s_b = cfg
                .seed
                .wrapping_add(((k * 2 + 1) as u64).wrapping_mul(EPOCH_SEED_STEP));
            let (na_ns, na_cs) = invoke_bench(noopt_bin, spec.id, calibrated_iterations, s_a)
                .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            let (nb_ns, nb_cs) = invoke_bench(noopt_bin, spec.id, calibrated_iterations, s_b)
                .map_err(|e| (EXIT_EXEC_FAIL, e))?;
            if na_cs != reference_a || nb_cs != reference_b {
                return Err((
                    EXIT_CHECKSUM_MISMATCH,
                    format!("--no-opt checksum mismatch on {} epoch {k}", spec.id),
                ));
            }
            noopt_samples.push(na_ns + nb_ns);
        }
        let med = median_u64(&noopt_samples);
        vesper_noopt_median_ns = Some(med);
        vesper_noopt_ns_per_iter = Some((med as f64) / ((calibrated_iterations * 2) as f64));
    }

    let rust_median_ns = median_u64(&rust_samples);
    let vesper_median_ns = median_u64(&vesper_samples);
    let pair_iters_f64 = (calibrated_iterations * 2) as f64;
    let rust_ns_per_iter = (rust_median_ns as f64) / pair_iters_f64;
    let vesper_ns_per_iter = (vesper_median_ns as f64) / pair_iters_f64;

    let (median_ratio, ci_lower, ci_upper) = binomial_median_interval(&pairs);
    let parity_pct = PERCENT_SCALE / median_ratio;
    let gap_pct = (median_ratio - 1.0) * PERCENT_SCALE;
    let opt_uplift =
        vesper_noopt_median_ns.map(|noopt| (noopt as f64) / (vesper_median_ns.max(1) as f64));
    let tier = classify_tier(median_ratio);

    Ok(WorkloadReport {
        spec,
        calibrated_iterations,
        checksum: canonical_checksum,
        rust_median_ns,
        vesper_median_ns,
        vesper_noopt_median_ns,
        rust_ns_per_iter,
        vesper_ns_per_iter,
        vesper_noopt_ns_per_iter,
        median_ratio,
        ci_lower,
        ci_upper,
        parity_pct,
        gap_pct,
        opt_uplift,
        tier,
        epochs: epoch_rows,
    })
}

fn geomean(values: &[f64]) -> f64 {
    if values.is_empty() {
        return 1.0;
    }
    let log_sum: f64 = values.iter().map(|v| v.max(1e-12).ln()).sum();
    (log_sum / (values.len() as f64)).exp()
}

fn summarize_domains(reports: &[WorkloadReport]) -> Vec<DomainSummary> {
    let mut domains: Vec<(&'static str, &'static str)> = Vec::new();
    for r in reports {
        if !domains.iter().any(|&(id, _)| id == r.spec.domain_id) {
            domains.push((r.spec.domain_id, r.spec.domain_title));
        }
    }

    let mut out = Vec::with_capacity(domains.len());
    for (domain_id, domain_title) in domains {
        let group: Vec<&WorkloadReport> = reports
            .iter()
            .filter(|r| r.spec.domain_id == domain_id)
            .collect();
        let ratios: Vec<f64> = group.iter().map(|r| r.median_ratio).collect();
        let gm = geomean(&ratios);
        let uplifts: Vec<f64> = group.iter().filter_map(|r| r.opt_uplift).collect();
        let gm_uplift = if uplifts.len() == group.len() && !uplifts.is_empty() {
            Some(geomean(&uplifts))
        } else {
            None
        };
        let best = group
            .iter()
            .min_by(|a, b| a.median_ratio.total_cmp(&b.median_ratio))
            .expect("non-empty domain");
        let widest = group
            .iter()
            .max_by(|a, b| a.median_ratio.total_cmp(&b.median_ratio))
            .expect("non-empty domain");

        out.push(DomainSummary {
            domain_id,
            domain_title,
            workload_count: group.len(),
            geomean_ratio: gm,
            parity_pct: PERCENT_SCALE / gm,
            geomean_opt_uplift: gm_uplift,
            best_workload: best.spec.id,
            best_ratio: best.median_ratio,
            widest_workload: widest.spec.id,
            widest_ratio: widest.median_ratio,
        });
    }
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn opt_f64_json(v: Option<f64>) -> String {
    match v {
        Some(x) => format!("{x:.6}"),
        None => String::from("null"),
    }
}

fn opt_u64_json(v: Option<u64>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => String::from("null"),
    }
}

fn file_size_bytes(path: &str) -> Option<u64> {
    fs::metadata(path).ok().map(|m| m.len())
}

fn build_report_json(
    cfg: &RunnerConfig,
    reports: &[WorkloadReport],
    domains: &[DomainSummary],
) -> String {
    let unix_ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());

    let all_ratios: Vec<f64> = reports.iter().map(|r| r.median_ratio).collect();
    let overall_geomean = geomean(&all_ratios);
    let overall_parity_pct = PERCENT_SCALE / overall_geomean;

    let mut sorted_ratios = all_ratios.clone();
    sorted_ratios.sort_by(f64::total_cmp);
    let median_workload_ratio = sorted_ratios[sorted_ratios.len() / 2];

    let all_uplifts: Vec<f64> = reports.iter().filter_map(|r| r.opt_uplift).collect();
    let overall_opt_uplift = if all_uplifts.len() == reports.len() && !all_uplifts.is_empty() {
        Some(geomean(&all_uplifts))
    } else {
        None
    };

    let ahead_count = reports
        .iter()
        .filter(|r| r.tier == "ahead_or_parity")
        .count();
    let near_count = reports.iter().filter(|r| r.tier == "near_parity").count();
    let moderate_count = reports.iter().filter(|r| r.tier == "moderate_gap").count();
    let target_count = reports
        .iter()
        .filter(|r| r.tier == "optimization_target")
        .count();

    let vesper_bytes = file_size_bytes(&cfg.vesper_bin);
    let vesper_noopt_bytes = cfg.vesper_noopt_bin.as_deref().and_then(file_size_bytes);
    let rust_bytes = file_size_bytes(&cfg.rust_bin);

    let mut json = String::with_capacity(65_536);
    json.push_str("{\n");
    json.push_str(&format!("  \"generated_unix_s\": {unix_ts},\n"));
    json.push_str(&format!(
        "  \"host\": \"{}\",\n",
        json_escape(&cfg.host_label)
    ));
    json.push_str(&format!(
        "  \"vesper_compiler\": \"{}\",\n",
        json_escape(&cfg.vesper_version)
    ));
    json.push_str(&format!(
        "  \"rust_compiler\": \"{}\",\n",
        json_escape(&cfg.rust_version)
    ));
    json.push_str("  \"protocol\": {\n");
    json.push_str("    \"design\": \"Interleaved ABBA / BAAB paired epochs with in-process monotonic_nanos / Instant\",\n");
    json.push_str(&format!("    \"paired_epochs\": {},\n", cfg.epochs));
    json.push_str(&format!("    \"warmup_epochs\": {},\n", cfg.warmup));
    json.push_str(&format!("    \"seed\": {},\n", cfg.seed));
    json.push_str(
        "    \"confidence_interval\": \"Exact two-sided binomial order-statistic (>= 95%)\"\n",
    );
    json.push_str("  },\n");

    json.push_str("  \"build_metrics\": {\n");
    json.push_str(&format!(
        "    \"vesper_opt_binary_bytes\": {},\n",
        opt_u64_json(vesper_bytes)
    ));
    json.push_str(&format!(
        "    \"vesper_noopt_binary_bytes\": {},\n",
        opt_u64_json(vesper_noopt_bytes)
    ));
    json.push_str(&format!(
        "    \"rust_release_binary_bytes\": {},\n",
        opt_u64_json(rust_bytes)
    ));
    json.push_str(&format!(
        "    \"vesper_opt_compile_ms\": {},\n",
        opt_u64_json(cfg.vesper_compile_ms)
    ));
    json.push_str(&format!(
        "    \"vesper_noopt_compile_ms\": {},\n",
        opt_u64_json(cfg.vesper_noopt_compile_ms)
    ));
    json.push_str(&format!(
        "    \"rust_release_compile_ms\": {}\n",
        opt_u64_json(cfg.rust_compile_ms)
    ));
    json.push_str("  },\n");

    json.push_str("  \"summary\": {\n");
    json.push_str(&format!("    \"workload_count\": {},\n", reports.len()));
    json.push_str(&format!("    \"domain_count\": {},\n", domains.len()));
    json.push_str(&format!(
        "    \"checksum_verified_count\": {},\n",
        reports.len()
    ));
    json.push_str(&format!(
        "    \"geomean_vesper_over_rust\": {overall_geomean:.6},\n"
    ));
    json.push_str(&format!(
        "    \"median_vesper_over_rust\": {median_workload_ratio:.6},\n"
    ));
    json.push_str(&format!(
        "    \"geomean_rust_parity_pct\": {overall_parity_pct:.2},\n"
    ));
    json.push_str(&format!(
        "    \"geomean_vesper_opt_uplift\": {},\n",
        opt_f64_json(overall_opt_uplift)
    ));
    json.push_str(&format!("    \"ahead_or_parity_count\": {ahead_count},\n"));
    json.push_str(&format!("    \"near_parity_count\": {near_count},\n"));
    json.push_str(&format!("    \"moderate_gap_count\": {moderate_count},\n"));
    json.push_str(&format!(
        "    \"optimization_target_count\": {target_count}\n"
    ));
    json.push_str("  },\n");

    json.push_str("  \"domains\": [\n");
    for (idx, d) in domains.iter().enumerate() {
        let comma = if idx + 1 < domains.len() { "," } else { "" };
        json.push_str("    {\n");
        json.push_str(&format!(
            "      \"id\": \"{}\",\n",
            json_escape(d.domain_id)
        ));
        json.push_str(&format!(
            "      \"title\": \"{}\",\n",
            json_escape(d.domain_title)
        ));
        json.push_str(&format!(
            "      \"workload_count\": {},\n",
            d.workload_count
        ));
        json.push_str(&format!(
            "      \"geomean_ratio\": {:.6},\n",
            d.geomean_ratio
        ));
        json.push_str(&format!("      \"parity_pct\": {:.2},\n", d.parity_pct));
        json.push_str(&format!(
            "      \"geomean_opt_uplift\": {},\n",
            opt_f64_json(d.geomean_opt_uplift)
        ));
        json.push_str(&format!(
            "      \"best_workload\": \"{}\",\n",
            json_escape(d.best_workload)
        ));
        json.push_str(&format!("      \"best_ratio\": {:.6},\n", d.best_ratio));
        json.push_str(&format!(
            "      \"widest_workload\": \"{}\",\n",
            json_escape(d.widest_workload)
        ));
        json.push_str(&format!("      \"widest_ratio\": {:.6}\n", d.widest_ratio));
        json.push_str(&format!("    }}{comma}\n"));
    }
    json.push_str("  ],\n");

    json.push_str("  \"workloads\": [\n");
    for (idx, r) in reports.iter().enumerate() {
        let comma = if idx + 1 < reports.len() { "," } else { "" };
        json.push_str("    {\n");
        json.push_str(&format!("      \"id\": \"{}\",\n", json_escape(r.spec.id)));
        json.push_str(&format!(
            "      \"title\": \"{}\",\n",
            json_escape(r.spec.title)
        ));
        json.push_str(&format!(
            "      \"domain_id\": \"{}\",\n",
            json_escape(r.spec.domain_id)
        ));
        json.push_str(&format!(
            "      \"domain_title\": \"{}\",\n",
            json_escape(r.spec.domain_title)
        ));
        json.push_str(&format!(
            "      \"iterations_per_half_epoch\": {},\n",
            r.calibrated_iterations
        ));
        json.push_str(&format!(
            "      \"checksum_hex\": \"0x{:016x}\",\n",
            r.checksum
        ));
        json.push_str("      \"checksum_match\": true,\n");
        json.push_str(&format!(
            "      \"rust_median_ns\": {},\n",
            r.rust_median_ns
        ));
        json.push_str(&format!(
            "      \"vesper_median_ns\": {},\n",
            r.vesper_median_ns
        ));
        json.push_str(&format!(
            "      \"vesper_noopt_median_ns\": {},\n",
            opt_u64_json(r.vesper_noopt_median_ns)
        ));
        json.push_str(&format!(
            "      \"rust_ns_per_iter\": {:.3},\n",
            r.rust_ns_per_iter
        ));
        json.push_str(&format!(
            "      \"vesper_ns_per_iter\": {:.3},\n",
            r.vesper_ns_per_iter
        ));
        json.push_str(&format!(
            "      \"vesper_noopt_ns_per_iter\": {},\n",
            opt_f64_json(r.vesper_noopt_ns_per_iter)
        ));
        json.push_str(&format!("      \"median_ratio\": {:.6},\n", r.median_ratio));
        json.push_str(&format!(
            "      \"ci_lower\": {},\n",
            opt_f64_json(r.ci_lower)
        ));
        json.push_str(&format!(
            "      \"ci_upper\": {},\n",
            opt_f64_json(r.ci_upper)
        ));
        json.push_str(&format!("      \"parity_pct\": {:.2},\n", r.parity_pct));
        json.push_str(&format!("      \"gap_pct\": {:.2},\n", r.gap_pct));
        json.push_str(&format!(
            "      \"opt_uplift\": {},\n",
            opt_f64_json(r.opt_uplift)
        ));
        json.push_str(&format!("      \"tier\": \"{}\",\n", r.tier));
        json.push_str(&format!(
            "      \"vesper_feature\": \"{}\",\n",
            json_escape(r.spec.vesper_feature)
        ));
        json.push_str(&format!(
            "      \"rust_baseline\": \"{}\",\n",
            json_escape(r.spec.rust_baseline)
        ));
        json.push_str(&format!(
            "      \"vesper_snippet\": \"{}\",\n",
            json_escape(r.spec.vesper_snippet)
        ));
        json.push_str(&format!(
            "      \"rust_snippet\": \"{}\",\n",
            json_escape(r.spec.rust_snippet)
        ));
        json.push_str("      \"epochs\": [");
        for (e_idx, ep) in r.epochs.iter().enumerate() {
            let e_comma = if e_idx + 1 < r.epochs.len() { ", " } else { "" };
            json.push_str(&format!(
                "{{\"epoch\":{},\"order\":\"{}\",\"rust_ns\":{},\"vesper_ns\":{},\"ratio\":{:.6}}}{e_comma}",
                ep.epoch, ep.order, ep.rust_ns, ep.vesper_ns, ep.ratio
            ));
        }
        json.push_str("]\n");
        json.push_str(&format!("    }}{comma}\n"));
    }
    json.push_str("  ]\n");
    json.push_str("}\n");
    json
}

fn stamp_dashboard_html(
    template_path: &str,
    out_path: &str,
    json_payload: &str,
) -> Result<(), String> {
    let html = fs::read_to_string(template_path)
        .map_err(|e| format!("failed to read HTML template {template_path}: {e}"))?;
    let start_idx = html
        .find(HTML_STAMP_START)
        .ok_or_else(|| format!("marker {HTML_STAMP_START} not found in {template_path}"))?;
    let end_idx = html
        .find(HTML_STAMP_END)
        .ok_or_else(|| format!("marker {HTML_STAMP_END} not found in {template_path}"))?;
    if end_idx <= start_idx {
        return Err(format!("malformed stamp markers in {template_path}"));
    }

    let mut stamped = String::with_capacity(html.len() + json_payload.len());
    stamped.push_str(&html[..start_idx + HTML_STAMP_START.len()]);
    stamped.push('\n');
    stamped.push_str("const EMBEDDED_REPORT = ");
    stamped.push_str(json_payload.trim());
    stamped.push_str(";\n");
    stamped.push_str(&html[end_idx..]);

    if let Some(parent) = Path::new(out_path).parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
    }
    fs::write(out_path, stamped)
        .map_err(|e| format!("failed to write stamped HTML {out_path}: {e}"))
}

fn main() -> ExitCode {
    let cfg = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("parity-runner: {msg}");
            return ExitCode::from(EXIT_USAGE);
        }
    };

    eprintln!(
        "Running {} Vesper vs. Release Rust parity workloads ({} ABBA/BAAB epochs, {} warmup)...",
        WORKLOADS.len(),
        cfg.epochs,
        cfg.warmup
    );

    let mut reports = Vec::with_capacity(WORKLOADS.len());
    for spec in WORKLOADS {
        match measure_workload(&cfg, spec) {
            Ok(report) => {
                let ci_str = match (report.ci_lower, report.ci_upper) {
                    (Some(lo), Some(hi)) => format!("[{lo:.2}x, {hi:.2}x]"),
                    _ => String::from("[-]"),
                };
                let uplift_str = report
                    .opt_uplift
                    .map_or_else(String::new, |u| format!("  opt-uplift={u:.2}x"));
                eprintln!(
                    "  {:<26} {:>6.2}x {:<16} vesper={:>9.1} us/it  rust={:>9.1} us/it  cs=0x{:016x}{}",
                    spec.id,
                    report.median_ratio,
                    ci_str,
                    report.vesper_ns_per_iter / 1000.0,
                    report.rust_ns_per_iter / 1000.0,
                    report.checksum,
                    uplift_str
                );
                reports.push(report);
            }
            Err((code, msg)) => {
                eprintln!("parity-runner ERROR: {msg}");
                return ExitCode::from(code);
            }
        }
    }

    let domains = summarize_domains(&reports);
    let json = build_report_json(&cfg, &reports, &domains);

    if let Some(ref json_path) = cfg.json_out {
        if let Some(parent) = Path::new(json_path).parent()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!("parity-runner: failed to create {}: {e}", parent.display());
            return ExitCode::from(EXIT_EXEC_FAIL);
        }
        if let Err(e) = fs::write(json_path, &json) {
            eprintln!("parity-runner: failed to write {json_path}: {e}");
            return ExitCode::from(EXIT_EXEC_FAIL);
        }
        eprintln!("Wrote JSON parity report to {json_path}");
    } else {
        println!("{json}");
    }

    if let (Some(tpl), Some(out)) = (&cfg.html_template, &cfg.html_out) {
        if let Err(e) = stamp_dashboard_html(tpl, out, &json) {
            eprintln!("parity-runner: {e}");
            return ExitCode::from(EXIT_EXEC_FAIL);
        }
        eprintln!("Stamped interactive HTML parity dashboard to {out}");
    }

    let ratios: Vec<f64> = reports.iter().map(|r| r.median_ratio).collect();
    let gm = geomean(&ratios);
    eprintln!(
        "Summary: geomean Vesper/Rust = {:.2}x ({:.1}% of Release Rust speed across {} verified workloads, 0 checksum diffs).",
        gm,
        PERCENT_SCALE / gm,
        reports.len()
    );
    ExitCode::SUCCESS
}
