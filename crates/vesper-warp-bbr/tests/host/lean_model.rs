//! Native pacing observations for the Lean model and its Vesper verifier.
mod client;
use client::Trace;
use std::path::PathBuf;
use vesper_warp_bbr::{SplitMix64, clamp_target_cwnd, edt_step, pacing_delay_ns, send_allowed};

fn source(name: &str) -> Vec<u8> {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    std::fs::read(base.join(name)).expect("read Lean source")
}

#[test]
fn lean_model_source_audit() {
    let mut trace = Trace::default();
    trace.bytes(&source("WarpBbr.lean"));
    trace.verdict("lean/audit");
}

fn edge(rng: &mut SplitMix64) -> u64 {
    match rng.below(5) {
        0 => 0,
        1 => u64::MAX - rng.below(4),
        2 => rng.next_u64(),
        _ => rng.below(1 << 40),
    }
}

#[test]
fn lean_model_matches_rust_pacing_functions() {
    if std::env::var_os("VESPER_LEAN").is_none() {
        eprintln!("VESPER_LEAN unset; Lean executable-model differential skipped");
        return;
    }
    let mut rng = SplitMix64(0x05ee_db0b);
    let mut input = String::new();
    let mut expected = Vec::new();
    let mut push = |line: String, want: String| {
        input.push_str(&line);
        input.push('\n');
        expected.push(want);
    };
    let bytes_edges = [0u32, 1, 1200, 1500, 65_535, u32::MAX];
    let rate_edges = [0u64, 1, 3, 999_999, 1_250_000, 12_500_000_000, u64::MAX];
    for &b in &bytes_edges {
        for &r in &rate_edges {
            push(format!("0 {b} {r}"), pacing_delay_ns(b, r).to_string());
        }
    }
    for _ in 0..400 {
        let b = if rng.below(2) == 0 {
            rng.next_u64() as u32
        } else {
            rng.below(65_536) as u32
        };
        let r = edge(&mut rng);
        push(format!("0 {b} {r}"), pacing_delay_ns(b, r).to_string());
        let (prev, now, delay) = (edge(&mut rng), edge(&mut rng), edge(&mut rng));
        let (launch, next) = edt_step(prev, now, delay);
        push(
            format!("1 {prev} {now} {delay}"),
            format!("{launch} {next}"),
        );
        let (cwnd, mss, hi) = (edge(&mut rng), rng.next_u64() as u32, edge(&mut rng));
        push(
            format!("2 {cwnd} {mss} {hi}"),
            clamp_target_cwnd(cwnd, mss, hi).to_string(),
        );
        let (inflight, cwnd) = (edge(&mut rng), edge(&mut rng));
        push(
            format!("3 {inflight} {cwnd}"),
            send_allowed(inflight, cwnd).to_string(),
        );
    }
    let mut trace = Trace::default();
    trace.bytes(&source("WarpBbr.lean"));
    trace.bytes(&source("WarpBbr/Fixture.lean"));
    trace.bytes(
        std::env::temp_dir()
            .to_str()
            .expect("UTF-8 scratch path")
            .as_bytes(),
    );
    trace.bytes(input.as_bytes());
    for response in expected {
        trace.bytes(response.as_bytes());
    }
    trace.verdict("lean/replay");
}
