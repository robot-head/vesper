//! The native client starts the replica processes. Vesper checks the
//! structured report and drives the command-line replay independently.
mod client;
mod replicas;

use client::{Trace, replica};
use replicas::{CLUSTERS, REJECTED};
use std::path::Path;
use vesper_tempest::{MAX_PREFIX_BYTES, Report, run};

fn list(trace: &mut Trace, words: &[u64]) {
    trace.words(&[size_of_val(words) as u64]);
    trace.words(words);
}

fn record(trace: &mut Trace, report: &Report) {
    trace.words(&[
        report.seed,
        report.nodes.into(),
        report.blocked_rpcs,
        report.checks,
    ]);
    list(trace, &report.committed);
    trace.words(&[report.epochs.len() as u64]);
    for epoch in &report.epochs {
        trace.words(&[
            epoch.previous_leader.into(),
            epoch.new_leader.into(),
            epoch.quorum_lost.into(),
            epoch.elected_ns,
            epoch.quiesced_ns,
            epoch.committed_len as u64,
            epoch.recoveries.len() as u64,
        ]);
        for cut in &epoch.recoveries {
            trace.words(&[
                cut.node.into(),
                cut.torn_bytes.into(),
                cut.reused_wal.into(),
                cut.cut_ns,
                cut.reopened_ns,
            ]);
            list(trace, &cut.recovered_prefix);
        }
    }
    trace.words(&[report.final_reads.len() as u64]);
    for words in &report.final_reads {
        list(trace, words);
    }
    trace.bytes(&report.wire_history);
}

fn observe(trace: &mut Trace, exe: &Path, nodes: u32, seed: u64, replay: bool) {
    let report =
        run(exe, nodes, seed).unwrap_or_else(|e| panic!("nodes {nodes}, seed {seed}: {e:#}"));
    record(trace, &report);
    if replay {
        trace.bytes(&serde_json::to_vec(&report).unwrap());
    }
}

#[test]
fn sweep_wal_prefixes_through_headers_and_payloads() {
    let exe = replica();
    let mut trace = Trace::default();
    trace.words(&[MAX_PREFIX_BYTES]);
    for nodes in CLUSTERS {
        for seed in 0..MAX_PREFIX_BYTES {
            observe(&mut trace, &exe, nodes, seed, false);
        }
    }
    trace.verdict("sweep_wal_prefixes_through_headers_and_payloads");
}

#[test]
fn cli_seed_replays_the_report_and_binary_history() {
    let exe = replica();
    let mut trace = Trace::default();
    let scratch = tempfile::tempdir().unwrap();
    trace.bytes(
        std::fs::canonicalize(scratch.path())
            .unwrap()
            .to_str()
            .unwrap()
            .as_bytes(),
    );
    trace.bytes(exe.to_str().unwrap().as_bytes());
    for (nodes, seed) in [(3, 42), (5, 1), (7, u64::MAX)] {
        observe(&mut trace, &exe, nodes, seed, true);
    }
    trace.verdict("cli_seed_replays_the_report_and_binary_history");
}

#[test]
fn unsupported_cluster_sizes_fail_before_launch() {
    let exe = replica();
    let mut trace = Trace::default();
    for nodes in REJECTED {
        trace.words(&[nodes.into(), run(&exe, nodes, 1).is_err().into()]);
    }
    trace.verdict("unsupported_cluster_sizes_fail_before_launch");
}
