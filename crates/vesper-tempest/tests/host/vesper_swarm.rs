//! The Rust API supplies reference reports. The Vesper observer invokes
//! the independent Linux coordinator and compares its JSON and wire bytes.
#![cfg(target_os = "linux")]

mod build;
mod client;
mod replicas;

use client::{Trace, replica};
use replicas::{CLUSTERS, REJECTED};
use std::fs;
use std::path::Path;
use vesper_tempest::{MAX_PREFIX_BYTES, run};

const PACKAGE: &str = "packages/vesper-tempest-coordinator";

fn prepare(scratch: &Path, replica: &Path) -> Trace {
    let exe = build::executable(scratch, PACKAGE);
    let mut trace = Trace::default();
    trace.bytes(
        fs::canonicalize(scratch)
            .unwrap()
            .to_str()
            .unwrap()
            .as_bytes(),
    );
    trace.bytes(replica.to_str().unwrap().as_bytes());
    trace.bytes(exe.to_str().unwrap().as_bytes());
    trace
}

#[test]
fn vesper_coordinator_reports_what_the_rust_one_does() {
    let scratch = tempfile::tempdir().unwrap();
    let exe = replica();
    let mut trace = prepare(scratch.path(), &exe);
    trace.words(&[MAX_PREFIX_BYTES]);
    for nodes in CLUSTERS {
        for seed in (0..MAX_PREFIX_BYTES).chain([u64::MAX]) {
            let report = run(&exe, nodes, seed)
                .unwrap_or_else(|e| panic!("nodes {nodes}, seed {seed}: {e:#}"));
            trace.words(&[report.nodes.into(), report.seed]);
            trace.bytes(&serde_json::to_vec(&report).unwrap());
            trace.bytes(&report.wire_history);
        }
    }
    trace.verdict("vesper_coordinator_reports_what_the_rust_one_does");
}

#[test]
fn vesper_coordinator_refuses_unsupported_cluster_sizes() {
    let scratch = tempfile::tempdir().unwrap();
    let exe = replica();
    let mut trace = prepare(scratch.path(), &exe);
    for nodes in REJECTED {
        trace.words(&[nodes.into(), run(&exe, nodes, 1).is_err().into()]);
    }
    trace.verdict("vesper_coordinator_refuses_unsupported_cluster_sizes");
}
