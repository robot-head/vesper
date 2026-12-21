//! Provide the committed model inputs and, when configured, the Lean
//! installation. Vesper audits the declarations and executes Lean.
#[path = "../common/aia_hyp_expected.rs"]
mod aia_hyp_expected;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;

use std::path::PathBuf;
use trace::Trace;

const BINARY: &str = "VESPER_SILICON_MODEL";
const SUITE: &str = "silicon-model";
const FRAMES: &str = "SiliconFrames.lean";
const AIA: &str = "SiliconAia.lean";

fn file(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../lean")
        .join(name)
}

fn source(name: &str) -> Trace {
    let mut trace = Trace::default();
    trace.bytes(&std::fs::read(file(name)).expect("read Lean model"));
    trace
}

#[test]
fn lean_model_has_no_escape_hatches() {
    source(FRAMES).verdict("lean_model_has_no_escape_hatches");
}

#[test]
fn aia_model_has_no_escape_hatches() {
    source(AIA).verdict("aia_model_has_no_escape_hatches");
}

#[test]
fn aia_model_trace_is_the_recorded_qemu_output() {
    let mut trace = source(AIA);
    trace.words(&[aia_hyp_expected::FAULT]);
    trace.words(aia_hyp_expected::HYPERVISOR_EXPECTED);
    trace.verdict("aia_model_trace_is_the_recorded_qemu_output");
}

#[test]
fn lean_model_checks() {
    if std::env::var_os("VESPER_LEAN").is_none() {
        eprintln!("VESPER_LEAN unset; SiliconFrames.lean and SiliconAia.lean not elaborated");
        return;
    }
    let mut trace = Trace::default();
    let root = std::env::current_dir().unwrap();
    for path in [root, file(FRAMES), file(AIA)] {
        trace.bytes(path.to_str().expect("UTF-8 Lean fixture path").as_bytes());
    }
    trace.verdict("lean_model_checks");
}
