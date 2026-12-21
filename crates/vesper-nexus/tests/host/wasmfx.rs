//! Observe the actual stack-switching engine and the WAT it executes.
mod client;

use client::Trace;
use vesper_nexus::wasmfx::{PROBE_CONFIG, WasmFxSupport, YIELD_SUM_WAT, probe};

#[test]
fn yield_effect_lowered_to_cont_new_resume_suspend() {
    let mut trace = Trace::default();
    trace.bytes(std::env::consts::ARCH.as_bytes());
    trace.bytes(std::env::consts::OS.as_bytes());
    trace.bytes(YIELD_SUM_WAT.as_bytes());
    trace.bytes(PROBE_CONFIG.as_bytes());
    match probe() {
        WasmFxSupport::Exercised { sum } => {
            trace.bytes(b"exercised");
            trace.words(&[i64::from(sum) as u64]);
        }
        WasmFxSupport::Unavailable { config, reason } => {
            trace.bytes(b"unavailable");
            trace.bytes(config.as_bytes());
            trace.bytes(reason.as_bytes());
        }
    }
    trace.verdict("yield_effect_lowered_to_cont_new_resume_suspend");
}
