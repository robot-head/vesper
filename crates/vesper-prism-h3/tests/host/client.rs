//! Cargo and Bazel run the same Vesper program on the native observations.
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
pub use trace::Trace;

const BINARY: &str = "VESPER_PRISM_H3_VERDICT";
const SUITE: &str = "prism-h3";
