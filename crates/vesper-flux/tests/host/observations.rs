//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_FLUX_TEST";
const SUITE: &str = "flux";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
