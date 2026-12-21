//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_SILICON_TEST";
const SUITE: &str = "silicon";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
