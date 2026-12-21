//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_KINETIC_TEST";
const SUITE: &str = "kinetic";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
