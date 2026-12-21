//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_SIMD_VERDICT";
const SUITE: &str = "simd";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
