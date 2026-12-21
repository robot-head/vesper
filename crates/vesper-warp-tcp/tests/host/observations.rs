//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_WARP_TCP_VERDICT";
const SUITE: &str = "warp-tcp";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
