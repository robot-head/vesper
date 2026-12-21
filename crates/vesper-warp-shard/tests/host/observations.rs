//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_WARP_SHARD_VERDICT";
const SUITE: &str = "warp-shard";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
