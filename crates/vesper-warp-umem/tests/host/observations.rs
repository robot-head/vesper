//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_WARP_UMEM_VERDICT";
const SUITE: &str = "warp-umem";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
