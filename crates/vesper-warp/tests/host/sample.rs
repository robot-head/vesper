//! Collect each native Warp observation for its Vesper verdict.
const BINARY: &str = "VESPER_WARP_CORE_TEST";
const SUITE: &str = "warp-core-host";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
