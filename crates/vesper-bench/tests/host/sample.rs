//! Collect each native benchmark invocation for its Vesper verdict.
const BINARY: &str = "VESPER_BENCH_TEST";
const SUITE: &str = "bench-host";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
