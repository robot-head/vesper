//! Collect each native FFI observation for its Vesper verdict.
const BINARY: &str = "VESPER_FFI_TEST";
const SUITE: &str = "ffi-host";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
