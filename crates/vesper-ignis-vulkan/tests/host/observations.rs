//! Support for name-filtered Cargo and Bazel observations.
const BINARY: &str = "VESPER_IGNIS_VULKAN_VERDICT";
const SUITE: &str = "ignis-vulkan";

#[path = "../../../../tests/integration/host/samples.rs"]
mod shared;
pub use shared::*;
