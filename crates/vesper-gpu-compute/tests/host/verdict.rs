const BINARY: &str = "VESPER_GPU_COMPUTE_HOST";
const SUITE: &str = "gpu-compute-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;
