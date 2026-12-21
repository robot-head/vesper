const BINARY: &str = "VESPER_LOOM_SANDBOX_HOST";
const SUITE: &str = "loom-sandbox-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;
