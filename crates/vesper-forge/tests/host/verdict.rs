const BINARY: &str = "VESPER_FORGE_HOST";
const SUITE: &str = "forge-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;
