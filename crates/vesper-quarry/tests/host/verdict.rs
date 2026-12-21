const BINARY: &str = "VESPER_QUARRY_HOST";
const SUITE: &str = "quarry-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;
