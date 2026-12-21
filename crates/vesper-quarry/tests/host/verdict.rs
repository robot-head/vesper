const BINARY: &str = "VESPER_QUARRY_HOST";
const SUITE: &str = "quarry-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub(crate) use shared::observe;
pub use shared::Trace;
