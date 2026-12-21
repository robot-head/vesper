//! Native sessions send framed observations to Anvil.
const SUITE: &str = "simpulse";
const BINARY: &str = "VESPER_SIMPULSE_TEST";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
pub use trace::Trace;
