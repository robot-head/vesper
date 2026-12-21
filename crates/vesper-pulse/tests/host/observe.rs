//! Native sessions send framed observations to Anvil.
const SUITE: &str = "pulse";
pub(super) const BINARY: &str = "VESPER_PULSE_TEST";
#[path = "../../../../tests/integration/host/trace.rs"]
pub(super) mod trace;
pub use trace::Trace;
