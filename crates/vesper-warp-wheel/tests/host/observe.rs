//! Collect observations from the Vesper-backed public API; compare in Anvil.
const BINARY: &str = "VESPER_WHEEL_TEST";
const SUITE: &str = "wheel";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
pub use trace::Trace;

pub fn debug(t: &mut Trace, observation: impl std::fmt::Debug) {
    t.bytes(format!("{observation:?}").as_bytes());
}
