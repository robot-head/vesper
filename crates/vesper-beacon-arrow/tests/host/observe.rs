//! Preserve the public Beacon Arrow API calls and send their complete results
//! to Anvil. Multi-word sums and trace identifiers are low limb first.
const BINARY: &str = "VESPER_BEACON_ARROW_TEST";
const SUITE: &str = "beacon-arrow";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
pub use trace::Trace;

/// Preserve the variant and all fields in structured values that have no wire encoding.
pub fn record(t: &mut Trace, value: impl std::fmt::Debug) {
    t.bytes(format!("{value:?}").as_bytes());
}
