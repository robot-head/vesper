//! Preserve the public Beacon API calls and send their complete results
//! to Anvil. Multi-word sums and trace identifiers are low limb first.
const BINARY: &str = "VESPER_BEACON_TEST";
const SUITE: &str = "beacon";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
pub use trace::Trace;

pub fn wide(t: &mut Trace, value: u128) {
    t.words(&[value as u64, (value >> u64::BITS) as u64]);
}

pub fn signed(value: i32) -> u64 {
    i64::from(value) as u64
}
