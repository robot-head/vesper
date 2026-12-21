//! Pass actual device responses and independent Rust reference outputs to
//! Vesper. Both launchers expose the same test and verdict names.
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
pub use trace::Trace;

const BINARY: &str = "VESPER_AETHER_VERDICT";
const SUITE: &str = "aether";
const FORMAT: &[u8] = b"vesper.aether/1";

pub fn start() -> Trace {
    let mut t = Trace::default();
    t.bytes(FORMAT);
    t
}
