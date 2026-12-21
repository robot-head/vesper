const BINARY: &str = "VESPER_CHRONO_HOST";
const SUITE: &str = "chrono-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;

/// Keep the independent streaming decoder's full result and the library
/// result together, including all positions and typed failures. The same
/// typed result feeds reconstruction even when decoding is nested.
#[derive(Default)]
pub struct Pairs(std::cell::RefCell<Trace>);

impl Pairs {
    pub fn record<T: std::fmt::Debug>(&self, actual: &T, streaming: T) {
        let mut out = self.0.borrow_mut();
        out.push(actual);
        out.push(streaming);
    }
    pub fn finish(self, out: &mut Trace) {
        out.append(&self.0.into_inner());
    }
}
