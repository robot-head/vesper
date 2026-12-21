const BINARY: &str = "VESPER_EBPF_HOST";
const SUITE: &str = "ebpf-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;

// Large ELF results can exceed the trace limit. Intern the complete values
// from both implementations in one bounded dictionary. Symbols are local
// to the batch, and only the Vesper suite compares them.
const SYMBOL_BATCH: usize = 32;
pub struct Symbols<T>(Vec<T>);

impl<T> Default for Symbols<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: Eq> Symbols<T> {
    fn intern(&mut self, value: T) -> usize {
        if let Some(index) = self.0.iter().position(|item| *item == value) {
            return index + 1;
        }
        self.0.push(value);
        self.0.len()
    }

    pub fn pair(&mut self, facts: &mut Trace, reference: T, actual: T) {
        if self.0.len() >= SYMBOL_BATCH {
            self.0.clear();
        }
        facts.count(self.intern(reference));
        facts.count(self.intern(actual));
    }
}
