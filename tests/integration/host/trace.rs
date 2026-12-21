//! The Vesper host library reads the same little-endian framing.
#[path = "runner.rs"]
mod runner;

#[derive(Default)]
pub struct Trace(pub(super) Vec<u8>);

/// Prepare the same observer for an isolated subprocess or a timed probe.
pub fn command() -> std::process::Command {
    runner::command(super::BINARY, super::SUITE)
}

impl Trace {
    pub fn words(&mut self, values: &[u64]) {
        for word in values {
            self.0.extend_from_slice(&word.to_le_bytes());
        }
    }

    pub fn bytes(&mut self, bytes: &[u8]) {
        self.words(&[bytes.len() as u64]);
        self.0.extend_from_slice(bytes);
    }

    pub fn verdict(self, test: &str) {
        runner::check(command(), test, &self.0);
    }
}
