//! Cargo and Bazel both need genuine libtest case names for their divergence
//! checks. Only this side of the pipe has access to the crate's Rust API.
//! The Vesper suite consumes the complete transcript and returns a verdict.
use std::fmt::{Debug, Write as _};
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

const PREBUILT: &str = "VESPER_PILOT_TEST";
const PORT: &str = "VESPER_PILOT_PORT";

#[derive(Default)]
pub struct Trace(String);

impl Trace {
    pub fn push(&mut self, value: impl Debug) {
        writeln!(self.0, "{value:?}").unwrap();
    }

    pub fn check(self, name: &str) {
        let mut command = runner::command(PREBUILT, "port-pilot");
        command.env(PORT, cfg!(feature = "vesper-port").to_string());
        runner::check(command, name, self.0.as_bytes());
    }
}

macro_rules! observe {
    ($name:ident, $trace:ident, $body:block) => {
        #[test]
        fn $name() {
            let mut $trace = crate::verdict::Trace::default();
            $body
            $trace.check(stringify!($name));
        }
    };
}
pub(crate) use observe;
