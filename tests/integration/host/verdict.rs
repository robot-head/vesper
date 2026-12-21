//! Each host case streams the observed values to its Vesper verdict.
//! Lengths are little endian so arbitrary record data is unambiguous.
use super::{BINARY, SUITE};
use std::fmt::Debug;
#[path = "trace.rs"]
mod trace;
pub use trace::Trace;

impl Trace {
    pub fn num(&mut self, value: u64) {
        self.words(&[value]);
    }

    pub fn flag(&mut self, value: bool) {
        self.num(u64::from(value));
    }

    pub fn count(&mut self, value: impl TryInto<u64>) {
        self.num(value.try_into().ok().expect("unsigned count"));
    }

    pub fn nested(&mut self, other: &Trace) {
        self.bytes(&other.0);
    }

    /// Bound the subprocess pipe and keep each record whole.
    pub fn flush(&mut self, name: &str, last: bool) {
        const BATCH_BYTES: usize = 2 * 1024 * 1024;
        if !self.0.is_empty() && (last || self.0.len() >= BATCH_BYTES) {
            std::mem::take(self).verdict(name);
        }
    }

    pub fn push(&mut self, value: impl Debug) {
        self.bytes(format!("{value:?}").as_bytes());
    }

    pub fn append(&mut self, other: &Trace) {
        self.0.extend_from_slice(&other.0);
    }
}

macro_rules! observe {
    ($(#[$attr:meta])* $name:ident, $trace:ident, $body:block) => {
        #[test]
        $(#[$attr])*
        fn $name() {
            let mut $trace = crate::verdict::Trace::default();
            $body
            $trace.verdict(stringify!($name));
        }
    };
    ($name:ident, $trace:ident, $error:ty, $body:block) => {
        #[test]
        fn $name() -> Result<(), $error> {
            let mut $trace = crate::verdict::Trace::default();
            let result = $body;
            $trace.verdict(stringify!($name));
            result
        }
    };
}
pub(crate) use observe;
