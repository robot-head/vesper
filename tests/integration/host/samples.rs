//! A native fixture records named observations. The Vesper suite owns the
//! expected values and comparisons. Each record contains a field name and
//! two length-prefixed byte slices. The second slice is empty for one value.
//!
//! Collection is scoped to the calling libtest thread. Child threads return
//! their observations to the parent before the parent writes them.
use super::{BINARY, SUITE};
use std::cell::RefCell;
use std::fmt::Debug;

#[path = "trace.rs"]
mod trace;
pub use trace::Trace;

thread_local! {
    static CURRENT: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

/// Preserve the four outcomes of a native partial order, including unordered.
pub fn ordering<A: PartialOrd<B> + ?Sized, B: ?Sized>(field: &str, actual: &A, reference: &B) {
    sample(field, &actual.partial_cmp(reference));
}

// Large experiments submit bounded subcases without discarding observations
// collected by their parent. Restore the parent even during unwinding.
struct Scope(Option<Trace>);

impl Drop for Scope {
    fn drop(&mut self) {
        CURRENT.set(self.0.take());
    }
}

/// Preserve the native harness's case name, filtering and return type.
/// Unexpected host errors and panics propagate normally.
pub fn collect<T>(case: &str, measure: impl FnOnce() -> T) -> T {
    let _scope = Scope(CURRENT.replace(Some(Trace::default())));
    let result = measure();
    let observations = CURRENT.take().expect("active observation scope");
    observations.verdict(case);
    result
}

pub fn bytes(field: &str, actual: &[u8], reference: &[u8]) {
    CURRENT.with_borrow_mut(|slot| {
        let observation = slot.as_mut().expect("observation outside its case");
        observation.bytes(field.as_bytes());
        observation.bytes(actual);
        observation.bytes(reference);
    });
}

// Encode the two images independently. Runs occupy one little-endian
// count and a byte. A tag distinguishes a raw image from a run stream so
// the Vesper byte comparison is lossless even for dense inputs.
fn pack(image: &[u8]) -> Vec<u8> {
    const RAW: u8 = 0;
    const RUNS: u8 = 1;
    let mut packed = vec![RUNS];
    for run in image.chunk_by(|a, b| a == b) {
        packed.extend_from_slice(&(run.len() as u64).to_le_bytes());
        packed.push(run[0]);
        if packed.len() > image.len() {
            packed.clear();
            packed.push(RAW);
            packed.extend_from_slice(image);
            break;
        }
    }
    packed
}

pub fn images(field: &str, actual: &[u8], reference: &[u8]) {
    bytes(field, &pack(actual), &pack(reference));
}

/// For complete debug representations with large repeated spans (for
/// example, a fully qualified name repeated through generated bindings).
pub fn packed_pair<T: Debug + PartialEq>(field: &str, actual: &T, reference: &T) {
    images(
        field,
        format!("{actual:?}").as_bytes(),
        format!("{reference:?}").as_bytes(),
    );
}

pub fn sample<T: Debug + ?Sized>(field: &str, actual: &T) {
    bytes(field, format!("{actual:?}").as_bytes(), &[]);
}

/// Keep the native type constraint and transmit both representations.
/// Only use this for types whose debug form contains the complete value.
pub fn pair<A: Debug + PartialEq<B> + ?Sized, B: Debug + ?Sized>(
    field: &str,
    actual: &A,
    reference: &B,
) {
    bytes(
        field,
        format!("{actual:?}").as_bytes(),
        format!("{reference:?}").as_bytes(),
    );
}
