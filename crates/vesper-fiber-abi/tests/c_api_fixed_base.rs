//! A fiber's stack at a base chosen through the C calls.
//!
//! The free base is only free until something else maps it, and every fiber
//! maps a stack, so this test is alone in its process.
#![cfg(vesper_direct_fibers)]

use vesper_fiber_abi::abi::{FiberContext, exit};
use vesper_fiber_abi::c_api::{
    WORD_STACK_BASE, WORD_STACK_TOP, vesper_fiber_create, vesper_fiber_destroy,
    vesper_fiber_evidence_new, vesper_fiber_free_fixed_base, vesper_fiber_word,
};

/// The effect number the evidence vector installs.
const EFFECT: u32 = 7;
/// Bytes of the fiber's data frame.
const FRAME_BYTES: u64 = 16;
/// What a C call that succeeds returns.
const OK: u64 = 0;

unsafe extern "C" fn entry(_ctx: *mut FiberContext, _arg: u64) -> u64 {
    exit::COMPLETE
}

#[test]
fn a_fixed_base_places_the_stack() {
    let base = vesper_fiber_free_fixed_base(0);
    assert_ne!(base, 0);
    // SAFETY: one word.
    let evidence = unsafe { vesper_fiber_evidence_new([EFFECT].as_ptr(), 1) };
    // SAFETY: `entry` follows the contract and is this binary's code.
    let fiber = unsafe { vesper_fiber_create(Some(entry), 0, evidence, 0, FRAME_BYTES, base) };
    assert_ne!(fiber, 0);
    let low = vesper_fiber_word(fiber, WORD_STACK_BASE);
    let high = vesper_fiber_word(fiber, WORD_STACK_TOP);
    assert!(base <= low && low < high);
    assert_eq!(vesper_fiber_destroy(fiber), OK);
}
