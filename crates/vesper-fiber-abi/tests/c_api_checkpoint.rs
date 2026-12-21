//! The checkpoint calls of `c_api`: a parked fiber's image restores onto a
//! matching fiber at its address, and every other use is refused with a code.
//! One test, so that no other mapping in this process can take the address.
#![cfg(vesper_direct_fibers)]
use vesper_fiber_abi::abi::{FiberContext, OP_READ, OP_YIELD, exit};
use vesper_fiber_abi::c_api::checkpoint::{
    IMAGE_ARGUMENT_MISMATCH, IMAGE_BAD_HANDLE, IMAGE_NOT_FIXED_ADDRESS, IMAGE_NOT_FRESH, IMAGE_OK,
    IMAGE_TRUNCATED, vesper_fiber_image_detail, vesper_fiber_image_encode, vesper_fiber_image_info,
    vesper_fiber_image_restore, vesper_fiber_stack_words,
};
use vesper_fiber_abi::c_api::{
    KIND_PARKED, NONE, RESUME_VALUE, WORD_OP, vesper_fiber_begin, vesper_fiber_create,
    vesper_fiber_destroy, vesper_fiber_entry_park, vesper_fiber_evidence_new,
    vesper_fiber_free_fixed_base, vesper_fiber_resume, vesper_fiber_word,
};

/// The effect number of the entry's one handler.
const EFFECT: u32 = 7;
const FRAME_BYTES: u64 = 16;
/// The captured fiber's argument, and another.
const ARG: u64 = 1;
const OTHER_ARG: u64 = 2;
/// `vesper_fiber_image_info` words, and the one that is the frame size.
const INFO_WORDS: usize = 3;
const INFO_DATA_LEN: usize = 2;
/// The status of a successful destroy.
const OK: u64 = 0;

/// Yield, then read.
unsafe extern "C" fn entry(ctx: *mut FiberContext, _arg: u64) -> u64 {
    for op in [OP_YIELD, OP_READ] {
        // SAFETY: `ctx` is this fiber's own.
        if unsafe { vesper_fiber_entry_park(ctx, 0, u64::from(op), 0, 0) } != RESUME_VALUE {
            return exit::FAILED;
        }
    }
    exit::COMPLETE
}

#[test]
fn an_image_restores_onto_a_matching_fiber_only() {
    // SAFETY: one word.
    let evidence = unsafe { vesper_fiber_evidence_new([EFFECT].as_ptr(), 1) };
    let base = vesper_fiber_free_fixed_base(0);
    assert_ne!(base, 0);
    // SAFETY: `entry` follows the contract and is this binary's code.
    let create = |arg, base| unsafe {
        vesper_fiber_create(Some(entry), arg, evidence, 0, FRAME_BYTES, base)
    };
    let mut len = 0;
    // SAFETY: the buffer holds its length and `len` is one word.
    let encode = |fiber, buf: &mut [u8], len: &mut u64| unsafe {
        vesper_fiber_image_encode(fiber, buf.as_mut_ptr(), buf.len(), len)
    };

    // The captured fiber comes first: a floating stack could take the address.
    let fiber = create(ARG, base);
    assert_eq!(encode(fiber, &mut [], &mut len), IMAGE_BAD_HANDLE);
    assert_eq!(vesper_fiber_begin(fiber), KIND_PARKED);
    // SAFETY: an empty buffer.
    let words = unsafe { vesper_fiber_stack_words(fiber, std::ptr::null_mut(), 0) };
    assert_ne!(words, NONE);
    assert_eq!(words % 2, 0);
    assert_eq!(encode(fiber, &mut [], &mut len), IMAGE_OK);
    let mut image = vec![0; usize::try_from(len).unwrap()];
    assert_eq!(encode(fiber, &mut image, &mut len), IMAGE_OK);
    let mut info = [0; INFO_WORDS];
    let mut frame = [0; FRAME_BYTES as usize];
    // SAFETY: every buffer holds its length.
    let status = unsafe {
        vesper_fiber_image_info(
            image.as_ptr(),
            image.len(),
            info.as_mut_ptr(),
            info.len(),
            frame.as_mut_ptr(),
            frame.len(),
        )
    };
    assert_eq!(status, IMAGE_OK);
    assert_eq!(info[INFO_DATA_LEN], FRAME_BYTES);

    let floating = create(ARG, 0);
    assert_eq!(vesper_fiber_begin(floating), KIND_PARKED);
    assert_eq!(encode(floating, &mut [], &mut len), IMAGE_NOT_FIXED_ADDRESS);
    assert_eq!(vesper_fiber_destroy(floating), OK);
    assert_eq!(vesper_fiber_destroy(fiber), OK);

    // SAFETY: the buffer holds its length.
    let restore = |fiber, bytes: &[u8]| unsafe {
        vesper_fiber_image_restore(fiber, bytes.as_ptr(), bytes.len())
    };
    let other = create(OTHER_ARG, base);
    assert_eq!(restore(other, &image), IMAGE_ARGUMENT_MISMATCH);
    assert_eq!(vesper_fiber_image_detail(0), ARG);
    assert_eq!(vesper_fiber_image_detail(1), OTHER_ARG);
    assert_eq!(vesper_fiber_image_detail(u64::MAX), 0);
    assert_eq!(restore(other, &image[..1]), IMAGE_TRUNCATED);
    assert_eq!(vesper_fiber_destroy(other), OK);

    let template = create(ARG, base);
    assert_eq!(restore(template, &image), IMAGE_OK);
    assert_eq!(restore(template, &image), IMAGE_NOT_FRESH);
    // Parked where the image was taken, it goes on to the second park.
    assert_eq!(vesper_fiber_word(template, WORD_OP), u64::from(OP_YIELD));
    assert_eq!(
        vesper_fiber_resume(template, RESUME_VALUE, 0, 0),
        KIND_PARKED
    );
    assert_eq!(vesper_fiber_word(template, WORD_OP), u64::from(OP_READ));
    assert_eq!(vesper_fiber_destroy(template), OK);
}
