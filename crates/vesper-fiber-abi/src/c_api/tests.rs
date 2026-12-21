use super::*;
use crate::abi::{OP_READ, OP_YIELD, exit};

/// The effect number the test entry's one handler installs.
const EFFECT: u32 = 7;
/// Bytes the test entry asks to read into the frame, and where.
const READ_LEN: u64 = 4;
const READ_AT: u64 = 8;
const FRAME_BYTES: u64 = 16;

/// Yield, read `READ_LEN` bytes at `READ_AT`, report their little-endian
/// value plus `arg`. An errno exits `FAILED` with the errno as the result; a
/// cancellation exits `CANCELLED`.
unsafe extern "C" fn entry(ctx: *mut FiberContext, arg: u64) -> u64 {
    // SAFETY: `ctx` is this fiber's own, and every buffer is a local array.
    unsafe {
        for (op, arg0, arg1) in [(OP_YIELD, 0, 0), (OP_READ, READ_LEN, READ_AT)] {
            match vesper_fiber_entry_park(ctx, 0, u64::from(op), arg0, arg1) {
                RESUME_VALUE => {}
                RESUME_ERROR => {
                    vesper_fiber_entry_set_result(ctx, vesper_fiber_entry_resume_value(ctx));
                    return exit::FAILED;
                }
                RESUME_CANCELLED => return exit::CANCELLED,
                _ => return exit::ABI_VIOLATION,
            }
        }
        let mut read = [0u8; READ_LEN as usize];
        if vesper_fiber_entry_data_read(ctx, READ_AT, read.as_mut_ptr(), read.len()) != OK {
            return exit::ABI_VIOLATION;
        }
        let sum = u64::from(u32::from_le_bytes(read)) + arg;
        vesper_fiber_entry_set_result(ctx, sum);
        let bytes = sum.to_le_bytes();
        if vesper_fiber_entry_data_write(ctx, 0, bytes.as_ptr(), bytes.len()) != OK {
            return exit::ABI_VIOLATION;
        }
        exit::COMPLETE
    }
}

fn evidence() -> u64 {
    // SAFETY: one word.
    unsafe { vesper_fiber_evidence_new([EFFECT].as_ptr(), 1) }
}

fn create(arg: u64, evidence: u64) -> u64 {
    // SAFETY: `entry` follows the contract and is this binary's code.
    unsafe { vesper_fiber_create(Some(entry), arg, evidence, 0, FRAME_BYTES, 0) }
}

fn error() -> String {
    let mut buf = [0u8; 256];
    // SAFETY: the buffer holds its length.
    let len = unsafe { vesper_fiber_last_error(buf.as_mut_ptr(), buf.len()) };
    String::from_utf8(buf[..len as usize].to_vec()).unwrap()
}

fn read(handle: u64, offset: u64) -> (u64, [u8; 8]) {
    let mut buf = [0u8; 8];
    // SAFETY: the buffer holds its length.
    let status = unsafe { vesper_fiber_data_read(handle, offset, buf.as_mut_ptr(), buf.len()) };
    (status, buf)
}

#[test]
fn a_host_drives_a_fiber_through_its_parks() {
    let evidence = evidence();
    let fiber = create(1, evidence);
    assert_ne!(fiber, 0, "{}", error());
    assert_eq!(vesper_fiber_evidence_free(evidence), OK);
    assert_eq!(
        vesper_fiber_word(fiber, WORD_STATE),
        FiberState::Created as u64
    );
    let id = vesper_fiber_word(fiber, WORD_FIBER_ID);
    assert_eq!(vesper_fiber_begin(fiber), KIND_PARKED);
    assert_eq!(vesper_fiber_word(fiber, WORD_OP), u64::from(OP_YIELD));
    assert_eq!(vesper_fiber_word(fiber, WORD_EVIDENCE_DEPTH), 0);
    let generation = vesper_fiber_word(fiber, WORD_GENERATION);
    // A wrong depth or kind leaves the fiber parked.
    assert_eq!(vesper_fiber_resume(fiber, RESUME_VALUE, 0, 1), KIND_FAULT);
    assert_eq!(vesper_fiber_resume(fiber, NONE, 0, 0), KIND_FAULT);
    assert_eq!(vesper_fiber_word(fiber, WORD_GENERATION), generation);
    assert_eq!(
        vesper_fiber_resume(fiber, RESUME_VALUE, 0, NONE),
        KIND_PARKED
    );
    assert_eq!(vesper_fiber_word(fiber, WORD_OP), u64::from(OP_READ));
    assert_eq!(vesper_fiber_word(fiber, WORD_ARG0), READ_LEN);
    assert_eq!(vesper_fiber_word(fiber, WORD_ARG1), READ_AT);
    let bytes = 41u32.to_le_bytes();
    // SAFETY: the buffers hold their lengths.
    unsafe {
        assert_eq!(
            vesper_fiber_data_write(fiber, FRAME_BYTES, bytes.as_ptr(), bytes.len()),
            EFAULT
        );
        assert_eq!(
            vesper_fiber_data_write(fiber, READ_AT, bytes.as_ptr(), bytes.len()),
            OK
        );
    }
    assert_eq!(
        vesper_fiber_resume(fiber, RESUME_VALUE, READ_LEN, 0),
        KIND_EXITED
    );
    assert_eq!(vesper_fiber_word(fiber, WORD_EXIT_STATUS), exit::COMPLETE);
    assert_eq!(vesper_fiber_word(fiber, WORD_RESULT), 42);
    assert_eq!(vesper_fiber_word(fiber, WORD_PARKS), 2);
    assert_eq!(vesper_fiber_word(fiber, WORD_FIBER_ID), id);
    assert_eq!(vesper_fiber_word(fiber, WORD_DATA_LEN), FRAME_BYTES);
    assert_eq!(read(fiber, 0), (OK, 42u64.to_le_bytes()));
    assert_eq!(read(fiber, FRAME_BYTES).0, EFAULT);
    assert_eq!(vesper_fiber_begin(fiber), KIND_FAULT);
    assert_eq!(error(), "fiber is not waiting to start");
    assert_eq!(vesper_fiber_destroy(fiber), OK);
    assert_eq!(vesper_fiber_word(fiber, WORD_STATE), NONE);
    assert_eq!(vesper_fiber_destroy(fiber), EINVAL);
}

#[test]
fn errors_and_cancellation_reach_the_fiber() {
    let evidence = evidence();
    let failed = create(0, evidence);
    assert_eq!(vesper_fiber_begin(failed), KIND_PARKED);
    assert_eq!(
        vesper_fiber_resume(failed, RESUME_ERROR, EINVAL, 0),
        KIND_EXITED
    );
    assert_eq!(vesper_fiber_word(failed, WORD_EXIT_STATUS), exit::FAILED);
    assert_eq!(vesper_fiber_word(failed, WORD_RESULT), EINVAL);

    let parked = create(0, evidence);
    assert_eq!(vesper_fiber_begin(parked), KIND_PARKED);
    assert_eq!(vesper_fiber_cancel(parked), KIND_EXITED);
    assert_eq!(vesper_fiber_word(parked, WORD_EXIT_STATUS), exit::CANCELLED);
    assert_eq!(vesper_fiber_cancel(parked), KIND_FAULT);

    let unstarted = create(0, evidence);
    assert_eq!(vesper_fiber_cancel(unstarted), KIND_EXITED);
    assert_eq!(
        vesper_fiber_word(unstarted, WORD_EXIT_STATUS),
        exit::CANCELLED
    );

    let dropped = create(0, evidence);
    assert_eq!(vesper_fiber_begin(dropped), KIND_PARKED);
    let abandoned = crate::fiber::abandoned_fibers();
    assert_eq!(vesper_fiber_destroy(dropped), OK);
    assert_eq!(crate::fiber::abandoned_fibers(), abandoned);
    for handle in [failed, parked, unstarted] {
        assert_eq!(vesper_fiber_destroy(handle), OK);
    }
}

#[test]
fn bad_arguments_name_their_reason() {
    assert_eq!(create(0, 0), 0);
    assert_eq!(error(), "unknown evidence handle");
    let evidence = evidence();
    // SAFETY: a null entry is refused before it is used.
    let null = unsafe { vesper_fiber_create(None, 0, evidence, 0, 0, 0) };
    assert_eq!(null, 0);
    assert_eq!(error(), "fiber entry is null");
    assert_eq!(vesper_fiber_evidence_free(evidence), OK);
    assert_eq!(vesper_fiber_evidence_free(evidence), EINVAL);
}

#[test]
fn a_fixed_base_places_the_stack() {
    let base = vesper_fiber_free_fixed_base(0);
    assert_ne!(base, 0, "{}", error());
    let evidence = evidence();
    // SAFETY: as `create`.
    let fiber = unsafe { vesper_fiber_create(Some(entry), 0, evidence, 0, FRAME_BYTES, base) };
    assert_ne!(fiber, 0, "{}", error());
    let low = vesper_fiber_word(fiber, WORD_STACK_BASE);
    let high = vesper_fiber_word(fiber, WORD_STACK_TOP);
    assert!(base <= low && low < high);
    assert_eq!(vesper_fiber_destroy(fiber), OK);
}

#[cfg(unix)]
#[test]
fn only_a_regular_file_takes_positional_reads() {
    use std::os::fd::AsRawFd;
    let file = std::fs::File::open(std::env::current_exe().unwrap()).unwrap();
    let device = std::fs::File::open("/dev/null").unwrap();
    assert_eq!(vesper_fiber_file_is_regular(file.as_raw_fd() as u64), 1);
    assert_eq!(vesper_fiber_file_is_regular(device.as_raw_fd() as u64), 0);
    assert_eq!(vesper_fiber_file_is_regular(u64::MAX), 0);
}
