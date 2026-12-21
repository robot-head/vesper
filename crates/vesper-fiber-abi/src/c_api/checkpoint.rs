//! C calls that checkpoint a parked fiber: the words of its stack that point
//! into the stack, and its byte image. The hosts of
//! `@vesper/chrono-activation` are written over these and the calls of the
//! parent module.
//!
//! An image call returns an `IMAGE_*` code. When the code carries numbers,
//! `vesper_fiber_image_detail` reads them; an `IMAGE_MALFORMED` reason is in
//! `vesper_fiber_last_error`.
use super::{OK, Slot, copy_out, host, put, record, take};
use crate::fiber::Fiber;
use crate::image::{FiberImage, ImageError};
use std::cell::Cell;

/// What an image call reports: `OK`, or why the image was refused. The codes
/// are the variants of [`ImageError`].
pub const IMAGE_OK: u64 = OK;
pub const IMAGE_NOT_FIXED_ADDRESS: u64 = 1;
pub const IMAGE_NOT_FRESH: u64 = 2;
/// Detail: the captured and the template address.
pub const IMAGE_ADDRESS_MISMATCH: u64 = 3;
/// Detail: the captured and the template reservation size.
pub const IMAGE_STACK_SIZE: u64 = 4;
/// Detail: the captured and the template entry.
pub const IMAGE_ENTRY_MISMATCH: u64 = 5;
/// Detail: the captured and the template argument.
pub const IMAGE_ARGUMENT_MISMATCH: u64 = 6;
pub const IMAGE_CODE_MISMATCH: u64 = 7;
pub const IMAGE_EVIDENCE_MISMATCH: u64 = 8;
/// Detail: the captured and the template data frame size.
pub const IMAGE_DATA_SIZE: u64 = 9;
pub const IMAGE_TRUNCATED: u64 = 10;
pub const IMAGE_BAD_MAGIC: u64 = 11;
/// Detail: the version.
pub const IMAGE_UNSUPPORTED_VERSION: u64 = 12;
pub const IMAGE_WRONG_TARGET: u64 = 13;
pub const IMAGE_BAD_SEAL: u64 = 14;
pub const IMAGE_MALFORMED: u64 = 15;
/// Detail: the number of trailing bytes.
pub const IMAGE_TRAILING_BYTES: u64 = 16;
/// The handle holds nothing the call applies to.
pub const IMAGE_BAD_HANDLE: u64 = 17;

/// The numbers a refusal can carry.
const DETAIL_WORDS: usize = 2;
/// `vesper_fiber_image_info` words.
const INFO_FIBER_ID: usize = 0;
const INFO_GENERATION: usize = 1;
const INFO_DATA_LEN: usize = 2;
const INFO_WORDS: usize = 3;

fn code_of(error: &ImageError) -> (u64, [u64; DETAIL_WORDS]) {
    let none = [0; DETAIL_WORDS];
    match *error {
        ImageError::NotFixedAddress => (IMAGE_NOT_FIXED_ADDRESS, none),
        ImageError::NotFresh => (IMAGE_NOT_FRESH, none),
        ImageError::AddressMismatch { captured, template } => {
            (IMAGE_ADDRESS_MISMATCH, [captured, template])
        }
        ImageError::StackSize { captured, template } => (IMAGE_STACK_SIZE, [captured, template]),
        ImageError::EntryMismatch { captured, template } => {
            (IMAGE_ENTRY_MISMATCH, [captured, template])
        }
        ImageError::ArgumentMismatch { captured, template } => {
            (IMAGE_ARGUMENT_MISMATCH, [captured, template])
        }
        ImageError::CodeMismatch => (IMAGE_CODE_MISMATCH, none),
        ImageError::EvidenceMismatch => (IMAGE_EVIDENCE_MISMATCH, none),
        ImageError::DataSize { captured, template } => {
            (IMAGE_DATA_SIZE, [captured as u64, template as u64])
        }
        ImageError::Truncated => (IMAGE_TRUNCATED, none),
        ImageError::BadMagic => (IMAGE_BAD_MAGIC, none),
        ImageError::UnsupportedVersion(version) => {
            (IMAGE_UNSUPPORTED_VERSION, [u64::from(version), 0])
        }
        ImageError::WrongTarget => (IMAGE_WRONG_TARGET, none),
        ImageError::BadSeal => (IMAGE_BAD_SEAL, none),
        ImageError::Malformed(_) => (IMAGE_MALFORMED, none),
        ImageError::TrailingBytes(count) => (IMAGE_TRAILING_BYTES, [count as u64, 0]),
    }
}

thread_local! {
    /// The numbers of this thread's last refused image call.
    static DETAIL: Cell<[u64; DETAIL_WORDS]> = const { Cell::new([0; DETAIL_WORDS]) };
}

/// Report `error`: its code, with its numbers kept for
/// `vesper_fiber_image_detail` and its text for `vesper_fiber_last_error`.
fn refused(error: &ImageError) -> u64 {
    let (code, words) = code_of(error);
    DETAIL.set(words);
    match error {
        ImageError::Malformed(reason) => record(*reason),
        other => record(other.to_string()),
    }
    code
}

/// One number of this thread's last refused image call, or 0 for a word the
/// refusal does not have.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_image_detail(word: u64) -> u64 {
    usize::try_from(word)
        .ok()
        .and_then(|word| DETAIL.get().get(word).copied())
        .unwrap_or(0)
}

/// # Safety
/// `bytes` holds `len` bytes.
unsafe fn slice<'a>(bytes: *const u8, len: usize) -> &'a [u8] {
    if len == 0 {
        return &[];
    }
    // SAFETY: by the contract above.
    unsafe { std::slice::from_raw_parts(bytes, len) }
}

/// The words between a parked fiber's saved stack pointer and its stack top
/// whose values point into that stack, as `address, value` pairs. Returns the
/// number of words, copied only when `pairs` holds them all, or `u64::MAX`
/// when the fiber is not parked.
///
/// # Safety
/// `pairs` holds `cap` words.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_stack_words(handle: u64, pairs: *mut u64, cap: usize) -> u64 {
    let found = host(|h| match h.fibers.get(&handle) {
        Some(Slot::Parked(k)) => Some(k.stack_self_pointers()),
        _ => None,
    });
    let Some(found) = found else {
        record("fiber is not parked");
        return super::NONE;
    };
    let words: Vec<u64> = found.into_iter().flat_map(|(at, v)| [at, v]).collect();
    if words.len() <= cap && !words.is_empty() {
        // SAFETY: by this function's contract.
        unsafe { std::ptr::copy_nonoverlapping(words.as_ptr(), pairs, words.len()) };
    }
    words.len() as u64
}

/// The sealed image of a parked fiber with a fixed stack. `len` receives the
/// image's size, and the bytes are copied only when `buf` holds them all.
/// Returns an `IMAGE_*` code.
///
/// # Safety
/// `buf` holds `cap` bytes and `len` one word.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_image_encode(
    handle: u64,
    buf: *mut u8,
    cap: usize,
    len: *mut u64,
) -> u64 {
    // Outside the table borrow: taking an image only reads the fiber.
    let k = match take(handle) {
        Some(Slot::Parked(k)) => k,
        other => {
            if let Some(slot) = other {
                put(handle, slot);
            }
            record("fiber is not parked");
            return IMAGE_BAD_HANDLE;
        }
    };
    let image = k.image();
    put(handle, Slot::Parked(k));
    match image {
        Ok(image) => {
            let bytes = image.encode();
            // SAFETY: by this function's contract.
            unsafe { *len = copy_out(&bytes, buf, cap) };
            IMAGE_OK
        }
        Err(error) => refused(&error),
    }
}

/// Decode an image and report its fiber id, generation and data frame size in
/// `info`, and the frame in `data` when it holds it all. Returns an `IMAGE_*`
/// code.
///
/// # Safety
/// `bytes` holds `len` bytes, `info` `info_len` words and `data` `cap` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_image_info(
    bytes: *const u8,
    len: usize,
    info: *mut u64,
    info_len: usize,
    data: *mut u8,
    cap: usize,
) -> u64 {
    if info_len < INFO_WORDS {
        record("image info needs more words");
        return IMAGE_BAD_HANDLE;
    }
    // SAFETY: by this function's contract.
    match FiberImage::decode(unsafe { slice(bytes, len) }) {
        Ok(image) => {
            let mut words = [0; INFO_WORDS];
            words[INFO_FIBER_ID] = image.fiber_id();
            words[INFO_GENERATION] = image.generation();
            // SAFETY: by this function's contract.
            unsafe {
                words[INFO_DATA_LEN] = copy_out(image.data(), data, cap);
                std::ptr::copy_nonoverlapping(words.as_ptr(), info, words.len());
            }
            IMAGE_OK
        }
        Err(error) => refused(&error),
    }
}

/// Restore an image onto the created fiber `handle`, which then holds the
/// parked activation. A refused restore leaves the fiber as it was. Returns
/// an `IMAGE_*` code.
///
/// # Safety
/// `bytes` holds `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_image_restore(
    handle: u64,
    bytes: *const u8,
    len: usize,
) -> u64 {
    // SAFETY: by this function's contract.
    let image = match FiberImage::decode(unsafe { slice(bytes, len) }) {
        Ok(image) => image,
        Err(error) => return refused(&error),
    };
    match take(handle) {
        Some(Slot::Created(template)) => match Fiber::from_image(template, &image) {
            Ok(parked) => {
                put(handle, Slot::Parked(parked));
                IMAGE_OK
            }
            Err(rejected) => {
                put(handle, Slot::Created(rejected.template));
                refused(&rejected.error)
            }
        },
        Some(other) => {
            put(handle, other);
            refused(&ImageError::NotFresh)
        }
        None => {
            record("unknown or busy fiber handle");
            IMAGE_BAD_HANDLE
        }
    }
}
