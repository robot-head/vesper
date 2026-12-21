//! C calls over fibers, for schedulers and hosts written in Vesper.
//!
//! Switching stacks is assembly, so fibers stay Rust. A host holds fibers and
//! evidence vectors by opaque handles: it creates and drives a fiber, reads its
//! park request and moves bytes through its data frame. The `vesper_fiber_entry_*`
//! calls are the fiber's side: an entry written in Vesper parks, reads and
//! writes its frame and reports a result through the context pointer it
//! receives.
//!
//! Handles belong to the thread that made them, are never reused, and 0 names
//! nothing. A handle that is not destroyed before its thread ends is leaked,
//! because running a fiber's cancellation edge during thread teardown is not
//! safe.
use crate::abi::{FiberContext, FiberState, ParkRequest};
use crate::evidence::{EvidenceRegistry, EvidenceVector, Installation};
use crate::fiber::vesper_fiber_park;
use crate::fiber::{EntryFn, Exit, Fiber, FiberConfig, Outcome, Parked, Resumption};
use crate::pulse::{EFAULT, EINVAL};
use crate::stack::{DEFAULT_STACK_SIZE, FiberStack};
use std::any::Any;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::mem::ManuallyDrop;
use std::rc::Rc;

/// What a start, resume or cancel reports.
pub const KIND_PARKED: u64 = 1;
pub const KIND_EXITED: u64 = 2;
pub const KIND_FAULT: u64 = 3;

/// `vesper_fiber_resume` kinds: the numbers of [`ResumeKind`](crate::abi::ResumeKind).
pub const RESUME_VALUE: u64 = 0;
pub const RESUME_ERROR: u64 = 1;
pub const RESUME_CANCELLED: u64 = 2;

/// `vesper_fiber_word` indices.
pub const WORD_STATE: u64 = 0;
pub const WORD_FIBER_ID: u64 = 1;
pub const WORD_GENERATION: u64 = 2;
pub const WORD_OP: u64 = 3;
pub const WORD_FLAGS: u64 = 4;
pub const WORD_ARG0: u64 = 5;
pub const WORD_ARG1: u64 = 6;
pub const WORD_EVIDENCE_DEPTH: u64 = 7;
pub const WORD_DATA_LEN: u64 = 8;
pub const WORD_EXIT_STATUS: u64 = 9;
pub const WORD_RESULT: u64 = 10;
pub const WORD_STACK_BASE: u64 = 11;
pub const WORD_STACK_TOP: u64 = 12;
/// How often an exited fiber parked.
pub const WORD_PARKS: u64 = 13;

/// A `WORD_STATE` or `WORD_EVIDENCE_DEPTH` with no answer, and what
/// `vesper_fiber_entry_park` returns when it cannot park.
pub const NONE: u64 = u64::MAX;

const OK: u64 = 0;

/// What one handle holds.
pub(crate) enum Slot {
    Created(Fiber),
    Parked(Parked),
    Exited(Exit),
    /// Taken out to run, or by a host call in progress.
    Busy,
}

struct Host {
    next: u64,
    registry: EvidenceRegistry,
    evidence: BTreeMap<u64, Rc<EvidenceVector>>,
    fibers: BTreeMap<u64, Slot>,
    /// The code owner of every fiber made here, so that an image of one fits
    /// a template made from the same entry.
    code: Rc<dyn Any>,
    error: String,
}

thread_local! {
    static HOST: ManuallyDrop<RefCell<Host>> = ManuallyDrop::new(RefCell::new(Host {
        next: 1,
        registry: EvidenceRegistry::new(),
        evidence: BTreeMap::new(),
        fibers: BTreeMap::new(),
        code: Rc::new(()),
        error: String::new(),
    }));
}

/// The borrow ends with `call`, so `call` must not run fiber code.
fn host<R>(call: impl FnOnce(&mut Host) -> R) -> R {
    HOST.with(|h| call(&mut h.borrow_mut()))
}

impl Host {
    fn issue(&mut self) -> u64 {
        let handle = self.next;
        self.next += 1;
        handle
    }
}

fn record(reason: impl Into<String>) {
    host(|h| h.error = reason.into());
}

/// Take what `handle` holds, leaving it busy, so that fiber code can run
/// without the table borrowed. Give it back with [`put`].
pub(crate) fn take(handle: u64) -> Option<Slot> {
    host(|h| {
        let slot = h.fibers.get_mut(&handle)?;
        match std::mem::replace(slot, Slot::Busy) {
            Slot::Busy => None,
            taken => Some(taken),
        }
    })
}

pub(crate) fn put(handle: u64, slot: Slot) {
    host(|h| {
        h.fibers.insert(handle, slot);
    });
}

fn settle(handle: u64, outcome: Outcome) -> u64 {
    match outcome {
        Outcome::Parked(k) => {
            put(handle, Slot::Parked(k));
            KIND_PARKED
        }
        Outcome::Exited(e) => {
            put(handle, Slot::Exited(e));
            KIND_EXITED
        }
    }
}

/// Put `slot` back and report why the call did not run it.
fn refuse(handle: u64, slot: Option<Slot>, reason: &str) -> u64 {
    if let Some(slot) = slot {
        put(handle, slot);
    }
    record(reason);
    KIND_FAULT
}

/// Copy `bytes` out. Returns the length and copies only when the buffer holds
/// it all.
///
/// # Safety
/// `buf` holds `cap` bytes.
unsafe fn copy_out(bytes: &[u8], buf: *mut u8, cap: usize) -> u64 {
    if bytes.len() <= cap && !bytes.is_empty() {
        // SAFETY: the caller's buffer holds `cap` bytes.
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), buf, bytes.len()) };
    }
    bytes.len() as u64
}

fn range(offset: u64, len: usize, frame: usize) -> Option<std::ops::Range<usize>> {
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(len)?;
    (end <= frame).then_some(start..end)
}

/// Copy `len` bytes of `frame` at `offset` to `buf`: `OK`, or `EFAULT` when
/// they are not all in the frame.
///
/// # Safety
/// `buf` holds `len` bytes.
unsafe fn read_frame(frame: &[u8], offset: u64, buf: *mut u8, len: usize) -> u64 {
    let Some(range) = range(offset, len, frame.len()) else {
        return EFAULT;
    };
    // SAFETY: by the contract above.
    unsafe { copy_out(&frame[range], buf, len) };
    OK
}

/// # Safety
/// `bytes` holds `len` bytes.
unsafe fn write_frame(frame: &mut [u8], offset: u64, bytes: *const u8, len: usize) -> u64 {
    let Some(range) = range(offset, len, frame.len()) else {
        return EFAULT;
    };
    if len != 0 {
        // SAFETY: by the contract above.
        frame[range].copy_from_slice(unsafe { std::slice::from_raw_parts(bytes, len) });
    }
    OK
}

/// The stack size `bytes` asks for (0 is the default), if this machine can
/// hold it.
fn stack_size(bytes: u64) -> Option<usize> {
    match usize::try_from(bytes).ok()? {
        0 => Some(DEFAULT_STACK_SIZE),
        size => Some(size),
    }
}

const TOO_BIG: &str = "fiber size does not fit this machine";

/// An evidence vector with one parking installation per effect number,
/// outermost first. Returns its handle, or 0 with the reason in
/// `vesper_fiber_last_error`.
///
/// # Safety
/// `effects` holds `len` words.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_evidence_new(effects: *const u32, len: usize) -> u64 {
    let effects: &[u32] = if len == 0 {
        &[]
    } else {
        // SAFETY: by the contract above.
        unsafe { std::slice::from_raw_parts(effects, len) }
    };
    let handlers: Vec<_> = effects.iter().map(|&e| Installation::parking(e)).collect();
    host(
        |h| match EvidenceVector::install(&mut h.registry, &handlers) {
            Ok(vector) => {
                let handle = h.issue();
                h.evidence.insert(handle, Rc::new(vector));
                handle
            }
            Err(error) => {
                h.error = error.to_string();
                0
            }
        },
    )
}

/// Release an evidence handle. Fibers made with it keep their share.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_evidence_free(handle: u64) -> u64 {
    let freed = host(|h| h.evidence.remove(&handle));
    if freed.is_some() { OK } else { EINVAL }
}

/// Make a fiber that will run `entry(ctx, arg)`. `stack_bytes` 0 is the
/// default stack size, and `fixed_base` 0 lets the system place the stack.
/// Returns the fiber's handle, or 0 with the reason in
/// `vesper_fiber_last_error`.
///
/// # Safety
/// `entry` follows the fiber ABI's entry contract and stays mapped while the
/// fiber lives.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_create(
    entry: Option<EntryFn>,
    arg: u64,
    evidence: u64,
    stack_bytes: u64,
    data_bytes: u64,
    fixed_base: u64,
) -> u64 {
    let Some(entry) = entry else {
        record("fiber entry is null");
        return 0;
    };
    let Some((vector, code)) = host(|h| Some((h.evidence.get(&evidence)?.clone(), h.code.clone())))
    else {
        record("unknown evidence handle");
        return 0;
    };
    let size = |word: u64| usize::try_from(word).ok();
    let (Some(stack), Some(data), Some(base)) =
        (stack_size(stack_bytes), size(data_bytes), size(fixed_base))
    else {
        record(TOO_BIG);
        return 0;
    };
    let config = FiberConfig {
        stack_size: stack,
        data_bytes: data,
        fixed_stack_base: (base != 0).then_some(base),
    };
    // SAFETY: by this function's contract.
    match unsafe { Fiber::new(entry, arg, vector, code, config) } {
        Ok(fiber) => host(|h| {
            let handle = h.issue();
            h.fibers.insert(handle, Slot::Created(fiber));
            handle
        }),
        Err(error) => {
            record(error.to_string());
            0
        }
    }
}

/// An address free to hold a fixed stack of `stack_bytes` (0 is the default
/// size), or 0 with the reason in `vesper_fiber_last_error`.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_free_fixed_base(stack_bytes: u64) -> u64 {
    let Some(size) = stack_size(stack_bytes) else {
        record(TOO_BIG);
        return 0;
    };
    match FiberStack::free_fixed_base(size) {
        Ok(base) => base as u64,
        Err(error) => {
            record(error.to_string());
            0
        }
    }
}

/// Start a created fiber. Returns a `KIND_*`.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_begin(handle: u64) -> u64 {
    match take(handle) {
        Some(Slot::Created(fiber)) => settle(handle, fiber.start()),
        other => refuse(handle, other, "fiber is not waiting to start"),
    }
}

/// Answer a park with a value, an errno or a cancellation, naming the parked
/// handler by its depth, or `NONE` for whichever handler the park named. A
/// rejected resume leaves the fiber parked. Returns a `KIND_*`.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_resume(handle: u64, kind: u64, value: u64, depth: u64) -> u64 {
    let k = match take(handle) {
        Some(Slot::Parked(k)) => k,
        other => return refuse(handle, other, "fiber is not parked"),
    };
    let evidence = if depth == NONE {
        Some(k.request().evidence)
    } else {
        usize::try_from(depth)
            .ok()
            .and_then(|depth| k.fiber().evidence().identity(depth))
    };
    let resumption = evidence.and_then(|evidence| match kind {
        RESUME_VALUE => Some(Resumption::value(evidence, value)),
        RESUME_ERROR => Some(Resumption::error(evidence, value)),
        RESUME_CANCELLED => Some(Resumption::cancelled(evidence)),
        _ => None,
    });
    let Some(resumption) = resumption else {
        return refuse(
            handle,
            Some(Slot::Parked(k)),
            "unknown resume kind or depth",
        );
    };
    match k.resume(resumption) {
        Ok(outcome) => settle(handle, outcome),
        Err(rejected) => {
            let reason = format!("resume rejected: {}", rejected.error);
            refuse(handle, Some(Slot::Parked(rejected.continuation)), &reason)
        }
    }
}

/// Cancel: a created fiber exits without running, a parked one takes its
/// cancellation edge and may park again. Returns a `KIND_*`.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_cancel(handle: u64) -> u64 {
    match take(handle) {
        Some(Slot::Created(fiber)) => settle(handle, Outcome::Exited(fiber.cancel())),
        Some(Slot::Parked(k)) => settle(handle, k.cancel()),
        other => refuse(handle, other, "fiber has nothing to cancel"),
    }
}

/// Drop a fiber. A parked one gets one best-effort cancellation resume first.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_destroy(handle: u64) -> u64 {
    let Some(slot) = take(handle) else {
        record("unknown or busy fiber handle");
        return EINVAL;
    };
    host(|h| h.fibers.remove(&handle));
    drop(slot);
    OK
}

fn word(slot: &Slot, which: u64) -> u64 {
    let parked = match slot {
        Slot::Parked(k) => Some(k),
        _ => None,
    };
    let exit = match slot {
        Slot::Exited(e) => Some(e),
        _ => None,
    };
    let fiber = match slot {
        Slot::Created(f) => Some(f),
        Slot::Parked(k) => Some(k.fiber()),
        _ => None,
    };
    let request = parked
        .map(Parked::request)
        .unwrap_or(ParkRequest::default());
    match which {
        WORD_STATE => match slot {
            Slot::Created(_) => FiberState::Created as u64,
            Slot::Parked(_) => FiberState::Parked as u64,
            Slot::Exited(_) => FiberState::Exited as u64,
            Slot::Busy => FiberState::Running as u64,
        },
        WORD_FIBER_ID => fiber.map_or_else(|| exit.map_or(0, |e| e.fiber_id), Fiber::id),
        WORD_GENERATION => parked.map_or(0, |k| k.token().generation),
        WORD_OP => u64::from(request.op),
        WORD_FLAGS => u64::from(request.flags),
        WORD_ARG0 => request.arg0,
        WORD_ARG1 => request.arg1,
        WORD_EVIDENCE_DEPTH => parked
            .and_then(|k| k.fiber().evidence().depth_of(request.evidence))
            .map_or(NONE, |depth| depth as u64),
        WORD_DATA_LEN => fiber.map_or_else(
            || exit.map_or(0, |e| e.data.len() as u64),
            |f| f.data().len() as u64,
        ),
        WORD_EXIT_STATUS => exit.map_or(0, |e| e.status),
        WORD_RESULT => exit.map_or(0, |e| e.result),
        WORD_STACK_BASE => fiber.map_or(0, |f| f.stack_range().0),
        WORD_STACK_TOP => fiber.map_or(0, |f| f.stack_range().1),
        WORD_PARKS => exit.map_or(0, |e| e.parks),
        _ => 0,
    }
}

/// One number about a fiber; see the `WORD_*` indices. An unknown handle
/// answers `NONE` to `WORD_STATE` and 0 to the rest.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_word(handle: u64, which: u64) -> u64 {
    let unknown = if which == WORD_STATE { NONE } else { 0 };
    host(|h| h.fibers.get(&handle).map_or(unknown, |s| word(s, which)))
}

/// Copy `len` bytes at `offset` of the data frame to `buf`. Returns 0 or an
/// errno.
///
/// # Safety
/// `buf` holds `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_data_read(
    handle: u64,
    offset: u64,
    buf: *mut u8,
    len: usize,
) -> u64 {
    host(|h| {
        let frame = match h.fibers.get(&handle) {
            Some(Slot::Created(f)) => f.data(),
            Some(Slot::Parked(k)) => k.data(),
            Some(Slot::Exited(e)) => &e.data,
            _ => return EINVAL,
        };
        // SAFETY: by this function's contract.
        unsafe { read_frame(frame, offset, buf, len) }
    })
}

/// Copy `len` bytes into the data frame at `offset`, which the fiber sees when
/// it runs. Returns 0 or an errno.
///
/// # Safety
/// `bytes` holds `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_data_write(
    handle: u64,
    offset: u64,
    bytes: *const u8,
    len: usize,
) -> u64 {
    host(|h| {
        let frame = match h.fibers.get_mut(&handle) {
            Some(Slot::Created(f)) => f.data_mut(),
            Some(Slot::Parked(k)) => k.data_mut(),
            _ => return EINVAL,
        };
        // SAFETY: by this function's contract.
        unsafe { write_frame(frame, offset, bytes, len) }
    })
}

/// 1 when `file` (a descriptor, or a handle on Windows) is a regular file,
/// which takes positional reads; 0 for a stream or anything else.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_file_is_regular(file: u64) -> u64 {
    #[cfg(unix)]
    {
        use std::os::fd::FromRawFd;
        let Ok(fd) = i32::try_from(file) else {
            return 0;
        };
        // SAFETY: the `File` is never dropped, so the descriptor stays the
        // caller's; a closed one only makes the query fail.
        let file = ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd) });
        u64::from(file.metadata().is_ok_and(|m| m.is_file()))
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::{FromRawHandle, RawHandle};
        // SAFETY: as above, for a handle.
        let file = ManuallyDrop::new(unsafe {
            std::fs::File::from_raw_handle(file as usize as RawHandle)
        });
        u64::from(file.metadata().is_ok_and(|m| m.is_file()))
    }
}

/// Copy the text of this thread's last failed call out: the length, copied
/// only when the buffer holds it all.
///
/// # Safety
/// `buf` holds `cap` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_last_error(buf: *mut u8, cap: usize) -> u64 {
    // SAFETY: by this function's contract.
    host(|h| unsafe { copy_out(h.error.as_bytes(), buf, cap) })
}

/// Park the running fiber on the handler at `depth` with operation `op`.
/// Returns the `RESUME_*` kind it was resumed with, or `NONE` when it cannot
/// park; the entry then exits with status `ABI_VIOLATION`.
///
/// # Safety
/// `ctx` is the context the running entry was given.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_entry_park(
    ctx: *mut FiberContext,
    depth: u64,
    op: u64,
    arg0: u64,
    arg1: u64,
) -> u64 {
    // SAFETY: by the contract above the context and its evidence vector are
    // live, and only the running fiber writes the park request.
    unsafe {
        let header = &*(*ctx).evidence;
        let Ok(op) = u32::try_from(op) else {
            return NONE;
        };
        if depth >= u64::from(header.len) {
            return NONE;
        }
        let identity = (*header.slots.add(depth as usize)).identity;
        (*ctx).park = ParkRequest {
            evidence: identity,
            op,
            flags: 0,
            arg0,
            arg1,
        };
        let signal = vesper_fiber_park(ctx);
        if signal.is_null() || (*signal).evidence != identity {
            return NONE;
        }
        u64::from((*signal).kind)
    }
}

/// The value or errno of the last resume.
///
/// # Safety
/// `ctx` is the context the running entry was given.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_entry_resume_value(ctx: *mut FiberContext) -> u64 {
    // SAFETY: by the contract above.
    unsafe { (*ctx).resume.value }
}

/// Set the result word the exit reports.
///
/// # Safety
/// `ctx` is the context the running entry was given.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_entry_set_result(ctx: *mut FiberContext, result: u64) -> u64 {
    // SAFETY: by the contract above.
    unsafe { (*ctx).result = result };
    OK
}

/// # Safety
/// `ctx` is the context the running entry was given.
unsafe fn entry_frame<'a>(ctx: *mut FiberContext) -> &'a mut [u8] {
    // SAFETY: the context names the fiber's own data frame, which only the
    // fiber touches while it runs.
    unsafe {
        let len = (*ctx).data_len as usize;
        if len == 0 {
            return &mut [];
        }
        std::slice::from_raw_parts_mut((*ctx).data_base as *mut u8, len)
    }
}

/// `vesper_fiber_data_read` from inside the fiber.
///
/// # Safety
/// `ctx` is the context the running entry was given; `buf` holds `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_entry_data_read(
    ctx: *mut FiberContext,
    offset: u64,
    buf: *mut u8,
    len: usize,
) -> u64 {
    // SAFETY: by this function's contract.
    unsafe { read_frame(entry_frame(ctx), offset, buf, len) }
}

/// `vesper_fiber_data_write` from inside the fiber.
///
/// # Safety
/// `ctx` is the context the running entry was given; `bytes` holds `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_entry_data_write(
    ctx: *mut FiberContext,
    offset: u64,
    bytes: *const u8,
    len: usize,
) -> u64 {
    // SAFETY: by this function's contract.
    unsafe { write_frame(entry_frame(ctx), offset, bytes, len) }
}

#[cfg(test)]
mod tests;
