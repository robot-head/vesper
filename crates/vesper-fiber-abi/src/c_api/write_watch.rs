//! C calls over [`TrackedRegion`] and [`PageSnapshot`], for the tracked arena
//! of `@vesper/chrono-tracked`.
//!
//! Regions and snapshots are named by nonzero `u64` handles that belong to
//! the thread that made them. An unknown handle is an error, never
//! dereferenced. A call that can fail returns a status: 0, or the operating
//! system's error number. A refused argument is `EINVAL`.
use crate::write_watch::{Mechanism, PageSnapshot, TrackedRegion, page_size};
use std::{cell::RefCell, collections::BTreeMap, io, rc::Rc};

/// The status of a successful call.
const OK: u64 = 0;
/// `EINVAL`: an unknown handle, a range outside the region or a short buffer.
const INVALID: u64 = 22;
/// `EIO`: a failure the operating system gave no number for.
const FAILED: u64 = 5;

/// `vesper_fiber_region_info` words.
const INFO_BASE: u64 = 0;
const INFO_LEN: u64 = 1;
const INFO_MECHANISM: u64 = 2;
const INFO_FAULTS: u64 = 3;

/// Mechanism codes, the `INFO_MECHANISM` word.
#[cfg(target_os = "linux")]
const MECHANISM_ASYNC_WP: u64 = 1;
const MECHANISM_MPROTECT: u64 = 2;
const MECHANISM_WRITE_WATCH: u64 = 3;

#[derive(Default)]
struct Handles {
    last: u64,
    regions: BTreeMap<u64, TrackedRegion>,
    snapshots: BTreeMap<u64, Rc<PageSnapshot>>,
}

impl Handles {
    fn next(&mut self) -> u64 {
        self.last += 1;
        self.last
    }
}

thread_local! {
    static HANDLES: RefCell<Handles> = RefCell::new(Handles::default());
}

fn status(error: &io::Error) -> u64 {
    match error.raw_os_error() {
        Some(code) if code != 0 => u64::from(code.unsigned_abs()),
        _ if error.kind() == io::ErrorKind::InvalidInput => INVALID,
        _ => FAILED,
    }
}

fn with_region(handle: u64, call: impl FnOnce(&mut TrackedRegion) -> io::Result<()>) -> u64 {
    HANDLES.with_borrow_mut(|h| match h.regions.get_mut(&handle) {
        Some(region) => call(region).map_or_else(|e| status(&e), |()| OK),
        None => INVALID,
    })
}

/// The bytes at `(ptr, len)`; an empty slice may come with any pointer.
///
/// # Safety
/// A nonzero `len` names that many readable bytes.
unsafe fn input<'a>(ptr: *const u8, len: u64) -> &'a [u8] {
    if len == 0 {
        return &[];
    }
    // SAFETY: by the contract above.
    unsafe { std::slice::from_raw_parts(ptr, len as usize) }
}

/// # Safety
/// A nonzero `len` names that many writable values nothing else borrows.
unsafe fn output<'a, T>(ptr: *mut T, len: u64) -> &'a mut [T] {
    if len == 0 {
        return &mut [];
    }
    // SAFETY: by the contract above.
    unsafe { std::slice::from_raw_parts_mut(ptr, len as usize) }
}

#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_page_size() -> u64 {
    page_size() as u64
}

/// Map a tracked region of `len` bytes, unarmed, and store its handle.
///
/// # Safety
/// `handle` is writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_region_new(len: u64, handle: *mut u64) -> u64 {
    match TrackedRegion::new(len as usize) {
        Ok(region) => HANDLES.with_borrow_mut(|h| {
            let id = h.next();
            h.regions.insert(id, region);
            // SAFETY: the caller's contract.
            unsafe { *handle = id };
            OK
        }),
        Err(e) => status(&e),
    }
}

/// Unmap a region. Its snapshots stay readable.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_region_free(handle: u64) -> u64 {
    match HANDLES.with_borrow_mut(|h| h.regions.remove(&handle)) {
        Some(_) => OK,
        None => INVALID,
    }
}

/// One word about a region: its base address, its mapped length, how its
/// writes are tracked or the write faults serviced for it. 0 for an unknown
/// handle or word.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_region_info(handle: u64, word: u64) -> u64 {
    HANDLES.with_borrow(|h| {
        let Some(region) = h.regions.get(&handle) else {
            return 0;
        };
        match word {
            INFO_BASE => region.range().0 as u64,
            INFO_LEN => region.len() as u64,
            INFO_MECHANISM => match region.mechanism() {
                #[cfg(target_os = "linux")]
                Mechanism::AsyncWriteProtect => MECHANISM_ASYNC_WP,
                Mechanism::MprotectFaults => MECHANISM_MPROTECT,
                Mechanism::WindowsWriteWatch => MECHANISM_WRITE_WATCH,
            },
            INFO_FAULTS => region.serviced_faults(),
            _ => 0,
        }
    })
}

/// Start an epoch, forgetting every recorded write.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_region_arm(handle: u64) -> u64 {
    with_region(handle, TrackedRegion::arm)
}

/// Store the pages written this epoch, ascending, in `pages[..*count]` and
/// start the next epoch. `capacity` must cover every page of the region, so
/// that a short buffer is refused before the epoch ends.
///
/// # Safety
/// `pages` names `capacity` writable words and `count` is writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_region_take_dirty(
    handle: u64,
    pages: *mut u64,
    capacity: u64,
    count: *mut u64,
) -> u64 {
    with_region(handle, |region| {
        if capacity < region.pages() as u64 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let dirty = region.take_dirty()?;
        // SAFETY: the caller's contract; `dirty` names pages of the region.
        unsafe {
            for (slot, page) in output(pages, capacity).iter_mut().zip(&dirty) {
                *slot = *page as u64;
            }
            *count = dirty.len() as u64;
        }
        Ok(())
    })
}

/// Copy `len` bytes at `offset` out of the region.
///
/// # Safety
/// `out` names `len` writable bytes outside the region.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_region_read(
    handle: u64,
    offset: u64,
    out: *mut u8,
    len: u64,
) -> u64 {
    // SAFETY: the caller's contract.
    with_region(handle, |r| {
        r.read(offset as usize, unsafe { output(out, len) })
    })
}

/// Copy `len` bytes into the region at `offset`; tracked like any store.
///
/// # Safety
/// `bytes` names `len` readable bytes outside the region.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_region_write(
    handle: u64,
    offset: u64,
    bytes: *const u8,
    len: u64,
) -> u64 {
    // SAFETY: the caller's contract.
    with_region(handle, |r| {
        r.write(offset as usize, unsafe { input(bytes, len) })
    })
}

/// Capture whole pages and store the snapshot's handle.
///
/// # Safety
/// `snapshot` is writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_region_snapshot(
    handle: u64,
    offset: u64,
    len: u64,
    snapshot: *mut u64,
) -> u64 {
    HANDLES.with_borrow_mut(|h| {
        let Some(region) = h.regions.get(&handle) else {
            return INVALID;
        };
        match region.snapshot_pages(offset as usize, len as usize) {
            Ok(pages) => {
                let id = h.next();
                h.snapshots.insert(id, Rc::new(pages));
                // SAFETY: the caller's contract.
                unsafe { *snapshot = id };
                OK
            }
            Err(e) => status(&e),
        }
    })
}

/// A second handle on the same captured pages, released on its own.
///
/// # Safety
/// `shared` is writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_snapshot_share(snapshot: u64, shared: *mut u64) -> u64 {
    HANDLES.with_borrow_mut(|h| {
        let Some(pages) = h.snapshots.get(&snapshot).cloned() else {
            return INVALID;
        };
        let id = h.next();
        h.snapshots.insert(id, pages);
        // SAFETY: the caller's contract.
        unsafe { *shared = id };
        OK
    })
}

/// Whether two handles name the same captured pages.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_snapshot_same(left: u64, right: u64) -> u64 {
    HANDLES.with_borrow(
        |h| match (h.snapshots.get(&left), h.snapshots.get(&right)) {
            (Some(a), Some(b)) => u64::from(Rc::ptr_eq(a, b)),
            _ => 0,
        },
    )
}

/// Copy `len` captured bytes at `offset` out of a snapshot.
///
/// # Safety
/// `out` names `len` writable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vesper_fiber_snapshot_read(
    snapshot: u64,
    offset: u64,
    out: *mut u8,
    len: u64,
) -> u64 {
    HANDLES.with_borrow(|h| {
        let bytes = h.snapshots.get(&snapshot).and_then(|s| {
            let start = offset as usize;
            s.bytes().get(start..start.checked_add(len as usize)?)
        });
        let Some(bytes) = bytes else {
            return INVALID;
        };
        // SAFETY: the caller's contract.
        unsafe { output(out, len) }.copy_from_slice(bytes);
        OK
    })
}

/// Release one snapshot handle.
#[unsafe(no_mangle)]
pub extern "C" fn vesper_fiber_snapshot_free(snapshot: u64) -> u64 {
    match HANDLES.with_borrow_mut(|h| h.snapshots.remove(&snapshot)) {
        Some(_) => OK,
        None => INVALID,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn handles_track_writes_and_refuse_unknown_and_short() {
        let page = vesper_fiber_page_size();
        let mut region = 0;
        // SAFETY: every pointer names a live local of the stated length.
        unsafe {
            assert_eq!(vesper_fiber_region_new(3 * page, &mut region), OK);
            assert_eq!(vesper_fiber_region_arm(region), OK);
            assert_eq!(vesper_fiber_region_write(region, page, [7].as_ptr(), 1), OK);
            let (mut pages, mut count) = ([0; 3], 0);
            assert_eq!(
                vesper_fiber_region_take_dirty(region, pages.as_mut_ptr(), 2, &mut count),
                INVALID
            );
            assert_eq!(
                vesper_fiber_region_take_dirty(region, pages.as_mut_ptr(), 3, &mut count),
                OK
            );
            assert_eq!((count, pages[0]), (1, 1));
            let (mut snapshot, mut shared) = (0, 0);
            assert_eq!(
                vesper_fiber_region_snapshot(region, page, page, &mut snapshot),
                OK
            );
            assert_eq!(vesper_fiber_snapshot_share(snapshot, &mut shared), OK);
            assert_eq!(vesper_fiber_snapshot_same(snapshot, shared), 1);
            assert_eq!(vesper_fiber_region_free(region), OK);
            assert_eq!(vesper_fiber_region_free(region), INVALID);
            assert_eq!(vesper_fiber_snapshot_free(snapshot), OK);
            let mut byte = 0;
            assert_eq!(vesper_fiber_snapshot_read(shared, 0, &mut byte, 1), OK);
            assert_eq!(byte, 7);
            assert_eq!(
                vesper_fiber_snapshot_read(shared, page, &mut byte, 1),
                INVALID
            );
            assert_eq!(vesper_fiber_snapshot_free(shared), OK);
        }
    }
}
