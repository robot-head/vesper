//! Measure backing lifetime, and inject failures or callbacks at the
//! actual allocation boundary instead of approximating allocator usage.

use std::{
    alloc::Layout,
    cell::{Cell, RefCell},
    collections::BTreeMap,
    ptr::NonNull,
    rc::Rc,
};
use vesper_alloc::{ChunkBacking, SystemBacking};

#[derive(Default)]
pub(super) struct Ledger {
    pub attempts: Cell<usize>,
    pub live: RefCell<BTreeMap<usize, Layout>>,
    pub allocations: Cell<usize>,
    pub releases: Cell<usize>,
    pub live_bytes: Cell<usize>,
    pub fail_after: Cell<Option<usize>>,
    pub callback: RefCell<Option<Box<dyn FnOnce()>>>,
}

#[derive(Clone, Default)]
pub(super) struct Counting(pub Rc<Ledger>);

// SAFETY: the successful allocation and release paths forward exactly
// the caller's layout and the pointer supplied by SystemBacking.
unsafe impl ChunkBacking for Counting {
    fn allocate(&mut self, layout: Layout) -> Option<NonNull<u8>> {
        let log = &self.0;
        log.attempts.set(log.attempts.get() + 1);
        if log
            .fail_after
            .get()
            .is_some_and(|n| log.allocations.get() >= n)
        {
            return None;
        }
        let callback = log.callback.borrow_mut().take();
        if let Some(callback) = callback {
            callback();
        }
        let ptr = SystemBacking.allocate(layout)?;
        if log
            .live
            .borrow_mut()
            .insert(ptr.addr().get(), layout)
            .is_some()
        {
            panic!("backing returned an outstanding pointer");
        }
        log.allocations.set(log.allocations.get() + 1);
        log.live_bytes.set(log.live_bytes.get() + layout.size());
        Some(ptr)
    }
    unsafe fn deallocate(&mut self, ptr: NonNull<u8>, layout: Layout) {
        let log = &self.0;
        if log.live.borrow_mut().remove(&ptr.addr().get()) != Some(layout) {
            panic!("cannot forward an unknown allocation or mismatched layout");
        }
        log.releases.set(log.releases.get() + 1);
        log.live_bytes.set(log.live_bytes.get() - layout.size());
        // SAFETY: the caller returns the originating allocation and layout.
        unsafe { SystemBacking.deallocate(ptr, layout) };
    }
}
