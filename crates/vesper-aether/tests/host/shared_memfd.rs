//! Zero-copy cross-VM snapshot pages: `UFFDIO_CONTINUE` over a sealed shared
//! memfd, hot-set prefetch, and fork clones that remap the snapshot
//! `MAP_PRIVATE` (§37.1.2, §37.1.3). Linux only; each test probes first and
//! passes with a printed reason where userfaultfd is refused (set
//! `VESPER_REQUIRE_UFFD=1` to make that a failure).
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

mod observe;
use observe::Trace;
use std::sync::Arc;
use vesper_aether::entropy::CloneEntropy;
use vesper_aether::fork::*;
use vesper_aether::host::*;
use vesper_aether::hotset::HotSet;
use vesper_aether::mapped_fork::*;
use vesper_aether::page_source::{PageFill, PageSource};
use vesper_aether::{Error, PAGE_BYTES};

fn unavailable(reason: impl std::fmt::Debug) {
    let mut obs = observe::start();
    obs.words(&[std::env::var_os("VESPER_REQUIRE_UFFD").is_some() as u64]);
    obs.bytes(format!("{reason:?}").as_bytes());
    obs.verdict("userfaultfd_unavailable");
}

fn order(obs: &mut Trace, pages: &[usize]) {
    obs.words(&[pages.len() as u64]);
    for page in pages {
        obs.words(&[*page as u64]);
    }
}

fn available(test: &str) -> bool {
    let probe = probe_userfaultfd();
    match &probe.route {
        Ok(route) => {
            eprintln!("{test}: userfaultfd available via {route:?}");
            true
        }
        Err(reason) => {
            unavailable(reason);
            eprintln!("{test}: userfaultfd UNAVAILABLE, kernel path not exercised: {probe:?}");
            false
        }
    }
}

/// Minor-fault support is a separate kernel feature (5.14+, shmem).
fn minor_available(test: &str, memfd: &Arc<SealedMemfd>) -> Option<MinorRegion> {
    match MinorRegion::map_private(memfd) {
        Ok(r) => Some(r),
        Err(UffdError::Unavailable(u)) => {
            unavailable(&u);
            eprintln!("{test}: UFFD minor faults UNAVAILABLE: {u:?}");
            None
        }
        Err(e) => panic!("{test}: {e:?}"),
    }
}

fn patterned(seed: u8) -> Box<[u8; PAGE_BYTES]> {
    let mut b = Box::new([0u8; PAGE_BYTES]);
    for (i, v) in b.iter_mut().enumerate() {
        *v = seed.wrapping_add((i % 251) as u8);
    }
    b
}

struct Pages(Vec<Option<Box<[u8; PAGE_BYTES]>>>);
impl PageSource for Pages {
    fn page_count(&self) -> usize {
        self.0.len()
    }
    fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
        match self.0.get(index) {
            Some(Some(p)) => Ok(PageFill::Borrowed(p)),
            Some(None) => Ok(PageFill::Zero),
            None => Err(Error::UnknownFault),
        }
    }
}

fn source(n: usize) -> Pages {
    Pages(
        (0..n)
            .map(|i| (i % 5 != 4).then(|| patterned(i as u8)))
            .collect(),
    )
}

#[test]
fn sealed_memfd_refuses_writes_growth_and_shared_writable_maps() {
    if !available("sealed_memfd") {
        return;
    }
    let src = source(6);
    let m = SealedMemfd::from_source(&src).unwrap();
    let mut obs = observe::start();
    obs.words(&[
        m.seals().unwrap() as u64,
        m.try_write().unwrap() as u64,
        m.try_map_shared_writable().unwrap() as u64,
    ]);
    for i in 0..6 {
        let want = src
            .fill(i)
            .unwrap()
            .bytes()
            .map_or([0u8; PAGE_BYTES], |b| *b);
        obs.bytes(m.read_page(i).unwrap().as_ref());
        obs.bytes(&want);
    }
    obs.bytes(format!("{:?}", m.read_page(6).unwrap_err()).as_bytes());
    obs.bytes(format!("{:?}", SealedMemfd::build(0, |_, _| Ok(false)).unwrap_err()).as_bytes());
    let bad = SealedMemfd::build(2, |i, _| {
        if i == 1 {
            Err(Error::CorruptObject)
        } else {
            Ok(false)
        }
    })
    .unwrap_err();
    obs.bytes(format!("{bad:?}").as_bytes());
    obs.verdict("sealed_memfd_refuses_writes_growth_and_shared_writable_maps");
}

#[test]
fn continue_maps_one_shared_page_into_many_private_clones() {
    if !available("continue_shared") {
        return;
    }
    let src = source(8);
    let memfd = Arc::new(SealedMemfd::from_source(&src).unwrap());
    let Some(a) = minor_available("continue_shared", &memfd) else {
        return;
    };
    let b = MinorRegion::map_private(&memfd).unwrap();
    let (pages_a, sa) = a
        .serve(64, |t| {
            (0..8).map(|i| t.read_page(i).unwrap()).collect::<Vec<_>>()
        })
        .unwrap();
    let (pages_b, sb) = b
        .serve(64, |t| {
            (0..8).map(|i| t.read_page(i).unwrap()).collect::<Vec<_>>()
        })
        .unwrap();
    let mut obs = observe::start();
    for i in 0..8 {
        let want = src
            .fill(i)
            .unwrap()
            .bytes()
            .map_or([0u8; PAGE_BYTES], |p| *p);
        obs.bytes(&want);
        obs.bytes(pages_a[i].as_ref());
        obs.bytes(pages_b[i].as_ref());
    }
    // Every first touch was a minor fault resolved in place, none copied.
    obs.words(&[
        sa.faults,
        sa.continued,
        sa.copied,
        sa.zeroed,
        sb.faults,
        sb.continued,
    ]);
    // Same physical page behind both clones (visible to privileged readers).
    let frames: Vec<_> = (0..8)
        .map(|i| (a.frame_number(i), b.frame_number(i)))
        .collect();
    match frames[0] {
        (Some(_), Some(_)) => {
            obs.words(&[1]);
            for (fa, fb) in &frames {
                obs.bytes(format!("{fa:?}").as_bytes());
                obs.bytes(format!("{fb:?}").as_bytes());
            }
            eprintln!("continue_shared: pagemap confirms shared frames: {frames:?}");
        }
        _ => {
            obs.words(&[0]);
            eprintln!(
                "continue_shared: pagemap frame numbers hidden; zero-copy not observed directly"
            );
        }
    }
    // A write in clone A is private: B and the memfd keep the snapshot page.
    let before = a.frame_number(3);
    let (v, s) = a
        .serve(4, |t| {
            obs.words(&[t.write_u8(3 * PAGE_BYTES + 7, 0xEE) as u64]);
            t.read_u8(3 * PAGE_BYTES + 7).unwrap()
        })
        .unwrap();
    let (vb, _) = b
        .serve(4, |t| t.read_u8(3 * PAGE_BYTES + 7).unwrap())
        .unwrap();
    obs.words(&[
        v as u64,
        s.faults,
        vb as u64,
        memfd.read_page(3).unwrap()[7] as u64,
    ]);
    if let (Some(x), Some(y)) = (before, a.frame_number(3)) {
        obs.words(&[1, x, y, b.frame_number(3).unwrap()]);
    } else {
        obs.words(&[0]);
    }
    obs.verdict("continue_maps_one_shared_page_into_many_private_clones");
}

#[test]
fn first_write_to_an_unmapped_page_is_a_minor_fault_then_cow() {
    if !available("write_minor") {
        return;
    }
    let memfd = Arc::new(SealedMemfd::from_source(&source(2)).unwrap());
    let Some(a) = minor_available("write_minor", &memfd) else {
        return;
    };
    let (v, s) = a
        .serve(4, |t| {
            t.write_u8(5, 9);
            t.read_u8(5).unwrap()
        })
        .unwrap();
    let mut obs = observe::start();
    obs.words(&[
        v as u64,
        s.faults,
        s.continued,
        memfd.read_page(0).unwrap()[5] as u64,
    ]);
    // Budget overruns fail the session, never hang.
    let b = MinorRegion::map_private(&memfd).unwrap();
    let error = b
        .serve(1, |t| (t.read_u8(0), t.read_u8(PAGE_BYTES)))
        .unwrap_err();
    obs.bytes(format!("{error:?}").as_bytes());
    obs.verdict("first_write_to_an_unmapped_page_is_a_minor_fault_then_cow");
}

#[test]
fn minor_recording_preserves_the_budget_across_full_batches() {
    const TEST: &str = "minor_recording_budget";
    // Cross two pages of worker records and several synchronous batches.
    const PAGES: usize = 1280;
    if !available(TEST) {
        return;
    }
    let memfd = Arc::new(SealedMemfd::from_source(&source(PAGES + 1)).unwrap());
    let Some(region) = minor_available(TEST, &memfd) else {
        return;
    };
    let touch = |t: &Toucher<'_>| {
        for index in (0..PAGES).rev() {
            t.read_u8(index * PAGE_BYTES).unwrap();
        }
    };
    let ((), stats, order) = region.serve_recording(PAGES as u64, touch).unwrap();
    let mut obs = observe::start();
    obs.words(&[stats.faults, stats.continued]);
    self::order(&mut obs, &order);
    let overflow = MinorRegion::map_private(&memfd).unwrap();
    let error = overflow
        .serve(PAGES as u64, |t| {
            touch(t);
            t.read_u8(PAGES * PAGE_BYTES)
        })
        .unwrap_err();
    obs.bytes(format!("{error:?}").as_bytes());
    obs.bytes(format!("{:?}", overflow.serve(1, |_| ()).unwrap_err()).as_bytes());
    obs.verdict("minor_recording_preserves_the_budget_across_full_batches");
}

#[test]
fn panicking_minor_toucher_joins_the_reader_before_reuse() {
    const TEST: &str = "minor_panic";
    if !available(TEST) {
        return;
    }
    let memfd = Arc::new(SealedMemfd::from_source(&source(2)).unwrap());
    let Some(region) = minor_available(TEST, &memfd) else {
        return;
    };
    let first = std::sync::OnceLock::new();
    let panic = std::panic::catch_unwind(|| {
        let _ = region.serve(1, |t| {
            first.set(t.read_u8(0).unwrap()).unwrap();
            panic!("stop after first MINOR fault");
        });
    });
    let mut obs = observe::start();
    obs.words(&[*first.get().unwrap() as u64]);
    obs.bytes(
        panic
            .unwrap_err()
            .downcast_ref::<&str>()
            .unwrap()
            .as_bytes(),
    );
    let (byte, stats, order) = region
        .serve_recording(1, |t| t.read_u8(PAGE_BYTES))
        .unwrap();
    obs.words(&[byte.unwrap() as u64, stats.continued]);
    self::order(&mut obs, &order);
    obs.verdict("panicking_minor_toucher_joins_the_reader_before_reuse");
}

#[test]
fn hot_set_prefetch_removes_first_touch_faults() {
    if !available("hot_set_prefetch") {
        return;
    }
    let n = 1200; // > two 2 MiB batches
    let src = source(n);
    let memfd = Arc::new(SealedMemfd::from_source(&src).unwrap());
    let Some(cold) = minor_available("hot_set_prefetch", &memfd) else {
        return;
    };
    // Session 1: the guest touches a working set; record the fault order.
    let working: Vec<usize> = (0..600).chain(900..1000).chain([1199, 3]).collect();
    let (_, s1, order) = cold
        .serve_recording(4096, |t| {
            for &p in &working {
                t.read_u8(p * PAGE_BYTES + 1);
            }
        })
        .unwrap();
    let mut obs = observe::start();
    obs.words(&[s1.faults, s1.continued, s1.raced]);
    self::order(&mut obs, &order);
    let hot = HotSet::from_fault_order(n, &order, 4096).unwrap();
    let runs = hot.runs(512).unwrap();
    obs.words(&[hot.len() as u64, runs.len() as u64]);
    // Session 2 (next clone): prefetch, then the same touches fault nowhere.
    let warm = MinorRegion::map_private(&memfd).unwrap();
    let p = warm.prefetch(&hot).unwrap();
    obs.words(&[p.prefetched, p.continued, p.faults]);
    let (_, s2) = warm
        .serve(4096, |t| {
            for &q in &working {
                obs.words(&[t.read_u8(q * PAGE_BYTES + 1).unwrap() as u64]);
            }
            // One cold page still faults.
            t.read_u8(700 * PAGE_BYTES);
        })
        .unwrap();
    obs.words(&[s2.faults]);
    // Prefetching again races on every page and stays correct.
    let again = warm.prefetch(&hot).unwrap();
    obs.words(&[again.raced, again.prefetched]);
    // The hot set survives its on-disk form.
    let decoded = HotSet::decode(&hot.encode(), n).unwrap();
    obs.bytes(format!("{decoded:?}").as_bytes());
    obs.bytes(format!("{hot:?}").as_bytes());
    obs.verdict("hot_set_prefetch_removes_first_touch_faults");
    eprintln!("hot_set_prefetch: cold session {s1:?}; warm prefetch {p:?}; warm session {s2:?}");
}

#[test]
fn mixed_prefetch_retries_preserve_existing_pages_and_fill_gaps() {
    if !available("mixed_prefetch") {
        return;
    }
    const PAGES: usize = 16;
    let src = source(PAGES);
    let copy = LazyRegion::new(PAGES).unwrap();
    let memfd = Arc::new(SealedMemfd::from_source(&src).unwrap());
    let Some(minor) = minor_available("mixed_prefetch", &memfd) else {
        return;
    };
    // Start with a present page so that the bulk operation encounters
    // EEXIST before it can populate any portion of the requested range.
    let first = HotSet::new(PAGES, &[0, 3, 6]).unwrap();
    let all = HotSet::new(PAGES, &(0..PAGES).collect::<Vec<_>>()).unwrap();
    let mut obs = observe::start();
    for hot in [&first, &all, &all] {
        let c = copy.prefetch(&src, hot).unwrap();
        let m = minor.prefetch(hot).unwrap();
        obs.words(&[
            c.prefetched,
            c.copied,
            c.raced,
            m.prefetched,
            m.continued,
            m.raced,
        ]);
    }
    let mut verify = |t: &Toucher<'_>| {
        for i in 0..PAGES {
            let expected = src.fill(i).unwrap();
            obs.bytes(t.read_page(i).unwrap().as_ref());
            obs.bytes(expected.bytes().unwrap_or(&[0; PAGE_BYTES]));
        }
    };
    let first = copy.serve(&src, 0, &mut verify).unwrap().1;
    let second = minor.serve(0, verify).unwrap().1;
    obs.words(&[first.faults, second.faults]);
    obs.verdict("mixed_prefetch_retries_preserve_existing_pages_and_fill_gaps");
}

#[test]
fn prefetch_source_failure_leaves_the_partial_batch_cold() {
    if !available("prefetch_source_failure") {
        return;
    }
    let source = source(3);
    let region = LazyRegion::new(source.page_count()).unwrap();
    let hot = HotSet::new(source.page_count(), &[0, 1, 2]).unwrap();
    struct FailSecond<'a>(&'a Pages);
    impl PageSource for FailSecond<'_> {
        fn page_count(&self) -> usize {
            self.0.page_count()
        }
        fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
            if index == 1 {
                Err(Error::CorruptObject)
            } else {
                self.0.fill(index)
            }
        }
    }
    let mut obs = observe::start();
    let error = region.prefetch(&FailSecond(&source), &hot).unwrap_err();
    obs.bytes(format!("{error:?}").as_bytes());
    // A retry must have three fresh copies and no race with a partial flush.
    let stats = region.prefetch(&source, &hot).unwrap();
    obs.words(&[stats.copied, stats.raced]);
    let (_, stats) = region
        .serve(&source, 0, |t| {
            for index in 0..source.page_count() {
                obs.bytes(t.read_page(index).unwrap().as_ref());
                obs.bytes(source.fill(index).unwrap().bytes().unwrap());
            }
        })
        .unwrap();
    obs.words(&[stats.faults]);
    obs.verdict("prefetch_source_failure_leaves_the_partial_batch_cold");
}

#[test]
fn copy_path_prefetch_for_private_lazy_regions() {
    if !available("copy_prefetch") {
        return;
    }
    let n = 700;
    let src = source(n);
    let region = LazyRegion::new(n).unwrap();
    let hot = HotSet::new(n, &(0..520).collect::<Vec<_>>()).unwrap();
    let p = region.prefetch(&src, &hot).unwrap();
    let mut obs = observe::start();
    obs.words(&[p.prefetched, p.copied]);
    let ((), s) = region
        .serve(&src, 1024, |t| {
            for i in 0..n {
                obs.bytes(t.read_page(i).unwrap().as_ref());
                obs.bytes(src.fill(i).unwrap().bytes().unwrap_or(&[0; PAGE_BYTES]));
            }
        })
        .unwrap();
    obs.words(&[s.faults]);
    obs.verdict("copy_path_prefetch_for_private_lazy_regions");
}

fn image(auth: &mut ForkAuthority, root: &RootKey) -> SnapshotImage {
    let sealer = auth.boot_sealer(root).unwrap();
    quiesce_and_snapshot(
        sealer,
        QuiescedMemory {
            pages: vec![
                Some(patterned(1)),
                None,
                Some(patterned(3)),
                Some(patterned(4)),
            ],
            genid: VmGenIdLocation {
                page: 2,
                offset: 64,
            },
            host_tsc_khz: 2_000_000,
            virtio_mmio_count: 3,
        },
    )
    .unwrap()
}

#[test]
fn mapped_fork_clones_share_the_snapshot_and_reseed_privately() {
    if !available("mapped_fork") {
        return;
    }
    let root = RootKey::new([0x33; 32]);
    let mut auth = ForkAuthority::new(0xfeed);
    let img = image(&mut auth, &root);
    let sealed = SealedSnapshot::seal(&img).unwrap();
    let (mut a, ta) = match sealed.fork_mapped(&mut auth) {
        Ok(v) => v,
        Err(MappedForkError::Uffd(UffdError::Unavailable(u))) => {
            unavailable(&u);
            eprintln!("mapped_fork: minor faults UNAVAILABLE: {u:?}");
            return;
        }
        Err(e) => panic!("{e:?}"),
    };
    let (mut b, tb) = sealed.fork_mapped(&mut auth).unwrap();
    // No guest touch before reseeding.
    let mut obs = observe::start();
    obs.bytes(format!("{:?}", a.serve(8, |t| t.read_u8(0)).unwrap_err()).as_bytes());
    // A ticket for the other clone is handed back unconsumed.
    let (err, tb) = *tb
        .reseed_mapped(&root, &mut a, CloneEntropy::gather().unwrap())
        .unwrap_err();
    obs.bytes(format!("{err:?}").as_bytes());
    let ea = CloneEntropy::gather().unwrap();
    let sources = ea.sources();
    eprintln!("mapped_fork: clone entropy sources {sources:?}");
    obs.words(&[sources.os as u64, sources.hardware.is_some() as u64]);
    let ra = ta.reseed_mapped(&root, &mut a, ea).unwrap();
    let rb = tb
        .reseed_mapped(&root, &mut b, CloneEntropy::gather().unwrap())
        .unwrap();
    obs.bytes(&ra.fresh_sealer.key_id());
    obs.bytes(&rb.fresh_sealer.key_id());
    obs.words(&[ra.fork_epoch_id, rb.fork_epoch_id]);
    for (clone, r) in [(&a, &ra), (&b, &rb)] {
        let (wire, s) = clone.serve(8, |t| read_genid(t, clone).unwrap()).unwrap();
        obs.words(&[
            r.fork_epoch_id,
            wire.vm_gen_lo,
            wire.vm_gen_hi,
            wire.host_tsc_khz as u64,
            wire.virtio_mmio_count as u64,
            s.faults,
        ]);
        let (p0, _) = clone.serve(8, |t| t.read_page(0).unwrap()).unwrap();
        obs.bytes(p0.as_ref());
    }
    // The sealed snapshot still has the parent's (unwritten) generation page.
    obs.bytes(sealed.memfd().read_page(2).unwrap().as_ref());
    // Untouched-by-write pages share frames; the generation page does not.
    if let (Some(x), Some(y)) = (a.frame_number(0), b.frame_number(0)) {
        obs.words(&[1, x, y]);
        obs.bytes(format!("{:?}", a.frame_number(2)).as_bytes());
        obs.bytes(format!("{:?}", b.frame_number(2)).as_bytes());
    } else {
        obs.words(&[0]);
    }
    ra.fresh_sealer.retire();
    rb.fresh_sealer.retire();
    obs.verdict("mapped_fork_clones_share_the_snapshot_and_reseed_privately");
}

#[test]
fn clone_entropy_mixes_hardware_and_os_sources() {
    let e = CloneEntropy::gather().unwrap();
    let s = e.sources();
    eprintln!("clone entropy: {s:?}");
    let mut obs = observe::start();
    obs.words(&[
        s.os as u64,
        std::env::var_os("VESPER_REQUIRE_HW_RNG").is_some() as u64,
        s.hardware.is_some() as u64,
        s.supplied as u64,
        CloneEntropy::supplied([1; 32]).sources().supplied as u64,
    ]);
    obs.verdict("clone_entropy_mixes_hardware_and_os_sources");
}

#[test]
fn aligned_frozen_snapshot_seals_every_present_and_zero_page() {
    let root = RootKey::new([0x33; 32]);
    let mut auth = ForkAuthority::new(0xfeed);
    let sealer = auth.boot_sealer(&root).unwrap();
    let pages = (0..PAGES_PER_HUGE_PAGE)
        .map(|i| (i % 3 != 1).then(|| patterned(i as u8)))
        .collect();
    let img = quiesce_and_snapshot(
        sealer,
        QuiescedMemory {
            pages,
            genid: VmGenIdLocation {
                page: PAGES_PER_HUGE_PAGE - 1,
                offset: PAGE_BYTES - VMGENID_WIRE_BYTES,
            },
            host_tsc_khz: 2_000_000,
            virtio_mmio_count: 3,
        },
    )
    .unwrap();
    let ordinary = SealedSnapshot::seal(&img).unwrap();
    let preferred = SealedSnapshot::seal_preferring_huge(&img).unwrap();
    let mut obs = observe::start();
    obs.words(&[
        ordinary.memfd().is_huge() as u64,
        preferred.memfd().is_huge() as u64,
        std::env::var_os("VESPER_REQUIRE_HUGEPAGES").is_some() as u64,
    ]);
    if !preferred.memfd().is_huge() {
        eprintln!("aligned frozen image used the 4 KiB fallback");
    }
    obs.words(&[
        ordinary.memfd().seals().unwrap() as u64,
        preferred.memfd().seals().unwrap() as u64,
        img.page_count() as u64,
    ]);
    let zero = [0; PAGE_BYTES];
    for sealed in [&ordinary, &preferred] {
        obs.words(&[
            sealed.page_count() as u64,
            sealed.memfd().try_write().is_some() as u64,
        ]);
        for i in 0..img.page_count() {
            let expected = img.page_bytes(i).unwrap().unwrap_or(&zero);
            obs.bytes(sealed.memfd().read_page(i).unwrap().as_ref());
            obs.bytes(expected);
        }
    }
    obs.verdict("aligned_frozen_snapshot_seals_every_present_and_zero_page");
}

#[test]
fn seal_preferring_huge_falls_back_for_images_below_two_mib() {
    if !available("prefer_huge_seal") {
        return;
    }
    let root = RootKey::new([0x44; 32]);
    let mut auth = ForkAuthority::new(0xbeef);
    let img = image(&mut auth, &root);
    let sealed = SealedSnapshot::seal_preferring_huge(&img).unwrap();
    let mut obs = observe::start();
    obs.words(&[sealed.memfd().is_huge() as u64]);
    obs.bytes(sealed.memfd().read_page(0).unwrap().as_ref());
    obs.verdict("seal_preferring_huge_falls_back_for_images_below_two_mib");
}

#[test]
fn recorded_bundle_prefetches_a_relocated_snapshot() {
    use std::collections::BTreeMap;
    use vesper_aether::hotset_store::{load_hot_sets, persist_hot_sets};
    use vesper_aether::{
        CasPage, Limits, MemorySlot, PAGE_SIZE_4K, PageMapping, Permission, SlotSnapshot,
        SnapshotMap,
    };
    use vesper_loom_cas::{Domain, Store};

    const TEST: &str = "recorded_bundle";
    if !available(TEST) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let store = Store::open(dir.path()).unwrap();
    let data = patterned(7);
    let blob = store.put_blob(Domain::Artifact, data.as_ref()).unwrap();
    let page = PageMapping::PrivateCow(CasPage {
        object: blob.id,
        object_len: blob.size,
        offset: 0,
    });
    let mut slots = [SlotSnapshot {
        slot: MemorySlot {
            vm_id: 1,
            slot_id: 3,
            guest_start: 0,
            host_virtual_start: 0x7000_0000,
            byte_len: 4 * PAGE_SIZE_4K,
            permission: Permission::Private,
        },
        pages: vec![page, PageMapping::Zero, page, PageMapping::Zero],
    }];
    let id = slots[0].slot.slot_id;
    let mut obs = observe::start();
    let bundle = {
        let map = SnapshotMap::validate(&slots, Limits::default()).unwrap();
        let src = map.slot_source(&store, slots[0].slot.vm_id, id).unwrap();
        let cold = LazyRegion::new(src.page_count()).unwrap();
        let (_, stats, order) = cold
            .serve_recording(&src, 2, |t| {
                obs.words(&[
                    t.read_u8(2 * PAGE_BYTES).unwrap() as u64,
                    t.read_u8(PAGE_BYTES).unwrap() as u64,
                    t.write_u8(2 * PAGE_BYTES, 0xff) as u64,
                ]);
            })
            .unwrap();
        obs.words(&[stats.faults, stats.copied, stats.zeroed]);
        self::order(&mut obs, &order);
        let hot = HotSet::from_fault_order(src.page_count(), &order, order.len()).unwrap();
        persist_hot_sets(&store, &slots, &BTreeMap::from([(id, hot)]))
            .unwrap()
            .bundle
    };
    drop(store);

    // Reopen the store with a fresh VM and HVA. The private write above
    // must not appear in the snapshot, including on a prefetched page.
    slots[0].slot.vm_id = 2;
    slots[0].slot.host_virtual_start = 0x9000_0000;
    let store = Store::open(dir.path()).unwrap();
    let sets = load_hot_sets(&store, &bundle, &slots).unwrap();
    let hot = &sets[&id];
    self::order(&mut obs, hot.pages());
    let map = SnapshotMap::validate(&slots, Limits::default()).unwrap();
    let src = map.slot_source(&store, slots[0].slot.vm_id, id).unwrap();
    let check = |obs: &mut Trace, t: &Toucher<'_>| {
        for i in [2, 1, 3, 0] {
            let expected = if i % 2 == 0 {
                data.as_ref()
            } else {
                &[0; PAGE_BYTES]
            };
            obs.bytes(t.read_page(i).unwrap().as_ref());
            obs.bytes(expected);
        }
    };
    let copy = LazyRegion::new(src.page_count()).unwrap();
    let pre = copy.prefetch(&src, hot).unwrap();
    obs.words(&[pre.copied, pre.prefetched]);
    let (_, stats, order) = copy
        .serve_recording(&src, 2, |t| check(&mut obs, t))
        .unwrap();
    self::order(&mut obs, &order);
    obs.words(&[stats.faults, stats.copied, stats.zeroed]);
    obs.verdict("recorded_bundle_prefetches_a_relocated_snapshot");

    let memfd = Arc::new(SealedMemfd::from_source(&src).unwrap());
    let Some(minor) = minor_available(TEST, &memfd) else {
        return;
    };
    let pre = minor.prefetch(hot).unwrap();
    let mut obs = observe::start();
    obs.words(&[pre.continued, pre.prefetched]);
    let (_, stats, order) = minor.serve_recording(2, |t| check(&mut obs, t)).unwrap();
    self::order(&mut obs, &order);
    obs.words(&[stats.faults, stats.continued]);
    obs.verdict("recorded_bundle_minor");
}
