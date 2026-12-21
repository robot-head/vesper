//! Real userfaultfd lazy restore (§37.5) where the host permits it.
//!
//! Each test probes first. Where userfaultfd is refused (non-Linux, sysctl
//! `vm.unprivileged_userfaultfd=0` without `CAP_SYS_PTRACE`, seccomp) the test
//! prints the typed reason and passes without claiming the kernel path ran.
//! Set `VESPER_REQUIRE_UFFD=1` to turn that skip into a failure.
mod observe;
use observe::Trace;
use vesper_aether::entropy::CloneEntropy;
use vesper_aether::fork::*;
use vesper_aether::host::*;
use vesper_aether::page_source::{PageFill, PageSource};
use vesper_aether::*;
use vesper_loom_cas::{Domain, Store};

fn counters(t: &mut Trace, stats: &UffdStats) {
    t.words(&[
        stats.faults,
        stats.copied,
        stats.zeroed,
        stats.raced,
        stats.continued,
        stats.prefetched,
    ]);
}

fn indices(t: &mut Trace, pages: &[usize]) {
    t.words(&[pages.len() as u64]);
    for page in pages {
        t.words(&[*page as u64]);
    }
}

fn available(test: &str) -> bool {
    let probe = probe_userfaultfd();
    match &probe.route {
        Ok(route) => {
            eprintln!("{test}: userfaultfd available via {route:?} ({probe:?})");
            true
        }
        Err(reason) => {
            let mut obs = observe::start();
            obs.words(&[std::env::var_os("VESPER_REQUIRE_UFFD").is_some() as u64]);
            obs.bytes(format!("{reason:?}").as_bytes());
            obs.verdict("userfaultfd_unavailable");
            eprintln!("{test}: userfaultfd UNAVAILABLE, kernel path not exercised: {probe:?}");
            false
        }
    }
}

fn patterned(seed: u8) -> Box<[u8; PAGE_BYTES]> {
    let mut b = Box::new([0u8; PAGE_BYTES]);
    for (i, v) in b.iter_mut().enumerate() {
        *v = seed.wrapping_add((i % 251) as u8);
    }
    b
}

#[test]
fn probe_is_typed_everywhere() {
    let probe = probe_userfaultfd();
    let mut obs = observe::start();
    obs.words(&[cfg!(target_os = "linux") as u64]);
    match &probe.route {
        Err(Unavailable::UserfaultfdDenied { errno, .. }) => {
            obs.bytes(b"denied");
            obs.words(&[*errno as u64]);
        }
        Err(Unavailable::UnsupportedPlatform) => obs.bytes(b"unsupported"),
        _ => obs.bytes(b"other"),
    }
    obs.verdict("probe_is_typed_everywhere");
    available("probe_is_typed_everywhere");
}

/// Scheduler-independent AFR1 examples also run on hosts without userfaultfd.
#[test]
fn concurrent_record_examples() {
    let mut obs = observe::start();
    for (races, pages) in [
        (0, &[0u32, 63, 64, 1023][..]),
        (1, &[1023, 63, 64, 64, 0]),
        (1, &[1023, 62, 64, 64, 0]),
        (1, &[1023, 63, 64, 65, 0]),
        (0, &[1023, 63, 64, 64, 0]),
        (1, &[1024, 63, 64, 64, 0]),
    ] {
        let prefetch = [0u64; 6];
        let demand = [pages.len() as u64, 4, 0, races, 0, 0];
        let mut frame = b"AFR1".to_vec();
        frame.extend(
            prefetch
                .into_iter()
                .chain(demand)
                .flat_map(u64::to_le_bytes),
        );
        frame.extend(pages.iter().copied().flat_map(u32::to_le_bytes));
        obs.bytes(&frame);
    }
    obs.verdict("concurrent_record_examples");
}

#[test]
fn restores_cas_snapshot_pages_on_first_touch() {
    if !available("restores_cas_snapshot_pages_on_first_touch") {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let store = Store::open(temp.path()).unwrap();
    let mut blob = Vec::new();
    for seed in [10u8, 20, 30] {
        blob.extend_from_slice(&*patterned(seed));
    }
    let id = store.put_blob(Domain::Artifact, &blob).unwrap().id;
    let page = |n: u64| CasPage {
        object: id,
        object_len: 3 * PAGE_SIZE_4K,
        offset: n * PAGE_SIZE_4K,
    };
    let entries = [SlotSnapshot {
        slot: MemorySlot {
            vm_id: 1,
            slot_id: 0,
            guest_start: 0x10_0000,
            host_virtual_start: 0x7000_0000,
            byte_len: 4 * PAGE_SIZE_4K,
            permission: Permission::Private,
        },
        pages: vec![
            PageMapping::PrivateCow(page(2)),
            PageMapping::Zero,
            PageMapping::PrivateCow(page(0)),
            PageMapping::PrivateCow(page(1)),
        ],
    }];
    let map = SnapshotMap::validate(&entries, Limits::default()).unwrap();
    let source = map.slot_source(&store, 1, 0).unwrap();
    let region = LazyRegion::new(4).unwrap();
    let ((wrote, pages, extra, byte), stats) = region
        .serve(&source, 64, |t| {
            // Touch out of order; the write fault on page 1 is served first.
            let wrote = t.write_u8(PAGE_BYTES + 5, 0xee);
            let pages: Vec<_> = [3, 0, 2, 1].map(|i| t.read_page(i).unwrap()).into();
            (wrote, pages, t.read_page(4), t.read_u8(4 * PAGE_BYTES))
        })
        .unwrap();
    let mut obs = observe::start();
    obs.words(&[wrote as u64, extra.is_some() as u64, byte.is_some() as u64]);
    for page in pages {
        obs.bytes(page.as_ref());
    }
    obs.words(&[stats.faults, stats.copied, stats.zeroed]);
    obs.verdict("restores_cas_snapshot_pages_on_first_touch");
    eprintln!("CAS lazy restore served {stats:?} via {:?}", region.route());
}

struct Counting {
    pages: usize,
}
impl PageSource for Counting {
    fn page_count(&self) -> usize {
        self.pages
    }
    fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
        if index % 5 == 4 {
            return Ok(PageFill::Zero);
        }
        Ok(PageFill::Owned(patterned(index as u8)))
    }
}

#[test]
fn concurrent_touchers_see_each_page_once() {
    if !available("concurrent_touchers_see_each_page_once") {
        return;
    }
    let pages = 64;
    let region = LazyRegion::new(pages).unwrap();
    let source = Counting { pages };
    let (observations, stats) = region
        .serve(&source, 4 * pages as u64, |t| {
            std::thread::scope(|s| {
                let workers = (0..4)
                    .map(|worker| {
                        s.spawn(move || {
                            (0..pages)
                                .map(|k| {
                                    let i = (k * 7 + worker * 13) % pages;
                                    t.read_page(i).unwrap()
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect::<Vec<_>>();
                workers
                    .into_iter()
                    .flat_map(|worker| worker.join().unwrap())
                    .collect::<Vec<_>>()
            })
        })
        .unwrap();
    let mut obs = observe::start();
    for page in observations {
        obs.bytes(page.as_ref());
    }
    obs.words(&[stats.copied, stats.zeroed, stats.faults, stats.raced]);
    obs.verdict("concurrent_touchers_see_each_page_once");
}

struct Failing;
impl PageSource for Failing {
    fn page_count(&self) -> usize {
        3
    }
    fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
        if index == 1 {
            Err(Error::CorruptObject)
        } else {
            Ok(PageFill::Zero)
        }
    }
}

#[test]
fn source_errors_and_budget_overruns_fail_without_hanging() {
    if !available("source_errors_and_budget_overruns_fail_without_hanging") {
        return;
    }
    let region = LazyRegion::new(3).unwrap();
    let err = region
        .serve(&Failing, 8, |t| t.read_u8(PAGE_BYTES).unwrap())
        .unwrap_err();
    let mut obs = observe::start();
    obs.bytes(format!("{err:?}").as_bytes());
    // The region was unregistered to release the toucher; it is now refused.
    obs.bytes(format!("{:?}", region.serve(&Failing, 8, |_| ()).unwrap_err()).as_bytes());
    let region = LazyRegion::new(3).unwrap();
    let err = region
        .serve(&Counting { pages: 3 }, 1, |t| {
            t.read_u8(0);
            t.read_u8(2 * PAGE_BYTES);
        })
        .unwrap_err();
    obs.bytes(format!("{err:?}").as_bytes());
    let region = LazyRegion::new(2).unwrap();
    obs.bytes(
        format!(
            "{:?}",
            region.serve(&Counting { pages: 3 }, 8, |_| ()).unwrap_err()
        )
        .as_bytes(),
    );
    obs.bytes(format!("{:?}", LazyRegion::new(0).unwrap_err()).as_bytes());
    obs.verdict("source_errors_and_budget_overruns_fail_without_hanging");
}

/// Snapshot fork in the UFFD model: two reseeded clones of one golden image are
/// lazily restored into separate regions; each guest view sees its own
/// generation block and private writes, and an un-reseeded clone is refused.
#[test]
fn forked_clones_restore_with_their_own_generation() {
    if !available("forked_clones_restore_with_their_own_generation") {
        return;
    }
    let genid = VmGenIdLocation {
        page: 2,
        offset: 128,
    };
    let root = RootKey::new([0x5a; 32]);
    let mut auth = ForkAuthority::new(0x1234_5678);
    let sealer = auth.boot_sealer(&root).unwrap();
    let image = quiesce_and_snapshot(
        sealer,
        QuiescedMemory {
            pages: vec![
                Some(patterned(1)),
                None,
                Some(patterned(3)),
                Some(patterned(4)),
            ],
            genid,
            host_tsc_khz: 1_000_000,
            virtio_mmio_count: 2,
        },
    )
    .unwrap();
    let mut views = Vec::new();
    let mut obs = observe::start();
    obs.words(&[cfg!(all(
        feature = "uffd",
        target_os = "linux",
        target_arch = "x86_64"
    )) as u64]);
    for marker in [0xa1u8, 0xb2] {
        let (mut clone, ticket) = image.fork(&mut auth).unwrap();
        clone.write(3 * PAGE_BYTES + 9, &[marker]).unwrap();
        let unseeded = LazyRegion::new(4).unwrap();
        #[cfg(all(feature = "uffd", target_os = "linux", target_arch = "x86_64"))]
        obs.words(&[clone.resident_pages().is_some() as u64]);
        obs.bytes(
            format!(
                "{:?}",
                unseeded.serve(&clone, 8, |t| t.read_u8(0)).unwrap_err()
            )
            .as_bytes(),
        );
        let epoch = ticket
            .reseed_after_fork(&root, &mut clone, CloneEntropy::gather().unwrap())
            .unwrap();
        let region = LazyRegion::new(4).unwrap();
        let (view, stats, order) = region
            .serve_recording(&clone, 8, |t| {
                (0..4).map(|i| t.read_page(i).unwrap()).collect::<Vec<_>>()
            })
            .unwrap();
        indices(&mut obs, &order);
        counters(&mut obs, &stats);
        #[cfg(all(feature = "uffd", target_os = "linux", target_arch = "x86_64"))]
        {
            // Force the callback path on exactly the same source. Both
            // sessions must observe the private writes and the zero page.
            struct Dynamic<'a>(&'a ForkClone);
            impl PageSource for Dynamic<'_> {
                fn page_count(&self) -> usize {
                    self.0.page_count()
                }
                fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
                    self.0.fill(index)
                }
            }
            obs.words(&[
                clone.resident_pages().unwrap().len() as u64,
                clone.page_count() as u64,
            ]);
            let (other, counters, indices) = LazyRegion::new(clone.page_count())
                .unwrap()
                .serve_recording(&Dynamic(&clone), 8, |t| {
                    (0..4).map(|i| t.read_page(i).unwrap()).collect::<Vec<_>>()
                })
                .unwrap();
            for (resident, dynamic) in view.iter().zip(other) {
                obs.bytes(resident.as_ref());
                obs.bytes(dynamic.as_ref());
            }
            crate::counters(&mut obs, &counters);
            crate::indices(&mut obs, &indices);
        }
        let wire = VmGenIdWire::decode(&view[2][128..128 + VMGENID_WIRE_BYTES]).unwrap();
        obs.words(&[
            wire.vm_gen_lo,
            epoch.fork_epoch_id,
            wire.vm_gen_hi,
            view[3][9] as u64,
        ]);
        obs.bytes(view[0].as_ref());
        // Only the generation page and the written page left the shared image.
        obs.words(&[clone.private_page_count() as u64, clone.is_shared(0) as u64]);
        views.push(epoch.fresh_sealer);
    }
    for s in views {
        s.retire();
    }
    obs.verdict("forked_clones_restore_with_their_own_generation");
}

#[cfg(all(feature = "uffd", target_os = "linux", target_arch = "x86_64"))]
#[test]
fn resident_reader_validates_table_and_joins_before_unwind() {
    if !available("resident_reader_validates_table_and_joins_before_unwind") {
        return;
    }
    struct Resident {
        page: Box<[u8; PAGE_BYTES]>,
        entries: usize,
    }
    impl PageSource for Resident {
        fn page_count(&self) -> usize {
            3
        }
        fn fill(&self, _: usize) -> Result<PageFill<'_>, Error> {
            panic!("resident reader requested a dynamic fill")
        }
        fn resident_pages(&self) -> Option<Vec<Option<&[u8; PAGE_BYTES]>>> {
            let mut table = vec![None; self.entries];
            table[1] = Some(self.page.as_ref());
            Some(table)
        }
    }
    let mut source = Resident {
        page: patterned(7),
        entries: 2,
    };
    let region = LazyRegion::new(source.page_count()).unwrap();
    let mut obs = observe::start();
    let error = region
        .serve(&source, 3, |_| panic!("invalid source accepted"))
        .unwrap_err();
    obs.bytes(format!("{error:?}").as_bytes());
    source.entries = source.page_count();
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        region.serve(&source, 1, |t| {
            obs.bytes(t.read_page(1).unwrap().as_ref());
            obs.bytes(source.page.as_ref());
            panic!("after resident copy")
        })
    }));
    obs.bytes(
        panic
            .unwrap_err()
            .downcast_ref::<&str>()
            .unwrap()
            .as_bytes(),
    );
    let (value, stats, order) = region
        .serve_recording(&source, 1, |t| {
            obs.words(&[u64::from(t.read_u8(PAGE_BYTES).unwrap())]);
            t.read_u8(2 * PAGE_BYTES)
        })
        .unwrap();
    obs.words(&[u64::from(value.unwrap())]);
    counters(&mut obs, &stats);
    indices(&mut obs, &order);
    obs.bytes(
        format!(
            "{:?}",
            region.serve(&source, 0, |t| t.read_u8(0)).unwrap_err()
        )
        .as_bytes(),
    );
    obs.bytes(format!("{:?}", region.serve(&source, 3, |_| ()).unwrap_err()).as_bytes());
    obs.verdict("resident_reader_validates_table_and_joins_before_unwind");
}

#[cfg(all(feature = "uffd", target_os = "linux", target_arch = "x86_64"))]
#[test]
fn resident_snapshot_and_prefetch_match_the_dynamic_source_across_batch_boundaries() {
    use vesper_aether::hotset::{HotSet, PREFETCH_BATCH_PAGES};

    const PAGES: usize = PREFETCH_BATCH_PAGES + 4;
    struct Source {
        page: Box<[u8; PAGE_BYTES]>,
        resident: bool,
    }
    impl Source {
        fn at(&self, i: usize) -> Option<&[u8; PAGE_BYTES]> {
            i.is_multiple_of(3).then_some(self.page.as_ref())
        }
    }
    impl PageSource for Source {
        fn page_count(&self) -> usize {
            PAGES
        }
        fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
            if self.resident {
                return Err(Error::InvalidPageRange);
            }
            Ok(self.at(index).map_or(PageFill::Zero, PageFill::Borrowed))
        }
        fn resident_pages(&self) -> Option<Vec<Option<&[u8; PAGE_BYTES]>>> {
            self.resident
                .then(|| (0..PAGES).map(|i| self.at(i)).collect())
        }
    }
    let direct = Source {
        page: patterned(9),
        resident: true,
    };
    let dynamic = Source {
        page: patterned(9),
        resident: false,
    };
    let file = SealedMemfd::from_source(&direct).unwrap();
    let expected = SealedMemfd::from_source(&dynamic).unwrap();
    let mut obs = observe::start();
    obs.words(&[
        file.seals().unwrap() as u64,
        expected.seals().unwrap() as u64,
    ]);
    obs.bytes(format!("{:?}", file.try_write()).as_bytes());
    obs.bytes(format!("{:?}", expected.try_write()).as_bytes());
    for i in 0..PAGES {
        obs.bytes(file.read_page(i).unwrap().as_ref());
        obs.bytes(expected.read_page(i).unwrap().as_ref());
    }
    obs.verdict("resident_snapshot_matches_dynamic");
    if !available("resident_snapshot_and_prefetch_match_the_dynamic_source_across_batch_boundaries")
    {
        return;
    }
    let cold = PAGES - 2;
    let pages: Vec<_> = (0..PAGES).filter(|i| *i != cold).collect();
    let hot = HotSet::new(PAGES, &pages).unwrap();
    let mut obs = observe::start();
    for source in [&direct, &dynamic] {
        let region = LazyRegion::new(PAGES).unwrap();
        let prefetched = region.prefetch(source, &hot).unwrap();
        let repeated = region.prefetch(source, &hot).unwrap();
        counters(&mut obs, &prefetched);
        counters(&mut obs, &repeated);
        let ((), stats, order) = region
            .serve_recording(source, 1, |memory| {
                for i in 0..PAGES {
                    obs.bytes(memory.read_page(i).unwrap().as_ref());
                    obs.bytes(expected.read_page(i).unwrap().as_ref());
                }
            })
            .unwrap();
        counters(&mut obs, &stats);
        indices(&mut obs, &order);
    }
    obs.verdict("resident_snapshot_and_prefetch_match_the_dynamic_source_across_batch_boundaries");
}

struct Panicking;
impl PageSource for Panicking {
    fn page_count(&self) -> usize {
        2
    }
    fn fill(&self, _index: usize) -> Result<PageFill<'_>, Error> {
        panic!("page source exploded");
    }
}

#[test]
fn panicking_source_releases_the_toucher_and_propagates() {
    if !available("panicking_source_releases_the_toucher_and_propagates") {
        return;
    }
    let region = LazyRegion::new(2).unwrap();
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        region.serve(&Panicking, 8, |t| t.read_u8(0))
    }));
    let panic = outcome.unwrap_err();
    let mut obs = observe::start();
    obs.bytes(panic.downcast_ref::<&str>().unwrap().as_bytes());
    obs.bytes(
        format!(
            "{:?}",
            region.serve(&Counting { pages: 2 }, 8, |_| ()).unwrap_err()
        )
        .as_bytes(),
    );
    obs.verdict("panicking_source_releases_the_toucher_and_propagates");
}

#[test]
fn concurrent_sessions_on_one_region_are_refused() {
    if !available("concurrent_sessions_on_one_region_are_refused") {
        return;
    }
    let region = LazyRegion::new(2).unwrap();
    let source = Counting { pages: 2 };
    let inside = std::sync::Barrier::new(2);
    let done = std::sync::Barrier::new(2);
    let mut obs = observe::start();
    std::thread::scope(|s| {
        let first = s.spawn(|| {
            region.serve(&source, 8, |t| {
                inside.wait();
                done.wait();
                t.read_u8(0)
            })
        });
        inside.wait();
        let response = region.serve(&source, 8, |_| ());
        done.wait();
        obs.bytes(format!("{:?}", response.unwrap_err()).as_bytes());
        let (byte, stats) = first.join().unwrap().unwrap();
        obs.words(&[u64::from(byte.unwrap()), stats.copied]);
    });
    // The session ended, so the region can serve again.
    let (byte, _) = region
        .serve(&source, 8, |t| t.read_u8(PAGE_BYTES + 1))
        .unwrap();
    obs.words(&[u64::from(byte.unwrap())]);
    obs.verdict("concurrent_sessions_on_one_region_are_refused");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod vesper_recording {
    use super::*;
    use std::fs;
    use std::process::Command;
    use std::sync::Arc;
    use vesper_aether::guest_mem::GuestMemory;
    use vesper_aether::hotset::HotSet;
    use vesper_aether::pvh::{build_test_pvh_elf, load_pvh, parse_pvh_elf};

    const MINOR_CONCURRENT: &str = "--concurrent-uffd-pvh";
    const COPY_CONCURRENT: &str = "--concurrent-copy-pvh";
    const WORKERS: usize = 4;
    const MINOR: &str = "--record-uffd-pvh";
    const COPY: &str = "--record-copy-pvh";
    const HOTSET: &str = "--hotset";
    const REPEAT_HOTSET: &str = "--repeat-hotset";
    const UNAVAILABLE: i32 = 77;
    const MIB: usize = 1 << 20;
    const CAPACITY: usize = 4 * MIB;
    const PAGES: usize = CAPACITY / PAGE_BYTES;
    const ENTRY: u32 = MIB as u32;
    const CMDLINE: &str = "console=none";

    struct Ram<'a>(&'a [u8]);

    impl PageSource for Ram<'_> {
        fn page_count(&self) -> usize {
            self.0.len() / PAGE_BYTES
        }
        fn fill(&self, index: usize) -> Result<PageFill<'_>, Error> {
            if index >= self.page_count() {
                return Err(Error::InvalidPageRange);
            }
            let page = &self.0[index * PAGE_BYTES..(index + 1) * PAGE_BYTES];
            if page.iter().all(|b| *b == 0) {
                Ok(PageFill::Zero)
            } else {
                Ok(PageFill::Borrowed(page.try_into().unwrap()))
            }
        }
    }

    fn indices(pages: &[usize]) -> Vec<u8> {
        pages
            .iter()
            .flat_map(|page| u32::try_from(*page).unwrap().to_le_bytes())
            .collect()
    }

    fn reference(
        obs: &mut Trace,
        mode: &str,
        ram: &Ram<'_>,
        hot: &HotSet,
        pages: &[usize],
        repeat: bool,
    ) -> Vec<u8> {
        let concurrent = matches!(mode, MINOR_CONCURRENT | COPY_CONCURRENT);
        let budget = (pages.len() * WORKERS) as u64;
        let touch = |t: &Toucher<'_>| {
            let read = |page: usize| {
                let offset = page * PAGE_BYTES;
                [t.read_u8(offset).unwrap(), ram.0[offset]]
            };
            if concurrent {
                let gate = std::sync::Barrier::new(WORKERS);
                std::thread::scope(|scope| {
                    let workers = (0..WORKERS)
                        .map(|worker| {
                            let gate = &gate;
                            scope.spawn(move || {
                                gate.wait();
                                let shift = worker * pages.len() / WORKERS;
                                (0..pages.len())
                                    .flat_map(|i| read(pages[(shift + i) % pages.len()]))
                                    .collect::<Vec<_>>()
                            })
                        })
                        .collect::<Vec<_>>();
                    workers
                        .into_iter()
                        .flat_map(|worker| worker.join().unwrap())
                        .collect::<Vec<_>>()
                })
            } else {
                pages.iter().copied().flat_map(read).collect::<Vec<_>>()
            }
        };
        let (prefetch, (reads, served, order)) = match mode {
            MINOR | MINOR_CONCURRENT => {
                let snapshot = Arc::new(SealedMemfd::from_source(ram).unwrap());
                let region = MinorRegion::map_private(&snapshot).unwrap();
                if repeat {
                    obs.words(&[region.prefetch(hot).unwrap().prefetched]);
                }
                (
                    region.prefetch(hot).unwrap(),
                    region.serve_recording(budget, touch).unwrap(),
                )
            }
            COPY | COPY_CONCURRENT => {
                let region = LazyRegion::new(PAGES).unwrap();
                if repeat {
                    obs.words(&[region.prefetch(ram, hot).unwrap().prefetched]);
                }
                (
                    region.prefetch(ram, hot).unwrap(),
                    region.serve_recording(ram, budget, touch).unwrap(),
                )
            }
            _ => unreachable!(),
        };
        obs.bytes(&reads);
        let mut bytes = b"AFR1".to_vec();
        for s in [prefetch, served] {
            for n in [
                s.faults,
                s.copied,
                s.zeroed,
                s.raced,
                s.continued,
                s.prefetched,
            ] {
                bytes.extend(n.to_le_bytes());
            }
        }
        bytes.extend(indices(&order));
        bytes
    }

    #[test]
    #[ignore = "requires VESPER_AETHER_KVM pointing to the Vesper runner"]
    fn prefetch_and_fault_order_match_linux() {
        if !available("prefetch_and_fault_order_match_linux") {
            return;
        }
        let runner = std::env::var_os("VESPER_AETHER_KVM").expect("missing Vesper KVM runner");
        let dir = tempfile::tempdir().unwrap();
        let guest = dir.path().join("guest.elf");
        let hotset = dir.path().join("hot.ahs");
        let order = dir.path().join("touch.u32");
        let elf = build_test_pvh_elf(ENTRY, &[0xf4]);
        fs::write(&guest, &elf).unwrap();
        let mut memory = GuestMemory::new(&[(0, CAPACITY as u64)]).unwrap();
        let image = parse_pvh_elf(&elf, &memory).unwrap();
        load_pvh(&image, &elf, &mut memory, CMDLINE).unwrap();
        let ram = Ram(memory.region_bytes(0).unwrap().1);
        let invoke = |mode: &str, hot: &HotSet, raw: &[u8], repeat: bool| {
            fs::write(&hotset, hot.encode()).unwrap();
            fs::write(&order, raw).unwrap();
            Command::new(&runner)
                .arg(if repeat { REPEAT_HOTSET } else { HOTSET })
                .arg(&hotset)
                .arg(mode)
                .arg(&guest)
                .arg(CMDLINE)
                .arg((CAPACITY / MIB).to_string())
                .arg(&order)
                .output()
                .unwrap()
        };
        let empty = HotSet::new(PAGES, &[]).unwrap();
        let sparse = HotSet::new(PAGES, &(0..701).chain([712, 714]).collect::<Vec<_>>()).unwrap();
        let full = HotSet::new(PAGES, &(0..PAGES).collect::<Vec<_>>()).unwrap();
        let touches = [1023, 256, 0, 7, 1, 256, 999, 701, 714, 6, 32, 0, 712];
        let shuffled = (0..PAGES).map(|i| (i * 37) % PAGES).collect::<Vec<_>>();
        let mut obs = observe::start();
        obs.words(&[std::env::var_os("VESPER_REQUIRE_UFFD").is_some() as u64]);
        for mode in [MINOR, COPY, MINOR_CONCURRENT, COPY_CONCURRENT] {
            let concurrent = matches!(mode, MINOR_CONCURRENT | COPY_CONCURRENT);
            for (hot, pages, repeat) in [
                (&empty, &touches[..], false),
                (&sparse, &touches, false),
                (&full, &touches, false),
                (&empty, &[], false),
                (&sparse, &touches, true),
                (&full, &touches, true),
                (&empty, &shuffled, false),
            ] {
                if (concurrent && repeat) || (!concurrent && pages.len() == PAGES) {
                    continue;
                }
                let result = invoke(mode, hot, &indices(pages), repeat);
                obs.words(&[result.status.code().unwrap() as u64]);
                if result.status.code() == Some(UNAVAILABLE) {
                    eprintln!("skipped {mode}, userfaultfd unavailable");
                    continue;
                }
                let expected = reference(&mut obs, mode, &ram, hot, pages, repeat);
                obs.bytes(&expected);
                obs.bytes(&result.stdout);
            }
            for invalid in [
                vec![0],
                indices(&[PAGES]),
                indices(&[1, 2, u32::MAX as usize]),
            ] {
                let result = invoke(mode, &full, &invalid, false);
                obs.words(&[result.status.code().unwrap() as u64]);
                obs.bytes(&result.stdout);
            }
        }
        obs.verdict("prefetch_and_fault_order_match_linux");
    }
}
