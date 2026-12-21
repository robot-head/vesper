//! 2 MiB huge-page snapshot memfds (§37.1.3): `MFD_HUGETLB | MFD_HUGE_2MB`,
//! sealed, mapped `MAP_PRIVATE` by several clones and served with
//! `UFFDIO_CONTINUE` under `UFFD_FEATURE_MINOR_HUGETLBFS`, one 2 MiB fault per
//! huge page. Each test probes first: without hugetlbfs or free pages in the
//! pool (`vm.nr_hugepages`) it passes with a printed reason
//! (`VESPER_REQUIRE_HUGEPAGES=1` turns that into a failure).
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

mod observe;
use std::sync::Arc;
use vesper_aether::PAGE_BYTES;
use vesper_aether::host::*;
use vesper_aether::hotset::HotSet;

/// Two huge pages of 4 KiB pages.
const PAGES: usize = 2 * PAGES_PER_HUGE_PAGE;

fn byte(page: usize, offset: usize) -> u8 {
    (page as u8)
        .wrapping_mul(31)
        .wrapping_add((offset % 253) as u8)
}

fn fill(index: usize, page: &mut [u8; PAGE_BYTES]) -> Result<bool, vesper_aether::Error> {
    if index % 7 == 6 {
        return Ok(false); // zero page
    }
    for (o, b) in page.iter_mut().enumerate() {
        *b = byte(index, o);
    }
    Ok(true)
}

fn skip(test: &str, why: impl std::fmt::Debug) {
    eprintln!("{test}: huge pages UNAVAILABLE, path not exercised: {why:?}");
    let mut t = observe::start();
    t.words(&[std::env::var_os("VESPER_REQUIRE_HUGEPAGES").is_some() as u64]);
    t.bytes(format!("{why:?}").as_bytes());
    t.verdict("huge_pages_unavailable");
}

/// A sealed huge memfd, or `None` (with the reason printed).
fn huge(test: &str) -> Option<Arc<SealedMemfd>> {
    if probe_userfaultfd().route.is_err() {
        skip(test, probe_userfaultfd());
        return None;
    }
    match SealedMemfd::build_huge(PAGES, fill) {
        Ok(m) => Some(Arc::new(m)),
        Err(UffdError::Unavailable(u)) => {
            skip(test, u);
            None
        }
        Err(e) => panic!("{test}: {e:?}"),
    }
}

fn region(test: &str, memfd: &Arc<SealedMemfd>) -> Option<MinorRegion> {
    match MinorRegion::map_private(memfd) {
        Ok(r) => Some(r),
        Err(e @ (UffdError::Unavailable(_) | UffdError::Os { op: "mmap", .. })) => {
            skip(test, e);
            None
        }
        Err(e) => panic!("{test}: {e:?}"),
    }
}

#[test]
fn huge_memfd_is_sealed_and_holds_the_snapshot() {
    let Some(m) = huge("huge_sealed") else {
        return;
    };
    let mut t = observe::start();
    t.words(&[
        m.is_huge() as u64,
        m.page_count() as u64,
        m.seals().unwrap() as u64,
        m.try_map_shared_writable().is_some() as u64,
    ]);
    for i in [0, 1, 6, 511, 512, 1000, PAGES - 1] {
        let p = m.read_page(i).unwrap();
        t.words(&[p[0] as u64, p[PAGE_BYTES - 1] as u64]);
    }
    // Not a whole number of huge pages.
    let bad = SealedMemfd::build_huge(PAGES_PER_HUGE_PAGE + 1, fill).err();
    t.bytes(format!("{bad:?}").as_bytes());
    t.verdict("huge_memfd_is_sealed_and_holds_the_snapshot");
}

#[test]
fn preferring_huge_falls_back_to_small_pages() {
    if probe_userfaultfd().route.is_err() {
        return;
    }
    // 3 pages cannot be huge: small pages, same contents.
    let m = SealedMemfd::build_preferring_huge(3, fill).unwrap();
    let mut t = observe::start();
    t.words(&[m.is_huge() as u64, m.read_page(2).unwrap()[5] as u64]);
    let m = SealedMemfd::build_preferring_huge(PAGES, fill).unwrap();
    eprintln!(
        "prefer_huge: {} MiB memfd is_huge={} (HugePages_Free now {:?})",
        (PAGES * PAGE_BYTES) >> 20,
        m.is_huge(),
        free_huge_pages()
    );
    t.words(&[m.read_page(PAGES - 1).unwrap()[9] as u64]);
    t.verdict("preferring_huge_falls_back_to_small_pages");
}

#[test]
fn huge_clones_fault_two_mib_at_a_time_and_share_frames() {
    let Some(memfd) = huge("huge_clones") else {
        return;
    };
    let Some(a) = region("huge_clones", &memfd) else {
        return;
    };
    let Some(b) = region("huge_clones", &memfd) else {
        return;
    };
    let mut obs = observe::start();
    obs.words(&[a.fault_granule() as u64]);
    let check = |t: &Toucher<'_>| {
        let mut reads = Vec::new();
        for i in 0..PAGES {
            for o in [0, 1234, PAGE_BYTES - 1] {
                reads.push(t.read_u8(i * PAGE_BYTES + o).unwrap());
            }
        }
        reads
    };
    let (first, sa, order) = a.serve_recording(16, check).unwrap();
    // 1024 pages touched, two faults: one per 2 MiB page.
    let (second, sb) = b.serve(16, check).unwrap();
    obs.bytes(&first);
    obs.bytes(&second);
    obs.words(&[
        sa.faults,
        sa.continued,
        sa.copied,
        sb.faults,
        order.len() as u64,
    ]);
    for page in order {
        obs.words(&[page as u64]);
    }
    match (a.frame_number(700), b.frame_number(700)) {
        (Some(x), Some(y)) => {
            obs.words(&[1, x, y, a.frame_number(PAGES_PER_HUGE_PAGE).unwrap()]);
            eprintln!("huge_clones: pagemap confirms shared huge frames ({x:#x})");
        }
        _ => {
            obs.words(&[0]);
            eprintln!("huge_clones: frame numbers hidden; sharing not observed directly");
        }
    }
    // A write in A copies on write (a whole huge page); B and the memfd keep
    // the snapshot bytes.
    let (v, s) = a
        .serve(4, |t| {
            obs.words(&[t.write_u8(5 * PAGE_BYTES + 3, 0xEE) as u64]);
            t.read_u8(5 * PAGE_BYTES + 3).unwrap()
        })
        .unwrap();
    let (vb, _) = b
        .serve(4, |t| t.read_u8(5 * PAGE_BYTES + 3).unwrap())
        .unwrap();
    obs.words(&[
        v as u64,
        s.faults,
        vb as u64,
        memfd.read_page(5).unwrap()[3] as u64,
    ]);
    obs.verdict("huge_clones_fault_two_mib_at_a_time_and_share_frames");
}

#[test]
fn huge_hot_set_prefetch_widens_to_whole_huge_pages() {
    let Some(memfd) = huge("huge_prefetch") else {
        return;
    };
    let Some(r) = region("huge_prefetch", &memfd) else {
        return;
    };
    // A hot set inside the second huge page only.
    let hot = HotSet::new(PAGES, &[600, 601, 900]).unwrap();
    let st = r.prefetch(&hot).unwrap();
    let mut obs = observe::start();
    obs.words(&[st.prefetched]);
    let ((), s) = r
        .serve(8, |t| {
            for index in [600 * PAGE_BYTES, 1023 * PAGE_BYTES + 9, 3 * PAGE_BYTES] {
                obs.words(&[t.read_u8(index).unwrap() as u64]);
            }
        })
        .unwrap();
    // Only the first huge page (not prefetched) faulted.
    obs.words(&[s.faults]);
    obs.verdict("huge_hot_set_prefetch_widens_to_whole_huge_pages");
}
