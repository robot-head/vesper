//! Kernel-assisted write tracking: raw-pointer stores into a tracked region
//! are recorded per page by the MMU (mprotect faults on Linux and macOS,
//! write watches on Windows).
#![cfg(any(target_os = "linux", target_os = "macos", windows))]
mod support;
use std::fmt::Write as _;
use vesper_fiber_abi::write_watch::{Mechanism, TrackedRegion, page_size};

#[test]
fn raw_pointer_writes_are_tracked_per_page() {
    let page = page_size();
    let mut region = TrackedRegion::new(8 * page - 1).unwrap();
    // The raw stores below assume a complete final page.
    assert!(
        region.len() >= 8 * page,
        "unsafe to probe a truncated mapping"
    );
    let mut log = String::new();
    writeln!(
        log,
        "{}\n{page}\n{}\n{}\n{:?}\n{:?}",
        std::env::consts::OS,
        region.len(),
        region.pages(),
        region.mechanism(),
        Mechanism::HOST
    )
    .unwrap();
    region.arm().unwrap();
    let base = region.as_mut_ptr();
    // SAFETY: in bounds of the live region, nothing else borrows it.
    unsafe {
        base.add(page + 17).write_volatile(0xa5);
        base.add(5 * page)
            .cast::<u64>()
            .write_volatile(0x1122_3344_5566_7788);
        // A second store to the same page is recorded once.
        base.add(5 * page + 100).write_volatile(1);
    }
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    // The stores really happened.
    let mut b = [0u8; 8];
    region.read(5 * page, &mut b).unwrap();
    writeln!(log, "{:?}", u64::from_le_bytes(b)).unwrap();
    region.read(page + 17, &mut b[..1]).unwrap();
    writeln!(log, "{:?}", b[0]).unwrap();
    writeln!(log, "{}", region.serviced_faults()).unwrap();

    // The next epoch starts empty; reads are not writes.
    region.read(0, &mut b).unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    // A page written in the previous epoch is tracked again.
    // SAFETY: as above.
    unsafe {
        base.add(5 * page + 8).write_volatile(2);
        base.add(7 * page + page - 1).write_volatile(3);
    }
    region.write(0, &[9; 3]).unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    let stats = region.stats();
    writeln!(log, "{:?}", stats.dirty_pages).unwrap();

    // Disarmed: writes are allowed and not recorded.
    writeln!(log, "{:?}", region.disarm().unwrap()).unwrap();
    writeln!(log, "{}", region.is_armed()).unwrap();
    // SAFETY: as above.
    unsafe { base.add(3 * page).write_volatile(4) };
    region.arm().unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    support::verdict("raw_pointer_writes_are_tracked_per_page", &log);
}

#[test]
fn a_write_spanning_pages_dirties_each_and_bounds_are_checked() {
    let mut log = String::new();
    let page = page_size();
    let mut region = TrackedRegion::new(4 * page).unwrap();
    region.arm().unwrap();
    let data = vec![7u8; page + 2];
    region.write(page - 1, &data).unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    writeln!(log, "{}", region.write(4 * page - 1, &[1, 2]).is_err()).unwrap();
    writeln!(log, "{}", region.read(usize::MAX, &mut [0]).is_err()).unwrap();
    writeln!(log, "{}", TrackedRegion::new(0).is_err()).unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    support::verdict(
        "a_write_spanning_pages_dirties_each_and_bounds_are_checked",
        &log,
    );
}

#[test]
fn several_regions_track_independently_and_slots_are_reused() {
    let mut log = String::new();
    let page = page_size();
    let mut a = TrackedRegion::new(2 * page).unwrap();
    let mut b = TrackedRegion::new(2 * page).unwrap();
    a.arm().unwrap();
    b.arm().unwrap();
    // SAFETY: in bounds of live regions.
    unsafe {
        a.as_mut_ptr().add(page).write_volatile(1);
        b.as_mut_ptr().write_volatile(1);
    }
    writeln!(log, "{:?}", a.take_dirty().unwrap()).unwrap();
    writeln!(log, "{:?}", b.take_dirty().unwrap()).unwrap();
    drop(a);
    drop(b);
    // Far more regions than handler slots over time, never at once.
    for i in 0..200 {
        let mut r = TrackedRegion::new(page).unwrap();
        r.arm().unwrap();
        // SAFETY: in bounds.
        unsafe { r.as_mut_ptr().write_volatile(i as u8) };
        writeln!(log, "{:?}", r.take_dirty().unwrap()).unwrap();
    }
    support::verdict(
        "several_regions_track_independently_and_slots_are_reused",
        &log,
    );
}

#[cfg(unix)]
fn fault_result(name: &str, marker: &str) {
    use std::os::unix::process::ExitStatusExt;
    let exe = std::env::current_exe().unwrap();
    let mut cmd = match std::env::var("VESPER_PROBE_RUNNER") {
        Ok(runner) if !runner.is_empty() => {
            let mut parts = runner.split_whitespace();
            let mut c = std::process::Command::new(parts.next().unwrap());
            c.args(parts).arg(exe);
            c
        }
        _ => std::process::Command::new(exe),
    };
    let mut child = cmd
        .args(["--exact", name, "--test-threads=1"])
        .env(marker, "1")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    const FAULT_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(60);
    const POLL: std::time::Duration = std::time::Duration::from_millis(20);
    let deadline = std::time::Instant::now() + FAULT_TIMEOUT;
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("timeout observing {name}");
        }
        std::thread::sleep(POLL);
    };
    let log = format!(
        "{}\n{}\n{}\n",
        status.signal().unwrap_or_default(),
        libc::SIGSEGV,
        libc::SIGBUS
    );
    support::verdict(name, &log);
}

/// Faults outside every tracked region still reach the previous handler: a
/// write to read-only memory that is not tracked kills the process with the
/// default action (checked in a child process).
#[cfg(unix)]
#[test]
fn foreign_faults_keep_their_default_action() {
    const CHILD: &str = "VESPER_WRITE_WATCH_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let page = page_size();
        let mut tracked = TrackedRegion::new(page).unwrap();
        tracked.arm().unwrap();
        // SAFETY: deliberately faulting on a read-only, untracked mapping.
        unsafe {
            let p = libc::mmap(
                std::ptr::null_mut(),
                page,
                libc::PROT_READ,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            );
            assert_ne!(p, libc::MAP_FAILED);
            p.cast::<u8>().write_volatile(1);
        }
        std::process::exit(0);
    }
    fault_result("foreign_faults_keep_their_default_action", CHILD);
}

/// An instruction fetch from a tracked (never executable) page is not a
/// write: the handler forwards it instead of unprotecting the page and
/// retrying forever, so the child dies of the fault.
#[cfg(all(unix, any(target_arch = "x86_64", target_arch = "aarch64")))]
#[test]
fn executing_a_tracked_page_is_forwarded_not_looped() {
    const CHILD: &str = "VESPER_WRITE_WATCH_EXEC_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let mut tracked = TrackedRegion::new(page_size()).unwrap();
        tracked.arm().unwrap();
        // SAFETY: deliberately jumping into a non-executable page.
        unsafe {
            let f: extern "C" fn() = std::mem::transmute(tracked.as_mut_ptr());
            f();
        }
        std::process::exit(0);
    }
    fault_result("executing_a_tracked_page_is_forwarded_not_looped", CHILD);
}

/// Regions created and dropped on one thread while another thread keeps
/// writing to its own region: every write of the long-lived region is
/// still recorded (slot reuse never steals its faults).
#[test]
fn concurrent_slot_reuse_keeps_other_regions_tracked() {
    let mut log = String::new();
    let page = page_size();
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let churn = {
        let stop = stop.clone();
        std::thread::spawn(move || {
            let mut sets = Vec::new();
            while !stop.load(std::sync::atomic::Ordering::Relaxed) {
                let mut r = TrackedRegion::new(page).unwrap();
                r.arm().unwrap();
                r.write(0, &[1]).unwrap();
                sets.push(r.take_dirty().unwrap());
            }
            sets
        })
    };
    let mut region = TrackedRegion::new(4 * page).unwrap();
    region.arm().unwrap();
    for round in 0..500usize {
        let p = round % 4;
        // SAFETY: in bounds of the live region.
        unsafe {
            region
                .as_mut_ptr()
                .add(p * page)
                .write_volatile(round as u8)
        };
        let pages = region.take_dirty().unwrap();
        writeln!(log, "{}", pages.len()).unwrap();
        for page in pages {
            writeln!(log, "{page}").unwrap();
        }
    }
    stop.store(true, std::sync::atomic::Ordering::Relaxed);
    let sets = churn.join().unwrap();
    writeln!(log, "{}", sets.len()).unwrap();
    for set in sets {
        writeln!(log, "{set:?}").unwrap();
    }
    support::verdict("concurrent_slot_reuse_keeps_other_regions_tracked", &log);
}

/// Reading pages that were never touched is not a write on any mechanism
/// (on Windows the first access to a demand-zero page would otherwise be
/// reported by the write watch).
#[test]
fn reading_untouched_pages_is_not_a_write() {
    let page = page_size();
    let mut region = TrackedRegion::new(4 * page).unwrap();
    region.arm().unwrap();
    let mut all = vec![0u8; 4 * page];
    region.read(0, &mut all).unwrap();
    use std::io::Write as _;
    let mut bytes = format!("{page}\n{}\n", all.len()).into_bytes();
    bytes.extend_from_slice(&all);
    writeln!(bytes, "{:?}", region.take_dirty().unwrap()).unwrap();
    region.write(2 * page, &[1]).unwrap();
    region.read(0, &mut all).unwrap();
    writeln!(bytes, "{:?}", region.take_dirty().unwrap()).unwrap();
    support::bytes("reading_untouched_pages_is_not_a_write", &bytes);
}

#[test]
fn the_registry_grows_beyond_the_first_block_and_snapshots_survive_unmap() {
    let mut log = String::new();
    let page = page_size();
    let mut regions: Vec<_> = (0..150)
        .map(|_| TrackedRegion::new(page).unwrap())
        .collect();
    for region in &mut regions {
        region.arm().unwrap();
    }
    for (i, region) in regions.iter_mut().enumerate() {
        region.write(0, &[i as u8]).unwrap();
    }
    for region in &mut regions {
        writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    }
    let last = regions.last_mut().unwrap();
    writeln!(log, "{}", last.snapshot_pages(1, page - 1).is_err()).unwrap();
    let image = last.snapshot_pages(0, page).unwrap();
    last.write(0, &[255]).unwrap();
    drop(regions);
    writeln!(log, "{:?}", image.bytes()[0]).unwrap();
    support::verdict(
        "the_registry_grows_beyond_the_first_block_and_snapshots_survive_unmap",
        &log,
    );
}

#[cfg(target_os = "linux")]
#[test]
fn async_write_protect_tracks_unpopulated_pages_in_multiple_scan_batches() {
    let mut log = String::new();
    const PAGES: usize = 300;
    const STRIDE: usize = 2;
    let page = page_size();
    let mut region = match TrackedRegion::new_async_wp(PAGES * page) {
        Ok(region) => region,
        Err(e) => {
            writeln!(
                log,
                "{:?}\n{}",
                e.kind(),
                e.raw_os_error().unwrap_or_default()
            )
            .unwrap();
            support::verdict(
                "async_write_protect_tracks_unpopulated_pages_in_multiple_scan_batches",
                &log,
            );
            eprintln!("asynchronous write protection unavailable: {e}");
            return;
        }
    };
    writeln!(log, "{:?}", region.mechanism()).unwrap();
    region.arm().unwrap();
    let touched: Vec<_> = (0..PAGES).step_by(STRIDE).collect();
    for &index in &touched {
        // SAFETY: the page is inside the live, exclusively held mapping.
        unsafe {
            region.as_mut_ptr().add(index * page).write_volatile(1);
        }
    }
    let pages = region.take_dirty().unwrap();
    writeln!(log, "{}", pages.len()).unwrap();
    for page in pages {
        writeln!(log, "{page}").unwrap();
    }
    writeln!(log, "{}", region.serviced_faults()).unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    region.write(page, &[3]).unwrap();
    writeln!(log, "{:?}", region.disarm().unwrap()).unwrap();
    region.write(page, &[4]).unwrap();
    region.arm().unwrap();
    writeln!(log, "{:?}", region.take_dirty().unwrap()).unwrap();
    eprintln!("exercised userfaultfd WP_ASYNC and PAGEMAP_SCAN");
    support::verdict(
        "async_write_protect_tracks_unpopulated_pages_in_multiple_scan_batches",
        &log,
    );
}
