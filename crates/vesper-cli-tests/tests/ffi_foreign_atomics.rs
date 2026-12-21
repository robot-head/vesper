//! Atomic views of foreign memory and the address of a pinned buffer
//! (§16.3).
//!
//! `tests/ffi/foreign_atomics` links `c/ring.c`: a C thread publishes a
//! payload into a mapping with a release store while Vesper spins on the
//! flag with acquire loads and acknowledges with a release store, bounds and
//! alignment failures answer `None`/`false`, a `ChunkSeq[u32]` has typed
//! atomics, and C is handed `Pinned::address`. The evaluator refuses foreign
//! memory, so the package runs as an executable that exits 0 when every
//! result is right. The invalid memory orders are refused by `check`.
#[path = "support/ffi.rs"]
mod ffi;
mod support;

use ffi::Temp;

/// The package under test, in `tests/ffi`.
const PACKAGE: &str = "foreign_atomics";

/// The library name in `sys/ring.vsys` (`link = "static"`).
const LIBRARY: &str = "vesper_ringatom";

/// The exit status of an executable whose checks all passed.
const ALL_MATCH: i32 = 0;

#[test]
#[cfg(target_os = "linux")]
#[ignore = "#6912: the Stage 2 native body hook declines this package"]
fn atomic_views_support_concurrent_acquire_release() {
    if !ffi::have_c_tools() {
        return;
    }
    let t = Temp::new("ring");
    let package = ffi::package(PACKAGE);
    ffi::static_archive(&t.0, &[&package.join("c/ring.c")], LIBRARY);
    let status = ffi::build_and_run(&package, &t.0.join("ring.bin"), &t.0);
    assert_eq!(status, Some(ALL_MATCH), "the number of the failed check");
}
