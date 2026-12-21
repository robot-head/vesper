//! Count calls to the native allocator, including calls from linked Vesper
//! objects that bypass the Rust global allocator in tests/host/zero_alloc.rs.
pub mod verdict;
use verdict::observe;
use vesper_chrono::HopKind;
use vesper_chrono::ring::vesper as recorder;

use std::{cell::Cell, ffi::c_void};

thread_local! {
    static CALLS: Cell<Option<usize>> = const { Cell::new(None) };
}

// This target links with --wrap for all three allocation functions used
// by the Vesper object. Only count allocations on the calling thread.
fn measure<T>(work: impl FnOnce() -> T) -> (T, usize, bool) {
    let free = CALLS.replace(Some(0)).is_none();
    let result = work();
    (result, CALLS.take().unwrap(), free)
}

fn record() {
    if let Some(count) = CALLS.get() {
        CALLS.set(Some(count.wrapping_add(1)));
    }
}

unsafe extern "C" {
    fn __real_malloc(size: usize) -> *mut c_void;
    fn __real_calloc(items: usize, size: usize) -> *mut c_void;
    fn __real_realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
}

// SAFETY: These test-only linker wrappers use the corresponding C ABI
// and pass all arguments and results through unchanged. The counter
// has const thread-local initialization and does not allocate.
#[unsafe(no_mangle)]
unsafe extern "C" fn __wrap_malloc(size: usize) -> *mut c_void {
    record();
    unsafe { __real_malloc(size) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn __wrap_calloc(items: usize, size: usize) -> *mut c_void {
    record();
    unsafe { __real_calloc(items, size) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn __wrap_realloc(ptr: *mut c_void, size: usize) -> *mut c_void {
    record();
    unsafe { __real_realloc(ptr, size) }
}

const CONFIG: recorder::RecorderConfig = recorder::RecorderConfig {
    ring_bytes: 64 * 1024,
    max_records: 1024,
    max_payload: 256,
    snapshot_slots: 4,
    snapshot_image_bytes: 512,
};
const ROUNDS: u64 = 20_000;
const SNAPSHOT_PERIOD: u64 = 64;
const FIBERS: u64 = 8;
const PAYLOAD_BYTES: usize = 200;
const LARGE_OUTCOME: usize = 64 * 1024 + 1;

observe!(
    recording_including_first_digest_and_tree_growth_allocates_nothing,
    facts,
    {
        let (mut log, setup, setup_free) = measure(|| recorder::new_recorder(CONFIG).unwrap());
        facts.flag(setup_free);
        facts.count(setup);
        let large = [0xA5; LARGE_OUTCOME];
        let payload = [0x5a; PAYLOAD_BYTES];
        let image = [7; CONFIG.snapshot_image_bytes as usize];
        let (_, count, work_free) = measure(|| {
            recorder::record_effect_digest(&mut log, 0, 0, 3, 1, &large).unwrap();
            for i in 0..ROUNDS {
                let time = i + 1;
                let fiber = i % FIBERS;
                let input = &payload[..i as usize % payload.len()];
                recorder::record_effect(&mut log, fiber, time, 2, 1, input).unwrap();
                recorder::record_effect_digest(&mut log, fiber, time, 3, 1, input).unwrap();
                recorder::record_inout_write(&mut log, fiber, time, i, i as u32).unwrap();
                let id = recorder::mint_obligation(&mut log, fiber, time, 1, None).unwrap();
                for kind in [HopKind::SinkMove, HopKind::UnpackDischarge] {
                    let hop = recorder::HopKind {
                        tag: kind.tag(),
                        aux: 0,
                    };
                    recorder::record_obligation_hop(&mut log, fiber, time, id, hop, 2).unwrap();
                }
                if i.is_multiple_of(SNAPSHOT_PERIOD) {
                    let snapshot = &image[..i as usize % image.len()];
                    recorder::capture_snapshot(&mut log, time, snapshot).unwrap();
                }
            }
        });
        let status = recorder::status(&log);
        let snapshots = ROUNDS.div_ceil(SNAPSHOT_PERIOD);
        let records = status.evicted + status.retained;
        facts.count(status.next_seq);
        facts.count(status.evicted);
        facts.count(status.retained);
        eprintln!("{records} records including {snapshots} snapshots, {count} allocations");
        facts.flag(work_free);
        facts.count(count);
    }
);
