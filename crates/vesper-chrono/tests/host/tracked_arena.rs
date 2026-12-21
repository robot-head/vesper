//! Kernel-tracked arena checkpoints: raw-pointer stores are caught by the
//! MMU (Linux userfaultfd, Unix mprotect or Windows write watches) and
//! end up in the next delta, which replays onto a `ShardArena` replica and
//! through the flight recorder.
#![cfg(any(target_os = "linux", target_os = "macos", windows))]
pub mod verdict;
use verdict::observe;
use vesper_chrono::arena::{ArenaDelta, ShardArena, rebuild_arena};
use vesper_chrono::ring::{FlightRecorder, RecorderConfig};
use vesper_chrono::tracked_arena::{TrackedArena, TrackedArenaError};
use vesper_fiber_abi::write_watch::page_size;

fn shard() -> usize {
    page_size().max(4096)
}

fn bytes(a: &TrackedArena) -> Vec<u8> {
    let mut out = vec![0; a.len()];
    a.read(0, &mut out).unwrap();
    out
}

fn shard_bytes(a: &ShardArena) -> Vec<u8> {
    let mut out = vec![0; a.len()];
    a.read(0, &mut out).unwrap();
    out
}

observe!(raw_pointer_writes_reach_the_checkpoint_delta, facts, {
    let s = shard();
    let mut arena = TrackedArena::new(6 * s, s).unwrap();
    let mut replica = ShardArena::new(6 * s, s).unwrap();
    let base = arena.as_mut_ptr();
    // SAFETY: in bounds of the live arena; nothing else borrows it.
    unsafe {
        base.add(2 * s + 5).write_volatile(0x42);
        base.add(4 * s).cast::<u32>().write_unaligned(0xdead_beef);
    }
    let d1 = arena.checkpoint().unwrap();
    facts.count(d1.epoch);
    let written: Vec<u32> = d1.shards.iter().map(|(i, _)| *i).collect();
    facts.push(written);
    facts.count(d1.shards[0].1[5]);
    ArenaDelta::decode(&d1.encode(), 64)
        .unwrap()
        .apply(&mut replica)
        .unwrap();
    replica.checkpoint();
    facts.bytes(&shard_bytes(&replica));
    facts.bytes(&bytes(&arena));

    // An epoch with no writes is an empty delta; reads are not writes.
    let _ = bytes(&arena);
    let d2 = arena.checkpoint().unwrap();
    facts.flag(d2.shards.is_empty());
    d2.apply(&mut replica).unwrap();
    replica.checkpoint();

    // A mix of safe and raw writes, including one spanning two shards.
    arena.write(s - 2, &[7, 7, 7, 7]).unwrap();
    // SAFETY: as above.
    unsafe { arena.as_mut_ptr().add(5 * s + s - 1).write_volatile(9) };
    let d3 = arena.checkpoint().unwrap();
    let written: Vec<u32> = d3.shards.iter().map(|(i, _)| *i).collect();
    facts.push(written);
    d3.apply(&mut replica).unwrap();
    replica.checkpoint();
    facts.bytes(&shard_bytes(&replica));
    facts.bytes(&bytes(&arena));
    facts.push(arena.mechanism());
    facts.count(arena.serviced_faults());
});

#[cfg(target_os = "linux")]
observe!(async_wp_scans_disjoint_runs_past_one_scan_batch, facts, {
    // Every other page of these is written: more runs than one scan batch.
    const PAGES: usize = 300;
    let page = shard();
    let arena = TrackedArena::new_async_wp(PAGES * page, page);
    facts.flag(arena.is_ok());
    match arena {
        Err(e) => {
            eprintln!("userfaultfd WP unavailable: {e}");
            facts.push(e);
        }
        Ok(arena) => {
            facts.flag(cfg!(vesper_watch));
            // Touch previously absent pages in both implementations.
            let indices: Vec<u32> = (0..PAGES as u32).step_by(2).collect();
            let mut run = |mut arena: TrackedArena| {
                facts.push(arena.mechanism());
                for &index in &indices {
                    arena.write(index as usize * page, &[1]).unwrap();
                }
                let delta = arena.checkpoint().unwrap();
                facts.push(delta.shards.iter().map(|s| s.0).collect::<Vec<_>>());
                facts.push(&indices);
                facts.flag(arena.checkpoint().unwrap().shards.is_empty());
                facts.count(arena.serviced_faults());
            };
            run(arena);
            #[cfg(vesper_watch)]
            run(TrackedArena::new_vesper_async_wp(PAGES * page, page).unwrap());
        }
    }
});

#[cfg(vesper_watch)]
observe!(
    vesper_async_watch_matches_live_rust_epochs_and_replay,
    facts,
    {
        const REQUIRE_WATCH: &str = "VESPER_REQUIRE_UFFD";
        const SHARDS: usize = 4;
        const PAGES_PER_SHARD: usize = 2;
        const SNAPSHOT_HEADER_ALLOWANCE: usize = 128;
        const KEYFRAME_INTERVAL: u64 = 3;
        let page = page_size();
        let size = PAGES_PER_SHARD * page;
        let length = SHARDS * size - 1;
        let rust = TrackedArena::new_async_wp(length, size);
        let vesper = TrackedArena::new_vesper_async_wp(length, size);
        facts.flag(std::env::var_os(REQUIRE_WATCH).is_some());
        match (rust, vesper) {
            (Ok(mut rust), Ok(mut vesper)) => {
                facts.flag(true);
                let mut run = |arena: &mut TrackedArena| {
                    facts.push(arena.mechanism());
                    let initial = arena.checkpoint_shared().unwrap();
                    facts.flag(initial.delta().shards.is_empty());
                    // SAFETY: all stores are inside the live arena with no other writers.
                    unsafe {
                        let base = arena.as_mut_ptr();
                        base.write_volatile(1);
                        base.write_volatile(0);
                        base.add(length - 1).write_volatile(42);
                    }
                    // Write both pages of a third shard. Each shard occurs once.
                    arena.write(size + page - 1, &[3, 4]).unwrap();
                    let second = arena.checkpoint_shared().unwrap();
                    let delta = second.delta();
                    facts.push(delta.shards.iter().map(|s| s.0).collect::<Vec<_>>());
                    facts.count(second.shared_with(&initial));
                    facts.count(initial.shard(1).unwrap()[page]);
                    let quiet = arena.checkpoint_shared().unwrap();
                    facts.count(quiet.shared_with(&second));
                    facts.flag(quiet.delta().shards.is_empty());

                    arena.restore(&initial.keyframe()).unwrap();
                    facts.count(length);
                    facts.bytes(&bytes(arena));
                    arena.apply(&delta).unwrap();
                    facts.count(bytes(arena)[length - 1]);
                    facts.flag(arena.checkpoint().unwrap().shards.is_empty());

                    let mut recorder = FlightRecorder::new(RecorderConfig {
                        snapshot_slots: SHARDS,
                        snapshot_image_bytes: SHARDS * size + SNAPSHOT_HEADER_ALLOWANCE,
                        ..RecorderConfig::small()
                    })
                    .unwrap();
                    let (_, key) = arena.capture(&mut recorder, 0, KEYFRAME_INTERVAL).unwrap();
                    arena.write(size, &[5]).unwrap();
                    let (_, next) = arena.capture(&mut recorder, 1, KEYFRAME_INTERVAL).unwrap();
                    facts.flag(key.keyframe);
                    facts.flag(next.keyframe);
                    facts.count(next.shards.len());
                    facts.count(arena.serviced_faults());
                    (delta, key, next, bytes(arena))
                };
                let live = run(&mut vesper);
                let baseline = run(&mut rust);
                facts.push(live);
                facts.push(baseline);
            }
            (rust, vesper) => {
                facts.flag(false);
                facts.push(rust.err());
                facts.push(vesper.err());
            }
        }
    }
);

observe!(snapshot_epochs_rebuild_and_restore, facts, {
    let s = shard();
    let mut arena = TrackedArena::new(4 * s, s).unwrap();
    let mut recorder = FlightRecorder::new(RecorderConfig {
        snapshot_slots: 8,
        snapshot_image_bytes: 4 * (s + 4) + 128,
        ..RecorderConfig::small()
    })
    .unwrap();
    let mut images = vec![];
    for round in 0..6u8 {
        // SAFETY: in bounds of the live arena.
        unsafe {
            arena
                .as_mut_ptr()
                .add(usize::from(round % 4) * s + usize::from(round))
                .write_volatile(round + 1)
        };
        let (_, image) = arena.capture(&mut recorder, u64::from(round), 3).unwrap();
        facts.flag(image.keyframe);
        images.push(image.encode());
    }
    let rebuilt = rebuild_arena(images.iter().map(Vec::as_slice), 64).unwrap();
    facts.bytes(&shard_bytes(&rebuilt));
    facts.bytes(&bytes(&arena));
    facts.count(rebuilt.epoch());
    facts.count(arena.epoch());

    // Restore to the epoch-4 keyframe: later raw writes are discarded and
    // the next delta follows it.
    let key = ArenaDelta::decode(&images[3], 64).unwrap();
    facts.flag(key.keyframe);
    facts.count(key.epoch);
    // SAFETY: as above.
    unsafe { arena.as_mut_ptr().add(3 * s + 1).write_volatile(0xff) };
    arena.restore(&key).unwrap();
    facts.count(arena.epoch());
    let mut replica = ShardArena::new(4 * s, s).unwrap();
    key.apply(&mut replica).unwrap();
    replica.checkpoint();
    facts.bytes(&shard_bytes(&replica));
    facts.bytes(&bytes(&arena));
    arena.write(2 * s, &[5]).unwrap();
    let next = arena.checkpoint().unwrap();
    facts.count(next.epoch);
    facts.count(next.shards.len());
    next.apply(&mut replica).unwrap();
    facts.bytes(&shard_bytes(&replica));
    facts.bytes(&bytes(&arena));

    // A tracked arena replays deltas too.
    let mut copy = TrackedArena::new(4 * s, s).unwrap();
    copy.apply(&key).unwrap();
    copy.apply(&next).unwrap();
    facts.bytes(&bytes(&copy));
    facts.bytes(&bytes(&arena));
    facts.push(copy.apply(&next));
});

observe!(bad_geometry_and_bounds_are_typed_errors, facts, {
    let s = shard();
    facts.push(TrackedArena::new(4 * s, s / 2).err());
    facts.flag(TrackedArena::new(0, s).is_err());
    facts.flag(TrackedArena::new(s, 3 * s).is_err());
    let mut a = TrackedArena::new(s + 1, s).unwrap();
    facts.count(a.shard_count());
    facts.push(a.write(s, &[1, 2]));
    let other = TrackedArena::new(2 * s, s).unwrap().keyframe().unwrap();
    facts.push(a.apply(&other));
    let delta = a.checkpoint().unwrap();
    facts.push(a.restore(&delta));
});

observe!(a_rejected_capture_hands_the_image_back_for_retry, facts, {
    let s = shard();
    let mut arena = TrackedArena::new(4 * s, s).unwrap();
    arena.write(s, &[1]).unwrap();
    // Too small for a keyframe of four shards.
    let mut small = FlightRecorder::new(RecorderConfig {
        snapshot_image_bytes: s,
        ..RecorderConfig::small()
    })
    .unwrap();
    let capture = arena.capture(&mut small, 0, 10);
    facts.push(&capture);
    if let Err(TrackedArenaError::NotRecorded { image, .. }) = capture {
        facts.flag(image.keyframe);
        facts.count(image.epoch);
        let mut big = FlightRecorder::new(RecorderConfig {
            snapshot_slots: 8,
            snapshot_image_bytes: 4 * (s + 4) + 128,
            ..RecorderConfig::small()
        })
        .unwrap();
        big.capture_snapshot(0, &image.encode()).unwrap();
        arena.write(2 * s, &[2]).unwrap();
        let (_, next) = arena.capture(&mut big, 1, 10).unwrap();
        facts.count(next.epoch);
        let rebuilt = rebuild_arena(
            [image.encode(), next.encode()].iter().map(Vec::as_slice),
            64,
        )
        .unwrap();
        facts.bytes(&shard_bytes(&rebuilt));
        facts.bytes(&bytes(&arena));
    }
});

observe!(
    shared_checkpoints_preserve_old_bytes_and_refresh_only_dirty_shards,
    facts,
    {
        let s = shard();
        let mut arena = TrackedArena::new(3 * s, s).unwrap();
        arena.write(s, &[7]).unwrap();
        let first = arena.checkpoint_shared().unwrap();
        facts.count(first.delta().shards.len());
        // SAFETY: in bounds of the live mapping, outside any borrowed slice.
        unsafe {
            arena.as_mut_ptr().add(s).write_volatile(9);
        }
        let second = arena.checkpoint_shared().unwrap();
        facts.count(second.shared_with(&first));
        facts.count(second.shard(1).unwrap()[0]);
        facts.count(first.shard(1).unwrap()[0]);
        let quiet = arena.checkpoint_shared().unwrap();
        facts.count(quiet.shared_with(&second));
        facts.flag(quiet.delta().shards.is_empty());
        arena.restore(&first.keyframe()).unwrap();
        facts.count(arena.checkpoint_shared().unwrap().shard(1).unwrap()[0]);
        arena.write(0, &[8]).unwrap();
        arena.checkpoint().unwrap();
        let last = arena.checkpoint_shared().unwrap();
        drop(arena);
        facts.count(last.shard(0).unwrap()[0]);
        facts.count(second.shard(1).unwrap()[0]);
    }
);
