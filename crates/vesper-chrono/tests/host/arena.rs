//! Copy-on-write shard checkpoints of a sharded arena (§31.1 item 2):
//! checkpoints share shards, the first write after one copies only that
//! shard, restores bring old contents back, and incremental deltas replay
//! onto the previous state and survive a snapshot-epoch round trip.

pub mod verdict;
use verdict::observe;
use vesper_chrono::arena::{
    ARENA_DELTA_MAGIC, ArenaDelta, ShardArena, capture_arena_epoch, probe_write_tracking,
    rebuild_arena,
};
use vesper_chrono::{
    Bundle, BundleKey, BundleLimits, FlightRecorder, RecorderConfig, RedactionPolicy,
};

const SHARD: usize = 4096;

fn read(a: &ShardArena, offset: usize, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    a.read(offset, &mut out).unwrap();
    out
}

observe!(checkpoints_share_shards_and_writes_copy_one_shard, facts, {
    let mut a = ShardArena::new(64 * SHARD + 100, SHARD).unwrap();
    facts.count(a.shard_count());
    a.write(10, b"hello").unwrap();
    a.write(SHARD * 3 - 2, b"span").unwrap(); // crosses shards 2 and 3
    facts.push(a.dirty());
    let c1 = a.checkpoint();
    facts.count(c1.epoch);
    facts.push(&c1.dirty);
    facts.flag(a.dirty().is_empty());
    // A checkpoint copies nothing: every shard is shared.
    facts.count(c1.shared_with(&a));
    let copies = a.stats().shard_copies;

    a.write(20, b"world").unwrap();
    facts.count(copies);
    facts.count(a.stats().shard_copies);
    a.write(30, b"again").unwrap();
    facts.count(a.stats().shard_copies);
    facts.count(c1.shared_with(&a));
    facts.push(&c1.shard(0).unwrap()[20..25]);
    facts.bytes(&read(&a, 20, 5));

    let c2 = a.checkpoint();
    facts.push(&c2.dirty);
    a.write(64 * SHARD + 95, b"tail!").unwrap();
    facts.flag(a.write(64 * SHARD + 96, b"tail!").is_err());
    facts.push(a.write(usize::MAX, b"x"));

    a.restore(&c1).unwrap();
    facts.bytes(&read(&a, 10, 5));
    facts.push(read(&a, 20, 5));
    facts.bytes(&read(&a, SHARD * 3 - 2, 4));
    facts.push(read(&a, 64 * SHARD + 95, 5));
    facts.count(a.epoch());
    facts.flag(a.dirty().is_empty());
    a.restore(&c2).unwrap();
    facts.bytes(&read(&a, 30, 5));
    let other = ShardArena::new(SHARD, SHARD).unwrap();
    let mut other = other;
    facts.push(other.restore(&c1));
});

observe!(deltas_replay_epochs_onto_a_replica, facts, {
    let mut live = ShardArena::new(16 * SHARD, SHARD).unwrap();
    let mut replica = ShardArena::new(16 * SHARD, SHARD).unwrap();
    let mut deltas = Vec::new();
    for epoch in 0..5u8 {
        for k in 0..3usize {
            let offset = ((epoch as usize * 5 + k * 7) % 16) * SHARD + k;
            live.write(offset, &[epoch + 1; 9]).unwrap();
        }
        let c = live.checkpoint();
        let d = c.delta();
        facts.count(d.shards.len());
        facts.count(c.dirty.len());
        let bytes = d.encode();
        facts.bytes(&bytes[..8]);
        facts.bytes(&ARENA_DELTA_MAGIC);
        // Incremental: only the dirty shards are in the image.
        facts.count(bytes.len());
        deltas.push(bytes);
    }
    for bytes in &deltas {
        let d = ArenaDelta::decode(bytes, 16).unwrap();
        d.apply(&mut replica).unwrap();
        replica.checkpoint();
    }
    facts.bytes(&read(&replica, 0, 16 * SHARD));
    facts.bytes(&read(&live, 0, 16 * SHARD));
    // Out of order, wrong shape, damaged and truncated deltas are rejected.
    let mut fresh = ShardArena::new(16 * SHARD, SHARD).unwrap();
    facts.push(
        ArenaDelta::decode(&deltas[1], 16)
            .unwrap()
            .apply(&mut fresh),
    );
    let mut small = ShardArena::new(8 * SHARD, SHARD).unwrap();
    facts.push(
        ArenaDelta::decode(&deltas[0], 16)
            .unwrap()
            .apply(&mut small),
    );
    let d = &deltas[0];
    for i in (0..d.len()).step_by(97) {
        let mut bad = d.clone();
        bad[i] ^= 4;
        facts.flag(ArenaDelta::decode(&bad, 16).is_err());
    }
    for n in [0, 8, 40, d.len() - 1] {
        facts.flag(ArenaDelta::decode(&d[..n], 16).is_err());
    }
    facts.push(ArenaDelta::decode(d, 1).err());
    // A forged delta naming a shard twice or past the end (valid digest).
    let forged = ArenaDelta {
        keyframe: false,
        epoch: 1,
        len: (16 * SHARD) as u64,
        shard_len: SHARD as u32,
        shards: vec![(3, vec![0; SHARD]), (3, vec![1; SHARD])],
    };
    facts.push(ArenaDelta::decode(&forged.encode(), 16));
    let forged = ArenaDelta {
        shards: vec![(16, vec![0; SHARD])],
        ..forged
    };
    facts.push(ArenaDelta::decode(&forged.encode(), 16));
});

observe!(bad_geometry_is_rejected, facts, {
    for (len, shard) in [(0, 4096), (4096, 100), (4096, 32), (4096, 2 << 20)] {
        facts.push(ShardArena::new(len, shard).err());
    }
});

observe!(arena_deltas_are_snapshot_epochs, facts, {
    let mut rec = FlightRecorder::new(RecorderConfig {
        snapshot_image_bytes: 12 * SHARD,
        ..RecorderConfig::small()
    })
    .unwrap();
    let mut a = ShardArena::new(8 * SHARD, SHARD).unwrap();
    a.write(5, b"epoch one").unwrap();
    let e1 = capture_arena_epoch(&mut rec, 10, &a.checkpoint(), 8).unwrap();
    a.write(3 * SHARD, b"epoch two").unwrap();
    let e2 = capture_arena_epoch(&mut rec, 20, &a.checkpoint(), 8).unwrap();
    let key = BundleKey::new([9; 32]);
    let bytes = Bundle::export(&rec, &RedactionPolicy::new(), b"", &key).unwrap();
    let bundle = Bundle::open(&bytes, &key, &BundleLimits::default()).unwrap();
    let mut replica = ShardArena::new(8 * SHARD, SHARD).unwrap();
    for id in [e1, e2] {
        let s = bundle.snapshots.iter().find(|s| s.epoch_id == id).unwrap();
        ArenaDelta::decode(&s.image, 8)
            .unwrap()
            .apply(&mut replica)
            .unwrap();
        replica.checkpoint();
    }
    facts.bytes(&read(&replica, 0, 8 * SHARD));
    facts.bytes(&read(&a, 0, 8 * SHARD));
});

observe!(kernel_write_tracking_is_probed_and_reported, facts, {
    let probes = probe_write_tracking();
    // Exactly the host mechanism is used, and it was exercised for real.
    facts.flag(cfg!(windows));
    facts.flag(cfg!(target_os = "linux"));
    facts.count(probes.len());
    for p in &probes {
        facts.push(p.mechanism);
        facts.flag(p.used);
        facts.flag(p.exercised);
        facts.push(p.host_permits);
        println!(
            "{:?}: permits={:?} exercised={} {}",
            p.mechanism, p.host_permits, p.exercised, p.detail
        );
    }
});

observe!(
    keyframes_keep_the_newest_state_rebuildable_after_slot_eviction,
    facts,
    {
        const SLOTS: usize = 4;
        let mut rec = FlightRecorder::new(RecorderConfig {
            snapshot_slots: SLOTS,
            snapshot_image_bytes: 16 * SHARD + 4096,
            ..RecorderConfig::small()
        })
        .unwrap();
        let mut a = ShardArena::new(8 * SHARD, SHARD).unwrap();
        // Shard 7 is written only in epoch 1, whose image is evicted below.
        a.write(7 * SHARD, b"only in epoch one").unwrap();
        let mut ids = Vec::new();
        for epoch in 1..=11u64 {
            if epoch > 1 {
                a.write((epoch as usize % 7) * SHARD + 3, &epoch.to_le_bytes())
                    .unwrap();
            }
            let c = a.checkpoint();
            facts.count(c.epoch);
            ids.push(capture_arena_epoch(&mut rec, epoch * 10, &c, SLOTS as u64).unwrap());
        }
        let key = BundleKey::new([3; 32]);
        let bytes = Bundle::export(&rec, &RedactionPolicy::new(), b"", &key).unwrap();
        let bundle = Bundle::open(&bytes, &key, &BundleLimits::default()).unwrap();
        let mut kept: Vec<_> = bundle.snapshots.iter().collect();
        kept.sort_by_key(|s| s.epoch_id);
        facts.count(kept.len());
        let images: Vec<&[u8]> = kept.iter().map(|s| s.image.as_slice()).collect();
        let rebuilt = rebuild_arena(images.iter().copied(), 8).unwrap();
        facts.bytes(&read(&rebuilt, 0, 8 * SHARD));
        facts.bytes(&read(&a, 0, 8 * SHARD));
        facts.bytes(&read(&rebuilt, 7 * SHARD, 17));
        // Deltas alone, without their keyframe, cannot be rebuilt.
        let deltas: Vec<&[u8]> = images
            .iter()
            .copied()
            .filter(|b| !ArenaDelta::decode(b, 8).unwrap().keyframe)
            .collect();
        facts.push(rebuild_arena(deltas.iter().copied(), 8).unwrap_err());
        let c = a.checkpoint();
        facts.push(capture_arena_epoch(&mut rec, 999, &c, 0).unwrap_err());
        // A keyframe applies onto an arena at any epoch.
        let mut other = ShardArena::new(8 * SHARD, SHARD).unwrap();
        other.write(0, b"stale").unwrap();
        other.checkpoint();
        other.checkpoint();
        c.keyframe().apply(&mut other).unwrap();
        facts.bytes(&read(&other, 0, 8 * SHARD));
        facts.bytes(&read(&a, 0, 8 * SHARD));
    }
);
