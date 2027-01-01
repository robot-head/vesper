//! Domain 6: Lexical Regions & Tiled Columnar Memory (optimal Rust baseline).
//! Uses a zero-heap-allocation stack/arena open-addressing flat hash table and
//! a 64-byte aligned 8-wide AoSoA tiled layout (`EventTile8`) matching Vesper's
//! `tiled(8)` hot/cold columnar layout.

use crate::common::{mix_checksum, mix_word, next_u64};

const REGION_TABLE_CAP: usize = 1024;
const REGION_SLOTS: usize = 2048;
const REGION_SLOT_MASK: usize = REGION_SLOTS - 1;
const REGION_OPS: u64 = 2048;
const REGION_KEY_MASK: u64 = 511;
const REGION_OP_MASK: u64 = 7;
const REGION_DELETE_SLOT: u64 = 7;
const SLOT_EMPTY: u16 = 0;
const SLOT_TOMB: u16 = u16::MAX;

const TILED_ROWS: usize = 4096;
const TILE_WIDTH: usize = 8;
const TILE_COUNT: usize = TILED_ROWS / TILE_WIDTH;
const TILED_PASSES: u64 = 4;
const TILED_GATE_STEP: u64 = 8;
const HOT_LATENCY_MASK: u64 = 0xff;
const HOT_LATENCY_SHIFT: u32 = 16;
const HOT_ALERT_THRESHOLD: u64 = 32;

struct ArenaFlatTable {
    keys: [u64; REGION_TABLE_CAP],
    vals: [u64; REGION_TABLE_CAP],
    hashes: [u64; REGION_TABLE_CAP],
    slots: [u16; REGION_SLOTS],
    len: usize,
}

impl ArenaFlatTable {
    #[inline(always)]
    fn new() -> Self {
        Self {
            keys: [0; REGION_TABLE_CAP],
            vals: [0; REGION_TABLE_CAP],
            hashes: [0; REGION_TABLE_CAP],
            slots: [SLOT_EMPTY; REGION_SLOTS],
            len: 0,
        }
    }

    #[inline(always)]
    fn find_slot(&self, key: u64, hash: u64) -> Option<usize> {
        let mut idx = (hash as usize) & REGION_SLOT_MASK;
        loop {
            let s = self.slots[idx];
            if s == SLOT_EMPTY {
                return None;
            }
            if s != SLOT_TOMB {
                let entry = (s - 1) as usize;
                if self.hashes[entry] == hash && self.keys[entry] == key {
                    return Some(idx);
                }
            }
            idx = (idx + 1) & REGION_SLOT_MASK;
        }
    }

    #[inline(always)]
    fn slot_of_entry(&self, hash: u64, target_slot_val: u16) -> usize {
        let mut idx = (hash as usize) & REGION_SLOT_MASK;
        loop {
            let s = self.slots[idx];
            if s == target_slot_val || s == SLOT_EMPTY {
                return idx;
            }
            idx = (idx + 1) & REGION_SLOT_MASK;
        }
    }

    #[inline(always)]
    fn try_insert(&mut self, key: u64, val: u64) -> Result<Option<u64>, u64> {
        let hash = mix_word(key);
        if let Some(slot_idx) = self.find_slot(key, hash) {
            let entry = (self.slots[slot_idx] - 1) as usize;
            let prev = self.vals[entry];
            self.vals[entry] = val;
            return Ok(Some(prev));
        }
        if self.len >= REGION_TABLE_CAP {
            return Err(val);
        }
        let entry = self.len;
        self.keys[entry] = key;
        self.vals[entry] = val;
        self.hashes[entry] = hash;
        self.len += 1;

        let mut idx = (hash as usize) & REGION_SLOT_MASK;
        loop {
            let s = self.slots[idx];
            if s == SLOT_EMPTY || s == SLOT_TOMB {
                self.slots[idx] = (entry + 1) as u16;
                break;
            }
            idx = (idx + 1) & REGION_SLOT_MASK;
        }
        Ok(None)
    }

    #[inline(always)]
    fn get(&self, key: u64) -> Option<u64> {
        let hash = mix_word(key);
        let slot_idx = self.find_slot(key, hash)?;
        let entry = (self.slots[slot_idx] - 1) as usize;
        Some(self.vals[entry])
    }

    #[inline(always)]
    fn remove(&mut self, key: u64) -> Option<u64> {
        let hash = mix_word(key);
        let slot_idx = self.find_slot(key, hash)?;
        let entry = (self.slots[slot_idx] - 1) as usize;
        let removed_val = self.vals[entry];
        self.slots[slot_idx] = SLOT_TOMB;
        let last = self.len - 1;
        if entry != last {
            let last_hash = self.hashes[last];
            let last_slot = self.slot_of_entry(last_hash, (last + 1) as u16);
            self.slots[last_slot] = (entry + 1) as u16;
            self.keys[entry] = self.keys[last];
            self.vals[entry] = self.vals[last];
            self.hashes[entry] = last_hash;
        }
        self.len -= 1;
        Some(removed_val)
    }
}

pub fn bench_region_arena_table(seed: u64) -> u64 {
    let mut table = ArenaFlatTable::new();
    let mut rng = seed;
    let mut acc = 0u64;

    for step in 0..REGION_OPS {
        let draw = next_u64(&mut rng);
        let key = draw & REGION_KEY_MASK;
        let kind = step & REGION_OP_MASK;
        if kind == REGION_DELETE_SLOT {
            let removed = table.remove(key).unwrap_or(0);
            acc = mix_checksum(acc, removed);
        } else if (kind & 1) == 0 {
            let val = mix_word(draw ^ step);
            let prev = match table.try_insert(key, val) {
                Ok(Some(old)) => old,
                Ok(None) => 0,
                Err(rejected) => rejected,
            };
            acc = mix_checksum(acc, prev ^ val);
        } else {
            let hit = table.get(key).unwrap_or(0);
            acc = mix_checksum(acc, hit);
        }
    }

    let count = table.len as u64;
    let mut entry_xor = 0u64;
    for idx in 0..table.len {
        entry_xor ^= mix_word(table.keys[idx].wrapping_add(table.vals[idx]));
    }
    let steady = 1u64;
    mix_checksum(mix_checksum(acc, count ^ steady), entry_xor)
}

#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct EventTile8 {
    // Hot 64-byte cache lines grouped contiguously per 8-row tile.
    timestamp: [u64; TILE_WIDTH],
    latency: [u64; TILE_WIDTH],
    // Cold columns isolated in trailing cache lines of the tile.
    trace_id: [u64; TILE_WIDTH],
    attributes: [u64; TILE_WIDTH],
}

impl EventTile8 {
    const fn zeroed() -> Self {
        Self {
            timestamp: [0; TILE_WIDTH],
            latency: [0; TILE_WIDTH],
            trace_id: [0; TILE_WIDTH],
            attributes: [0; TILE_WIDTH],
        }
    }
}

pub fn bench_tiled_columnar_scan(seed: u64) -> u64 {
    let mut tiles = [EventTile8::zeroed(); TILE_COUNT];
    let mut rng = seed;
    for (tile_idx, tile) in tiles.iter_mut().enumerate() {
        let base_row = tile_idx * TILE_WIDTH;
        for lane in 0..TILE_WIDTH {
            let idx = (base_row + lane) as u64;
            let r0 = next_u64(&mut rng);
            let r1 = next_u64(&mut rng);
            tile.timestamp[lane] = idx
                .wrapping_mul(TILED_PASSES)
                .wrapping_add(r0 & HOT_LATENCY_MASK);
            tile.latency[lane] = r0 >> HOT_LATENCY_SHIFT;
            tile.trace_id[lane] = r1;
            tile.attributes[lane] = mix_word(r0 ^ r1);
        }
    }

    let mut acc = 0u64;
    for pass in 0..TILED_PASSES {
        let window_gate = HOT_ALERT_THRESHOLD.wrapping_add(pass.wrapping_mul(TILED_GATE_STEP));
        let mut hot_sum = 0u64;
        let mut cold_hits = 0u64;
        for tile in &tiles {
            for lane in 0..TILE_WIDTH {
                let ts = tile.timestamp[lane];
                let lat = tile.latency[lane];
                let bucket = lat & HOT_LATENCY_MASK;
                hot_sum = hot_sum.wrapping_add(ts ^ bucket);
                if bucket < window_gate {
                    cold_hits ^= tile.trace_id[lane];
                }
            }
        }
        acc = mix_checksum(acc, hot_sum ^ cold_hits);
    }
    acc
}
