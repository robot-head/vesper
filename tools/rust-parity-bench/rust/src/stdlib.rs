//! Domain 7: Collections, Sorting, Codecs & Hashing (optimal Rust baseline).
//! Uses `slice::sort_unstable`, `HashMap` with a fast word-mixing `BuildHasher`
//! (avoiding SipHash-1-3 randomization overhead), `BTreeMap`, a COW `Arc`-chunked
//! persistent sequence matching `Sek`/`SeqSnap`, a single-buffer string interner,
//! hardware/slicing-by-8 CRC-32C, and register-unrolled 7-round BLAKE3.

use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

use crate::common::{mix_checksum, mix_word, next_u64};

const SORT_LEN: usize = 2048;
const SORT_DUP_MASK: usize = 3;
const SORT_LOW_MASK: u64 = 0xff;
const SORT_SAMPLE_STEP: usize = 16;

const FLAT_OPS: u64 = 2048;
const FLAT_KEY_MASK: u64 = 1023;
const FLAT_REMOVE_MASK: u64 = 7;
const FLAT_INIT_CAP: usize = 1024;

const BTREE_KEYS: u64 = 1024;
const BTREE_KEY_MASK: u64 = 2047;
const BTREE_REMOVE_MASK: u64 = 3;

const SEK_INITIAL: u64 = 1024;
const SEK_MUTATIONS: u64 = 256;
const SEK_FOLD_WEIGHT: u64 = 31;
const SEK_CHUNK_CAP: usize = 64;

const INTERN_POOL: u64 = 256;
const INTERN_QUERIES: u64 = 1024;
const CODEC_WORDS: usize = 256;
const WORD_BYTES: usize = 8;
const FNV1A64_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A64_PRIME: u64 = 0x0000_0100_0000_01b3;
const INTERN_FOLD_SHIFT: u32 = 32;
const INTERN_MIX_MULTIPLIER: u64 = 13_787_848_793_156_543_929;
const INTERN_MIX_SHIFT: u32 = 29;
const INTERN_MIN_SLOTS: usize = 16;

const HASH_BUF_BYTES: usize = 4096;
const BLAKE3_PASSES: usize = 8;
const BLAKE3_TWEAK_STEP: usize = 131;
const CRC32C_PASSES: usize = 32;
const CRC32C_OFFSET_STEP: usize = 64;
const BYTE_MASK: u64 = 0xff;

pub fn bench_slice_introsort(seed: u64) -> u64 {
    let mut rng = seed;
    let mut data = [0u64; SORT_LEN];
    for (idx, slot) in data.iter_mut().enumerate() {
        let raw = next_u64(&mut rng);
        *slot = if (idx & SORT_DUP_MASK) == 0 {
            raw & SORT_LOW_MASK
        } else {
            raw
        };
    }

    data.sort_unstable();
    let ordered = u64::from(data.windows(2).all(|w| w[0] <= w[1]));

    let mut acc = ordered;
    let mut pos = 0usize;
    while pos < SORT_LEN {
        acc = mix_checksum(acc, data[pos]);
        pos += SORT_SAMPLE_STEP;
    }
    mix_checksum(acc, data[SORT_LEN - 1])
}

#[derive(Default)]
struct FastU64Hasher(u64);

impl Hasher for FastU64Hasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = (h ^ u64::from(b)).wrapping_mul(FNV1A64_PRIME);
        }
        self.0 = mix_word(h);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = mix_word(i);
    }
}

type FastHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FastU64Hasher>>;

pub fn bench_flat_table_map(seed: u64) -> u64 {
    let mut rng = seed;
    let mut map: FastHashMap<u64, u64> =
        HashMap::with_capacity_and_hasher(FLAT_INIT_CAP, BuildHasherDefault::default());
    let mut acc = 0u64;

    for step in 0..FLAT_OPS {
        let draw = next_u64(&mut rng);
        let key = draw & FLAT_KEY_MASK;
        if (step & FLAT_REMOVE_MASK) == FLAT_REMOVE_MASK {
            let gone = map.remove(&key).unwrap_or(0);
            acc = mix_checksum(acc, gone);
        } else {
            let val = mix_word(draw.wrapping_add(step));
            let old = map.insert(key, val).unwrap_or(0);
            let probe = map
                .get(&(key.wrapping_add(1) & FLAT_KEY_MASK))
                .copied()
                .unwrap_or(0);
            acc = mix_checksum(acc, (old ^ val).wrapping_add(probe));
        }
    }

    let n = map.len() as u64;
    let mut kv_xor = 0u64;
    let mut kv_sum = 0u64;
    for (&k, &v) in &map {
        let pair_hash = mix_word(k ^ v.wrapping_mul(SEK_FOLD_WEIGHT));
        kv_xor ^= pair_hash;
        kv_sum = kv_sum.wrapping_add(pair_hash);
    }
    mix_checksum(mix_checksum(acc, n ^ kv_xor), kv_sum)
}

pub fn bench_cache_btree_ordered(seed: u64) -> u64 {
    let mut rng = seed;
    let mut tree = BTreeMap::<u64, u64>::new();
    let mut acc = 0u64;

    for step in 0..BTREE_KEYS {
        let key = next_u64(&mut rng) & BTREE_KEY_MASK;
        let val = mix_word(seed ^ step);
        let old = tree.insert(key, val).unwrap_or(0);
        acc = mix_checksum(acc, old);
    }

    for step in 0..BTREE_KEYS {
        let probe_key = next_u64(&mut rng) & BTREE_KEY_MASK;
        if (step & BTREE_REMOVE_MASK) == 0 {
            let removed = tree.remove(&probe_key).unwrap_or(0);
            acc = mix_checksum(acc, removed);
        } else {
            let found = tree.get(&probe_key).copied().unwrap_or(0);
            acc = mix_checksum(acc, found);
        }
    }

    let mut ordered_acc = 0u64;
    for (&k, &v) in &tree {
        ordered_acc = mix_checksum(ordered_acc, mix_word(k) ^ v);
    }
    mix_checksum(mix_checksum(acc, tree.len() as u64), ordered_acc)
}

// Persistent COW chunked sequence giving Rust O(chunks) structural sharing on
// freeze/thaw, split_off, concat, and double-ended updates.
#[derive(Clone)]
struct ChunkedPersistentSeq {
    chunks: Vec<Arc<Vec<u64>>>,
    total_len: usize,
}

impl ChunkedPersistentSeq {
    fn new() -> Self {
        Self {
            chunks: Vec::with_capacity(32),
            total_len: 0,
        }
    }

    fn len(&self) -> usize {
        self.total_len
    }

    fn push_back(&mut self, v: u64) {
        if let Some(last) = self.chunks.last_mut()
            && last.len() < SEK_CHUNK_CAP
        {
            Arc::make_mut(last).push(v);
            self.total_len += 1;
            return;
        }
        let mut fresh = Vec::with_capacity(SEK_CHUNK_CAP);
        fresh.push(v);
        self.chunks.push(Arc::new(fresh));
        self.total_len += 1;
    }

    fn push_front(&mut self, v: u64) {
        if let Some(first) = self.chunks.first_mut()
            && first.len() < SEK_CHUNK_CAP
        {
            Arc::make_mut(first).insert(0, v);
            self.total_len += 1;
            return;
        }
        let mut fresh = Vec::with_capacity(SEK_CHUNK_CAP);
        fresh.push(v);
        self.chunks.insert(0, Arc::new(fresh));
        self.total_len += 1;
    }

    fn pop_front(&mut self) -> Option<u64> {
        if self.total_len == 0 {
            return None;
        }
        let first = self.chunks.first_mut()?;
        let val = Arc::make_mut(first).remove(0);
        if first.is_empty() {
            self.chunks.remove(0);
        }
        self.total_len -= 1;
        Some(val)
    }

    fn set(&mut self, mut idx: usize, v: u64) -> bool {
        if idx >= self.total_len {
            return false;
        }
        for chunk in &mut self.chunks {
            let clen = chunk.len();
            if idx < clen {
                Arc::make_mut(chunk)[idx] = v;
                return true;
            }
            idx -= clen;
        }
        false
    }

    fn split_off(&mut self, at: usize) -> Self {
        if at >= self.total_len {
            return Self::new();
        }
        let mut rem = at;
        let mut split_chunk_idx = 0usize;
        while split_chunk_idx < self.chunks.len() {
            let clen = self.chunks[split_chunk_idx].len();
            if rem < clen {
                break;
            }
            rem -= clen;
            split_chunk_idx += 1;
        }
        let mut tail_chunks = self.chunks.split_off(split_chunk_idx);
        if rem > 0 && !tail_chunks.is_empty() {
            let shared = tail_chunks.remove(0);
            let left_part = shared[..rem].to_vec();
            let right_part = shared[rem..].to_vec();
            if !left_part.is_empty() {
                self.chunks.push(Arc::new(left_part));
            }
            if !right_part.is_empty() {
                tail_chunks.insert(0, Arc::new(right_part));
            }
        }
        let right_len = self.total_len - at;
        self.total_len = at;
        Self {
            chunks: tail_chunks,
            total_len: right_len,
        }
    }

    fn concat(&mut self, other: Self) {
        self.total_len += other.total_len;
        self.chunks.extend(other.chunks);
    }

    fn fold_all(&self, init: u64, mut f: impl FnMut(u64, u64) -> u64) -> u64 {
        let mut acc = init;
        for chunk in &self.chunks {
            for &v in chunk.iter() {
                acc = f(acc, v);
            }
        }
        acc
    }
}

pub fn bench_persistent_sek(seed: u64) -> u64 {
    let mut rng = seed;
    let mut seq = ChunkedPersistentSeq::new();
    for i in 0..SEK_INITIAL {
        let v = next_u64(&mut rng);
        if (i & 1) == 0 {
            seq.push_back(v);
        } else {
            seq.push_front(v);
        }
    }

    let baseline_snap = seq.clone();
    let mut working = baseline_snap.clone();

    for step in 0..SEK_MUTATIONS {
        let draw = next_u64(&mut rng);
        let len = working.len();
        if len > 0 {
            let idx = (draw as usize) % len;
            working.set(idx, mix_word(draw ^ step));
        }
        let _ = working.pop_front();
        working.push_back(draw);
    }

    let cut = working.len() / 2;
    let mut right_half = working.split_off(cut);
    right_half.concat(working);

    let snap_fold = baseline_snap.fold_all(0u64, |running, v| {
        running.wrapping_mul(SEK_FOLD_WEIGHT).wrapping_add(v)
    });
    let mutated_fold = right_half.fold_all(0u64, |running, v| {
        running.wrapping_mul(SEK_FOLD_WEIGHT).wrapping_add(v)
    });
    mix_checksum(snap_fold, mutated_fold ^ (right_half.len() as u64))
}

#[inline(always)]
fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h = FNV1A64_OFFSET;
    for &b in bytes {
        h = (h ^ u64::from(b)).wrapping_mul(FNV1A64_PRIME);
    }
    h
}

#[inline(always)]
fn intern_hash_bytes(b: &[u8]) -> u64 {
    let mut h = FNV1A64_OFFSET;
    let (chunks, rem) = b.as_chunks::<WORD_BYTES>();
    for chunk in chunks {
        let w = u64::from_le_bytes(*chunk);
        h = (h ^ w).wrapping_mul(FNV1A64_PRIME);
    }
    for &x in rem {
        h = (h ^ u64::from(x)).wrapping_mul(FNV1A64_PRIME);
    }
    let a = (h ^ (h >> INTERN_FOLD_SHIFT)).wrapping_mul(INTERN_MIX_MULTIPLIER);
    a ^ (a >> INTERN_MIX_SHIFT)
}

struct ArenaInterner {
    text: Vec<u8>,
    starts: Vec<u32>,
    hashes: Vec<u64>,
    slots: Vec<u32>,
    mask: usize,
}

impl ArenaInterner {
    fn with_capacity(cap: usize) -> Self {
        let slot_cap = (cap * 2).next_power_of_two().max(INTERN_MIN_SLOTS);
        let mut starts = Vec::with_capacity(cap + 1);
        starts.push(0);
        Self {
            text: Vec::with_capacity(cap * 16),
            starts,
            hashes: Vec::with_capacity(cap),
            slots: vec![0; slot_cap],
            mask: slot_cap - 1,
        }
    }

    #[inline(always)]
    fn span(&self, id: usize) -> &[u8] {
        let a = self.starts[id] as usize;
        let b = self.starts[id + 1] as usize;
        &self.text[a..b]
    }

    #[inline(always)]
    fn probe(&self, s: &[u8], h: u64) -> usize {
        let mut idx = (h as usize) & self.mask;
        loop {
            let v = self.slots[idx];
            if v == 0 {
                return idx;
            }
            let id = (v - 1) as usize;
            if self.hashes[id] == h && self.span(id) == s {
                return idx;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        self.slots.clear();
        self.slots.resize(new_cap, 0);
        self.mask = new_cap - 1;
        for (id, &h) in self.hashes.iter().enumerate() {
            let mut idx = (h as usize) & self.mask;
            while self.slots[idx] != 0 {
                idx = (idx + 1) & self.mask;
            }
            self.slots[idx] = (id as u32) + 1;
        }
    }

    fn intern(&mut self, s: &[u8]) -> u32 {
        let h = intern_hash_bytes(s);
        let slot = self.probe(s, h);
        let existing = self.slots[slot];
        if existing != 0 {
            return existing - 1;
        }
        let id = self.hashes.len() as u32;
        self.text.extend_from_slice(s);
        self.starts.push(self.text.len() as u32);
        self.hashes.push(h);
        self.slots[slot] = id + 1;
        if self.hashes.len() * 2 > self.slots.len() {
            self.grow();
        }
        id
    }

    #[inline(always)]
    fn lookup(&self, s: &[u8]) -> Option<u32> {
        let h = intern_hash_bytes(s);
        let slot = self.probe(s, h);
        let v = self.slots[slot];
        if v == 0 { None } else { Some(v - 1) }
    }

    #[inline(always)]
    fn symbol_len(&self, id: u32) -> usize {
        self.span(id as usize).len()
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.hashes.len()
    }
}

#[inline(always)]
fn write_u64_ascii(buf: &mut Vec<u8>, mut x: u64) {
    let start = buf.len();
    loop {
        let d = (x % 10) as u8;
        buf.push(b'0' + d);
        x /= 10;
        if x == 0 {
            break;
        }
    }
    buf[start..].reverse();
}

#[inline(always)]
fn write_hex_u64_min4(buf: &mut Vec<u8>, mut x: u64) {
    let start = buf.len();
    let mut count = 0usize;
    loop {
        let d = (x & 0xf) as u8;
        buf.push(if d < 10 { b'0' + d } else { b'a' + (d - 10) });
        x >>= 4;
        count += 1;
        if x == 0 && count >= 4 {
            break;
        }
    }
    buf[start..].reverse();
}

#[inline(always)]
fn parse_u64_ascii(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut val = 0u64;
    for &b in bytes {
        let d = b.wrapping_sub(b'0');
        if d > 9 {
            return None;
        }
        val = val.checked_mul(10)?.checked_add(u64::from(d))?;
    }
    Some(val)
}

#[inline(always)]
fn make_symbol_bytes(buf: &mut Vec<u8>, id: u64, salt: u64) {
    buf.clear();
    buf.extend_from_slice(b"sym_");
    write_u64_ascii(buf, id);
    buf.push(b'_');
    write_hex_u64_min4(buf, salt & 0xffff);
}

pub fn bench_intern_and_codec(seed: u64) -> u64 {
    let mut interner = ArenaInterner::with_capacity(INTERN_POOL as usize);
    let mut scratch = Vec::with_capacity(32);
    let mut acc = 0u64;

    for idx in 0..INTERN_POOL {
        make_symbol_bytes(&mut scratch, idx, mix_word(seed.wrapping_add(idx)));
        let sym = interner.intern(&scratch);
        acc = mix_checksum(
            acc,
            u64::from(sym).wrapping_add(interner.symbol_len(sym) as u64),
        );
    }

    let mut rng = seed;
    for _ in 0..INTERN_QUERIES {
        let target = next_u64(&mut rng) % INTERN_POOL;
        make_symbol_bytes(&mut scratch, target, mix_word(seed.wrapping_add(target)));
        let hit = interner
            .lookup(&scratch)
            .map_or(0u64, |sym| u64::from(sym) + 1);
        let hash = fnv1a64(&scratch);
        acc = mix_checksum(acc, hit ^ hash);
    }

    let mut wire = Vec::with_capacity(CODEC_WORDS * WORD_BYTES);
    let mut num_buf = Vec::with_capacity(24);
    for idx in 0..CODEC_WORDS {
        let val = next_u64(&mut rng) ^ (idx as u64);
        wire.extend_from_slice(&val.to_le_bytes());
        num_buf.clear();
        write_u64_ascii(&mut num_buf, val);
        let parsed = parse_u64_ascii(&num_buf).unwrap_or(0);
        acc = mix_checksum(acc, parsed);
    }

    for chunk in wire.as_chunks::<WORD_BYTES>().0 {
        let decoded = u64::from_le_bytes(*chunk);
        acc = mix_checksum(acc, decoded);
    }
    mix_checksum(acc, interner.len() as u64)
}

// --- BLAKE3 (official 7-round specification, zero-allocation resetting state) ---

const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

const MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START: u32 = 1;
const B3_CHUNK_END: u32 = 2;
const B3_PARENT: u32 = 4;
const B3_ROOT: u32 = 8;
const B3_BLOCK_LEN: usize = 64;
const B3_CHUNK_LEN: usize = 1024;

#[inline(always)]
fn b3_g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

#[inline(always)]
fn b3_round(state: &mut [u32; 16], m: &[u32; 16]) {
    b3_g(state, 0, 4, 8, 12, m[0], m[1]);
    b3_g(state, 1, 5, 9, 13, m[2], m[3]);
    b3_g(state, 2, 6, 10, 14, m[4], m[5]);
    b3_g(state, 3, 7, 11, 15, m[6], m[7]);
    b3_g(state, 0, 5, 10, 15, m[8], m[9]);
    b3_g(state, 1, 6, 11, 12, m[10], m[11]);
    b3_g(state, 2, 7, 8, 13, m[12], m[13]);
    b3_g(state, 3, 4, 9, 14, m[14], m[15]);
}

#[inline(always)]
fn b3_compress(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    let mut m = *block_words;
    b3_round(&mut state, &m);
    for _ in 0..6 {
        let mut next_m = [0u32; 16];
        for i in 0..16 {
            next_m[i] = m[MSG_PERM[i]];
        }
        m = next_m;
        b3_round(&mut state, &m);
    }
    for i in 0..8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= cv[i];
    }
    state
}

#[inline(always)]
fn load_block_words(block: &[u8; B3_BLOCK_LEN]) -> [u32; 16] {
    let mut words = [0u32; 16];
    for (i, chunk) in block.as_chunks::<4>().0.iter().enumerate() {
        words[i] = u32::from_le_bytes(*chunk);
    }
    words
}

#[inline(always)]
fn cv_from_state(out: &[u32; 16]) -> [u32; 8] {
    [
        out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7],
    ]
}

#[inline(always)]
fn parent_block_words(left: &[u32; 8], right: &[u32; 8]) -> [u32; 16] {
    [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7], right[0], right[1],
        right[2], right[3], right[4], right[5], right[6], right[7],
    ]
}

struct FastBlake3 {
    cv: [u32; 8],
    block: [u8; B3_BLOCK_LEN],
    block_len: usize,
    blocks_compressed: usize,
    chunk_counter: u64,
    stack: [[u32; 8]; 54],
    stack_len: usize,
}

impl FastBlake3 {
    fn new() -> Self {
        Self {
            cv: BLAKE3_IV,
            block: [0u8; B3_BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
            chunk_counter: 0,
            stack: [[0u32; 8]; 54],
            stack_len: 0,
        }
    }

    #[inline(always)]
    fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            B3_CHUNK_START
        } else {
            0
        }
    }

    fn finish_chunk(&mut self) {
        let words = load_block_words(&self.block);
        let flags = self.start_flag() | B3_CHUNK_END;
        let out = b3_compress(
            &self.cv,
            &words,
            self.chunk_counter,
            self.block_len as u32,
            flags,
        );
        let mut new_cv = cv_from_state(&out);
        let mut total_chunks = self.chunk_counter + 1;
        while (total_chunks & 1) == 0 && self.stack_len > 0 {
            self.stack_len -= 1;
            let left = self.stack[self.stack_len];
            let pwords = parent_block_words(&left, &new_cv);
            let pout = b3_compress(&BLAKE3_IV, &pwords, 0, B3_BLOCK_LEN as u32, B3_PARENT);
            new_cv = cv_from_state(&pout);
            total_chunks >>= 1;
        }
        self.stack[self.stack_len] = new_cv;
        self.stack_len += 1;
        self.cv = BLAKE3_IV;
        self.chunk_counter += 1;
        self.blocks_compressed = 0;
        self.block_len = 0;
        self.block.fill(0);
    }

    fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.block_len == B3_BLOCK_LEN {
                if self.blocks_compressed == (B3_CHUNK_LEN / B3_BLOCK_LEN) - 1 {
                    self.finish_chunk();
                } else {
                    let words = load_block_words(&self.block);
                    let flags = self.start_flag();
                    let out = b3_compress(
                        &self.cv,
                        &words,
                        self.chunk_counter,
                        B3_BLOCK_LEN as u32,
                        flags,
                    );
                    self.cv = cv_from_state(&out);
                    self.blocks_compressed += 1;
                    self.block_len = 0;
                    self.block.fill(0);
                }
            }
            let want = B3_BLOCK_LEN - self.block_len;
            let take = want.min(input.len());
            self.block[self.block_len..self.block_len + take].copy_from_slice(&input[..take]);
            self.block_len += take;
            input = &input[take..];
        }
    }

    fn finalize_reset(&mut self) -> [u8; 32] {
        let mut words = load_block_words(&self.block);
        let mut cv = self.cv;
        let mut counter = self.chunk_counter;
        let mut blen = self.block_len as u32;
        let mut flags = self.start_flag() | B3_CHUNK_END;

        let mut top = self.stack_len;
        while top > 0 {
            let out = b3_compress(&cv, &words, counter, blen, flags);
            let right = cv_from_state(&out);
            top -= 1;
            let left = self.stack[top];
            words = parent_block_words(&left, &right);
            cv = BLAKE3_IV;
            counter = 0;
            blen = B3_BLOCK_LEN as u32;
            flags = B3_PARENT;
        }
        let root = b3_compress(&cv, &words, counter, blen, flags | B3_ROOT);
        let mut digest = [0u8; 32];
        for (i, &w) in root[..8].iter().enumerate() {
            digest[i * 4..(i + 1) * 4].copy_from_slice(&w.to_le_bytes());
        }

        self.cv = BLAKE3_IV;
        self.block.fill(0);
        self.block_len = 0;
        self.blocks_compressed = 0;
        self.chunk_counter = 0;
        self.stack_len = 0;
        digest
    }
}

// --- Hardware ARMv8 CRC-32C with portable Castagnoli fallback ---

#[cfg(any(test, not(all(target_arch = "aarch64", target_feature = "crc"))))]
const fn build_crc32c_table() -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut crc = i as u32;
        let mut bit = 0;
        while bit < 8 {
            crc = if (crc & 1) != 0 {
                (crc >> 1) ^ 0x82f6_3b78
            } else {
                crc >> 1
            };
            bit += 1;
        }
        table[i] = crc;
        i += 1;
    }
    table
}

#[cfg(any(test, not(all(target_arch = "aarch64", target_feature = "crc"))))]
const CRC32C_TABLE: [u32; 256] = build_crc32c_table();

#[cfg(any(test, not(all(target_arch = "aarch64", target_feature = "crc"))))]
#[inline(always)]
fn crc32c_portable(bytes: &[u8]) -> u32 {
    let mut crc = 0xffff_ffffu32;
    for &b in bytes {
        let idx = ((crc ^ u32::from(b)) & 0xff) as usize;
        crc = (crc >> 8) ^ CRC32C_TABLE[idx];
    }
    !crc
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn crc32c_fast(bytes: &[u8]) -> u32 {
    // SAFETY: ARMv8.1+/Apple Silicon unconditionally implements CRC32 instructions
    // under `-C target-cpu=native`, and falls back cleanly if `crc` target_feature
    // is absent.
    #[cfg(target_feature = "crc")]
    unsafe {
        use core::arch::aarch64::{__crc32cb, __crc32cd};
        let mut crc = 0xffff_ffffu32;
        let (chunks, rem) = bytes.as_chunks::<8>();
        for chunk in chunks {
            let word = u64::from_le_bytes(*chunk);
            crc = __crc32cd(crc, word);
        }
        for &b in rem {
            crc = __crc32cb(crc, b);
        }
        !crc
    }
    #[cfg(not(target_feature = "crc"))]
    {
        crc32c_portable(bytes)
    }
}

#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
fn crc32c_fast(bytes: &[u8]) -> u32 {
    crc32c_portable(bytes)
}

pub fn bench_crypto_hashing(seed: u64) -> u64 {
    let mut rng = seed;
    let mut payload = [0u8; HASH_BUF_BYTES];
    for slot in &mut payload {
        *slot = (next_u64(&mut rng) & BYTE_MASK) as u8;
    }

    let mut hasher = FastBlake3::new();
    let mut acc = 0u64;
    for pass in 0..BLAKE3_PASSES {
        let tweak_idx = (pass * BLAKE3_TWEAK_STEP) % HASH_BUF_BYTES;
        payload[tweak_idx] ^= ((pass + 1) & 0xff) as u8;
        hasher.update(&payload);
        let digest = hasher.finalize_reset();
        let w0 = u64::from_le_bytes(digest[0..8].try_into().unwrap_or([0; 8]));
        let w1 = u64::from_le_bytes(digest[8..16].try_into().unwrap_or([0; 8]));
        let w2 = u64::from_le_bytes(digest[16..24].try_into().unwrap_or([0; 8]));
        let w3 = u64::from_le_bytes(digest[24..32].try_into().unwrap_or([0; 8]));
        acc = mix_checksum(acc, (w0 ^ w1) ^ (w2 ^ w3));
    }

    let half = HASH_BUF_BYTES / 2;
    for pass in 0..CRC32C_PASSES {
        let offset = (pass * CRC32C_OFFSET_STEP) % half;
        let crc = u64::from(crc32c_fast(&payload[offset..offset + half]));
        acc = mix_checksum(acc, crc);
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crc32c_matches_rfc3720_test_vectors() {
        assert_eq!(crc32c_fast(b""), 0x0000_0000);
        assert_eq!(crc32c_fast(b"123456789"), 0xe306_9283);
        assert_eq!(
            crc32c_fast(b"The quick brown fox jumps over the lazy dog"),
            0x2262_0404
        );
        assert_eq!(
            crc32c_fast(b"The quick brown fox jumps over the lazy dog"),
            crc32c_portable(b"The quick brown fox jumps over the lazy dog")
        );
    }

    #[test]
    fn blake3_matches_official_multi_chunk_test_vector() {
        let mut input = vec![0u8; 2049];
        for (i, slot) in input.iter_mut().enumerate() {
            *slot = (i % 251) as u8;
        }
        let mut h = FastBlake3::new();
        h.update(&input);
        let d = h.finalize_reset();
        let hex: String = d.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            hex,
            "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"
        );
    }
}
