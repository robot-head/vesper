# Packed Book lifetime: rewind, finalization and stale handles (Chapter 1 gaps 10 and 18)

This replay connects the actual arena allocation-book lifetime paths between resolved slot publication, marks, debt refusal, finalization, logical truncation and subsequent handle resolution. No host allocation, memory access or destructor operation is simulated as proven machine behavior.

## Source closure

Base `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`:
- `packages/vesper-alloc/src/lib.ves` blob `5b925e350317edc7f14601ad36babd0b6fbc2b07`: actual Cfg, Chunk, Slot, Mark, Action, Fault, Place, Placed, Book, ByteRange, Stats, Bump.
- `packages/vesper-alloc/src/records.ves` blob `bd2b76b17734946d46dabf66b5c0198cffc633fc`: actual word/flag layout and packed access.
- `packages/vesper-alloc/src/backing.ves` blob `d09fe51284ba232bcb446ed553d8c2210ff6b94d`: actual chunk/slot publication, truncation, placement and release queue helpers.
- `packages/vesper-alloc/src/reclaim.ves` blob `27b4aa3dc5b9ce3ed5975952fb640b1841ab7e94`: actual mark floor/chunk, tip/reclaim/resolve.
- `packages/vesper-alloc/src/marks.ves` blob `86b5ab6bd3df4d3c31f9847164dec46e6b2eeb13`: actual checkpoint, find mark, finalization, commit, reset and finish.
- `packages/vesper-alloc/src/placement.ves` blob `b76265ecc4ddb9ff5499cfd7468dd7aaf708b824`: actual place, spare/fresh, book rewind, region rewind and rewind_at.
- `packages/vesper-alloc/src/allocation.ves` blob `e9ee8d84265ca3b61e829f066094c7236b6cf823`: actual allocation publication and Book allocation sources.
- `packages/vesper-alloc/src/bytes.ves` blob `cab13a02c92dbb286c208146d7acbefce9bcd532`: actual release/take.
- `packages/vesper-alloc/src/config.ves` blob `dae425fb280e6dd391a31c934c7424f8b5ffb521`: actual book_new, stats, take pending, try range.

All selected function bodies and packed records are unchanged, with only concatenated module scope and imports removed. The full closure checks/emits (normal). Kernel compilation of the 939-line full emitted allocation module was killed (exit 137) in the bounded environment. Therefore the Lean file uses the smaller unchanged lifetime closure, removing only the full/fast allocation entry/placement/validation routines (see exact transform below); its actual packed publication `push_slot` remains. This 722-line generated module compiles successfully. The concrete Lean fixture helper `alloc` supplies an already-placed aligned eight-byte region, uses actual push_chunk, set_cursor, pack, push_slot, and constructs the corresponding live-linear count, then all subsequent actual emitted operations execute. It is not a proof of general allocation placement; the independent native replay exercises the full production allocation entry itself.

Interpreting the results as region behavior requires a valid Book: packed rows really describe the intended chunks/allocations, capacities/addresses/lengths and cursor calculations do not wrap, slot/chunk indices and logical lengths are consistent, marks hold actual floors and cursors, serials are unique and nonwrapping until exhaustion, and live_linear/finalize_end accurately summarize the logical live prefix. The exact word-model theorems do not establish these invariants from every allocation operation. The backing must separately execute queued finalizers/releases in order before reusing or releasing bytes. No assertion of actual host free, destructor execution, uniqueness of arbitrary source keys, or all-backend temporal safety.

## Kernel-checked results

Eleven symbolic/model statements, all ordinary standard axioms:
- `resolve_exact`, `no_stale_handle`: actual packed handle validation checks logical length, serial, kind and live/moved/stale state; an out-of-bound or wrongly serialized slot is stale.
- `mark_scan` / `mark_entry`: actual finite scan agrees with last matching serial (or sentinel), under the explicit nonwrapping word bound.
- `finalize_scan` / `finalize_entry`: actual descending loop uses logical truncation, exact live-linearity counter decrement and queue append for nonzero finalizers / nonempty element drops, preserving skip of non-live slots. Entry chooses finalize_end only if the live-linear count is zero. The word model makes no claim that this optimization's supplied bound is valid on arbitrary malformed inputs.
- `debt_refusal_scan` / `rewind_debt_refusal`: with an actual present matching mark, nonzero cached live-linear count, in-range suffix and a positive counted live linear suffix, the actual rewind rejects with that exact debt count and preserves the entire Book unchanged.
- `finalize_one_storage`, `finalize_scan_storage`, `finalized_suffix_stale`: finalizer substage leaves raw packed slots/chunks/marks and serial/epoch unchanged, sets logical slot length to floor, and actual resolver makes every suffix slot at/above that floor stale. This does not assert epoch/cursor updates from the larger rewind on arbitrary inputs; those run in finite concrete controls.

Twenty finite kernel controls cover actual publication of already-placed slots and mark/debt/reclaim chain: nested top-mark rejection, both strict and storage rewind reject live debt, take consumes linear ownership without running its finalizer, exact reused slot/address with fresh serial, stale/incorrect-kind rejection and fresh acceptance, finalization in reverse order, storage variant discards marks, stale range and fresh address after rewind, released tail reclamation and repeated release refusal, old mark stale, reset refusal, forced finish reports abandoned debt and queues drop/release actions. All 31 statements audited; axiom reports are only propext, Classical.choice, Quot.sound. Concrete reduction uses `decide +kernel`, not native proof axioms. Full arbitrary successful rewind composition through cursor/epoch and general allocator invariants are still open.

## Reproduce full source and smaller kernel unit

Official pinned Vesper bootstrap-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`; Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Save the following exact full source as `arena.ves` with final newline.

Full source SHA-256 `524a338c08bf7ca877b6937bf58a70c1fbd0b40331a231423ec6af5d3927fd66`; emitted SHA-256 `918755d4127d984792f6c1c7288b4c9fa416ff6d7bb54ff4778e56abbe3ae212`. The full source check `[]` and emit passed; full generated module compile was killed exit 137 and is not a claimed kernel result. 

```vesper
pub copy struct Cfg {
    initial: u64,
    max_chunk: u64,
    max_reserved: u64,
    max_align: u64,
    max_allocations: u64,
    max_checkpoints: u64,
    retained: u64,
}

pub copy struct Chunk {
    base: u64,
    cap: u64,
    align: u64,
    cursor: u64,
}

pub copy struct Slot {
    serial: u64,
    addr: u64,
    chunk: u64,
    prior: u64,
    start: u64,
    len: u64,
    align: u64,
    kind: u64,
    st: u64,
    fin: u64,
    lin: bool,
    elems: bool,
    elen: u64,
    ecap: u64,
    esize: u64,
    edrop: u64,
    elin: bool,
}

pub copy struct Mark {
    serial: u64,
    slot_len: u64,
    chunk: u64,
    cursor: u64,
}

pub copy struct ByteRange {
    addr: u64,
    len: u64,
}

pub copy struct Stats {
    reserved: u64,
    used: u64,
    chunks: u64,
    tracked: u64,
    live_linear: u64,
    checkpoints: u64,
    epoch: u64,
}

pub copy struct Bump {
    addr: u64,
    slot: u64,
    serial: u64,
}

pub copy enum Action {
    // Run the drop function `fin` on the value at `addr`.
    Finalize {
        fin: u64,
        addr: u64,
    },
    // Run the element drop function `fin` on `len` elements at `addr`.
    DropElems {
        fin: u64,
        addr: u64,
        len: u64,
    },
    // Return a chunk to the backing.
    Release {
        base: u64,
        cap: u64,
        align: u64,
    },
}

pub copy enum Fault {
    InvalidAlignment(u64),
    AlignmentTooLarge {
        align: u64,
        max: u64,
    },
    SizeOverflow,
    CapacityExceeded {
        requested: u64,
        reserved: u64,
        limit: u64,
    },
    TooManyAllocations(u64),
    ExhaustedSerials,
    Stale,
    Moved,
    Linear(u64),
    TooManyCheckpoints(u64),
    Protected,
    // A `ConfigError`.
    Config(u64),
}

pub copy enum Place {
    At {
        chunk: u64,
        prior: u64,
        start: u64,
    },
    Need {
        cap: u64,
        align: u64,
    },
    Fail(Fault),
}

pub copy enum Placed {
    Done {
        slot: u64,
        serial: u64,
        addr: u64,
        pending: u64,
    },
    Need {
        cap: u64,
        align: u64,
    },
    Fail(Fault),
}

pub struct Book {
    cfg: Cfg,
    chunks: ChunkSeq[u64],
    nchunks: u64,
    current: u64,
    reserved: u64,
    slots: ChunkSeq[u64],
    nslots: u64,
    // Upper bound on the end of the prefix that may require a destructor.
    finalize_end: u64,
    next_serial: u64,
    marks: ChunkSeq[Mark],
    live_linear: u64,
    epoch: u64,
    pending: ChunkSeq[Action],
}

pub const MAX_U64: u64 = 18446744073709551615;

pub const ISIZE_MAX: u64 = 9223372036854775807;

pub const CHUNK_ALIGN: u64 = 16;

pub const MAX_ALLOCATIONS: u64 = 4294967295;

pub const GROWTH_FACTOR: u64 = 2;

pub const MIN_CAP_BYTES: u64 = 8;

pub const SMALL_ELEMENT_MAX: u64 = 1024;

pub const MIN_CAP_SMALL: u64 = 4;

pub const MIN_CAP_LARGE: u64 = 1;

pub const CHUNK_WORDS: u64 = 4;

pub const SLOT_WORDS: u64 = 13;

const KIND_MASK: u64 = 3;

const STATE_SHIFT: u64 = 2;

const STATE_MASK: u64 = 3;

pub const KIND_STATE_MASK: u64 = 15;

pub enum Kind: _ {
    Bytes,
    Value,
    Elements,
    Frozen,
}

pub enum State: _ {
    Live,
    Moved,
    Released,
}

pub enum ChunkWord: _ {
    Base,
    Cap,
    Align,
    Cursor,
}

pub enum SlotWord: _ {
    Serial,
    Chunk,
    Prior,
    Start,
    Len,
    Align,
    Flags,
    Fin,
    Addr,
    Elen,
    Ecap,
    Esize,
    Edrop,
}

pub enum Flag: _ {
    Lin = 16,
    Elems = 32,
    Elin = 64,
}

pub fn max(a: u64, b: u64) -> u64 {
    if a > b { a } else { b }
}

pub fn min(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

pub fn dec(n: u64) -> u64 {
    n -% 1
}

pub fn inc(n: u64) -> u64 {
    n +% 1
}

pub fn is_pow2(x: u64) -> bool {
    count_ones_u64(x) == 1
}

pub fn add_overflows(a: u64, b: u64) -> bool {
    (a +% b) < a
}

pub fn layout_ok(size: u64, align: u64) -> bool {
    size <= ISIZE_MAX -% dec(align)
}

pub fn cget(in b: Book, i: u64, f: u64) -> u64 {
    b.chunks.try_get((i *% CHUNK_WORDS) +% f).unwrap_or(0)
}

pub fn cset(inout b.{chunks}: Book, i: u64, f: u64, v: u64) {
    b.chunks.try_set((i *% CHUNK_WORDS) +% f, v);
}

pub fn sget(in b: Book, i: u64, f: u64) -> u64 {
    b.slots.try_get((i *% SLOT_WORDS) +% f).unwrap_or(0)
}

pub fn sset(inout b.{slots}: Book, i: u64, f: u64, v: u64) {
    b.slots.try_set((i *% SLOT_WORDS) +% f, v);
}

pub fn flag(flags: u64, bit: u64) -> bool {
    (flags & bit) != 0
}

pub fn kind_of(flags: u64) -> u64 {
    flags & KIND_MASK
}

pub fn state_of(flags: u64) -> u64 {
    (flags >> STATE_SHIFT) & STATE_MASK
}

pub fn pack(kind: u64, st: u64, lin: bool, elems: bool, elin: bool) -> u64 {
    let mut f = kind | (st << STATE_SHIFT);
    if lin {
        f = f | Flag::Lin;
    }
    if elems {
        f = f | Flag::Elems;
    }
    if elin {
        f = f | Flag::Elin;
    }
    f
}


pub fn chunk_at(in b: Book, i: u64) -> Chunk {
    Chunk {
        base: cget(in b, i, ChunkWord::Base),
        cap: cget(in b, i, ChunkWord::Cap),
        align: cget(in b, i, ChunkWord::Align),
        cursor: cget(in b, i, ChunkWord::Cursor),
    }
}

fn set_chunk(inout b.{chunks}: Book, i: u64, c: Chunk) {
    cset(inout b, i, ChunkWord::Base, c.base);
    cset(inout b, i, ChunkWord::Cap, c.cap);
    cset(inout b, i, ChunkWord::Align, c.align);
    cset(inout b, i, ChunkWord::Cursor, c.cursor);
}

pub fn push_chunk(inout b.{chunks, nchunks}: Book, c: Chunk) {
    b.chunks.push(c.base);
    b.chunks.push(c.cap);
    b.chunks.push(c.align);
    b.chunks.push(c.cursor);
    b.nchunks = inc(b.nchunks);
}

fn truncate_chunks(inout b.{chunks, nchunks}: Book, n: u64) {
    b.chunks.truncate(n *% CHUNK_WORDS);
    b.nchunks = n;
}

pub fn cursor_of(in b: Book, i: u64) -> u64 {
    cget(in b, i, ChunkWord::Cursor)
}

pub fn set_cursor(inout b.{chunks, nchunks}: Book, i: u64, cursor: u64) {
    if i < b.nchunks {
        cset(inout b, i, ChunkWord::Cursor, cursor);
    }
}

pub fn slot_at(in b: Book, i: u64) -> Slot {
    let flags = sget(in b, i, SlotWord::Flags);
    Slot {
        serial: sget(in b, i, SlotWord::Serial),
        addr: sget(in b, i, SlotWord::Addr),
        chunk: sget(in b, i, SlotWord::Chunk),
        prior: sget(in b, i, SlotWord::Prior),
        start: sget(in b, i, SlotWord::Start),
        len: sget(in b, i, SlotWord::Len),
        align: sget(in b, i, SlotWord::Align),
        kind: kind_of(flags),
        st: state_of(flags),
        fin: sget(in b, i, SlotWord::Fin),
        lin: flag(flags, Flag::Lin),
        elems: flag(flags, Flag::Elems),
        elen: sget(in b, i, SlotWord::Elen),
        ecap: sget(in b, i, SlotWord::Ecap),
        esize: sget(in b, i, SlotWord::Esize),
        edrop: sget(in b, i, SlotWord::Edrop),
        elin: flag(flags, Flag::Elin),
    }
}

pub fn set_slot(inout b.{finalize_end, slots}: Book, i: u64, s: Slot) {
    if s.edrop != 0 {
        b.finalize_end = max(b.finalize_end, inc(i));
    }
    sset(inout b, i, SlotWord::Serial, s.serial);
    sset(inout b, i, SlotWord::Chunk, s.chunk);
    sset(inout b, i, SlotWord::Prior, s.prior);
    sset(inout b, i, SlotWord::Start, s.start);
    sset(inout b, i, SlotWord::Len, s.len);
    sset(inout b, i, SlotWord::Align, s.align);
    sset(inout b, i, SlotWord::Flags, pack(s.kind, s.st, s.lin, s.elems, s.elin));
    sset(inout b, i, SlotWord::Fin, s.fin);
    sset(inout b, i, SlotWord::Addr, s.addr);
    sset(inout b, i, SlotWord::Elen, s.elen);
    sset(inout b, i, SlotWord::Ecap, s.ecap);
    sset(inout b, i, SlotWord::Esize, s.esize);
    sset(inout b, i, SlotWord::Edrop, s.edrop);
}

pub fn truncate_slots(inout b.{finalize_end, nslots}: Book, n: u64) {
    // Slot words hold no owned values. push_slot reinitializes a reused
    // record before advancing nslots, the bound for every handle lookup.
    b.nslots = n;
    b.finalize_end = min(b.finalize_end, n);
}

pub fn addr_of(in b: Book, s: Slot) -> u64 {
    s.addr
}

// ----- placement ---------------------------------------------------------------

pub fn check_align(in b: Book, align: u64) -> Option[Fault] {
    if !is_pow2(align) {
        return Option::Some(Fault::InvalidAlignment(align));
    }
    if align > b.cfg.max_align {
        return Option::Some(Fault::AlignmentTooLarge { align, max: b.cfg.max_align });
    }
    Option::None
}

// Offset of an aligned `size`-byte block at the cursor of `c`, if it fits;
// `MAX_U64` otherwise.
pub fn fit(c: Chunk, size: u64, align: u64) -> u64 {
    if add_overflows(c.base, c.cursor) {
        return MAX_U64;
    }
    let at = c.base +% c.cursor;
    if add_overflows(at, dec(align)) {
        return MAX_U64;
    }
    let bumped = at +% dec(align);
    let aligned = bumped & ~dec(align);
    let start = aligned -% c.base;
    if add_overflows(start, size) {
        return MAX_U64;
    }
    if (start +% size) <= c.cap {
        start
    } else {
        MAX_U64
    }
}

pub fn commit_placement(inout b: Book, chunk: u64, start: u64, size: u64) -> Place {
    let prior = cursor_of(in b, chunk);
    set_cursor(inout b, chunk, start +% size);
    Place::At { chunk, prior, start }
}

pub fn queue_release(inout b.{pending, reserved}: Book, c: Chunk) {
    b.reserved = b.reserved -% c.cap;
    b.pending.push(Action::Release { base: c.base, cap: c.cap, align: c.align });
}

// Releases chunks `from..to` and closes the gap.
pub fn release_chunks(inout b: Book, from: u64, to: u64) {
    if from >= to {
        return;
    }
    for i in from..to {
        let c = chunk_at(in b, i);
        queue_release(inout b, c);
    }
    let n = b.nchunks;
    let gap = to -% from;
    for i in to..n {
        let c = chunk_at(in b, i);
        set_chunk(inout b, i -% gap, c);
    }
    truncate_chunks(inout b, n -% gap);
}



pub fn mark_floor(in b: Book) -> u64 {
    let n = b.marks.len();
    if n == 0 {
        0
    } else {
        match b.marks.try_get(dec(n)) {
            Option::Some(m) => m.slot_len,
            Option::None => 0,
        }
    }
}

fn mark_chunk(in b: Book) -> u64 {
    let n = b.marks.len();
    if n == 0 {
        0
    } else {
        match b.marks.try_get(dec(n)) {
            Option::Some(m) => m.chunk,
            Option::None => 0,
        }
    }
}

// Whether `index` is the newest allocation, is not protected by a watermark,
// and ends exactly at the bump cursor of the active chunk.
pub fn is_tip(in b: Book, index: u64) -> bool {
    if inc(index) != b.nslots || index < mark_floor(in b) {
        return false;
    }
    let chunk = sget(in b, index, SlotWord::Chunk);
    chunk == b.current
        && cursor_of(in b, chunk)
            == sget(in b, index, SlotWord::Start) +% sget(in b, index, SlotWord::Len)
}

// Pops released or moved allocations at the tip so their bytes are reused.
// When the active chunk empties, the previous chunk becomes active again.
pub fn reclaim_tail(inout b: Book) {
    loop {
        let pinned = mark_chunk(in b);
        loop {
            if b.current <= pinned {
                break;
            }
            if chunk_at(in b, b.current).cursor != 0 {
                break;
            }
            let n = b.nslots;
            if n != 0 && slot_at(in b, dec(n)).chunk >= b.current {
                break;
            }
            b.current = dec(b.current);
        }
        let n = b.nslots;
        if n == 0 {
            break;
        }
        let last = dec(n);
        let s = slot_at(in b, last);
        if s.st == State::Live || !is_tip(in b, last) {
            break;
        }
        truncate_slots(inout b, last);
        set_cursor(inout b, s.chunk, s.prior);
    }
}

// ----- handle validation -------------------------------------------------------

pub fn resolve(in b: Book, slot: u64, serial: u64, kind: u64) -> Result[u64, Fault] {
    if slot >= b.nslots || sget(in b, slot, SlotWord::Serial) != serial {
        return Result::Err(Fault::Stale);
    }
    let flags = sget(in b, slot, SlotWord::Flags);
    if kind_of(flags) != kind {
        return Result::Err(Fault::Stale);
    }
    let st = state_of(flags);
    if st == State::Live {
        Result::Ok(slot)
    } else if st == State::Moved {
        Result::Err(Fault::Moved)
    } else {
        Result::Err(Fault::Stale)
    }
}



// ----- checkpoints, rewind, reset ------------------------------------------------

pub fn book_checkpoint(inout b: Book) -> Result[u64, Fault] {
    if b.marks.len() >= b.cfg.max_checkpoints {
        return Result::Err(Fault::TooManyCheckpoints(b.cfg.max_checkpoints));
    }
    if b.next_serial == MAX_U64 {
        return Result::Err(Fault::ExhaustedSerials);
    }
    let serial = b.next_serial;
    b.next_serial = inc(serial);
    let cursor = if b.current < b.nchunks {
        chunk_at(in b, b.current).cursor
    } else {
        0
    };
    b.marks.push(Mark { serial, slot_len: b.nslots, chunk: b.current, cursor });
    Result::Ok(serial)
}

pub fn find_mark(in b: Book, serial: u64) -> u64 {
    let mut found = MAX_U64;
    for i in 0..b.marks.len() {
        match b.marks.try_get(i) {
            Option::Some(m) => {
                if m.serial == serial {
                    found = i;
                }
            },
            Option::None => (),
        }
    }
    found
}

// Pops slots down to `floor` in LIFO order and queues their finalizers.
pub fn finalize_from(inout b: Book, floor: u64) {
    let n = b.nslots;
    if n <= floor {
        return;
    }
    // A rewind with no linear obligations only needs to visit slots that
    // could hold finalizers. A forced close must still count every owner.
    let mut i = if b.live_linear == 0 {
        b.finalize_end
    } else {
        n
    };
    loop {
        if i <= floor {
            break;
        }
        i = dec(i);
        let flags = sget(in b, i, SlotWord::Flags);
        if state_of(flags) == State::Live {
            if flag(flags, Flag::Lin) {
                b.live_linear = dec(b.live_linear);
            }
            let addr = sget(in b, i, SlotWord::Addr);
            let fin = sget(in b, i, SlotWord::Fin);
            if fin != 0 {
                b.pending.push(Action::Finalize { fin, addr });
            }
            if flag(flags, Flag::Elems) {
                let edrop = sget(in b, i, SlotWord::Edrop);
                let elen = sget(in b, i, SlotWord::Elen);
                if edrop != 0 && elen > 0 {
                    b.pending.push(Action::DropElems { fin: edrop, addr, len: elen });
                }
            }
        }
    }
    truncate_slots(inout b, floor);
}

// Discards a watermark without rewinding.
pub fn book_commit(inout b: Book, serial: u64) -> Result[u64, Fault] {
    let pos = find_mark(in b, serial);
    if pos == MAX_U64 {
        return Result::Err(Fault::Stale);
    }
    let n = b.marks.len();
    for i in inc(pos)..n {
        match b.marks.try_get(i) {
            Option::Some(m) => {
                b.marks.try_set(dec(i), m);
            },
            Option::None => (),
        }
    }
    b.marks.truncate(dec(n));
    reclaim_tail(inout b);
    Result::Ok(0)
}

// Finalizes every allocation and returns chunk capacity beyond the retained
// bytes. Fails without changes while linear payloads are live.
pub fn book_reset(inout b: Book) -> Result[u64, Fault] {
    if b.live_linear > 0 {
        return Result::Err(Fault::Linear(b.live_linear));
    }
    b.marks.clear();
    finalize_from(inout b, 0);
    let n = b.nchunks;
    let mut kept: u64 = 0;
    let mut retained: u64 = 0;
    let mut stop = false;
    for i in 0..n {
        if !stop {
            let c = chunk_at(in b, i);
            let total = if add_overflows(retained, c.cap) {
                MAX_U64
            } else {
                retained +% c.cap
            };
            if total > b.cfg.retained {
                stop = true;
            } else {
                retained = total;
                set_cursor(inout b, i, 0);
                kept = inc(kept);
            }
        }
    }
    release_chunks(inout b, kept, n);
    b.current = 0;
    b.epoch = inc(b.epoch);
    Result::Ok(b.pending.len())
}

// Region drop and close: finalizes every allocation, then releases every
// chunk. Returns the number of live linear obligations that were abandoned.
pub fn book_finish(inout b: Book) -> u64 {
    let abandoned = b.live_linear;
    b.marks.clear();
    finalize_from(inout b, 0);
    let n = b.nchunks;
    release_chunks(inout b, 0, n);
    b.current = 0;
    abandoned
}


pub fn place(inout b: Book, size: u64, align: u64, fresh_base: u64, fresh_cap: u64) -> Place {
    match check_align(in b, align) {
        Option::Some(f) => {
            return Place::Fail(f);
        },
        Option::None => (),
    }
    if size > ISIZE_MAX {
        return Place::Fail(Fault::SizeOverflow);
    }
    let n = b.nchunks;
    if b.current < n {
        let cur = b.current;
        let c = chunk_at(in b, cur);
        let start = fit(c, size, align);
        if start != MAX_U64 {
            set_cursor(inout b, cur, start +% size);
            return Place::At { chunk: cur, prior: c.cursor, start };
        }
    }
    place_spare_or_fresh(inout b, size, align, fresh_base, fresh_cap)
}

fn place_spare_or_fresh(
    inout b: Book,
    size: u64,
    align: u64,
    fresh_base: u64,
    fresh_cap: u64,
) -> Place {
    let n = b.nchunks;
    // Reuse spare chunks retained by an earlier rewind. Spares before the
    // first one that fits are released, so the chunk list stays
    // allocation-ordered.
    let first_spare = if n == 0 { 0 } else { inc(b.current) };
    let mut found = MAX_U64;
    let mut found_start: u64 = 0;
    for i in first_spare..n {
        if found == MAX_U64 {
            let s = fit(chunk_at(in b, i), size, align);
            if s != MAX_U64 {
                found = i;
                found_start = s;
            }
        }
    }
    if found != MAX_U64 {
        release_chunks(inout b, first_spare, found);
        b.current = first_spare;
        return commit_placement(inout b, first_spare, found_start, size);
    }
    // No spare fits: a new chunk replaces them all, so their capacity counts
    // as available to it.
    let mut spare_bytes: u64 = 0;
    for i in first_spare..n {
        spare_bytes = spare_bytes +% chunk_at(in b, i).cap;
    }
    let growth = if first_spare == 0 {
        b.cfg.initial
    } else {
        let last = chunk_at(in b, dec(first_spare)).cap;
        let doubled = if last > ISIZE_MAX {
            MAX_U64
        } else {
            last *% GROWTH_FACTOR
        };
        min(doubled, b.cfg.max_chunk)
    };
    let reserved = b.reserved -% spare_bytes;
    let remaining = b.cfg.max_reserved -% reserved;
    let exceeded = Fault::CapacityExceeded { requested: size, reserved, limit: b.cfg.max_reserved };
    if size > remaining {
        return Place::Fail(exceeded);
    }
    let capacity = max(min(growth, remaining), size);
    if capacity == 0 {
        return Place::Fail(exceeded);
    }
    let lay = max(CHUNK_ALIGN, align);
    if !layout_ok(capacity, lay) {
        return Place::Fail(Fault::SizeOverflow);
    }
    if fresh_cap == 0 {
        return Place::Need { cap: capacity, align: lay };
    }
    let c = Chunk { base: fresh_base, cap: fresh_cap, align: lay, cursor: 0 };
    b.reserved = b.reserved +% fresh_cap;
    let start = fit(c, size, align);
    if fresh_cap != capacity || start == MAX_U64 {
        queue_release(inout b, c);
        return Place::Fail(Fault::SizeOverflow);
    }
    release_chunks(inout b, first_spare, n);
    push_chunk(inout b, c);
    let cur = dec(b.nchunks);
    b.current = cur;
    commit_placement(inout b, cur, start, size)
}

pub fn book_rewind(inout b: Book, serial: u64) -> Result[u64, Fault] {
    let pos = find_mark(in b, serial);
    rewind_at(inout b, pos, serial)
}

pub fn region_rewind(inout b: Book, serial: u64) -> Result[u64, Fault] {
    if b.marks.is_empty() {
        return Result::Err(Fault::Stale);
    }
    let pos = dec(b.marks.len());
    rewind_at(inout b, pos, serial)
}

fn rewind_at(inout b: Book, pos: u64, serial: u64) -> Result[u64, Fault] {
    let Option::Some(record) = b.marks.try_get(pos) else {
        return Result::Err(Fault::Stale);
    };
    if record.serial != serial {
        return Result::Err(Fault::Stale);
    }
    let floor = record.slot_len;
    let mut count: u64 = 0;
    if b.live_linear != 0 {
        for i in floor..b.nslots {
            let flags = sget(in b, i, SlotWord::Flags);
            if state_of(flags) == State::Live && flag(flags, Flag::Lin) {
                count = inc(count);
            }
        }
    }
    if count > 0 {
        return Result::Err(Fault::Linear(count));
    }
    b.marks.truncate(pos);
    finalize_from(inout b, floor);
    for i in record.chunk..b.nchunks {
        set_cursor(inout b, i, 0);
    }
    if record.chunk < b.nchunks {
        set_cursor(inout b, record.chunk, record.cursor);
    }
    b.current = record.chunk;
    b.epoch = inc(b.epoch);
    Result::Ok(b.pending.len())
}

pub fn reserve_slot(in b: Book) -> Option[Fault] {
    if b.nslots >= b.cfg.max_allocations {
        return Option::Some(Fault::TooManyAllocations(b.cfg.max_allocations));
    }
    if b.next_serial == MAX_U64 {
        return Option::Some(Fault::ExhaustedSerials);
    }
    Option::None
}

fn push_slot_at(
    inout b.{finalize_end, next_serial, nslots, slots}: Book,
    chunk: u64,
    chunk_base: u64,
    prior: u64,
    start: u64,
    len: u64,
    align: u64,
    flags: u64,
    fin: u64,
) -> (u64, u64, u64) {
    let serial = b.next_serial;
    b.next_serial = inc(serial);
    let addr = chunk_base +% start;
    // A new record starts zeroed. Only element buffers ever write the
    // element fields. Clear those fields on reuse, including relocated
    // buffers whose Elems bit was cleared when ownership moved.
    let base = b.nslots *% SLOT_WORDS;
    if base == b.slots.len() {
        b.slots.resize(base +% SLOT_WORDS, 0);
    } else {
        let prev_flags = b.slots.try_get(base +% SlotWord::Flags).unwrap_or(0);
        let previous = kind_of(prev_flags);
        if previous == Kind::Elements || previous == Kind::Frozen {
            b.slots.try_set(base +% SlotWord::Elen, 0);
            b.slots.try_set(base +% SlotWord::Ecap, 0);
            b.slots.try_set(base +% SlotWord::Esize, 0);
            b.slots.try_set(base +% SlotWord::Edrop, 0);
        }
    }
    b.slots.try_set(base +% SlotWord::Serial, serial);
    b.slots.try_set(base +% SlotWord::Chunk, chunk);
    b.slots.try_set(base +% SlotWord::Prior, prior);
    b.slots.try_set(base +% SlotWord::Start, start);
    b.slots.try_set(base +% SlotWord::Len, len);
    b.slots.try_set(base +% SlotWord::Align, align);
    b.slots.try_set(base +% SlotWord::Flags, flags);
    b.slots.try_set(base +% SlotWord::Fin, fin);
    b.slots.try_set(base +% SlotWord::Addr, addr);
    let i = b.nslots;
    b.nslots = inc(i);
    if fin != 0 {
        b.finalize_end = b.nslots;
    }
    (i, serial, addr)
}

pub fn push_slot(
    inout b: Book,
    chunk: u64,
    prior: u64,
    start: u64,
    len: u64,
    align: u64,
    flags: u64,
    fin: u64,
) -> (u64, u64, u64) {
    let chunk_base = cget(in b, chunk, ChunkWord::Base);
    push_slot_at(inout b, chunk, chunk_base, prior, start, len, align, flags, fin)
}

fn done(in b: Book, slot: u64, serial: u64, addr: u64) -> Placed {
    Placed::Done { slot, serial, addr, pending: b.pending.len() }
}

pub fn book_try_alloc(
    inout b.{
        chunks,
        finalize_end,
        next_serial,
        nslots,
        slots,
        cfg.max_align,
        cfg.max_allocations,
        current,
        nchunks,
        pending
    }: Book,
    size: u64,
    align: u64,
    kind: u64,
) -> Option[Bump] {
    if b.current >= b.nchunks
        || !b.pending.is_empty()
        || size > ISIZE_MAX
        || b.nslots >= b.cfg.max_allocations
        || b.next_serial == MAX_U64
        || !is_pow2(align)
        || align > b.cfg.max_align
    {
        return Option::None;
    }
    let cur = b.current;
    let cbase = cur *% CHUNK_WORDS;
    let chunk_base = b.chunks.try_get(cbase +% ChunkWord::Base).unwrap_or(0);
    let cap = b.chunks.try_get(cbase +% ChunkWord::Cap).unwrap_or(0);
    let cursor = b.chunks.try_get(cbase +% ChunkWord::Cursor).unwrap_or(0);
    let c = Chunk { base: chunk_base, cap, align: 0, cursor };
    let start = fit(c, size, align);
    if start == MAX_U64 {
        return Option::None;
    }
    b.chunks.try_set(cbase +% ChunkWord::Cursor, start +% size);
    let flags = pack(kind, State::Live, false, false, false);
    let (slot, serial, addr) = push_slot_at(
        inout b,
        cur,
        chunk_base,
        cursor,
        start,
        size,
        align,
        flags,
        0,
    );
    Option::Some(Bump { slot, serial, addr })
}

pub fn book_alloc(
    inout b: Book,
    size: u64,
    align: u64,
    kind: u64,
    fin: u64,
    lin: bool,
    fresh_base: u64,
    fresh_cap: u64,
) -> Placed {
    match reserve_slot(in b) {
        Option::Some(f) => {
            return Placed::Fail(f);
        },
        Option::None => (),
    }
    match place(inout b, size, align, fresh_base, fresh_cap) {
        Place::At { chunk, prior, start } => {
            let (i, serial, addr) = push_slot(
                inout b,
                chunk,
                prior,
                start,
                size,
                align,
                pack(kind, State::Live, lin, false, false),
                fin,
            );
            if lin {
                b.live_linear = inc(b.live_linear);
            }
            done(in b, i, serial, addr)
        },
        Place::Need { cap, align } => Placed::Need { cap, align },
        Place::Fail(f) => Placed::Fail(f),
    }
}

pub fn book_release(inout b: Book, slot: u64, serial: u64) -> Result[u64, Fault] {
    match resolve(in b, slot, serial, Kind::Bytes) {
        Result::Ok(i) => {
            let mut s = slot_at(in b, i);
            s.st = State::Released;
            if s.lin {
                s.lin = false;
                b.live_linear = dec(b.live_linear);
            }
            set_slot(inout b, i, s);
            reclaim_tail(inout b);
            Result::Ok(0)
        },
        Result::Err(f) => Result::Err(f),
    }
}

pub fn book_take(inout b: Book, slot: u64, serial: u64) -> Result[u64, Fault] {
    match resolve(in b, slot, serial, Kind::Value) {
        Result::Ok(i) => {
            let mut s = slot_at(in b, i);
            s.st = State::Moved;
            s.fin = 0;
            if s.lin {
                s.lin = false;
                b.live_linear = dec(b.live_linear);
            }
            set_slot(inout b, i, s);
            let addr = addr_of(in b, s);
            reclaim_tail(inout b);
            Result::Ok(addr)
        },
        Result::Err(f) => Result::Err(f),
    }
}

pub fn book_new(c: Cfg) -> Book {
    Book {
        cfg: c,
        chunks: ChunkSeq::new[u64](),
        nchunks: 0,
        current: 0,
        reserved: 0,
        slots: ChunkSeq::new[u64](),
        nslots: 0,
        finalize_end: 0,
        next_serial: 0,
        marks: ChunkSeq::new[Mark](),
        live_linear: 0,
        epoch: 0,
        pending: ChunkSeq::new[Action](),
    }
}

pub fn book_stats(in b: Book) -> Stats {
    let mut used: u64 = 0;
    for i in 0..b.nchunks {
        used = used +% chunk_at(in b, i).cursor;
    }
    Stats {
        reserved: b.reserved,
        used,
        chunks: b.nchunks,
        tracked: b.nslots,
        live_linear: b.live_linear,
        checkpoints: b.marks.len(),
        epoch: b.epoch,
    }
}

pub fn book_take_pending(inout b.{pending}: Book) -> ChunkSeq[Action] {
    let mut r#out: ChunkSeq[Action] = ChunkSeq::new[Action]();
    for i in 0..b.pending.len() {
        match b.pending.try_get(i) {
            Option::Some(a) => r#out.push(a),
            Option::None => (),
        }
    }
    b.pending.clear();
    r#out
}

pub fn book_try_range(in b: Book, slot: u64, serial: u64, kind: u64) -> Option[ByteRange] {
    if slot >= b.nslots {
        return Option::None;
    }
    let base = slot *% SLOT_WORDS;
    let s = b.slots.try_get(base +% SlotWord::Serial).unwrap_or(0);
    if s != serial {
        return Option::None;
    }
    let flags = b.slots.try_get(base +% SlotWord::Flags).unwrap_or(0);
    if (flags & KIND_STATE_MASK) != kind {
        return Option::None;
    }
    let addr = b.slots.try_get(base +% SlotWord::Addr).unwrap_or(0);
    let len = b.slots.try_get(base +% SlotWord::Len).unwrap_or(0);
    Option::Some(ByteRange { addr, len })
}
```

Use the following deterministic removal of only unrelated allocation/placement entries; it preserves the byte text of every remaining function and all intervening newlines:

```python
from pathlib import Path
s = Path("arena.ves").read_text()
def block(s, key):
    i = s.index(key)
    k = s.index("(", i) + 1
    depth = 1
    while depth:
        depth += (s[k] == "(") - (s[k] == ")")
        k += 1
    k = s.index("{", k) + 1
    depth = 1
    while depth:
        depth += (s[k] == "{") - (s[k] == "}")
        k += 1
    return s[i:k]
for key in ["pub fn book_alloc(", "pub fn book_try_alloc(", "pub fn place(",
            "fn place_spare_or_fresh(", "pub fn check_align(", "pub fn fit(",
            "pub fn commit_placement(", "pub fn is_pow2(",
            "pub fn reserve_slot(", "fn done("]:
    s = s.replace(block(s,key), "", 1)
Path("lifetime.ves").write_text(s)
```

Lifetime source SHA-256 `64079baea11cbc764df611febd23c0b18d2b0c9668666ecf9293198cd9bf4bfe`; generated Lean SHA-256 `afbe2c922f45dd4cf16b621974c7f38e6c9ea876301dd921fb4de28f3d6ebc16`.

```sh
vesper check lifetime.ves --json
vesper emit lifetime.ves --emit lean -o ArenaLifetimeExtract.lean
lean -o ArenaLifetimeExtract.olean ArenaLifetimeExtract.lean
LEAN_PATH=. lean ArenaLifetimeProof.lean
```

The above smaller source check `[]`, normal emit, generated module compile and full Lean proof/audit all passed. No no-opt or hosted CI comparison.

## Independent native full allocation lifecycle

Append the following main to the full `arena.ves` unit. Check `[]`, evaluator and JIT each printed42, native Linux x86-64 build succeeded and executable exited42. This actual full packed Book operation replay exercises real placement and publication but uses address integers as supplied backing descriptors; it neither calls host alloc/free nor dereferences those addresses.

```vesper
pub fn main() -> u64 {
    let mut b = book_new(Cfg {
        initial: 64, max_chunk: 64, max_reserved: 128, max_align: 8,
        max_allocations: 8, max_checkpoints: 4, retained: 0,
    });
    let Result::Ok(older) = book_checkpoint(inout b) else { return 1; };
    let Placed::Done { slot: a, serial: sa, addr: aa, .. } = book_alloc(inout b, 8, 8, Kind::Value, 11, false, 4096, 64) else { return 2; };
    let Result::Ok(newer) = book_checkpoint(inout b) else { return 3; };
    let Placed::Done { slot: debt, serial: sd, addr: ad, .. } = book_alloc(inout b, 8, 8, Kind::Value, 22, true, 0, 0) else { return 4; };
    let Result::Err(Fault::Stale) = region_rewind(inout b, older) else { return 5; };
    let Result::Err(Fault::Linear(1)) = region_rewind(inout b, newer) else { return 6; };
    if b.nslots != 2 || b.epoch != 0 || b.live_linear != 1 || b.marks.len() != 2 || b.pending.len() != 0 { return 7; }
    let Result::Ok(moved) = book_take(inout b, debt, sd) else { return 8; };
    if moved != ad || b.live_linear != 0 || b.pending.len() != 0 { return 9; }
    let Placed::Done { slot: reused, serial: sr, addr: ar, .. } = book_alloc(inout b, 8, 8, Kind::Value, 33, false, 0, 0) else { return 10; };
    if reused != debt || ar != ad || sr == sd { return 11; }
    let Result::Err(Fault::Stale) = resolve(in b, reused, sd, Kind::Value) else { return 12; };
    let Result::Err(Fault::Stale) = resolve(in b, reused, sr, Kind::Bytes) else { return 13; };
    let Result::Ok(_) = book_commit(inout b, newer) else { return 14; };
    let Result::Ok(2) = region_rewind(inout b, older) else { return 15; };
    if b.nslots != 0 || b.epoch != 1 || b.marks.len() != 0 || cursor_of(in b, 0) != 0 { return 16; }
    let mut acts = book_take_pending(inout b);
    let Option::Some(Action::Finalize { fin: 33, addr: first_addr }) = acts.try_get(0) else { return 17; };
    let Option::Some(Action::Finalize { fin: 11, addr: second_addr }) = acts.try_get(1) else { return 18; };
    if acts.len() != 2 || first_addr != ar || second_addr != aa || b.pending.len() != 0 { return 19; }
    let Option::None = book_try_range(in b, a, sa, Kind::Value) else { return 20; };
    let Placed::Done { slot: latest, serial: sl, addr: al, .. } = book_alloc(inout b, 8, 8, Kind::Bytes, 0, false, 0, 0) else { return 21; };
    if latest != a || al != aa || sl == sa { return 22; }
    let Result::Ok(_) = book_release(inout b, latest, sl) else { return 23; };
    if b.nslots != 0 || cursor_of(in b, 0) != 0 { return 24; }
    let Result::Err(Fault::Stale) = book_release(inout b, latest, sl) else { return 25; };
    42
}
```

## Six real source mutations

Each single-snippet mutation of the exact lifetime source passed Vesper check, normal emit, emitted module compile and both changed-witness theorems with standard axioms. For each, copy fixture definitions from `def cfg` through `def allocated` into a small proof importing the mutated module and isolate the two checks below. Full symbolic suite replay on each mutant is not claimed. Each same mutation of the full allocation source also compiled the same native replay and produced the listed non-42 failure exit.

### Top (native exit 5)

Original:
```vesper
let pos = dec(b.marks.len());
    rewind_at(inout b, pos, serial)
```
Replacement:
```vesper
let pos = find_mark(in b, serial);
    rewind_at(inout b, pos, serial)
```
```lean
theorem original_rejects : (reg debt 0).map Prod.fst ≠ some #[1] := by decide +kernel
theorem changed_witness : (reg debt 0).map Prod.fst = some #[2,1] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Debt (native exit 6)

Original:
```vesper
if count > 0 {
        return Result::Err(Fault::Linear(count));
```
Replacement:
```vesper
if false {
        return Result::Err(Fault::Linear(count));
```
```lean
theorem original_rejects : (reg debt 2).map Prod.fst ≠ some #[2,1] := by decide +kernel
theorem changed_witness : (reg debt 2).map Prod.fst = some #[0,1] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Finalize (native exit 15)

Original:
```vesper
if fin != 0 {
                b.pending.push(Action::Finalize
```
Replacement:
```vesper
if false {
                b.pending.push(Action::Finalize
```
```lean
theorem original_rejects : (reg committed 0).map Prod.fst ≠ some #[0,2] := by decide +kernel
theorem changed_witness : (reg committed 0).map Prod.fst = some #[0,0] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Serial (native exit 12)

Original:
```vesper
if slot >= b.nslots || sget(in b, slot, SlotWord::Serial) != serial {
```
Replacement:
```vesper
if slot >= b.nslots {
```
```lean
theorem original_rejects : resultView (resolve reused 1 3 1) ≠ #[1] := by decide +kernel
theorem changed_witness : resultView (resolve reused 1 3 1) = #[0,1] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Epoch (native exit 16)

Original:
```vesper
b.current = record.chunk;
    b.epoch = inc(b.epoch);
```
Replacement:
```vesper
b.current = record.chunk;
    b.epoch = b.epoch;
```
```lean
theorem original_rejects : (reg committed 0).map (fun (_,v) => v.1[2]!) ≠ some 1 := by decide +kernel
theorem changed_witness : (reg committed 0).map (fun (_,v) => v.1[2]!) = some 0 := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Take (native exit 9)

Original:
```vesper
s.st = State::Moved;
            s.fin = 0;
            if s.lin {
                s.lin = false;
                b.live_linear = dec(b.live_linear);
```
Replacement:
```vesper
s.st = State::Moved;
            s.fin = 0;
            if s.lin {
                s.lin = false;
                b.live_linear = b.live_linear;
```
```lean
theorem original_rejects : (taken debt 1 3).map (fun (_,v) => v.1[1]!) ≠ some 0 := by decide +kernel
theorem changed_witness : (taken debt 1 3).map (fun (_,v) => v.1[1]!) = some 1 := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```
