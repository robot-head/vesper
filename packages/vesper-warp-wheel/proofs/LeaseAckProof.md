# Source-linked PTO lease acknowledgement and generation retirement (Chapter 1 item 20)

The Warp wheel's PTO lease index maps a packet-number space and packet
number to a wheel index and generation. The source's public park,
acknowledge and rearm operations use the same index and wheel. This
proof connects their finite source transitions to concrete operation
outcomes and actual storage state; it is not a proof of all scheduling
or driver histories.

## Source projection and scope

The standalone source projects the unchanged `LeaseCore` and
`space_tag`, `mix`, `next_power_of_two`, the home/find/set_slot/remove_at
and park/on_ack/rearm methods, and the public operation wrappers from
`packages/vesper-warp-wheel/src/leases.ves`. It retains the unchanged
`WheelCore`, `build_wheel`, generation check/release/insert and relevant
read/list access methods in `wheel.ves`, the placement, ready insertion,
append and unlink methods from `wheel_lists.ves`, and the exact required
types and utility functions from `types.ves` and `util.ves`. The
fixtures supply valid small configurations, using the actual build_wheel
and the actual lease index dimensions; they are not a proof of the
effectful configuration-validation path. The hexadecimal decoder is
the test-only utility from `packages/vesper-disasm/src/text.ves`.

The source has a power-of-two slot table with mask equal to slot count
minus one, a free slot in each probe run under the load bound, and four
parallel arrays of matching length. An admitted live mapping supplies
an existing wheel index and matching generation; the wheel's list,
entry and free-link arrays must agree. Each occupied table row has
one admitted packet key, space tag in range and a valid wheel handle.
Word offsets and list displacements are nonwrapping when interpreted
as natural intervals; the unbounded reuse of a wrapped generation or
sequence is not covered. The symbolic block equations explicitly state
their finite fuel/read outcomes and describe the source writes, not a
proof of all initial invariants or arbitrary loop termination.

`LeaseAckProof.lean` imports the normal emitted source module. It
states exact slot field writes, generation increment/free-head and
link retirement, foreign/unlinked/stale/live handle decisions, the
initial deletion and preserved removed handle, the wrapped and nonwrapped cyclic interval decisions, shifting or
keeping of a probe row, and the actual ACK branch outcomes for absent,
stale and live handles. The live branch hands the removed table state
and validated index to the actual unlink and release continuation;
its returned wheel is the composed actual unlink and release state.
The stale ACK removes its index row before returning NotOutstanding;
it does not retire the wheel entry. Stale rearm refuses while leaving
the mapping in place; the deliberately inconsistent test-only inputs
exercise that behavior, not an admissible public mutation. Generation
retirement requires the caller to unlink the actual live entry first.
There is no claim of full temporal safety, all simultaneous schedules,
host behavior, every hash-table history, or infinite trace correctness.

`LeaseAckDirectProof.lean` states complete exact arrays over 28 finite
action traces. The small independent expected-state model uses probe
home from the defined hash, a free-index queue, list order, and
clear-and-reinsert of the occupied suffix after deletion rather than
the production cyclic interval branch. The expected arrays are
independently specified from these small traces, not extracted from
the observed runtime outputs. The source and Lean observer report the
same fields:

* Three result words per action: code, result index/old index and
  second index. Park/ACK/rearm success is code0; packet too large1,
  duplicate2, full3, park deadline4, lease not outstanding5,
  rearm deadline6; contains7 (Boolean answer in the second word),
  raw handle check8 (live0, foreign1, stale2), and explicit
  test-only index-generation fault injection9.
* Live count, free-head, next sequence, overflow minimum; occupancy
  bit words for each level.
* Each hash slot: tag+1, packet number, index, generation. Unoccupied
  slots are normalized to four zero words, because the other stored
  words there are irrelevant. The actual source does not zero all
  of them on deletion.
* Every wheel entry's generation, prev, next and list, including
  its free link; all list heads and tails.

The wrapped probe cluster for packets9,19,33 has home7 in the
eight-slot table. Packet2 in Initial and Handshake has the same home2
and must still be keyed by its space. Cases exercise deletion at
each position, retaining a different-home entry, moving a rearmed
generation with the remaining cluster, duplicate and full refusal,
rearming a full table, stale/foreign generations, packet boundary,
deadline precedence, overflow list removal, ready-list ordering and
capacity-one reuse. No full public polling, driver, timer advancement
or concurrent schedule theorem follows.

## Replay

Save the standalone source below as `main.ves`. The pinned Vesper CLI
should check it; the evaluator, JIT and linked native execution should
return 42. Emit
`vesper emit main.ves --emit lean -o LeaseAckExtract.lean`.
Compile the generated source with Lean 4.37.1
(`lean -o LeaseAckExtract.olean LeaseAckExtract.lean`) and load both proof
files with that module on the Lean search path. The direct fixture
uses a named finite replay fuel. Axiom reports should contain only
ordinary Lean axioms.

```vesper
pub copy struct WheelConfig {
    tick_ns: u64,
    slot_bits: u8,
    levels: u8,
    capacity: u32,
    start_ns: u64,
}

pub copy enum WheelConfigError {
    ZeroTick,
    SlotBits(u8),
    Levels(u8),
    Capacity(u32),
    StartOutOfRange,
}

pub copy enum InsertErrorKind {
    Full,
    DeadlineOutOfRange,
}

pub copy enum HandleError {
    Foreign,
    Stale,
}

pub copy enum PacketNumberSpace {
    InitialSpace,
    HandshakeSpace,
    ApplicationData,
}

pub copy enum ParkErrorKind {
    PacketNumberTooLarge,
    DuplicatePacket,
    Full,
    DeadlineOutOfRange,
}

pub copy enum LeaseError {
    NotOutstanding,
    DeadlineOutOfRange,
}

pub fn no_link() -> u64 { 4294967295 }

pub fn link_of(word: u64) -> Option[u64] {
    if word == no_link() {
        Option::None
    } else {
        Option::Some(word)
    }
}

pub fn link_word(link: Option[u64]) -> u64 {
    link.unwrap_or(no_link())
}

pub fn u64_max() -> u64 { 18446744073709551615 }

pub fn max_time_ns() -> u64 { 18446744073709551614 }

pub fn max_packet_number() -> u64 {
    4611686018427387904
}

pub fn at(in s: Slice[u64], i: u64) -> u64 {
    s.try_get(i).unwrap_or(0)
}

pub fn min(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

pub fn shl(x: u64, s: u64) -> u64 {
    if s < 64 {
        wrapping_shl_u64(x, wrapping_u32(s))
    } else {
        0
    }
}

pub fn div(a: u64, b: u64) -> u64 {
    if b != 0 { a / b } else { 0 }
}

pub fn filled(n: u64, v: u64) -> ChunkSeq[u64] {
    let mut s: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n);
    s.resize(n, v);
    s
}

pub fn ix(index: u64, field: u64) -> u64 {
    (index *% 8) +% field
}

pub fn lx(list: u64, end: u64) -> u64 {
    (list *% 2) +% end
}

pub struct WheelCore {
    e: ChunkSeq[u64],
    l: ChunkSeq[u64],
    occupied: ChunkSeq[u64],
    // `level_of_bit[b] = min(b / slot_bits, levels)`: the level of a tick
    // distance whose highest set bit is `b` (`levels` is overflow; see
    // `place`).
    level_of_bit: ChunkSeq[u64],
    tick_ns: u64,
    slot_bits: u64,
    levels: u64,
    slots: u64,
    capacity: u64,
    free_head: u64,
    len: u64,
    cursor: u64,
    now_ns: u64,
    next_seq: u64,
    overflow_min_tick: u64,
}

pub fn build_wheel(config: WheelConfig) -> WheelCore {
    let slot_bits = widen_u64(config.slot_bits);
    let levels = widen_u64(config.levels);
    let slots = shl(1, slot_bits);
    let cap = widen_u64(config.capacity);
    // cap <= max_capacity() (a u32), so cap * 8 cannot wrap.
    let mut e: ChunkSeq[u64] = filled(cap *% 8, 0);
    for i in 0..cap {
        let after = i +% 1;
        e.try_set(ix(i, 4), no_link());
        if after < cap {
            e.try_set(ix(i, 5), after);
        } else {
            e.try_set(ix(i, 5), no_link());
        }
        e.try_set(ix(i, 6), no_link());
    }
    let lists = (levels *% slots) +% 2;
    let mut level_of_bit: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](64);
    for b in 0..64 {
        level_of_bit.push(min(div(b, slot_bits), levels));
    }
    WheelCore {
        e,
        l: filled(lists *% 2, no_link()),
        occupied: filled(levels, 0),
        level_of_bit,
        tick_ns: config.tick_ns,
        slot_bits,
        levels,
        slots,
        capacity: cap,
        free_head: 0,
        len: 0,
        cursor: div(config.start_ns, config.tick_ns),
        now_ns: config.start_ns,
        next_seq: 0,
        overflow_min_tick: u64_max(),
    }
}

impl WheelCore {
fn overflow_list(in self) -> u64 {
        self.levels *% self.slots
    }
fn ready_list(in self) -> u64 {
        (self.levels *% self.slots) +% 1
    }
fn slot_mask(in self) -> u64 {
        self.slots -% 1
    }
fn deadline_of(in self, index: u64) -> u64 {
        at(in self.e.as_slice(), ix(index, 0))
    }
fn next_of(in self, index: u64) -> Option[u64] {
        link_of(at(in self.e.as_slice(), ix(index, 5)))
    }
fn prev_of(in self, index: u64) -> Option[u64] {
        link_of(at(in self.e.as_slice(), ix(index, 4)))
    }
fn head_of(in self, list: u64) -> Option[u64] {
        link_of(at(in self.l.as_slice(), lx(list, 0)))
    }
fn tail_of(in self, list: u64) -> Option[u64] {
        link_of(at(in self.l.as_slice(), lx(list, 1)))
    }
fn clear_occupied(inout self, list: u64) {
        if list < self.overflow_list() {
            let level = wrapping_shr_u64(list, wrapping_u32(self.slot_bits));
            let slot = list & self.slot_mask();
            let bits = at(in self.occupied.as_slice(), level);
            self.occupied.try_set(level, bits & ~wrapping_shl_u64(1, wrapping_u32(slot)));
        }
    }
fn check(in self, index: u64, generation: u64) -> Option[HandleError] {
        if index >= self.capacity {
            return Option::Some(HandleError::Foreign);
        }
        if !link_of(at(in self.e.as_slice(), ix(index, 6))).is_some()
            || at(in self.e.as_slice(), ix(index, 3)) != generation
        {
            return Option::Some(HandleError::Stale);
        }
        Option::None
    }
fn insert(inout self, deadline_ns: u64) -> Result[(u64, u64), InsertErrorKind] {
        if deadline_ns > max_time_ns() {
            return Result::Err(InsertErrorKind::DeadlineOutOfRange);
        }
        let Option::Some(index) = link_of(self.free_head) else {
            return Result::Err(InsertErrorKind::Full);
        };
        let seq = self.next_seq;
        // A u64 sequence cannot be exhausted by inserts in practice.
        self.next_seq = seq +% 1;
        let tick = div(deadline_ns, self.tick_ns);
        self.free_head = link_word(self.next_of(index));
        self.e.try_set(ix(index, 0), deadline_ns);
        self.e.try_set(ix(index, 1), tick);
        self.e.try_set(ix(index, 2), seq);
        let generation = at(in self.e.as_slice(), ix(index, 3));
        self.len = self.len +% 1;
        self.place_tick(index, tick);
        Result::Ok((index, generation))
    }
fn release(inout self.{e, free_head, len}, index: u64) {
        let generation = at(in self.e.as_slice(), ix(index, 3));
        self.e.try_set(ix(index, 3), generation +% 1);
        self.e.try_set(ix(index, 6), no_link());
        self.e.try_set(ix(index, 4), no_link());
        self.e.try_set(ix(index, 5), self.free_head);
        self.free_head = index;
        self.len = self.len -% 1;
    }
fn place_tick(inout self, index: u64, tick: u64) {
        if tick < self.cursor {
            self.insert_ready_sorted(index);
            return;
        }
        let diff = tick ^ self.cursor;
        // The level is `(63 - leading_zeros(diff)) / slot_bits` (0 for
        // `diff == 0`), or `levels` (overflow) past the last level, read
        // from the precomputed table. `diff | 1` has the same highest bit
        // for a non-zero `diff`, and bit 0 (level 0) for zero.
        let top = 63 -% widen_u64(leading_zeros_u64(diff | 1));
        let level = at(in self.level_of_bit.as_slice(), top);
        // One `push_back` call site, so the inliner takes it.
        let list = if level >= self.levels {
            self.overflow_min_tick = min(self.overflow_min_tick, tick);
            self.overflow_list()
        } else {
            // level * slot_bits < levels * slot_bits <= 63, and
            // slot < slots <= 2^MAX_SLOT_BITS <= 64.
            let low = wrapping_u32(level *% self.slot_bits);
            let slot = wrapping_shr_u64(tick, low) & self.slot_mask();
            let bits = at(in self.occupied.as_slice(), level);
            self.occupied.try_set(level, bits | wrapping_shl_u64(1, wrapping_u32(slot)));
            (wrapping_shl_u64(level, wrapping_u32(self.slot_bits)) +% slot)
        };
        self.push_back(list, index);
    }
fn push_back(inout self, list: u64, index: u64) {
        let tail = self.tail_of(list);
        self.e.try_set(ix(index, 4), link_word(tail));
        self.e.try_set(ix(index, 5), no_link());
        self.e.try_set(ix(index, 6), list);
        match tail {
            Option::None => {
                self.l.try_set(lx(list, 0), index);
            },
            Option::Some(last) => {
                self.e.try_set(ix(last, 5), index);
            },
        }
        self.l.try_set(lx(list, 1), index);
    }
fn unlink(inout self, index: u64) {
        let prev = self.prev_of(index);
        let next = self.next_of(index);
        let list = at(in self.e.as_slice(), ix(index, 6));
        match prev {
            Option::None => {
                self.l.try_set(lx(list, 0), link_word(next));
            },
            Option::Some(before) => {
                self.e.try_set(ix(before, 5), link_word(next));
            },
        }
        match next {
            Option::None => {
                self.l.try_set(lx(list, 1), link_word(prev));
            },
            Option::Some(behind) => {
                self.e.try_set(ix(behind, 4), link_word(prev));
            },
        }
        if !self.head_of(list).is_some() {
            if list < self.overflow_list() {
                self.clear_occupied(list);
            } else if list == self.overflow_list() {
                self.overflow_min_tick = u64_max();
            }
        }
        self.e.try_set(ix(index, 4), no_link());
        self.e.try_set(ix(index, 5), no_link());
    }
fn insert_ready_sorted(inout self, index: u64) {
        let list = self.ready_list();
        let deadline = self.deadline_of(index);
        let mut after = self.tail_of(list);
        loop {
            match after {
                Option::None => {
                    break;
                },
                Option::Some(entry) => {
                    if self.deadline_of(entry) <= deadline {
                        break;
                    }
                    after = self.prev_of(entry);
                },
            }
        }
        let next = match after {
            Option::None => self.head_of(list),
            Option::Some(entry) => self.next_of(entry),
        };
        self.e.try_set(ix(index, 4), link_word(after));
        self.e.try_set(ix(index, 5), link_word(next));
        self.e.try_set(ix(index, 6), list);
        match after {
            Option::None => {
                self.l.try_set(lx(list, 0), index);
            },
            Option::Some(entry) => {
                self.e.try_set(ix(entry, 5), index);
            },
        }
        match next {
            Option::None => {
                self.l.try_set(lx(list, 1), index);
            },
            Option::Some(entry) => {
                self.e.try_set(ix(entry, 4), index);
            },
        }
    }
}

pub struct LeaseCore {
    wheel: WheelCore,
    k_space: ChunkSeq[u64],
    k_pn: ChunkSeq[u64],
    s_space: ChunkSeq[u64],
    s_pn: ChunkSeq[u64],
    s_index: ChunkSeq[u64],
    s_generation: ChunkSeq[u64],
    mask: u64,
}

fn space_tag(space: PacketNumberSpace) -> u64 {
    match space {
        PacketNumberSpace::InitialSpace => 0,
        PacketNumberSpace::HandshakeSpace => 1,
        PacketNumberSpace::ApplicationData => 2,
    }
}

const SPACE_TAG_SHIFT: u64 = 62;

const SPLITMIX_MUL_1: u64 = 13787848793156543929;

const SPLITMIX_MUL_2: u64 = 10723151780598845931;

fn mix(tag: u64, pn: u64) -> u64 {
    let mut z = (tag << SPACE_TAG_SHIFT) | pn;
    z = (z ^ (z >> 30)) *% SPLITMIX_MUL_1;
    z = (z ^ (z >> 27)) *% SPLITMIX_MUL_2;
    z ^ (z >> 31)
}

impl LeaseCore {
fn home(in self, tag: u64, pn: u64) -> u64 {
        mix(tag, pn) & self.mask
    }
fn find(in self, tag: u64, pn: u64) -> Option[u64] {
        let mut i = self.home(tag, pn);
        loop {
            let s = at(in self.s_space.as_slice(), i);
            if s == 0 {
                break Option::None;
            }
            if s == (tag +% 1) && at(in self.s_pn.as_slice(), i) == pn {
                break Option::Some(i);
            }
            i = (i +% 1) & self.mask;
        }
    }
fn set_slot(
        inout self.{s_generation, s_index, s_pn, s_space},
        i: u64,
        tag_plus_one: u64,
        pn: u64,
        index: u64,
        generation: u64,
    ) {
        self.s_space.try_set(i, tag_plus_one);
        self.s_pn.try_set(i, pn);
        self.s_index.try_set(i, index);
        self.s_generation.try_set(i, generation);
    }
fn remove_at(inout self, hole0: u64) -> (u64, u64) {
        let removed = (
            at(in self.s_index.as_slice(), hole0),
            at(in self.s_generation.as_slice(), hole0),
        );
        self.s_space.try_set(hole0, 0);
        let mut hole = hole0;
        let mut j = hole0;
        loop {
            j = (j +% 1) & self.mask;
            let s = at(in self.s_space.as_slice(), j);
            if s == 0 {
                break;
            }
            let pn = at(in self.s_pn.as_slice(), j);
            let home = self.home(s -% 1, pn);
            // Move `j` into the hole unless its home lies cyclically in
            // (hole, j].
            let in_range = if hole <= j {
                hole < home && home <= j
            } else {
                hole < home || home <= j
            };
            if !in_range {
                let index = at(in self.s_index.as_slice(), j);
                let generation = at(in self.s_generation.as_slice(), j);
                self.set_slot(hole, s, pn, index, generation);
                self.s_space.try_set(j, 0);
                hole = j;
            }
        }
        removed
    }
fn park(
        inout self,
        space: PacketNumberSpace,
        pn: u64,
        deadline_ns: u64,
    ) -> Result[u64, ParkErrorKind] {
        if pn >= max_packet_number() {
            return Result::Err(ParkErrorKind::PacketNumberTooLarge);
        }
        let tag = space_tag(space);
        if self.find(tag, pn).is_some() {
            return Result::Err(ParkErrorKind::DuplicatePacket);
        }
        let (index, generation) = match self.wheel.insert(deadline_ns) {
            Result::Ok(h) => h,
            Result::Err(InsertErrorKind::Full) => {
                return Result::Err(ParkErrorKind::Full);
            },
            Result::Err(InsertErrorKind::DeadlineOutOfRange) => {
                return Result::Err(ParkErrorKind::DeadlineOutOfRange);
            },
        };
        self.k_space.try_set(index, tag);
        self.k_pn.try_set(index, pn);
        // Load factor <= 1/2 guarantees a free slot.
        let mut i = self.home(tag, pn);
        loop {
            if at(in self.s_space.as_slice(), i) == 0 {
                break;
            }
            i = (i +% 1) & self.mask;
        }
        self.set_slot(i, tag +% 1, pn, index, generation);
        Result::Ok(index)
    }
fn on_ack(inout self, space: PacketNumberSpace, pn: u64) -> Result[u64, LeaseError] {
        let Option::Some(i) = self.find(space_tag(space), pn) else {
            return Result::Err(LeaseError::NotOutstanding);
        };
        let (index, generation) = self.remove_at(i);
        match self.wheel.check(index, generation) {
            Option::Some(_) => Result::Err(LeaseError::NotOutstanding),
            Option::None => {
                self.wheel.unlink(index);
                self.wheel.release(index);
                Result::Ok(index)
            },
        }
    }
fn rearm(
        inout self,
        space: PacketNumberSpace,
        pn: u64,
        deadline_ns: u64,
    ) -> Result[(u64, u64), LeaseError] {
        if deadline_ns > max_time_ns() {
            return Result::Err(LeaseError::DeadlineOutOfRange);
        }
        let tag = space_tag(space);
        let Option::Some(i) = self.find(tag, pn) else {
            return Result::Err(LeaseError::NotOutstanding);
        };
        let old = at(in self.s_index.as_slice(), i);
        let generation = at(in self.s_generation.as_slice(), i);
        match self.wheel.check(old, generation) {
            Option::Some(_) => {
                return Result::Err(LeaseError::NotOutstanding);
            },
            Option::None => (),
        }
        self.wheel.unlink(old);
        self.wheel.release(old);
        // The cancel freed an entry and the deadline is in range, so this
        // insert cannot fail.
        match self.wheel.insert(deadline_ns) {
            Result::Ok((index, new_generation)) => {
                self.k_space.try_set(index, tag);
                self.k_pn.try_set(index, pn);
                self.set_slot(i, tag +% 1, pn, index, new_generation);
                Result::Ok((old, index))
            },
            Result::Err(_) => Result::Err(LeaseError::NotOutstanding),
        }
    }
}

fn next_power_of_two(n: u64) -> u64 {
    let mut p: u64 = 1;
    loop {
        if p >= n {
            break;
        }
        p = p *% 2;
    }
    p
}

pub fn lease_core_len(in l: LeaseCore) -> u64 {
    l.wheel.len
}

pub fn lease_core_contains(in l: LeaseCore, space: PacketNumberSpace, pn: u64) -> bool {
    l.find(space_tag(space), pn).is_some()
}

pub fn lease_core_park(
    inout l: LeaseCore,
    space: PacketNumberSpace,
    pn: u64,
    pto_deadline_ns: u64,
) -> Result[u64, ParkErrorKind] {
    l.park(space, pn, pto_deadline_ns)
}

pub fn lease_core_on_ack(
    inout l: LeaseCore,
    space: PacketNumberSpace,
    pn: u64,
) -> Result[u64, LeaseError] {
    l.on_ack(space, pn)
}

pub fn lease_core_rearm(
    inout l: LeaseCore,
    space: PacketNumberSpace,
    pn: u64,
    pto_deadline_ns: u64,
) -> Result[(u64, u64), LeaseError] {
    l.rearm(space, pn, pto_deadline_ns)
}
pub fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;

// Fixture uses actual validated build_wheel and the same table dimensions as
// lease_core_new. It supplies a small valid config, not a config proof.
fn fixture(capacity:u32,start:u64)->LeaseCore {
    let config=WheelConfig{tick_ns:1,slot_bits:2,levels:2,capacity:capacity,start_ns:start};
    let wheel=build_wheel(config);
    let cap=widen_u64(capacity);
    let slots=next_power_of_two(cap *% 2);
    LeaseCore {
        wheel,
        k_space: filled(cap,0), k_pn: filled(cap,0),
        s_space: filled(slots,0), s_pn: filled(slots,0),
        s_index: filled(slots,0), s_generation: filled(slots,0),
        mask: slots -% 1,
    }
}
fn tag_space(tag:u64)->PacketNumberSpace {
    if tag==0 {PacketNumberSpace::InitialSpace}
    else if tag==1 {PacketNumberSpace::HandshakeSpace}
    else {PacketNumberSpace::ApplicationData}
}
fn append_result(inout rows:ChunkSeq[u64],code:u64,a:u64,b:u64) {
    rows.push(code); rows.push(a); rows.push(b);
}
fn snapshot(inout rows:ChunkSeq[u64],in core:LeaseCore) {
    rows.push(lease_core_len(in core));
    rows.push(core.wheel.free_head);
    rows.push(core.wheel.next_seq);
    rows.push(core.wheel.overflow_min_tick);
    for i in 0..core.wheel.occupied.len() {
        rows.push(at(in core.wheel.occupied.as_slice(),i));
    }
    for i in 0..core.s_space.len() {
        let tag=at(in core.s_space.as_slice(),i);
        rows.push(tag);
        if tag==0 {rows.push(0);rows.push(0);rows.push(0);}
        else {
            rows.push(at(in core.s_pn.as_slice(),i));
            rows.push(at(in core.s_index.as_slice(),i));
            rows.push(at(in core.s_generation.as_slice(),i));
        }
    }
    for i in 0..core.wheel.capacity {
        for k in 3..7 {rows.push(at(in core.wheel.e.as_slice(),ix(i,k)));}
    }
    for i in 0..core.wheel.l.len() {rows.push(at(in core.wheel.l.as_slice(),i));}
}
fn observe(in actions:Slice[u64],cap:u32,start:u64)->ChunkSeq[u64] {
    let mut core=fixture(cap,start);
    let mut rows=ChunkSeq::new[u64]();
    for i in 0..(actions.len()/4) {
        let j=i *% 4;
        let op=at(in actions,j);
        let tag=at(in actions,j +% 1);
        let pn=at(in actions,j +% 2);
        let deadline=at(in actions,j +% 3);
        let space=tag_space(tag);
        if op==0 {
            match lease_core_park(inout core,space,pn,deadline) {
                Result::Ok(index)=>append_result(inout rows,0,index,0),
                Result::Err(ParkErrorKind::PacketNumberTooLarge)=>append_result(inout rows,1,0,0),
                Result::Err(ParkErrorKind::DuplicatePacket)=>append_result(inout rows,2,0,0),
                Result::Err(ParkErrorKind::Full)=>append_result(inout rows,3,0,0),
                Result::Err(ParkErrorKind::DeadlineOutOfRange)=>append_result(inout rows,4,0,0),
            }
        } else if op==1 {
            match lease_core_on_ack(inout core,space,pn) {
                Result::Ok(index)=>append_result(inout rows,0,index,0),
                Result::Err(_)=>append_result(inout rows,5,0,0),
            }
        } else if op==2 {
            match lease_core_rearm(inout core,space,pn,deadline) {
                Result::Ok((old,index))=>append_result(inout rows,0,old,index),
                Result::Err(LeaseError::NotOutstanding)=>append_result(inout rows,5,0,0),
                Result::Err(LeaseError::DeadlineOutOfRange)=>append_result(inout rows,6,0,0),
            }
        } else if op==3 {
            append_result(inout rows,7,if lease_core_contains(in core,space,pn) {1}else{0},0);
        } else if op==4 {
            let status=match core.wheel.check(pn,deadline) {
                Option::None=>0,
                Option::Some(HandleError::Foreign)=>1,
                Option::Some(HandleError::Stale)=>2,
            };
            append_result(inout rows,8,status,0);
        } else {
            // Deliberately inconsistent test-only index generation.
            // This is a fault-control state, not a supported public mutation.
            if let Option::Some(i)=core.find(tag,pn) {
                let _=core.s_generation.try_set(i,deadline);
            }
            append_result(inout rows,9,0,0);
        }
    }
    snapshot(inout rows,in core);
    rows
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {
        words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));
    }
    words
}
fn same_words(in a:Slice[u64],in b:Slice[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if at(in a,i)!=at(in b,i){return false;}}
    true
}
// empty lookup and foreign check
fn case_0()->bool {
    let actions=words_from_hex(in "0100000000000000000000000000000009000000000000000000000000000000030000000000000000000000000000000900000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000");
    let expected=words_from_hex(in "050000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000080000000000000001000000000000000000000000000000080000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000100000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// single park active generation
fn case_1()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000004000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// single ACK frees and increments
fn case_2()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000001000000000000000000000000000000090000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000003000000000000000000000000000000090000000000000000000000000000000100000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000002000000000000000000000000000000080000000000000002000000000000000000000000000000070000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff000000000100000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// index reused with fresh generation
fn case_3()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000100000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000001300000000000000010000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000002000000000000000000000000000000080000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001300000000000000000000000000000001000000000000000100000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// wrapped cluster head delete
fn case_4()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000000000000000000000000000000000000130000000000000001000000000000000000000000000000000000000000000021000000000000000100000000000000010000000000000000000000000000000900000000000000000000000000000003000000000000000000000000000000130000000000000000000000000000000300000000000000000000000000000021000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000020000000000000000000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000010000000000000021000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001300000000000000010000000000000000000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000010000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// wrapped cluster middle delete
fn case_5()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000000000000000000000000000000000000130000000000000001000000000000000000000000000000000000000000000021000000000000000100000000000000010000000000000000000000000000001300000000000000000000000000000003000000000000000000000000000000090000000000000000000000000000000300000000000000000000000000000021000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000020000000000000001000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000010000000000000021000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000020000000000000001000000000000000100000000000000ffffffff000000000300000000000000ffffffff0000000000000000000000000000000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// wrapped cluster tail delete
fn case_6()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000000000000000000000000000000000000130000000000000001000000000000000000000000000000000000000000000021000000000000000100000000000000010000000000000000000000000000002100000000000000000000000000000003000000000000000000000000000000090000000000000000000000000000000300000000000000000000000000000013000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000020000000000000002000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000010000000000000013000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff000000000100000000000000010000000000000000000000000000000000000000000000ffffffff0000000001000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// wrapped cluster cyclic home retained
fn case_7()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000013000000000000000100000000000000010000000000000000000000000000000900000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000013000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000020000000000000000000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001300000000000000020000000000000000000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000010000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// nonwrapped cluster head delete
fn case_8()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000400000000000000010000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000006000000000000000100000000000000010000000000000000000000000000000400000000000000000000000000000003000000000000000000000000000000050000000000000000000000000000000300000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000020000000000000000000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000500000000000000010000000000000000000000000000000100000000000000060000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000010000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// nonwrapped unrelated home retained
fn case_9()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000400000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000005000000000000000100000000000000010000000000000000000000000000000400000000000000000000000000000003000000000000000000000000000000010000000000000000000000000000000300000000000000000000000000000005000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000020000000000000000000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000500000000000000020000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000010000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// same PN different spaces retained
fn case_10()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000009000000000000000100000000000000000000000000000001000000000000000900000000000000010000000000000000000000000000000200000000000000090000000000000001000000000000000100000000000000010000000000000009000000000000000000000000000000030000000000000000000000000000000900000000000000000000000000000003000000000000000200000000000000090000000000000000000000000000000300000000000000010000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000000000000000000000000000000000000020000000000000001000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000009000000000000000200000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000020000000000000001000000000000000100000000000000ffffffff000000000300000000000000ffffffff0000000000000000000000000000000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// duplicate precedence over bad deadline
fn case_11()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000009000000000000000100000000000000000000000000000000000000000000000900000000000000ffffffffffffffff");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// packet boundary max inclusive and too large
fn case_12()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000ffffffffffffff3f0100000000000000000000000000000000000000000000000000000000000040010000000000000003000000000000000000000000000000ffffffffffffff3f0000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffffffffffff020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffffffffff3f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// full capacity retains exact state
fn case_13()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000000000000000000000000000000000013000000000000000100000000000000000000000000000000000000000000002100000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000400000000000000ffffffffffffffff");
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000ffffffff000000000400000000000000ffffffffffffffff02000000000000000000000000000000010000000000000013000000000000000100000000000000000000000000000001000000000000002100000000000000020000000000000000000000000000000100000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000010000000000000001000000000000000000000000000000000000000000000002000000000000000100000000000000000000000000000001000000000000000300000000000000010000000000000000000000000000000200000000000000ffffffff000000000100000000000000ffffffff00000000ffffffff0000000000000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// bad deadline without lease
fn case_14()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000ffffffffffffffff0300000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "040000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000100000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// rearm same key increments generation and changes list
fn case_15()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000200000000000000000000000000000009000000000000000200000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000300000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000002000000000000000000000000000000080000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000010000000000000001000000000000000200000000000000ffffffffffffffff04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000001000000000000000100000000000000ffffffff00000000ffffffff0000000002000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// rearm full table succeeds after release
fn case_16()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000009000000000000000100000000000000000000000000000000000000000000001300000000000000010000000000000000000000000000000000000000000000210000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000000000000000000001300000000000000020000000000000004000000000000000000000000000000010000000000000000000000000000000400000000000000000000000000000001000000000000000100000000000000");
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000001000000000000000800000000000000020000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000ffffffff000000000500000000000000ffffffffffffffff06000000000000000000000000000000010000000000000013000000000000000100000000000000010000000000000001000000000000002100000000000000020000000000000000000000000000000100000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000020000000000000001000000000000000100000000000000ffffffff00000000ffffffff000000000200000000000000000000000000000000000000000000000300000000000000010000000000000000000000000000000200000000000000ffffffff000000000100000000000000ffffffff00000000ffffffff000000000000000000000000030000000000000001000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// rearm missing and deadline precedence
fn case_17()->bool {
    let actions=words_from_hex(in "0200000000000000000000000000000009000000000000000200000000000000020000000000000000000000000000000900000000000000ffffffffffffffff");
    let expected=words_from_hex(in "050000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000100000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// rearm bad deadline preserves original live row
fn case_18()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000009000000000000000100000000000000020000000000000000000000000000000900000000000000ffffffffffffffff0400000000000000000000000000000000000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// rearm then ACK returns exact reused index
fn case_19()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000200000000000000000000000000000009000000000000000200000000000000010000000000000000000000000000000900000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000300000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000002000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000ffffffff000000000100000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// stale indexed generation removes mapping but not wheel
fn case_20()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000500000000000000000000000000000009000000000000000100000000000000010000000000000000000000000000000900000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// stale indexed generation rearm refusal preserves row
fn case_21()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000500000000000000000000000000000009000000000000000100000000000000020000000000000000000000000000000900000000000000020000000000000004000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000001000000000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// overflow sole retirement clears overflow minimum
fn case_22()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000010000000000000000100000000000000000000000000000009000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff000000000100000000000000ffffffff000000000000000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// overflow retirement leaves remaining entry and prior hint
fn case_23()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000009000000000000001000000000000000000000000000000000000000000000001300000000000000110000000000000001000000000000000000000000000000090000000000000000000000000000000300000000000000000000000000000013000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000001000000000000000000000000000000010000000000000000000000000000000200000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001300000000000000010000000000000000000000000000000100000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff0000000008000000000000000000000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000100000000000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// ready sorted head/middle removal
fn case_24()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000009000000000000000300000000000000000000000000000000000000000000001300000000000000010000000000000000000000000000000000000000000000210000000000000002000000000000000100000000000000000000000000000021000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000020000000000000002000000000000000300000000000000ffffffffffffffff000000000000000000000000000000000100000000000000130000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000009000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff0000000009000000000000000000000000000000ffffffff00000000000000000000000009000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000");
    let rows=observe(in actions,4,4);
    same_words(in rows,in expected)
}
// capacity one wraps and reuses
fn case_25()->bool {
    let actions=words_from_hex(in "00000000000000000000000000000000090000000000000001000000000000000100000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000001300000000000000010000000000000002000000000000000000000000000000130000000000000002000000000000000400000000000000000000000000000000000000000000000200000000000000");
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000100000000000000ffffffff000000000300000000000000ffffffffffffffff04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001300000000000000000000000000000002000000000000000200000000000000ffffffff00000000ffffffff000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,1,0);
    same_words(in rows,in expected)
}
// shift rearmed generation and ACK through collision cluster
fn case_26()->bool {
    let actions=words_from_hex(in "000000000000000000000000000000000900000000000000010000000000000000000000000000000000000000000000130000000000000001000000000000000200000000000000000000000000000013000000000000000100000000000000000000000000000000000000000000002100000000000000010000000000000001000000000000000000000000000000090000000000000000000000000000000100000000000000000000000000000013000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000400000000000000ffffffffffffffff02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000002100000000000000020000000000000000000000000000000100000000000000ffffffff000000000300000000000000ffffffff000000000200000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000002000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
// same PN across colliding spaces remains distinct
fn case_27()->bool {
    let actions=words_from_hex(in "0000000000000000000000000000000002000000000000000100000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000200000000000000020000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000003000000000000000200000000000000020000000000000000000000000000000300000000000000010000000000000002000000000000000000000000000000");
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000001000000000000000000000000000000070000000000000000000000000000000000000000000000020000000000000001000000000000000300000000000000ffffffffffffffff02000000000000000000000000000000030000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000020000000000000001000000000000000100000000000000ffffffff000000000300000000000000ffffffff0000000000000000000000000000000000000000ffffffff0000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000");
    let rows=observe(in actions,4,0);
    same_words(in rows,in expected)
}
fn main()->u64 {
    if !case_0(){return 100;}
    if !case_1(){return 101;}
    if !case_2(){return 102;}
    if !case_3(){return 103;}
    if !case_4(){return 104;}
    if !case_5(){return 105;}
    if !case_6(){return 106;}
    if !case_7(){return 107;}
    if !case_8(){return 108;}
    if !case_9(){return 109;}
    if !case_10(){return 110;}
    if !case_11(){return 111;}
    if !case_12(){return 112;}
    if !case_13(){return 113;}
    if !case_14(){return 114;}
    if !case_15(){return 115;}
    if !case_16(){return 116;}
    if !case_17(){return 117;}
    if !case_18(){return 118;}
    if !case_19(){return 119;}
    if !case_20(){return 120;}
    if !case_21(){return 121;}
    if !case_22(){return 122;}
    if !case_23(){return 123;}
    if !case_24(){return 124;}
    if !case_25(){return 125;}
    if !case_26(){return 126;}
    if !case_27(){return 127;}
    42
}

```

## Mutation controls

Apply one exact replacement at a time in the unchanged production
projection, leaving all fixture expectations intact. The marked
case should reject each mutation. The changed observer array gives
the complete mutated state and result trace for the same input; the
original direct equality should not hold.

### packet_number_limit

Case `case_12`.

Before:
```vesper
if pn >= max_packet_number() {
```
After:
```vesper
if pn > max_packet_number() {
```

Changed observer words: `[0,0,0,0,1,0,7,1,0,2,2,2,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4611686018427387904,1,0,1,4611686018427387903,0,0,0,0,0,0,0,4294967295,1,1,0,0,4294967295,1,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,0,1,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### duplicate_unchecked

Case `case_11`.

Before:
```vesper
if self.find(tag, pn).is_some() {
```
After:
```vesper
if false {
```

Changed observer words: `[0,0,0,4,0,0,1,1,1,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,0,0,4294967295,4294967295,1,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### home_wrong_packet

Case `case_1`.

Before:
```vesper
mix(tag, pn) & self.mask
```
After:
```vesper
mix(tag, 0) & self.mask
```

Changed observer words: `[0,0,0,8,0,0,7,1,0,1,1,1,18446744073709551615,2,0,1,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4294967295,4294967295,1,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### lookup_wrong_space

Case `case_27`.

Before:
```vesper
s == (tag +% 1) && at(in self.s_pn.as_slice(), i) == pn
```
After:
```vesper
at(in self.s_pn.as_slice(), i) == pn
```

Changed observer words: `[0,0,0,2,0,0,0,1,0,0,0,0,7,0,0,7,1,0,7,0,0,1,0,2,18446744073709551615,2,0,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,2,4294967295,0,4294967295,4294967295,1,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,1,1,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### slot_wrong_generation

Case `case_15`.

Before:
```vesper
self.s_generation.try_set(i, generation);
```
After:
```vesper
self.s_generation.try_set(i, 0);
```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,0,0,7,1,0,1,1,2,18446744073709551615,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,0,1,4294967295,4294967295,2,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### slot_wrong_index

Case `case_4`.

Before:
```vesper
self.s_index.try_set(i, index);
```
After:
```vesper
self.s_index.try_set(i, 0);
```

Changed observer words: `[0,0,0,0,1,0,0,2,0,0,0,0,7,1,0,7,1,0,2,0,3,18446744073709551615,2,0,1,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,19,0,0,1,4294967295,3,4294967295,0,4294967295,2,1,0,1,4294967295,1,0,4294967295,4294967295,4294967295,4294967295,4294967295,1,2,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### remove_wrong_handle

Case `case_19`.

Before:
```vesper
at(in self.s_generation.as_slice(), hole0),
```
After:
```vesper
0,
```

Changed observer words: `[0,0,0,0,0,0,5,0,0,8,0,0,7,0,0,1,1,2,18446744073709551615,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,4294967295,2,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### leave_deleted_slot

Case `case_2`.

Before:
```vesper
self.s_space.try_set(hole0, 0);
```
After:
```vesper

```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,2,0,7,1,0,5,0,0,0,0,1,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,0,1,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wrong_nonwrap_range

Case `case_8`.

Before:
```vesper
hole < home && home <= j
```
After:
```vesper
hole <= home && home <= j
```

Changed observer words: `[0,0,0,0,1,0,0,2,0,0,0,0,7,0,0,7,0,0,2,0,3,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5,1,0,1,6,2,0,0,0,0,0,1,4294967295,3,4294967295,0,4294967295,2,1,0,1,4294967295,1,0,4294967295,4294967295,4294967295,4294967295,4294967295,1,2,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wrong_wrap_range

Case `case_7`.

Before:
```vesper
hole < home || home <= j
```
After:
```vesper
hole < home && home <= j
```

Changed observer words: `[0,0,0,0,1,0,0,2,0,0,0,0,7,0,0,7,1,0,2,0,3,18446744073709551615,2,0,1,19,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,4294967295,3,4294967295,0,4294967295,2,1,0,1,4294967295,1,0,4294967295,4294967295,4294967295,4294967295,4294967295,1,2,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### reverse_shift

Case `case_4`.

Before:
```vesper
if !in_range {
```
After:
```vesper
if in_range {
```

Changed observer words: `[0,0,0,0,1,0,0,2,0,0,0,0,7,0,0,7,0,0,2,0,3,18446744073709551615,2,0,1,19,1,0,1,33,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,3,4294967295,0,4294967295,2,1,0,1,4294967295,1,0,4294967295,4294967295,4294967295,4294967295,4294967295,1,2,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### shift_no_generation

Case `case_26`.

Before:
```vesper
let generation = at(in self.s_generation.as_slice(), j);
```
After:
```vesper
let generation = 0;
```

Changed observer words: `[0,0,0,0,1,0,0,1,1,0,2,0,0,0,0,5,0,0,2,0,4,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,33,2,0,1,4294967295,3,4294967295,1,4294967295,2,1,0,1,4294967295,1,0,4294967295,4294967295,4294967295,4294967295,4294967295,1,2,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wheel_foreign_boundary

Case `case_0`.

Before:
```vesper
if index >= self.capacity {
```
After:
```vesper
if index > self.capacity {
```

Changed observer words: `[5,0,0,7,0,0,8,0,0,8,2,0,0,0,0,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wheel_stale_gen

Case `case_3`.

Before:
```vesper
|| at(in self.e.as_slice(), ix(index, 3)) != generation
```
After:
```vesper

```

Changed observer words: `[0,0,0,0,0,0,0,0,0,8,0,0,8,0,0,1,1,2,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,19,0,1,1,4294967295,4294967295,1,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wheel_release_generation

Case `case_2`.

Before:
```vesper
generation +% 1);
```
After:
```vesper
generation);
```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,2,0,7,0,0,5,0,0,0,0,1,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wheel_release_live_list

Case `case_2`.

Before:
```vesper
self.e.try_set(ix(index, 6), no_link());
```
After:
```vesper

```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,0,0,7,0,0,5,0,0,0,0,1,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,1,1,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wheel_release_free_head

Case `case_2`.

Before:
```vesper
self.free_head = index;
```
After:
```vesper
self.free_head = self.free_head;
```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,2,0,7,0,0,5,0,0,0,1,1,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### wheel_release_len

Case `case_2`.

Before:
```vesper
self.len = self.len -% 1;
```
After:
```vesper
self.len = self.len;
```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,2,0,7,0,0,5,0,0,1,0,1,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### unlink_wrong_head

Case `case_4`.

Before:
```vesper
self.l.try_set(lx(list, 0), link_word(next));
```
After:
```vesper
self.l.try_set(lx(list, 0), no_link());
```

Changed observer words: `[0,0,0,0,1,0,0,2,0,0,0,0,7,1,0,7,1,0,2,0,3,18446744073709551615,0,0,1,33,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,19,1,0,1,4294967295,3,4294967295,0,4294967295,2,1,0,1,4294967295,1,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,2,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### unlink_wrong_tail

Case `case_6`.

Before:
```vesper
self.l.try_set(lx(list, 1), link_word(prev));
```
After:
```vesper
self.l.try_set(lx(list, 1), no_link());
```

Changed observer words: `[0,0,0,0,1,0,0,2,0,0,2,0,7,1,0,7,1,0,2,2,3,18446744073709551615,2,0,1,19,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,0,0,4294967295,1,1,0,0,4294967295,1,1,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### clear_occupied_wrong

Case `case_2`.

Before:
```vesper
bits & ~wrapping_shl_u64(1, wrapping_u32(slot))
```
After:
```vesper
bits
```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,2,0,7,0,0,5,0,0,0,0,1,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### ack_wrong_generation_check

Case `case_2`.

Before:
```vesper
match self.wheel.check(index, generation) {
```
After:
```vesper
match self.wheel.check(index, generation +% 1) {
```

Changed observer words: `[0,0,0,5,0,0,8,0,0,8,2,0,7,0,0,5,0,0,1,1,1,18446744073709551615,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4294967295,4294967295,1,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### rearm_no_stale_gate

Case `case_21`.

Before:
```vesper
match self.wheel.check(old, generation) {
```
After:
```vesper
match self.wheel.check(old, 0) {
```

Changed observer words: `[0,0,0,9,0,0,0,0,0,8,2,0,7,1,0,1,1,2,18446744073709551615,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,1,1,4294967295,4294967295,2,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### rearm_wrong_deadline

Case `case_15`.

Before:
```vesper
match self.wheel.insert(deadline_ns) {
            Result::Ok((index, new_generation))
```
After:
```vesper
match self.wheel.insert(0) {
            Result::Ok((index, new_generation))
```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,0,0,7,1,0,1,1,2,18446744073709551615,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,1,1,4294967295,4294967295,0,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### rearm_no_republish

Case `case_15`.

Before:
```vesper
self.set_slot(i, tag +% 1, pn, index, new_generation);
```
After:
```vesper

```

Changed observer words: `[0,0,0,0,0,0,8,2,0,8,0,0,7,1,0,1,1,2,18446744073709551615,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,0,1,4294967295,4294967295,2,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.

### overflow_no_clear

Case `case_22`.

Before:
```vesper
self.overflow_min_tick = u64_max();
```
After:
```vesper

```

Changed observer words: `[0,0,0,0,0,0,0,0,1,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4294967295,1,4294967295,0,4294967295,2,4294967295,0,4294967295,3,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]`.
