# Source-linked fiber idle-cache custody and generation lookup (Chapter 1 items 13 and 20)

## Actual source and scope

The fixture retains unchanged `Record`, `Evidence`, `Stack`,
`Fibers`, `fibers_new`, `worker_fibers`, `claim_idle`,
`fibers_idle_stacks`, `next_serial`, `index_of`, `record_of`,
`free_record`, `evidence_slot_of` and `evidence_at` from
`packages/vesper-fiber-abi/src/fibers.ves`. The test-only
hex utilities come from `packages/vesper-disasm/src/text.ves`.
The complete actual Fibers representation is retained, including
record and free tables, evidence, serial and identity, error
and abandoned counters, cache-size flag and idle stacks. The
fixture creates finite rows directly and observes their complete
state before/after actual operations. It does not perform the
foreign reservations in the proof fixture, nor reconstruct the
arbitrary source-level fiber creation path.

## Cache and identity semantics

`claim_idle` scans indices starting at the idle array's length
and decrementing before each row lookup. An exact usable-length
match is required; neither smaller nor larger usable length is
admitted. On a hit it pops the last row, replaces the selected
slot with the popped row if the selected index still exists,
and returns the originally matched row. On a miss the full
state is unchanged. Consequently the selected row is the
highest matching index in the **current** array. Swap-pop can
change relative array order, so this is not an unchanging
chronological insertion-age theorem. The full state controls
include a sequence that distinguishes these policies. A valid
cache must supply unique, currently owned, zeroed, correctly
reserved non-overlapping mappings with usable size/extent
facts; the lookup itself does not verify those invariants.
Raw zero-size and maximum-word controls exercise comparison,
not valid reservation admission. Normal fibers begin without
arbitrary-size caching; worker fibers enable it. This flag is
used by the separate effectful placement/release paths, not
by claim_idle's exact-match scan.

The complete record lookup masks the low half of the requested
handle to obtain the index, checks exact nonzero full-handle
equality, and otherwise returns the actual free record.
Stale generations of the same slot fail; a record in the wrong
slot is not found by scanning unrelated rows. The lookup does
not filter lifecycle phase; its callers do. Fresh serial
issuance and index capacity are caller premises. The raw
next_serial update is modulo 2^64, not a proof generation can
validly wrap: place_stack's separate generation guard and
other lifecycle paths are outside the pure proof.

Evidence selection scans in ascending index order and returns
the first exact nonzero unfreed handle. Raw evidence_at is
a separate row access: it returns the stored row even when
freed, or its exact missing sentinel with freed=true.
Malformed duplicate handles and zero share counts are
explicit finite controls, not claims valid evidence tables
permit duplicate live handles or invalid share ownership.
Valid handle generation, unique custody, reference counting,
foreign release, reservation/protection, scheduling and
actual switch-frame semantics remain outside this proof.

## Lean scope

`FiberCustodyProof.lean` gives 19 source-linked theorem
statements. The exact emitted loop's nonmatching row step
consumes seven fuel levels and leaves both the Fibers state
and requested length unchanged. NoMatchChain explicitly
describes a supplied finite decreasing suffix of present
nonmatching rows; its proof composes the actual emitted
step by induction. From the actual initial idle size,
claim_no_match reaches the empty scan after such a suffix.
The two claim_first_hit_*_after_suffix statements compose
that suffix with an exact matching read, last-row pop premise
and selected index relative to popped size, yielding the
actual full state with optional slot replacement. This
characterizes the selected current-array suffix under
explicit complete-row, nonwrapping index and exact lookup
premises, not all possible interleavings or mapping lifetimes.
The evidence scan equations give actual exhausted, exact
nonzero/unfreed hit, freed skip and wrong-handle skip
continuations. The record hit/stale/miss/zero and raw evidence
lookup equations state the actual return rows, and serial_step
states the full returned state update. No mutable-element
alias lookup or try_get_mut is used: normal emission explicitly
writes the popped array and setIfInBounds result back to Fibers.

`FiberCustodyDirectProof.lean` enumerates 40 complete finite
observations against that real unadapted emitted module.
The observation includes all record/free/evidence/idle fields,
constructor metadata, every claim's selected row and remaining
stack table, each actual record/evidence lookup, serial steps,
and final complete Fibers state. The fixture's expected arrays
are independently specified by finite reverse scan/swap-pop,
full handle comparison and ascending evidence scan. The
finite fuel bound is named; no full source scheduler theorem.

| Case | Expected distinction |
| --- | --- |
| 0 | normal constructor empty |
| 1 | worker constructor empty |
| 2 | empty cache miss |
| 3 | one exact claim |
| 4 | one wrong usable length cannot lend a smaller stack |
| 5 | newest matching index last |
| 6 | middle matching row swap-pop preserves last record |
| 7 | first matching row swap-pop |
| 8 | multiple same lengths consume each once |
| 9 | alternating lengths preserve exact custody |
| 10 | swap-pop order is current table index not chronological insertion |
| 11 | same map length distinct usable length |
| 12 | raw zero-size row, not valid mapping claim |
| 13 | full maximum word usable length raw comparison |
| 14 | cache claim preserves all other live values |
| 15 | record matching full nonzero generation |
| 16 | stale generation same slot refused |
| 17 | low-half index must select matching row |
| 18 | out of range low-half index |
| 19 | zero handle with raw zero row is not found |
| 20 | zero generation nonzero handle raw exact; caller must issue valid serial |
| 21 | max serial valid raw handle low index |
| 22 | phase not filtered by record lookup; caller checks phase |
| 23 | wrong slot row handle cannot authenticate by scan |
| 24 | evidence first live matching lookup |
| 25 | freed evidence inaccessible by handle but inspectable by raw row |
| 26 | freed duplicate ignored then live row |
| 27 | malformed duplicate live handles choose first |
| 28 | zero handle never selected even if not freed |
| 29 | unknown evidence falls through; index missing sentinel |
| 30 | raw evidence live row zero share not filtered by lookup |
| 31 | evidence maximum handle exact |
| 32 | serial step preserves other state |
| 33 | serial raw half mask boundary; caller generation guard outside |
| 34 | raw serial modulo wrap not valid fresh generation |
| 35 | normal constructor does not enable size cache even with records |
| 36 | worker constructor enables size cache |
| 37 | interleaved failed and successful exact claims |
| 38 | lookup after cache compaction preserves handle/evidence tables |
| 39 | longer cache scan with no exact match |

## Replay

Save the exact fixture below as Main.ves. The pinned Vesper
compiler should check it, and evaluator, JIT and linked native
execution should return 42. Emit the normal module with
`vesper emit Main.ves --emit lean -o FiberCustodyExtract.lean`,
compile with `lean -o FiberCustodyExtract.olean FiberCustodyExtract.lean`,
and check FiberCustodyProof.lean and FiberCustodyDirectProof.lean
with the emitted module on LEAN_PATH. The axioms audit should
use only standard propext, Classical.choice and Quot.sound,
or no axioms.

The existing real public Linux replay
`tests/executable/fiber-host` should check and build
(`vesper build tests/executable/fiber-host -o host-replay`).
Its linked executable should exit zero when its entire report
matches `data/host.golden`, including the stale-generation
handle, stack reuse/zeroing and close, fixed-base claim and
release controls. This is the existing real switch/FFI execution
test, not a proof of every host scheduling or reservation
history, and does not infer macOS/Windows behavior.

The mutation controls replace exactly one production expression
in the fixture and retain only the target case with a main
which returns 42 on its expected observation and 100 otherwise.
Each altered native fixture should reject that expected
observation; its genuine normal emitted module should accept
the changed concrete row and reject the original equality.

## Exact source fixture

```vesper
const HALF_MASK: u64 = 4294967295;
const PHASE_FREE: u64 = 0;
pub const ERROR_NONE: u64 = 0;
copy struct Record {
    handle: u64,
    phase: u64,
    fiber_id: u64,
    ctx: u64,
    map: u64,
    map_len: u64,
    stack_base: u64,
    stack_len: u64,
    data: u64,
    data_len: u64,
    evidence: u64,
    parks: u64,
    status: u64,
    result: u64,
    fixed: bool,
    // The data frame a relocation left behind, until the fiber has run past
    // its reload point; 0 for none.
    retired: u64,
}

copy struct Evidence {
    handle: u64,
    header: u64,
    len: u64,
    // The handle's share, if it is not freed, and one per fiber.
    shares: u64,
    freed: bool,
}

copy struct Stack {
    map: u64,
    map_len: u64,
    base: u64,
    len: u64,
}

pub struct Fibers {
    records: ChunkSeq[Record],
    free: ChunkSeq[u64],
    evidence: ChunkSeq[Evidence],
    /// The last handle, fiber id and evidence identity issued.
    serial: u64,
    identity: u64,
    error: u64,
    abandoned: u64,
    /// System-placed reservations of ended fibers, zeroed.
    cache_sizes: bool,
    idle: ChunkSeq[Stack],
}
pub fn fibers_new() -> Fibers {
    Fibers {
        records: ChunkSeq::new[Record](),
        free: ChunkSeq::new[u64](),
        evidence: ChunkSeq::new[Evidence](),
        serial: 0,
        identity: 0,
        error: ERROR_NONE,
        abandoned: 0,
        cache_sizes: false,
        idle: ChunkSeq::new[Stack](),
    }
}

pub fn worker_fibers() -> Fibers {
    let mut fibers = fibers_new();
    fibers.cache_sizes = true;
    fibers
}

fn next_serial(inout fibers.{serial}: Fibers) -> u64 {
    fibers.serial = fibers.serial +% 1;
    fibers.serial
}

fn claim_idle(inout fibers.{idle}: Fibers, len: u64) -> Option[Stack] {
    let mut i = fibers.idle.len();
    while i != 0 {
        i = i -% 1;
        if let Option::Some(stack) = fibers.idle.try_get(i) {
            if stack.len == len {
                let Option::Some(last) = fibers.idle.pop() else {
                    return Option::None;
                };
                if i < fibers.idle.len() {
                    let _ = fibers.idle.try_set(i, last);
                }
                return Option::Some(stack);
            }
        }
    }
    Option::None
}

pub fn fibers_idle_stacks(in fibers: Fibers) -> u64 {
    fibers.idle.len()
}

fn evidence_slot_of(in fibers: Fibers, handle: u64) -> Option[u64] {
    for i in 0..fibers.evidence.len() {
        match fibers.evidence.try_get(i) {
            Option::Some(found) => {
                if found.handle == handle && !found.freed && handle != 0 {
                    return Option::Some(i);
                }
            },
            Option::None => {},
        }
    }
    Option::None
}

fn evidence_at(in fibers: Fibers, index: u64) -> Evidence {
    match fibers.evidence.try_get(index) {
        Option::Some(found) => found,
        Option::None => Evidence { handle: 0, header: 0, len: 0, shares: 0, freed: true },
    }
}

fn free_record() -> Record {
    Record {
        handle: 0,
        phase: PHASE_FREE,
        fiber_id: 0,
        ctx: 0,
        map: 0,
        map_len: 0,
        stack_base: 0,
        stack_len: 0,
        data: 0,
        data_len: 0,
        evidence: 0,
        parks: 0,
        status: 0,
        result: 0,
        fixed: false,
        retired: 0,
    }
}

fn index_of(handle: u64) -> u64 {
    handle & HALF_MASK
}

fn record_of(in fibers: Fibers, handle: u64) -> Record {
    match fibers.records.try_get(index_of(handle)) {
        Option::Some(found) => if found.handle == handle && handle != 0 {
            found
        } else {
            free_record()
        },
        Option::None => free_record(),
    }
}

const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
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
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}


fn word(in seq:Slice[u64],i:u64)->u64 {seq.try_get(i).unwrap_or(0)}
fn bit(value:bool)->u64 {if value {1}else{0}}
fn put_stack(inout obs:ChunkSeq[u64],row:Stack) {
    obs.push(row.map);obs.push(row.map_len);obs.push(row.base);obs.push(row.len);
}
fn put_record(inout obs:ChunkSeq[u64],row:Record) {
    obs.push(row.handle);obs.push(row.phase);obs.push(row.fiber_id);obs.push(row.ctx);
    obs.push(row.map);obs.push(row.map_len);obs.push(row.stack_base);obs.push(row.stack_len);
    obs.push(row.data);obs.push(row.data_len);obs.push(row.evidence);obs.push(row.parks);
    obs.push(row.status);obs.push(row.result);obs.push(bit(row.fixed));obs.push(row.retired);
}
fn put_evidence(inout obs:ChunkSeq[u64],row:Evidence) {
    obs.push(row.handle);obs.push(row.header);obs.push(row.len);obs.push(row.shares);obs.push(bit(row.freed));
}
fn put_state(inout obs:ChunkSeq[u64],in fibers:Fibers) {
    obs.push(fibers.serial);obs.push(fibers.identity);obs.push(fibers.error);obs.push(fibers.abandoned);
    obs.push(bit(fibers.cache_sizes));
    obs.push(fibers.records.len());
    for i in 0..fibers.records.len(){if let Option::Some(row)=fibers.records.try_get(i){put_record(inout obs,row);}}
    obs.push(fibers.free.len());
    for i in 0..fibers.free.len(){obs.push(fibers.free.try_get(i).unwrap_or(0));}
    obs.push(fibers.evidence.len());
    for i in 0..fibers.evidence.len(){if let Option::Some(row)=fibers.evidence.try_get(i){put_evidence(inout obs,row);}}
    obs.push(fibers_idle_stacks(in fibers));
    for i in 0..fibers.idle.len(){if let Option::Some(row)=fibers.idle.try_get(i){put_stack(inout obs,row);}}
}
fn fixture_fibers(worker:bool,in stacks:Slice[u64],in records:Slice[u64],in evidence:Slice[u64],in free:Slice[u64],in meta:Slice[u64])->Fibers {
    let mut fibers=if worker {worker_fibers()}else{fibers_new()};
    if meta.len()==4 {
        fibers.serial=word(in meta,0);fibers.identity=word(in meta,1);fibers.error=word(in meta,2);fibers.abandoned=word(in meta,3);
    }
    for i in 0..stacks.len()/4 {
        let at:u64=i*%4;
        fibers.idle.push(Stack {map:word(in stacks,at),map_len:word(in stacks,at+%1),base:word(in stacks,at+%2),len:word(in stacks,at+%3)});
    }
    for i in 0..records.len()/16 {
        let at:u64=i*%16;
        fibers.records.push(Record {handle:word(in records,at),phase:word(in records,at+%1),fiber_id:word(in records,at+%2),ctx:word(in records,at+%3),
            map:word(in records,at+%4),map_len:word(in records,at+%5),stack_base:word(in records,at+%6),stack_len:word(in records,at+%7),
            data:word(in records,at+%8),data_len:word(in records,at+%9),evidence:word(in records,at+%10),parks:word(in records,at+%11),
            status:word(in records,at+%12),result:word(in records,at+%13),fixed:word(in records,at+%14)!=0,retired:word(in records,at+%15)});
    }
    for i in 0..evidence.len()/5 {
        let at:u64=i*%5;
        fibers.evidence.push(Evidence {handle:word(in evidence,at),header:word(in evidence,at+%1),len:word(in evidence,at+%2),shares:word(in evidence,at+%3),freed:word(in evidence,at+%4)!=0});
    }
    fibers.free.extend(in free);
    fibers
}
fn observe_fibers(worker:bool,in stacks:Slice[u64],in records:Slice[u64],in evidence:Slice[u64],in free:Slice[u64],
                   in meta:Slice[u64],in requests:Slice[u64],in queries:Slice[u64],serial_steps:u64)->ChunkSeq[u64] {
    let mut fibers=fixture_fibers(worker,in stacks,in records,in evidence,in free,in meta);
    let mut obs=ChunkSeq::new[u64]();
    put_state(inout obs,in fibers);
    for j in 0..requests.len() {
        let len=word(in requests,j);
        match claim_idle(inout fibers,len) {
            Option::Some(row)=>{obs.push(1);put_stack(inout obs,row);},
            Option::None=>{obs.push(0);},
        };
        obs.push(fibers_idle_stacks(in fibers));
        for i in 0..fibers.idle.len(){if let Option::Some(row)=fibers.idle.try_get(i){put_stack(inout obs,row);}}
    }
    for j in 0..queries.len()/3 {
        let at:u64=j*%3;
        let handle=word(in queries,at);
        obs.push(index_of(handle));
        put_record(inout obs,record_of(in fibers,handle));
        match evidence_slot_of(in fibers,word(in queries,at+%1)) {
            Option::Some(slot)=>{obs.push(1);obs.push(slot);},
            Option::None=>{obs.push(0);obs.push(0);},
        };
        put_evidence(inout obs,evidence_at(in fibers,word(in queries,at+%2)));
    }
    for i in 0..serial_steps {obs.push(next_serial(inout fibers));}
    put_state(inout obs,in fibers);
    obs
}
fn same_words(in actual:ChunkSeq[u64],in expected:ChunkSeq[u64])->bool {
    if actual.len()!=expected.len(){return false;}
    for i in 0..actual.len(){if actual.try_get(i).unwrap_or(0)!=expected.try_get(i).unwrap_or(0){return false;}}
    true
}

// case 0: normal constructor empty
fn case_0()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: worker constructor empty
fn case_1()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: empty cache miss
fn case_2()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: one exact claim
fn case_3()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: one wrong usable length cannot lend a smaller stack
fn case_4()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "00800000000000000020000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000");
    same_words(in actual,in expected)
}

// case 5: newest matching index last
fn case_5()->bool {
    let stacks=words_from_hex(in "000001000000000000600000000000000020010000000000004000000000000000000200000000000060000000000000002002000000000000400000000000000000030000000000006000000000000000200300000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000600000000000000020020000000000004000000000000000000300000000000060000000000000002003000000000000400000000000000100000000000000000003000000000000600000000000000020030000000000004000000000000002000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000600000000000000020020000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000006000000000000000200200000000000040000000000000");
    same_words(in actual,in expected)
}

// case 6: middle matching row swap-pop preserves last record
fn case_6()->bool {
    let stacks=words_from_hex(in "000001000000000000a00000000000000020010000000000008000000000000000000200000000000060000000000000002002000000000000400000000000000000030000000000002001000000000000200300000000000000010000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000001000000000000a00000000000000020010000000000008000000000000000000200000000000060000000000000002002000000000000400000000000000000030000000000002001000000000000200300000000000000010000000000010000000000000000000200000000000060000000000000002002000000000000400000000000000200000000000000000001000000000000a0000000000000002001000000000000800000000000000000030000000000002001000000000000200300000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000001000000000000a0000000000000002001000000000000800000000000000000030000000000002001000000000000200300000000000000010000000000");
    same_words(in actual,in expected)
}

// case 7: first matching row swap-pop
fn case_7()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000000002000000000000a0000000000000002002000000000000800000000000000000030000000000002001000000000000200300000000000000010000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000020010000000000002003000000000000000100000000000100000000000000000001000000000000600000000000000020010000000000004000000000000002000000000000000000030000000000002001000000000000200300000000000000010000000000000002000000000000a0000000000000002002000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000030000000000002001000000000000200300000000000000010000000000000002000000000000a000000000000000200200000000000080000000000000");
    same_words(in actual,in expected)
}

// case 8: multiple same lengths consume each once
fn case_8()->bool {
    let stacks=words_from_hex(in "000001000000000000600000000000000020010000000000004000000000000000000200000000000060000000000000002002000000000000400000000000000000030000000000006000000000000000200300000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000004000000000000000400000000000000040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000030000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000006000000000000000200200000000000040000000000000000003000000000000600000000000000020030000000000004000000000000001000000000000000000030000000000006000000000000000200300000000000040000000000000020000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000006000000000000000200200000000000040000000000000010000000000000000000200000000000060000000000000002002000000000000400000000000000100000000000000000001000000000000600000000000000020010000000000004000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: alternating lengths preserve exact custody
fn case_9()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000060000000000000002003000000000000400000000000000000040000000000002001000000000000200400000000000000010000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "00400000000000000080000000000000000001000000000000400000000000000080000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a000000000000000200200000000000080000000000000000003000000000000600000000000000020030000000000004000000000000000000400000000000020010000000000002004000000000000000100000000000100000000000000000003000000000000600000000000000020030000000000004000000000000003000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000400000000000020010000000000002004000000000000000100000000000100000000000000000002000000000000a000000000000000200200000000000080000000000000020000000000000000000100000000000060000000000000002001000000000000400000000000000000040000000000002001000000000000200400000000000000010000000000010000000000000000000400000000000020010000000000002004000000000000000100000000000100000000000000000001000000000000600000000000000020010000000000004000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: swap-pop order is current table index not chronological insertion
fn case_10()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000000002000000000000a0000000000000002002000000000000800000000000000000030000000000002001000000000000200300000000000000010000000000000004000000000000a000000000000000200400000000000080000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000008000000000000000800000000000000000010000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a0000000000000002002000000000000800000000000000000030000000000002001000000000000200300000000000000010000000000000004000000000000a000000000000000200400000000000080000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000300000000000000000004000000000000a000000000000000200400000000000080000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000020010000000000002003000000000000000100000000000100000000000000000002000000000000a0000000000000002002000000000000800000000000000200000000000000000004000000000000a00000000000000020040000000000008000000000000000000300000000000020010000000000002003000000000000000100000000000100000000000000000004000000000000a00000000000000020040000000000008000000000000001000000000000000000030000000000002001000000000000200300000000000000010000000000010000000000000000000300000000000020010000000000002003000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: same map length distinct usable length
fn case_11()->bool {
    let stacks=words_from_hex(in "00000100000000000080000000000000002001000000000000400000000000000000020000000000008000000000000000200200000000000060000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "008000000000000000600000000000000040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000010000000000008000000000000000200100000000000040000000000000000002000000000000800000000000000020020000000000006000000000000000000000000000000200000000000000000001000000000000800000000000000020010000000000004000000000000000000200000000000080000000000000002002000000000000600000000000000100000000000000000002000000000000800000000000000020020000000000006000000000000001000000000000000000010000000000008000000000000000200100000000000040000000000000010000000000000000000100000000000080000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: raw zero-size row, not valid mapping claim
fn case_12()->bool {
    let stacks=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000010000000000006000000000000000200100000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "00000000000000000040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000060000000000000002001000000000000400000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: full maximum word usable length raw comparison
fn case_13()->bool {
    let stacks=words_from_hex(in "010000000000000002000000000000000300000000000000ffffffffffffffff0000010000000000006000000000000000200100000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "ffffffffffffffff0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000002000000000000000300000000000000ffffffffffffffff00000100000000000060000000000000002001000000000000400000000000000100000000000000010000000000000002000000000000000300000000000000ffffffffffffffff01000000000000000000010000000000006000000000000000200100000000000040000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: cache claim preserves all other live values
fn case_14()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000000002000000000000a000000000000000200200000000000080000000000000");
    let records=words_from_hex(in "000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000");
    let evidence=words_from_hex(in "1f000000000000003300000000000000340000000000000035000000000000000000000000000000");
    let free=words_from_hex(in "02000000000000000500000000000000");
    let meta=words_from_hex(in "0900000000000000080000000000000007000000000000000600000000000000");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "00000000040000001f000000000000000000000000000000");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),1);
    let expected=words_from_hex(in "090000000000000008000000000000000700000000000000060000000000000001000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f000000000000000100000000000000700000000000000002000000000000000200000000000000050000000000000001000000000000001f00000000000000330000000000000034000000000000003500000000000000000000000000000002000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a000000000000000200200000000000080000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000100000000000000000002000000000000a0000000000000002002000000000000800000000000000000000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000010000000000000000000000000000001f0000000000000033000000000000003400000000000000350000000000000000000000000000000a000000000000000a0000000000000008000000000000000700000000000000060000000000000001000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f000000000000000100000000000000700000000000000002000000000000000200000000000000050000000000000001000000000000001f0000000000000033000000000000003400000000000000350000000000000000000000000000000100000000000000000002000000000000a000000000000000200200000000000080000000000000");
    same_words(in actual,in expected)
}

// case 15: record matching full nonzero generation
fn case_15()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000900000009000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000010000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000010000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 16: stale generation same slot refused
fn case_16()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000800000009000000000000000000000000000000000000000a00000009000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000900000002000000000000000900000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: low-half index must select matching row
fn case_17()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "0000000009000000010000000000000009000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000000000000000000001600000000000000010000000900000002000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000001000000000000002000000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "010000000900000000000000000000000000000000000000000000000900000000000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000009000000010000000000000009000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000000000000000000001600000000000000010000000900000002000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f00000000000000010000000000000020000000000000000000000000000000000000000000000000000000000000000100000000000000010000000900000002000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000001000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000009000000010000000000000009000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f000000000000001000000000000000110000000000000012000000000000001300000000000000140000000000000015000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000009000000010000000000000009000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000000000000000000001600000000000000010000000900000002000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000001000000000000002000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: out of range low-half index
fn case_18()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "000000000900000001000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "010000000900000000000000000000000000000000000000ffffffff090000000000000000000000ffffffffffffffff");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000900000001000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000900000001000000000000000900000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 19: zero handle with raw zero row is not found
fn case_19()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "000000000000000002000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f00000000000000100000000000000011000000000000001200000000000000130000000000000014000000000000001500000000000000160000000000000001000000000000001700000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000000000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f00000000000000100000000000000011000000000000001200000000000000130000000000000014000000000000001500000000000000160000000000000001000000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f00000000000000100000000000000011000000000000001200000000000000130000000000000014000000000000001500000000000000160000000000000001000000000000001700000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 20: zero generation nonzero handle raw exact; caller must issue valid serial
fn case_20()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "000000000400000001000000000000000400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000010000000000000003000000000000000000000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000000000000000000007000000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "010000000000000000000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400000001000000000000000400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000010000000000000003000000000000000000000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000003000000000000000000000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000400000001000000000000000400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000010000000000000003000000000000000000000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: max serial valid raw handle low index
fn case_21()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "00000000ffffffff0300000000000000ffffffff000000005100000000000000520000000000000053000000000000005400000000000000550000000000000056000000000000005700000000000000580000000000000059000000000000005a000000000000005b0000000000000000000000000000005c00000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "00000000ffffffff00000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000ffffffff0300000000000000ffffffff000000005100000000000000520000000000000053000000000000005400000000000000550000000000000056000000000000005700000000000000580000000000000059000000000000005a000000000000005b0000000000000000000000000000005c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0300000000000000ffffffff000000005100000000000000520000000000000053000000000000005400000000000000550000000000000056000000000000005700000000000000580000000000000059000000000000005a000000000000005b0000000000000000000000000000005c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000ffffffff0300000000000000ffffffff000000005100000000000000520000000000000053000000000000005400000000000000550000000000000056000000000000005700000000000000580000000000000059000000000000005a000000000000005b0000000000000000000000000000005c00000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: phase not filtered by record lookup; caller checks phase
fn case_22()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "00000000030000000000000000000000030000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f00000000000000300000000000000031000000000000003200000000000000330000000000000000000000000000003400000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000300000000000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000030000000000000000000000030000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f00000000000000300000000000000031000000000000003200000000000000330000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000030000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f00000000000000300000000000000031000000000000003200000000000000330000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000030000000000000000000000030000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f00000000000000300000000000000031000000000000003200000000000000330000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: wrong slot row handle cannot authenticate by scan
fn case_23()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "0100000002000000010000000000000002000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000000000000000000001600000000000000000000000200000002000000000000000200000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000200000000000000000000000000000000000000010000000200000000000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000002000000010000000000000002000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000000000000000000001600000000000000000000000200000002000000000000000200000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f00000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000002000000010000000000000002000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000000000000000000001600000000000000000000000200000002000000000000000200000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 24: evidence first live matching lookup
fn case_24()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "05000000000000000b000000000000000c000000000000000d00000000000000000000000000000006000000000000001500000000000000160000000000000017000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000006000000000000000000000000000000000000000000000005000000000000000100000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000005000000000000000b000000000000000c000000000000000d000000000000000000000000000000060000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000005000000000000000b000000000000000c000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000060000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000005000000000000000b000000000000000c000000000000000d000000000000000000000000000000060000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 25: freed evidence inaccessible by handle but inspectable by raw row
fn case_25()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "05000000000000000b000000000000000c000000000000000d000000000000000100000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000005000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000b000000000000000c000000000000000d0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000b000000000000000c000000000000000d0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000b000000000000000c000000000000000d0000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 26: freed duplicate ignored then live row
fn case_26()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "05000000000000000b000000000000000c000000000000000d00000000000000010000000000000005000000000000001500000000000000160000000000000017000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000005000000000000000000000000000000000000000000000005000000000000000100000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000005000000000000000b000000000000000c000000000000000d000000000000000100000000000000050000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000005000000000000000b000000000000000c000000000000000d0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000050000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000005000000000000000b000000000000000c000000000000000d000000000000000100000000000000050000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 27: malformed duplicate live handles choose first
fn case_27()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "05000000000000000b000000000000000c000000000000000d00000000000000000000000000000005000000000000001500000000000000160000000000000017000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000005000000000000000100000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000005000000000000000b000000000000000c000000000000000d0000000000000000000000000000000500000000000000150000000000000016000000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000005000000000000000b000000000000000c000000000000000d000000000000000000000000000000050000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 28: zero handle never selected even if not freed
fn case_28()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "00000000000000000b000000000000000c000000000000000d000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000000000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000b000000000000000c000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000c000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000b000000000000000c000000000000000d0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 29: unknown evidence falls through; index missing sentinel
fn case_29()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "01000000000000000b000000000000000c000000000000000d000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "00000000000000000900000000000000020000000000000000000000000000000900000000000000ffffffffffffffff");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000b000000000000000c000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000b000000000000000c000000000000000d0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 30: raw evidence live row zero share not filtered by lookup
fn case_30()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "07000000000000000a000000000000000b0000000000000000000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "000000000000000007000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000007000000000000000a000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000007000000000000000a000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000007000000000000000a000000000000000b00000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 31: evidence maximum handle exact
fn case_31()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "ffffffffffffffff0b000000000000000c000000000000000d000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "0000000000000000ffffffffffffffff0000000000000000000000000000000001000000000000000000000000000000");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffffffffffff0b000000000000000c000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000ffffffffffffffff0b000000000000000c000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0b000000000000000c000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffffffffffff0b000000000000000c000000000000000d0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 32: serial step preserves other state
fn case_32()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000");
    let evidence=words_from_hex(in "1f000000000000003300000000000000340000000000000035000000000000000000000000000000");
    let free=words_from_hex(in "0400000000000000");
    let meta=words_from_hex(in "080000000000000009000000000000000a000000000000000b00000000000000");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),3);
    let expected=words_from_hex(in "080000000000000009000000000000000a000000000000000b0000000000000000000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000010000000000000070000000000000000100000000000000040000000000000001000000000000001f000000000000003300000000000000340000000000000035000000000000000000000000000000000000000000000009000000000000000a000000000000000b000000000000000b0000000000000009000000000000000a000000000000000b0000000000000000000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000010000000000000070000000000000000100000000000000040000000000000001000000000000001f0000000000000033000000000000003400000000000000350000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 33: serial raw half mask boundary; caller generation guard outside
fn case_33()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "feffffff00000000070000000000000008000000000000000900000000000000");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),2);
    let expected=words_from_hex(in "feffffff0000000007000000000000000800000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000001000000000000000100000007000000000000000800000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 34: raw serial modulo wrap not valid fresh generation
fn case_34()->bool {
    let stacks=words_from_hex(in "");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "ffffffffffffffff070000000000000008000000000000000900000000000000");
    let requests=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),2);
    let expected=words_from_hex(in "ffffffffffffffff0700000000000000080000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000007000000000000000800000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 35: normal constructor does not enable size cache even with records
fn case_35()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000");
    let records=words_from_hex(in "000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000");
    let evidence=words_from_hex(in "1f000000000000003300000000000000340000000000000035000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(false,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000001000000000000001f00000000000000330000000000000034000000000000003500000000000000000000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000001000000000000001f0000000000000033000000000000003400000000000000350000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 36: worker constructor enables size cache
fn case_36()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000");
    let records=words_from_hex(in "000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000");
    let evidence=words_from_hex(in "1f000000000000003300000000000000340000000000000035000000000000000000000000000000");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0040000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000001000000000000001f00000000000000330000000000000034000000000000003500000000000000000000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000000000000000000001000000000000001f0000000000000033000000000000003400000000000000350000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 37: interleaved failed and successful exact claims
fn case_37()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000020010000000000002003000000000000000100000000000000040000000000006000000000000000200400000000000040000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "0000000000000000004000000000000000040000000000000080000000000000004000000000000000000100000000000000010000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000020010000000000002003000000000000000100000000000000040000000000006000000000000000200400000000000040000000000000000000000000000004000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a000000000000000200200000000000080000000000000000003000000000000200100000000000020030000000000000001000000000000000400000000000060000000000000002004000000000000400000000000000100000000000000000004000000000000600000000000000020040000000000004000000000000003000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a0000000000000002002000000000000800000000000000000030000000000002001000000000000200300000000000000010000000000000000000000000003000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000020010000000000002003000000000000000100000000000100000000000000000002000000000000a000000000000000200200000000000080000000000000020000000000000000000100000000000060000000000000002001000000000000400000000000000000030000000000002001000000000000200300000000000000010000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000100000000000000000003000000000000200100000000000020030000000000000001000000000001000000000000000000030000000000002001000000000000200300000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 38: lookup after cache compaction preserves handle/evidence tables
fn case_38()->bool {
    let stacks=words_from_hex(in "0000010000000000006000000000000000200100000000000040000000000000000002000000000000a0000000000000002002000000000000800000000000000000030000000000006000000000000000200300000000000040000000000000");
    let records=words_from_hex(in "000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000010000000500000001000000000000000500000000000000c900000000000000ca00000000000000cb00000000000000cc00000000000000cd00000000000000ce00000000000000cf00000000000000d000000000000000d100000000000000d200000000000000d3000000000000000000000000000000d400000000000000");
    let evidence=words_from_hex(in "04000000000000000b000000000000000c000000000000000d00000000000000010000000000000005000000000000001500000000000000160000000000000017000000000000000000000000000000");
    let free=words_from_hex(in "0300000000000000");
    let meta=words_from_hex(in "0500000000000000120000000000000013000000000000001400000000000000");
    let requests=words_from_hex(in "00800000000000000040000000000000");
    let queries=words_from_hex(in "010000000500000005000000000000000100000000000000000000000400000004000000000000000000000000000000000000000300000000000000000000000200000000000000");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),1);
    let expected=words_from_hex(in "050000000000000012000000000000001300000000000000140000000000000001000000000000000200000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000010000000500000001000000000000000500000000000000c900000000000000ca00000000000000cb00000000000000cc00000000000000cd00000000000000ce00000000000000cf00000000000000d000000000000000d100000000000000d200000000000000d3000000000000000000000000000000d40000000000000001000000000000000300000000000000020000000000000004000000000000000b000000000000000c000000000000000d0000000000000001000000000000000500000000000000150000000000000016000000000000001700000000000000000000000000000003000000000000000000010000000000006000000000000000200100000000000040000000000000000002000000000000a00000000000000020020000000000008000000000000000000300000000000060000000000000002003000000000000400000000000000100000000000000000002000000000000a00000000000000020020000000000008000000000000002000000000000000000010000000000006000000000000000200100000000000040000000000000000003000000000000600000000000000020030000000000004000000000000001000000000000000000030000000000006000000000000000200300000000000040000000000000010000000000000000000100000000000060000000000000002001000000000000400000000000000100000000000000010000000500000001000000000000000500000000000000c900000000000000ca00000000000000cb00000000000000cc00000000000000cd00000000000000ce00000000000000cf00000000000000d000000000000000d100000000000000d200000000000000d3000000000000000000000000000000d40000000000000001000000000000000100000000000000050000000000000015000000000000001600000000000000170000000000000000000000000000000000000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f00000000000000010000000000000070000000000000000000000000000000000000000000000004000000000000000b000000000000000c000000000000000d0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000600000000000000060000000000000012000000000000001300000000000000140000000000000001000000000000000200000000000000000000000400000002000000000000000400000000000000650000000000000066000000000000006700000000000000680000000000000069000000000000006a000000000000006b000000000000006c000000000000006d000000000000006e000000000000006f0000000000000001000000000000007000000000000000010000000500000001000000000000000500000000000000c900000000000000ca00000000000000cb00000000000000cc00000000000000cd00000000000000ce00000000000000cf00000000000000d000000000000000d100000000000000d200000000000000d3000000000000000000000000000000d40000000000000001000000000000000300000000000000020000000000000004000000000000000b000000000000000c000000000000000d0000000000000001000000000000000500000000000000150000000000000016000000000000001700000000000000000000000000000001000000000000000000010000000000006000000000000000200100000000000040000000000000");
    same_words(in actual,in expected)
}

// case 39: longer cache scan with no exact match
fn case_39()->bool {
    let stacks=words_from_hex(in "00000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a0000000000004000000000000000000b0000000000007000000000000000200b0000000000005000000000000000000c0000000000008000000000000000200c00000000000060000000000000");
    let records=words_from_hex(in "");
    let evidence=words_from_hex(in "");
    let free=words_from_hex(in "");
    let meta=words_from_hex(in "");
    let requests=words_from_hex(in "393000000000000000500000000000000f270000000000000060000000000000");
    let queries=words_from_hex(in "");
    let actual=observe_fibers(true,in stacks.as_slice(),in records.as_slice(),in evidence.as_slice(),in free.as_slice(),in meta.as_slice(),in requests.as_slice(),in queries.as_slice(),0);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000c0000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a0000000000004000000000000000000b0000000000007000000000000000200b0000000000005000000000000000000c0000000000008000000000000000200c0000000000006000000000000000000000000000000c0000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a0000000000004000000000000000000b0000000000007000000000000000200b0000000000005000000000000000000c0000000000008000000000000000200c00000000000060000000000000010000000000000000000b0000000000007000000000000000200b000000000000500000000000000b0000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a0000000000004000000000000000000c0000000000008000000000000000200c0000000000006000000000000000000000000000000b0000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a0000000000004000000000000000000c0000000000008000000000000000200c00000000000060000000000000010000000000000000000c0000000000008000000000000000200c000000000000600000000000000a0000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a00000000000040000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000a0000000000000000000100000000000060000000000000002001000000000000400000000000000000020000000000007000000000000000200200000000000050000000000000000003000000000000800000000000000020030000000000006000000000000000000400000000000060000000000000002004000000000000400000000000000000050000000000007000000000000000200500000000000050000000000000000006000000000000800000000000000020060000000000006000000000000000000700000000000060000000000000002007000000000000400000000000000000080000000000007000000000000000200800000000000050000000000000000009000000000000800000000000000020090000000000006000000000000000000a0000000000006000000000000000200a00000000000040000000000000");
    same_words(in actual,in expected)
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
    if !case_28(){return 128;}
    if !case_29(){return 129;}
    if !case_30(){return 130;}
    if !case_31(){return 131;}
    if !case_32(){return 132;}
    if !case_33(){return 133;}
    if !case_34(){return 134;}
    if !case_35(){return 135;}
    if !case_36(){return 136;}
    if !case_37(){return 137;}
    if !case_38(){return 138;}
    if !case_39(){return 139;}
    42
}
```

## Exact production mutation replacements

### cache_normal_wrong (case 0)

Old:

```vesper
cache_sizes: false,
        idle: ChunkSeq::new[Stack]()
```

New:

```vesper
cache_sizes: true,
        idle: ChunkSeq::new[Stack]()
```

### cache_worker_wrong (case 1)

Old:

```vesper
fibers.cache_sizes = true;
```

New:

```vesper
fibers.cache_sizes = false;
```

### serial_increment_wrong (case 32)

Old:

```vesper
fibers.serial = fibers.serial +% 1;
```

New:

```vesper
fibers.serial = fibers.serial +% 2;
```

### serial_return_old (case 32)

Old:

```vesper
fibers.serial
}

fn claim_idle
```

New:

```vesper
fibers.serial -% 1
}

fn claim_idle
```

### claim_skip_last (case 3)

Old:

```vesper
let mut i = fibers.idle.len();
```

New:

```vesper
let mut i = fibers.idle.len();
    if i != 0 {i=i-%1;}
```

### claim_first_instead_newest (case 5)

Old:

```vesper
let mut i = fibers.idle.len();
```

New:

```vesper
let mut i = if fibers.idle.len() != 0 {1} else {0};
```

### claim_wrong_len_map (case 3)

Old:

```vesper
if stack.len == len {
```

New:

```vesper
if stack.map_len == len {
```

### claim_allow_smaller (case 4)

Old:

```vesper
if stack.len == len {
```

New:

```vesper
if stack.len <= len {
```

### claim_allow_larger (case 4)

Old:

```vesper
if stack.len == len {
```

New:

```vesper
if stack.len >= len {
```

### claim_pop_wrong_value (case 6)

Old:

```vesper
return Option::Some(stack);
```

New:

```vesper
return Option::Some(last);
```

### claim_no_slot_replace (case 6)

Old:

```vesper
if i < fibers.idle.len() {
                    let _ = fibers.idle.try_set(i, last);
                }
```

New:

```vesper
if false {
                    let _ = fibers.idle.try_set(i, last);
                }
```

### claim_replace_wrong_slot (case 6)

Old:

```vesper
fibers.idle.try_set(i, last)
```

New:

```vesper
fibers.idle.try_set(0, last)
```

### claim_replace_wrong_row (case 6)

Old:

```vesper
fibers.idle.try_set(i, last)
```

New:

```vesper
fibers.idle.try_set(i, stack)
```

### claim_idle_count_wrong (case 0)

Old:

```vesper
pub fn fibers_idle_stacks(in fibers: Fibers) -> u64 {
    fibers.idle.len()
```

New:

```vesper
pub fn fibers_idle_stacks(in fibers: Fibers) -> u64 {
    fibers.idle.len() +% 1
```

### ev_skip_freed_wrong (case 25)

Old:

```vesper
found.handle == handle && !found.freed && handle != 0
```

New:

```vesper
found.handle == handle && handle != 0
```

### ev_zero_wrong (case 28)

Old:

```vesper
found.handle == handle && !found.freed && handle != 0
```

New:

```vesper
found.handle == handle && !found.freed
```

### ev_wrong_handle (case 24)

Old:

```vesper
found.handle == handle && !found.freed && handle != 0
```

New:

```vesper
found.handle != handle && !found.freed && handle != 0
```

### ev_wrong_slot (case 24)

Old:

```vesper
return Option::Some(i);
```

New:

```vesper
return Option::Some(i +% 1);
```

### ev_default_freed_wrong (case 29)

Old:

```vesper
Evidence { handle: 0, header: 0, len: 0, shares: 0, freed: true }
```

New:

```vesper
Evidence { handle: 0, header: 0, len: 0, shares: 0, freed: false }
```

### ev_default_share_wrong (case 29)

Old:

```vesper
Evidence { handle: 0, header: 0, len: 0, shares: 0, freed: true }
```

New:

```vesper
Evidence { handle: 0, header: 0, len: 0, shares: 1, freed: true }
```

### ev_lookup_wrong_index (case 24)

Old:

```vesper
fibers.evidence.try_get(index)
```

New:

```vesper
fibers.evidence.try_get(0)
```

### record_index_wrong (case 17)

Old:

```vesper
handle & HALF_MASK
```

New:

```vesper
handle >> 32
```

### record_ignore_generation (case 16)

Old:

```vesper
found.handle == handle && handle != 0
```

New:

```vesper
index_of(found.handle) == index_of(handle) && handle != 0
```

### record_zero_wrong (case 19)

Old:

```vesper
found.handle == handle && handle != 0
```

New:

```vesper
found.handle == handle
```

### record_wrong_slot (case 17)

Old:

```vesper
fibers.records.try_get(index_of(handle))
```

New:

```vesper
fibers.records.try_get(0)
```

### record_free_phase_wrong (case 16)

Old:

```vesper
phase: PHASE_FREE,
```

New:

```vesper
phase: 1,
```

### record_free_retired_wrong (case 16)

Old:

```vesper
retired: 0,
    }
}

fn index_of
```

New:

```vesper
retired: 1,
    }
}

fn index_of
```

### record_mismatch_returns_found (case 16)

Old:

```vesper
} else {
            free_record()
        },
```

New:

```vesper
} else {
            found
        },
```
