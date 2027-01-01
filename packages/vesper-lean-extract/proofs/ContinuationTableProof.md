# Continuation table: one park token, cancellation and cleanup (Chapter 1 gaps 9, 12 and 20)

This is a source-linked replay for the native continuation table at the boundary between a scheduler completion and a fiber switch. It complements the existing queue and handler results. It does not prove the native switch or driver: that would require deriving the interface replies and park identity from actual host and stack operations.

## Source and assumptions

Base `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`. Actual table source `packages/vesper-fiber-abi/src/continuations.ves` blob `de781b087b7cd0a089cae5c7fb9f880ebca2f6b2` supplies all records and all functions unchanged except removal of its imports and FFI effect annotations, and substitution of a finite projected `Fibers` interface. Constants for the boundary are identical to `packages/vesper-fiber-abi/src/fibers.ves` blob `10b59cddf9b3f101d4a882048abfe4d5c2018f02`. No production fiber implementation or other compilation phase is reimplemented in this replay.

The projection supplies `fiber_word` observations for state, identity and generation; `fiber_resume` and `fiber_cancel` each return a supplied next-stop kind (fault, parked, exited). On a park the projected row's generation becomes the supplied next generation; on exit the state becomes exited; on fault rows are unchanged. The request log records precisely the arguments the table passes to resume, or the handle of a cancel invocation (the remaining cancel-event words are projection placeholders, not claims about the underlying ABI). The projected adapter is not the host: to interpret a table result against the machine require stable unique live fiber identities/handles, the projected word observations agreeing with external results, preservation of the relevant rows on a refused action, generation freshness/no wrap at each later park, and a valid finite table with aligned handle identity and context. Source-to-runtime integration has to establish those explicitly. In particular this is not a proof of stack allocation, evidence-vector validity, FFI implementation, linear capture completeness, native switch, or external scheduler once-delivery. Faults can be retried; only a successfully cancelled parked entry is marked cancelled and protected from a second cancel attempt. An ordinary resumed fiber is removed even if it reparks; a cancelled cleanup that reparks is retained. A fresh token is required to answer a later generation.

## Kernel-checked results

Ten symbolic/source theorems:
- `position_scan` and `position_entry`: the actual finite lookup agrees with the first live matching fiber ID scan, falling back to table length.
- `place_scan` and `place_entry`: actual insertion placement replaces the first dead row or appends when none exists.
- `insert_entry`: the full emitted insertion agrees with the parked-state guard, duplicate check and the first-free placement.
- `check_entry`: the full emitted check agrees with the selected index and the current state/generation decision.
- `take_entry`: the full emitted take leaves the table unchanged on a refused token, otherwise removes the selected entry and returns its handle.
- `resume_entry`: the full emitted resume agrees with the explicit check/reply model: invalid tokens do not call the interface, a fault preserves the table, a successful ordinary return removes an entry, and only the cancelled-yet-parked case keeps it.
- `cancel_scan` and `cancel_entry`: the full emitted cancel-all scan agrees with the sequential model over arbitrary finite rows and supplied outcomes, preserving ordered output prefixes, skipping dead/already-cancelled rows, marking/re-retaining new parks and removing exited entries, while a fault does not mark the entry.

These source theorems use emitted fuel functions in Option; every bound in the statements is explicit, and entry lengths must fit the word. The scans describe the actual recurrence, not a general proof that a driver supplies unique IDs or completes promptly. The projection includes a request log to observe non-invocation and exact arguments without claiming to model a physical fiber.

Nineteen finite executable kernel controls exercise duplicate and nonparked insertion, first-hole reuse, append, fresh/stale/unknown/not-parked check, stale/unknown no request, fault preservation with request arguments, removing ordinary repark and exit, take once, mixed cancel batch including preexisting output, stale token/new token after cancellation, repeated cancel only attempts the prior fault, retained cleanup repark and removed cleanup exit. All 29 audited declarations report only the standard axioms propext, Classical.choice, Quot.sound (or a subset). The closed controls use `decide +kernel`, not native proof axioms.

## Reproduce

Official pinned bootstrap-4 Vesper source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`. Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Save the following exact unit as `table.ves` with its final newline.

```sh
vesper check table.ves --json
vesper emit table.ves --emit lean -o ContinuationExtract.lean
lean -o ContinuationExtract.olean ContinuationExtract.lean
LEAN_PATH=. lean ContinuationTableProof.lean
```

Observed check `[]`, normal emission (no no-opt equivalence assertion), generated module compile and full proof pass. Source SHA-256 `3435603430d26bde41c00756fb9aa65832c641ef9f845d8a7ca61fda0dfba14c`. Generated Lean SHA-256 `8c84c3217ca9ada0bf64043d2939b4d3d6955eada573233a20d58e4243272eff`.

```vesper
pub const KIND_PARKED: u64 = 1;
pub const KIND_EXITED: u64 = 2;
pub const KIND_FAULT: u64 = 3;
pub const RESUME_CANCELLED: u64 = 2;
pub const WORD_STATE: u64 = 0;
pub const WORD_FIBER_ID: u64 = 1;
pub const WORD_GENERATION: u64 = 2;
pub const STATE_CREATED: u64 = 0;
pub const STATE_PARKED: u64 = 2;
pub const STATE_EXITED: u64 = 3;

// A supplied observation of the external fiber interface, not the implementation.
pub copy struct FiberRow {
    fiber_id: u64,
    generation: u64,
    state: u64,
    resume_kind: u64,
    cancel_kind: u64,
    next_generation: u64,
}
pub copy struct Request {
    handle: u64,
    kind: u64,
    value: u64,
    depth: u64,
    cancel: bool,
}
pub struct Fibers {
    rows: ChunkSeq[FiberRow],
    requests: ChunkSeq[Request],
}
fn fiber_row(in fibers: Fibers, handle: u64) -> FiberRow {
    fibers.rows.try_get(handle).unwrap_or(FiberRow {
        fiber_id: 0, generation: 0, state: 18446744073709551615,
        resume_kind: KIND_FAULT, cancel_kind: KIND_FAULT, next_generation: 0,
    })
}
fn fiber_word(in fibers: Fibers, handle: u64, which: u64) -> u64 {
    let row = fiber_row(in fibers, handle);
    if which == WORD_STATE { row.state }
    else if which == WORD_FIBER_ID { row.fiber_id }
    else if which == WORD_GENERATION { row.generation }
    else { 0 }
}
fn project_reply(inout fibers: Fibers, handle: u64, next: u64) {
    let mut row = fiber_row(in fibers, handle);
    if next == KIND_PARKED {
        row.state = STATE_PARKED;
        row.generation = row.next_generation;
        let _ = fibers.rows.try_set(handle, row);
    } else if next == KIND_EXITED {
        row.state = STATE_EXITED;
        let _ = fibers.rows.try_set(handle, row);
    }
}
fn fiber_resume(inout fibers: Fibers, handle: u64, kind: u64, value: u64, depth: u64) -> u64 {
    fibers.requests.push(Request { handle, kind, value, depth, cancel: false });
    let next = fiber_row(in fibers, handle).resume_kind;
    project_reply(inout fibers, handle, next);
    next
}
fn fiber_cancel(inout fibers: Fibers, handle: u64) -> u64 {
    fibers.requests.push(Request { handle, kind: 0, value: 0, depth: 0, cancel: true });
    let next = fiber_row(in fibers, handle).cancel_kind;
    project_reply(inout fibers, handle, next);
    next
}

/// What a call on a token answers.
pub const CONTINUATION_OK: u64 = 0;
/// The table holds no parked fiber of that token's identity: it was resumed
/// or taken, or never inserted.
pub const CONTINUATION_UNKNOWN: u64 = 1;
/// The fiber has parked again since the token was made.
pub const CONTINUATION_STALE: u64 = 2;
/// `fiber_resume` refused the answer; `fiber_last_error` says why.
pub const CONTINUATION_REFUSED: u64 = 3;

/// The name of one park: the fiber's identity and the park's generation, two
/// numbers a completion record can carry.
pub copy struct Continuation {
    pub fiber_id: u64,
    pub generation: u64,
}

/// What `continuation_resume` did: a `CONTINUATION_*` status and, when that is
/// `CONTINUATION_OK`, the `KIND_*` of the fiber's next stop.
pub copy struct Resumed {
    pub status: u64,
    pub kind: u64,
}

copy struct Owned {
    handle: u64,
    fiber_id: u64,
    // The fiber has had its cancellation resume from `continuation_cancel_all`.
    cancelled: bool,
    live: bool,
}

pub struct Continuations {
    owned: ChunkSeq[Owned],
}

pub fn continuations_new() -> Continuations {
    Continuations { owned: ChunkSeq::new[Owned]() }
}

fn entry_of(in table: Continuations, index: u64) -> Owned {
    table.owned
        .try_get(index)
        .unwrap_or(Owned { handle: 0, fiber_id: 0, cancelled: false, live: false })
}

// Where the table holds `fiber_id`, or its length when it does not.
fn position(in table: Continuations, fiber_id: u64) -> u64 {
    for i in 0..table.owned.len() {
        let entry = entry_of(in table, i);
        if entry.live && entry.fiber_id == fiber_id {
            return i;
        }
    }
    table.owned.len()
}

fn remove(inout table: Continuations, index: u64) {
    let mut entry = entry_of(in table, index);
    entry.live = false;
    let _ = table.owned.try_set(index, entry);
}

fn place(inout table: Continuations, added: Owned) {
    for i in 0..table.owned.len() {
        if !entry_of(in table, i).live {
            let _ = table.owned.try_set(i, added);
            return;
        }
    }
    table.owned.push(added);
}

fn token_of(in fibers: Fibers, handle: u64) -> Continuation {
    Continuation {
        fiber_id: fiber_word(in fibers, handle, WORD_FIBER_ID),
        generation: fiber_word(in fibers, handle, WORD_GENERATION),
    }
}

/// Keep the parked fiber `handle` and name its park. A fiber that is not
/// parked is not kept, and its token's `fiber_id` is 0.
pub fn continuation_insert(
    inout table: Continuations,
    in fibers: Fibers,
    handle: u64,
) -> Continuation {
    if fiber_word(in fibers, handle, WORD_STATE) != STATE_PARKED {
        return Continuation { fiber_id: 0, generation: 0 };
    }
    let token = token_of(in fibers, handle);
    let index = position(in table, token.fiber_id);
    if index >= table.owned.len() {
        place(
            inout table,
            Owned { handle, fiber_id: token.fiber_id, cancelled: false, live: true },
        );
    }
    token
}

/// How many fibers the table holds.
pub fn continuation_count(in table: Continuations) -> u64 {
    let mut count = 0u64;
    for i in 0..table.owned.len() {
        if entry_of(in table, i).live {
            count = count +% 1;
        }
    }
    count
}

/// Whether `token` names the park its fiber is at: a `CONTINUATION_*`.
pub fn continuation_check(in table: Continuations, in fibers: Fibers, token: Continuation) -> u64
    {
    let index = position(in table, token.fiber_id);
    if index >= table.owned.len() {
        return CONTINUATION_UNKNOWN;
    }
    let handle = entry_of(in table, index).handle;
    if fiber_word(in fibers, handle, WORD_STATE) != STATE_PARKED {
        CONTINUATION_UNKNOWN
    } else if fiber_word(in fibers, handle, WORD_GENERATION) != token.generation {
        CONTINUATION_STALE
    } else {
        CONTINUATION_OK
    }
}

/// Remove the fiber `token` names without resuming it, and return its handle,
/// or 0 when `continuation_check` refuses the token.
pub fn continuation_take(inout table: Continuations, in fibers: Fibers, token: Continuation) -> u64
    {
    if continuation_check(in table, in fibers, token) != CONTINUATION_OK {
        return 0;
    }
    let index = position(in table, token.fiber_id);
    let handle = entry_of(in table, index).handle;
    remove(inout table, index);
    handle
}

/// Answer the park `token` names. The fiber leaves the table, unless it is
/// still in the cleanup `continuation_cancel_all` started and parks again. A
/// refused call leaves the table and the fiber as they were.
pub fn continuation_resume(
    inout table: Continuations,
    inout fibers: Fibers,
    token: Continuation,
    kind: u64,
    value: u64,
    depth: u64,
) -> Resumed {
    let status = continuation_check(in table, in fibers, token);
    if status != CONTINUATION_OK {
        return Resumed { status, kind: KIND_FAULT };
    }
    let index = position(in table, token.fiber_id);
    let entry = entry_of(in table, index);
    let next = fiber_resume(inout fibers, entry.handle, kind, value, depth);
    if next == KIND_FAULT {
        return Resumed { status: CONTINUATION_REFUSED, kind: next };
    }
    if !(entry.cancelled && next == KIND_PARKED) {
        remove(inout table, index);
    }
    Resumed { status: CONTINUATION_OK, kind: next }
}

/// Whether the fiber of identity `fiber_id` has had its cancellation resume.
pub fn continuation_cancel_delivered(in table: Continuations, fiber_id: u64) -> bool {
    let index = position(in table, fiber_id);
    index < table.owned.len() && entry_of(in table, index).cancelled
}

/// Cancel every held fiber that has not been cancelled yet. The handles of
/// those that exit are pushed to `exited` and leave the table; those that park
/// again stay, their new tokens pushed to `reparked`, and are not cancelled a
/// second time.
pub fn continuation_cancel_all(
    inout table: Continuations,
    inout fibers: Fibers,
    inout exited: ChunkSeq[u64],
    inout reparked: ChunkSeq[Continuation],
) {
    for i in 0..table.owned.len() {
        let mut entry = entry_of(in table, i);
        if entry.live && !entry.cancelled {
            let next = fiber_cancel(inout fibers, entry.handle);
            if next == KIND_EXITED {
                exited.push(entry.handle);
                remove(inout table, i);
            } else if next == KIND_PARKED {
                entry.cancelled = true;
                let _ = table.owned.try_set(i, entry);
                reparked.push(token_of(in fibers, entry.handle));
            }
        }
    }
}
```

## Independent native lifecycle replay

Append the main function below to the exact extraction source. On pinned Vesper, `check native.ves --json` returned `[]`; `run` and `jit` printed 42, `build native.ves -o native.bin` succeeded and the Linux x86-64 native binary exited 42. The replay exercises the original continuation-table transitions on the explicit supplied fiber interface, not on actual foreign stacks. The separate checked-in `tests/executable/fiber-host` host fixture imports native FFI and is not rebuilt here (its files are under another change); no host-switch or full CI pass is claimed.

```vesper
pub fn main() -> u64 {
    let mut fibers = Fibers { rows: ChunkSeq::new[FiberRow](), requests: ChunkSeq::new[Request]() };
    fibers.rows.push(FiberRow { fiber_id: 0, generation: 0, state: 0, resume_kind: 3, cancel_kind: 3, next_generation: 0 });
    fibers.rows.push(FiberRow { fiber_id: 11, generation: 1, state: 2, resume_kind: 1, cancel_kind: 1, next_generation: 2 });
    fibers.rows.push(FiberRow { fiber_id: 22, generation: 4, state: 2, resume_kind: 2, cancel_kind: 2, next_generation: 5 });
    fibers.rows.push(FiberRow { fiber_id: 33, generation: 7, state: 2, resume_kind: 3, cancel_kind: 3, next_generation: 8 });
    let mut table = continuations_new();
    let t1 = continuation_insert(inout table, in fibers, 1);
    let dupe = continuation_insert(inout table, in fibers, 1);
    let t2 = continuation_insert(inout table, in fibers, 2);
    let t3 = continuation_insert(inout table, in fibers, 3);
    let bad = continuation_insert(inout table, in fibers, 0);
    if t1.fiber_id != 11 || t1.generation != 1 || dupe.fiber_id != 11 || t2.fiber_id != 22 || bad.fiber_id != 0 || continuation_count(in table) != 3 { return 1; }
    let wrong = Continuation { fiber_id: 11, generation: 0 };
    let refused = continuation_resume(inout table, inout fibers, wrong, 0, 9, 4);
    if refused.status != 2 || fibers.requests.len() != 0 { return 2; }
    let fault = continuation_resume(inout table, inout fibers, t3, 0, 123, 7);
    if fault.status != 3 || continuation_count(in table) != 3 || fibers.requests.len() != 1 { return 3; }
    let mut exited = ChunkSeq::new[u64]();
    let mut reparked = ChunkSeq::new[Continuation]();
    continuation_cancel_all(inout table, inout fibers, inout exited, inout reparked);
    if exited.try_get(0) != Option::Some(2) || exited.len() != 1 || reparked.len() != 1 || !continuation_cancel_delivered(in table, 11) || continuation_count(in table) != 2 { return 4; }
    let next = reparked.try_get(0).unwrap_or(Continuation { fiber_id: 0, generation: 0 });
    if next.fiber_id != 11 || next.generation != 2 || continuation_check(in table, in fibers, t1) != 2 || continuation_check(in table, in fibers, next) != 0 { return 5; }
    continuation_cancel_all(inout table, inout fibers, inout exited, inout reparked);
    if fibers.requests.len() != 5 || exited.len() != 1 || reparked.len() != 1 { return 6; }
    let mut row = fiber_row(in fibers, 1);
    row.next_generation = 3;
    let _ = fibers.rows.try_set(1,row);
    let parked = continuation_resume(inout table, inout fibers, next, 0, 55, 8);
    if parked.status != 0 || parked.kind != 1 || continuation_count(in table) != 2 || continuation_check(in table, in fibers, next) != 2 { return 7; }
    let fresh = Continuation { fiber_id: 11, generation: 3 };
    row = fiber_row(in fibers, 1);
    row.resume_kind = 2;
    let _ = fibers.rows.try_set(1,row);
    let ended = continuation_resume(inout table, inout fibers, fresh, 0, 66, 9);
    if ended.status != 0 || ended.kind != 2 || continuation_count(in table) != 1 || continuation_check(in table, in fibers, fresh) != 1 { return 8; }
    if continuation_take(inout table, in fibers, t3) != 3 || continuation_take(inout table, in fibers, t3) != 0 || continuation_count(in table) != 0 { return 9; }
    42
}
```

## Actual source mutation controls

Each of the six single-snippet substitutions below was independently checked, normally emitted, the generated Lean compiled, and both witness theorems passed with only standard kernel axioms. For each mutation, use the modified module with the proof's fixture definitions from `def row` through `def removed`, omitting unrelated theorems; isolate the listed two witness checks. Each mutation also built the identical native harness appended to the modified source and gave the specified non-42 exit. A full symbolic proof replay against each mutation is not claimed.

### Generation (native exit 2)

Original:
```vesper
else if fiber_word(in fibers, handle, WORD_GENERATION) != token.generation {
```
Replacement:
```vesper
else if false {
```
```lean
theorem original_rejects : checked table world wrong ≠ some 2 := by decide +kernel
theorem changed_witness : checked table world wrong = some 0 := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Fault (native exit 3)

Original:
```vesper
if next == KIND_FAULT {
```
Replacement:
```vesper
if next == 999 {
```
```lean
theorem original_rejects : resumedView table world t3 ≠ some ((3,3),view table,#[#[3,0,123,7,0]],states world) := by decide +kernel
theorem changed_witness : resumedView table world t3 = some ((0,3),#[#[1,11,0,1],#[2,22,0,1],#[3,33,0,0]],#[#[3,0,123,7,0]],states world) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### CancelSkip (native exit 6)

Original:
```vesper
if entry.live && !entry.cancelled {
```
Replacement:
```vesper
if entry.live {
```
```lean
theorem original_rejects : cancelledView afterCancel.1 afterCancel.2 ≠ some (view afterCancel.1,#[#[1,0,0,0,1],#[2,0,0,0,1],#[3,0,0,0,1],#[3,0,0,0,1]],(#[],#[])) := by decide +kernel
theorem changed_witness : cancelledView afterCancel.1 afterCancel.2 = some (view afterCancel.1,#[#[1,0,0,0,1],#[2,0,0,0,1],#[3,0,0,0,1],#[1,0,0,0,1],#[3,0,0,0,1]],(#[],#[(11,2)])) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Retain (native exit 7)

Original:
```vesper
if !(entry.cancelled && next == KIND_PARKED) {
```
Replacement:
```vesper
if true {
```
```lean
theorem original_rejects : view afterResume.1 ≠ view afterCancel.1 := by decide +kernel
theorem changed_witness : view afterResume.1 = #[#[1,11,1,0],#[2,22,0,0],#[3,33,0,1]] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Duplicate (native exit 1)

Original:
```vesper
if index >= table.owned.len() {
        place(
```
Replacement:
```vesper
if true {
        place(
```
```lean
theorem original_rejects : inserted table world 1 ≠ some (11,1,view table) := by decide +kernel
theorem changed_witness : inserted table world 1 = some (11,1,#[#[1,11,0,1],#[2,22,0,1],#[3,33,0,1],#[1,11,0,1]]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Take (native exit 9)

Original:
```vesper
let handle = entry_of(in table, index).handle;
    remove(inout table, index);
    handle
```
Replacement:
```vesper
let handle = entry_of(in table, index).handle;
    handle
```
```lean
theorem original_rejects : taken table world t1 ≠ some (1,#[#[1,11,0,0],#[2,22,0,1],#[3,33,0,1]]) := by decide +kernel
theorem changed_witness : taken table world t1 = some (1,view table) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```
