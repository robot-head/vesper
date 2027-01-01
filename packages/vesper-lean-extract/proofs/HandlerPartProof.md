# Chapter 1 — handler replacement-part admission

Refs #7802. Actual finite replacement-path table update in `packages/vesper-check-diagnostics/src/handler_loans.ves` (blob `65e5ff3d28040adbbd47bb007f0be79a89c94493`) and `u32_at` from `packages/vesper-check-data/src/util.ves` (blob `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`); base main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`. Both exact files matched main at publication. Complete copied source records, constants and functions unchanged; no implementation or gate edits. This is not a proof of the transitive replacement analysis, all handler loans, overall compiler acceptance or all layout/table construction.

## Kernel evidence and premises

The finite actual emitted entry, specialized to Option as the outer termination effect, agrees with its finite table scan and append result at fuel `extra + scanBudget (cappedCount path) n + 4`, where `scanBudget count n = 5 + 3*count.toNat + 87*n`. Explicit `validChain` requires a zero terminator after n rows, every nonzero one-based part index present, ordered stored field interval with end within the original field array, stored length at most 16, and a strictly decreasing next pointer. The separate cap theorem requires path size below 2^64. For the new-part success observation a present parameter row is required. The exact record formula uses source UInt64 wrapping arithmetic; interpreting start/end and new head as ordinary natural indices additionally requires nonwrapping array-size bounds (in particular existing fields plus capped count and existing parts plus one must fit). No such bounds or well-formedness are asserted for all compiler-generated inputs.

* `compare_loop`: actual inner emitted loop compares each stored field and retains false after the first failing comparison, with explicit continuation to remaining entries when no match. `compare_iff`, `prefix_match_iff`: prefix match requires stored length at most the capped count and every corresponding field equal (using the exact source u32_at lookup, default zero).
* `append_loop`: actual append loop matches exact finite successive pushes of source path elements. `append_size`: resulting field array grows by exactly the number requested.
* `scan_loop`, `add_part_entry`: complete actual chain scan and public source entry agree with reference traversal. `scan_cases`: if any stored prefix matches in the finite chain the result is false and the exact original full table is retained; otherwise use the exact append recurrence and update.
* `cap_bound`: actual cap expression agrees with min(path size,16) under the stated size bound.
* `new_part_observation`: on present parameter head, new part admission returns true, fields size grows by count, parts array is exactly old parts plus a new (start,end,next) whose next is old head, only the selected first entry is updated to new part count, and heads/next symbol tables are preserved.

All ten symbolic/model theorems and nine concrete controls (empty path, exact duplicate, existing shorter prefix, distinct append, longer prior path, older chain match, root prefix, 17-field cap, and distinct parameter) passed Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`). All axiom reports standard only: propext, Classical.choice, Quot.sound; no sorryAx. Normal optimized emission only; no no-opt equivalence claim.

## Replay

Official Linux bootstrap-vesper-4 executable, source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`, official archive SHA-256 `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`. Copy the exact source below, including trailing blank lines, to HandlerPart.ves in scratch alongside HandlerPartProof.lean.

```sh
vesper check HandlerPart.ves
vesper emit HandlerPart.ves --emit lean -o HandlerPartExtract.lean
lean -o HandlerPartExtract.olean HandlerPartExtract.lean
LEAN_PATH=. lean HandlerPartProof.lean
```

Exact tested hashes (SHA-256):
* HandlerPart.ves `afb5692f8b71978e0a867191a9b7d1c8600baf56c5e80962f870826bc25eec8c`
* HandlerPartExtract.lean `47b9d592c2c3e747f65e18c7d494c1fe40a48e71f956474aafcbeb5d88afc5e0`
* HandlerPartProof.lean `2a93f8c07b9e87f62663e4e02ce87a765a634531616d37d95cbb533c2ebc8f3d`

```vesper
copy struct Part {
    start: u64,
    end: u64,
    next: u64,
}

// The parts that each function replaces, by index into `Ck::params` (`first`, an
// index + 1), and the parameters by name (`heads` by symbol, then `next`; each an
// index + 1).
struct Replaced {
    first: ChunkSeq[u64],
    parts: ChunkSeq[Part],
    fields: ChunkSeq[u32],
    heads: ChunkSeq[u32],
    next: ChunkSeq[u32],
}

// A longer path to a replaced part stops here, at what holds the part.
const MAX_FIELDS: u64 = 16;

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

fn first_part(in table: Replaced, param: u32) -> u64 {
    table.first.try_get(widen_u64(param)).unwrap_or(0)
}

fn part_at(in table: Replaced, entry: u64) -> Part {
    table.parts.try_get(entry -% 1).unwrap_or(Part { start: 0, end: 0, next: 0 })
}

// Records that a function replaces the part of its parameter `param` that `path`
// leads to. Returns whether that is news.
fn add_part(inout table: Replaced, param: u32, in path: ChunkSeq[u32]) -> bool {
    let count = if path.len() < MAX_FIELDS {
        path.len()
    } else {
        MAX_FIELDS
    };
    let mut entry = first_part(in table, param);
    while entry != 0 {
        let part = part_at(in table, entry);
        let length = part.end -% part.start;
        let mut holds = length <= count;
        for i in 0..length {
            holds = holds && u32_at(in table.fields, part.start +% i) == u32_at(in path, i);
        }
        if holds {
            return false;
        }
        entry = part.next;
    }
    let start = table.fields.len();
    for i in 0..count {
        table.fields.push(u32_at(in path, i));
    }
    let next = first_part(in table, param);
    table.parts.push(Part { start, end: start +% count, next });
    table.first.try_set(widen_u64(param), table.parts.len())
}


```

## Actual mutations

Each independent literal source mutation checked and emitted in Vesper, compiled in Lean, and passed the negation of the unchanged concrete control plus the changed expected observation by kernel reduction. All eight reports standard axioms only. No full symbolic mutant replay.

For each mutation save as MutNAME.ves, check, emit and compile, then import its generated module in Lean. Inside namespace Vesper with maxRecDepth 10000 and maxHeartbeats 1000000, copy the two definitions sampleTable and observe from HandlerPartProof.lean, append the two theorems and audits, close namespace and run `LEAN_PATH=. lean MutNAMEControl.lean`.

### Strict

Replace `length <= count` with `length < count`.

```sh
vesper check MutStrict.ves
vesper emit MutStrict.ves --emit lean -o MutStrict.lean
lean -o MutStrict.olean MutStrict.lean
```

```lean
theorem original_false : ¬ (observe #[1] #[⟨0,2,0⟩] #[7,8] 0 #[7,8] = some (false,#[1],#[7,8],#[1,0,2,0])) := by decide
theorem changed_witness : observe #[1] #[⟨0,2,0⟩] #[7,8] 0 #[7,8] = some (true,#[2],#[7,8,7,8],#[2,2,4,1]) := by decide
#print axioms original_false
#print axioms changed_witness
```

### Disjoin

Replace `holds && u32_at` with `holds || u32_at`.

```sh
vesper check MutDisjoin.ves
vesper emit MutDisjoin.ves --emit lean -o MutDisjoin.lean
lean -o MutDisjoin.olean MutDisjoin.lean
```

```lean
theorem original_false : ¬ (observe #[1,0] #[⟨0,1,0⟩] #[7] 0 #[8,9] = some (true,#[2,0],#[7,8,9],#[2,1,3,1])) := by decide
theorem changed_witness : observe #[1,0] #[⟨0,1,0⟩] #[7] 0 #[8,9] = some (false,#[1,0],#[7],#[1,0,1,0]) := by decide
#print axioms original_false
#print axioms changed_witness
```

### Cap

Replace `MAX_FIELDS: u64 = 16` with `MAX_FIELDS: u64 = 15`.

```sh
vesper check MutCap.ves
vesper emit MutCap.ves --emit lean -o MutCap.lean
lean -o MutCap.olean MutCap.lean
```

```lean
theorem original_false : ¬ (observe #[0] #[] #[] 0 #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] = some (true,#[1],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],#[1,0,16,0])) := by decide
theorem changed_witness : observe #[0] #[] #[] 0 #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] = some (true,#[1],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],#[1,0,15,0]) := by decide
#print axioms original_false
#print axioms changed_witness
```

### Next

Replace `end: start +% count, next` with `end: start +% count, next: 0`.

```sh
vesper check MutNext.ves
vesper emit MutNext.ves --emit lean -o MutNext.lean
lean -o MutNext.olean MutNext.lean
```

```lean
theorem original_false : ¬ (observe #[1,0] #[⟨0,1,0⟩] #[7] 0 #[8,9] = some (true,#[2,0],#[7,8,9],#[2,1,3,1])) := by decide
theorem changed_witness : observe #[1,0] #[⟨0,1,0⟩] #[7] 0 #[8,9] = some (true,#[2,0],#[7,8,9],#[2,1,3,0]) := by decide
#print axioms original_false
#print axioms changed_witness
```

