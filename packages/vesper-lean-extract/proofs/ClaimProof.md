# Chapter 1 — out destination leaf claim

Refs #7802. This is a bounded extracted-source result for the checker’s out-destination leaf claim, not a proof of the entire out/borrow checker, layout construction, control-flow joins, runtime memory, or Chapter 1 completion. The exact full production `claim_leaves` function and complete associated records are copied unmodified from `packages/vesper-check-diagnostics/src/out_dest.ves`, on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74` (blob `2ba494c8b5e482df5345d27f1e8a2b09f020798e`; exact source still present on main when queued). No implementation or CI changes.

## Scope and theorem evidence

The emitted fuel-defined entry, specialized to Option, returns an outer `some` when the finite computation has adequate fuel; its inner Option is the source function's return value. Given present first/limit entries with ordered range, and `start.toNat + n = bound.toNat`, the exact full record result agrees with a finite recurrence for any extra fuel at `extra + 8 + 7*n`. The loop theorem allows a different current index and start. Bounds are explicit, not assumptions about every generated layout.

* `claim_loop`, `claim_entry`: actual emitted block and entry correspond to the finite claim recurrence; absent array reads stop rather than fabricate a leaf.
* `claim_prefix`, `claim_all_zero`: successful initially-zero prefix writes exactly 1; an all-zero interval returns `some (bound-start)` and the resulting full Writes record. No wrap in this range premise. An empty range returns zero.
* `prefix_outside` and `prefix_inside`: the exact prefix leaves other positions unchanged and, under the explicit array-bound condition, sets every in-range leaf to 1.
* `claim_first_duplicate`: if the first k entries were zero, and the next is a nonzero bit before the bound, the result is None and the record is exactly the result of writing only that preceding prefix, with duplicate updated to expr. **Failure does not roll back the prefix.**
* `prefix_marker`: prefix writes preserve duplicate before a conflict. The recurrence and prefix structure preserve every other record field.

Seven concrete kernel controls additionally exercise successful and empty range, maybe/foreign duplicate, first/limit lookup failure and an invalid leaf after two successful writes. These observations include the actual return, initialized array and selected unrelated metadata. All 8 symbolic/model statements and 7 concrete controls were checked by Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), and all `#print axioms` reports contained only ordinary Lean axioms (propext, Classical.choice, Quot.sound), except `prefix_marker`, which uses none. No `sorryAx`. The normal emitted optimized source was used; the no-opt emitter declined this extraction, so no equivalence between emitted optimization modes is claimed. Separate count/join/linear-own helper emissions succeeded but were not kernel-proved here.

## Replay

Use the official Linux bootstrap-vesper-4 executable (source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`, release archive SHA-256 `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`). In a scratch directory copy this source into `Claim.ves` (including final blank line) and the checked-in `ClaimProof.lean`.

```sh
vesper check Claim.ves
vesper emit Claim.ves --emit lean -o ClaimExtract.lean
lean -o ClaimExtract.olean ClaimExtract.lean
LEAN_PATH=. lean ClaimProof.lean
```

SHA-256 (exact tested bytes):
* Claim.ves: `95df272ec9c7a9639d916d0fdef9ac800daf0eb5d9aea86544b627b640b41887`
* ClaimExtract.lean: `618805420f424691c73750e359bc13c30ca7faf33411e7f0f455bfaa850c839f`
* ClaimProof.lean: `0a2e0177181747f06cea87663bfa7d45025cbba1a680bc31d1ecfe6f7b546697`

```vesper
const LEAF_MAYBE: u8 = 2;
const LEAF_FOREIGN: u8 = 3;

struct Layout {
    slice: bool,
    // A `Slice[T, @N]` with a literal N, laid out as the array of N elements.
    fixed: bool,
    // The literal N of a fixed layout.
    extent: Option[u64],
    local: bool,
    params: u32,
    start: u32,
    end: u32,
    names: ChunkSeq[u32],
    parents: ChunkSeq[u32],
    first: ChunkSeq[u64],
    limit: ChunkSeq[u64],
    linear: ChunkSeq[u64],
    leaves: u64,
    // The leaves whose type this module does not declare, and that type.
    foreign: ChunkSeq[u64],
    foreign_types: ChunkSeq[u32],
}

copy struct Flow {
    pending: u32,
    upper: u32,
    written: u64,
    live: bool,
}

struct Writes {
    equalities: ChunkSeq[u32],
    initialized: ChunkSeq[u8],
    approved: ChunkSeq[u32],
    // Root mentions that read leaves not yet written when they ran. A later
    // unrolled iteration must not approve them again.
    denied: ChunkSeq[u32],
    duplicate: u32,
    incomplete: u32,
    unwind: u32,
    // The place whose index or interval lies outside its array.
    invalid: u32,
    // (name, value) pairs of the counted loops being unrolled, innermost last.
    counters: ChunkSeq[u64],
    // The state at each `break` of the loops being walked, with the bits
    // of `initialized` it left, one run of leaves per entry.
    breaks: ChunkSeq[Flow],
    break_bits: ChunkSeq[u8],
    steps: u64,
    // The indices of the array argument a call with a selector initializes.
    // Empty for an ordinary destination.
    selection: ChunkSeq[u64],
    segments: ChunkSeq[u64],
}

fn claim_leaves(
    in tree: Layout,
    node: u64,
    inout writes.{duplicate, initialized}: Writes,
    expr: u32,
) -> Option[u64] {
    let start = tree.first.try_get(node)?;
    let end = tree.limit.try_get(node)?;
    for i in start..end {
        if writes.initialized.try_get(i)? != 0 {
            writes.duplicate = expr;
            return Option::None;
        }
        writes.initialized.try_set(i, 1);
    }
    Option::Some(end -% start)
}


```

## Actual source mutation controls

Each single replacement below was applied to the scratch source, independently checked and emitted by the same Vesper executable (normal emission), compiled in Lean, then the negation of the unchanged control and the changed witness were both proved using `by decide` against that mutated generated module. This is genuine mutation of the production helper, not a mutation of the independent model. All eight mutation witnesses passed the kernel with ordinary axioms; the entire symbolic theorem suite was not rerun on the mutants.

### Guard

Replace `!= 0` with `== 0` in Claim.ves, save as MutGuard.ves, then run:

```sh
vesper check MutGuard.ves
vesper emit MutGuard.ves --emit lean -o MutGuard.lean
lean -o MutGuard.olean MutGuard.lean
```

Copy the three sample definitions from ClaimProof.lean into a file importing MutGuard (inside namespace Vesper), and append:

```lean
theorem original_false : ¬ (observe #[1] #[3] 0 #[3,0,0,2] = some (some 2,#[3,1,1,2],99,12,#[8])) := by decide
theorem changed_witness : observe #[1] #[3] 0 #[3,0,0,2] = some (none,#[3,0,0,2],42,12,#[8]) := by decide
#print axioms original_false
#print axioms changed_witness
```

Then close the namespace and run `LEAN_PATH=. lean MutGuardControl.lean`.

### Bit

Replace `try_set(i, 1)` with `try_set(i, LEAF_MAYBE)` in Claim.ves, save as MutBit.ves, then run:

```sh
vesper check MutBit.ves
vesper emit MutBit.ves --emit lean -o MutBit.lean
lean -o MutBit.olean MutBit.lean
```

Copy the three sample definitions from ClaimProof.lean into a file importing MutBit (inside namespace Vesper), and append:

```lean
theorem original_false : ¬ (observe #[1] #[3] 0 #[3,0,0,2] = some (some 2,#[3,1,1,2],99,12,#[8])) := by decide
theorem changed_witness : observe #[1] #[3] 0 #[3,0,0,2] = some (some 2,#[3,2,2,2],99,12,#[8]) := by decide
#print axioms original_false
#print axioms changed_witness
```

Then close the namespace and run `LEAN_PATH=. lean MutBitControl.lean`.

### Marker

Replace `writes.duplicate = expr;` with `writes.duplicate = 0;` in Claim.ves, save as MutMarker.ves, then run:

```sh
vesper check MutMarker.ves
vesper emit MutMarker.ves --emit lean -o MutMarker.lean
lean -o MutMarker.olean MutMarker.lean
```

Copy the three sample definitions from ClaimProof.lean into a file importing MutMarker (inside namespace Vesper), and append:

```lean
theorem original_false : ¬ (observe #[1] #[4] 0 #[3,0,2,0,3] = some (none,#[3,1,2,0,3],42,12,#[8])) := by decide
theorem changed_witness : observe #[1] #[4] 0 #[3,0,2,0,3] = some (none,#[3,1,2,0,3],0,12,#[8]) := by decide
#print axioms original_false
#print axioms changed_witness
```

Then close the namespace and run `LEAN_PATH=. lean MutMarkerControl.lean`.

### Count

Replace `end -% start` with `end` in Claim.ves, save as MutCount.ves, then run:

```sh
vesper check MutCount.ves
vesper emit MutCount.ves --emit lean -o MutCount.lean
lean -o MutCount.olean MutCount.lean
```

Copy the three sample definitions from ClaimProof.lean into a file importing MutCount (inside namespace Vesper), and append:

```lean
theorem original_false : ¬ (observe #[1] #[3] 0 #[3,0,0,2] = some (some 2,#[3,1,1,2],99,12,#[8])) := by decide
theorem changed_witness : observe #[1] #[3] 0 #[3,0,0,2] = some (some 3,#[3,1,1,2],99,12,#[8]) := by decide
#print axioms original_false
#print axioms changed_witness
```

Then close the namespace and run `LEAN_PATH=. lean MutCountControl.lean`.

