# Chapter 1 — exact projected argument forwarding containment

Refs #7802. Actual unchanged `forwarded_within`, `covers_use`, `declared_path` and all needed helper functions and table records from `packages/vesper-check-diagnostics/src/projections.ves` (blob `1b54273e977ced121552cd790f11791099061e47`), `u32_at` from `packages/vesper-check-data/src/util.ves` (blob `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`), `TyPass` from `packages/vesper-check-data/src/types.ves` (blob `b3222345e83dff5ccdb1f3143fa49781048576cd`), base main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`. Exact full files matched current main when queued. Overlap is a dependency of this nested proof; the new claim is the actual forwarding decision including all selected paths, not a duplicate general field overlap result.

## Premises and result

The proof uses actual emitted nested fuel functions specialized to Option, whose outer some indicates finite execution. Every visited caller and selected row has an explicit uniform declared path-length bound `rowBound proj pi limit` (and similarly selected). No guessed helper verdicts or foreign proof axioms are used. For natural prefix interpretation, the caller path and concatenated chain sizes must fit UInt64, and actual declared row ranges must be valid/nonwrapping if interpreting source reads as real AST field paths. The extraction models the source's actual default lookup and wrapping arithmetic; it does not prove those well-formedness conditions for every AST. No overall checker soundness, all borrowing or runtime ownership claim.

* `build_size`, `path_loop`, `path_entry`, `path_model_size`: actual emitted path row extraction exactly appends the requested symbols according to the source lookup.
* `overlap_loop`, `overlap_entry`, `equal_fields_iff`, `covers_one_prefix`: actual nested overlap computation agrees with finite symbol equality on the shared length. Combined with the caller length test and explicit UInt64 size bounds, containment is precisely caller prefix of chain, including equality.
* `cover_loop`, `cover_entry`, `cover_exists`: actual caller coverage accepts iff some declared caller path covers the chain, for sufficient finite fuel. Empty caller projection list cannot cover a path.
* `forward_loop`, `forward_entry`, `forward_all`, `forward_entry_all`: actual entry returns some true iff selected is not NONE64, selected path count is nonzero, and **every selected suffix**, separately appended to the original base, has **some caller-declared path** covering the resulting chain. This formalizes the fresh clear/extend per branch, including the sentinel and empty-selection rejection. The explicit adequate budget is `extra+forwardBudget proj pi limit (path_count proj selected).toNat+6`, where `forwardBudget proj pi limit n = 4+coverBudget limit (path_count proj pi).toNat+5*n`, and `coverBudget limit n = 9+5*limit+7*n`.

All 15 symbolic/source-model statements and 11 concrete controls passed Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), including both selected branches covered, only one covered, shorter prefix, wrong/empty base, sentinel, missing selector, no caller paths, equal and longer caller path and direct extracted suffix. All `#print axioms` reports standard only (propext, Classical.choice, Quot.sound, or subsets); no sorryAx. Normal optimized emission used; no no-opt equivalence or entire symbolic mutant replay claimed.

## Replay

Official Linux bootstrap-vesper-4 executable from source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`, archive SHA-256 `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`. Copy exact source below including final blank line to ProjectionForward.ves in scratch alongside the Lean proof.

```sh
vesper check ProjectionForward.ves
vesper emit ProjectionForward.ves --emit lean -o ProjectionForwardExtract.lean
lean -o ProjectionForwardExtract.olean ProjectionForwardExtract.lean
LEAN_PATH=. lean ProjectionForwardProof.lean
```

Exact tested SHA-256:
* ProjectionForward.ves `020c5ba3571f2037f8704d0d752c8ae3e7cfaa5fe26f551090c904d94b60886b`
* ProjectionForwardExtract.lean `fd4983dd4668affd11e2723da6c773415c7c88475d9014e728cce86ecec18986`
* ProjectionForwardProof.lean `f8a7139c0dd395b117b76e17f01f4eb68c4ea6915b0b38e0bb7b0f07d86c4d4f`

```vesper
const NONE64: u64 = 18446744073709551615;

pub enum TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
}

pub copy struct ProjParam {
    start: u64,
    end: u64,
    first: u64,
    count: u64,
}

pub copy struct ProjPath {
    at: u64,
    len: u64,
    pass: u8,
}

pub struct Projections {
    params: ChunkSeq[ProjParam],
    paths: ChunkSeq[ProjPath],
    syms: ChunkSeq[u32],
    // The AST's projection rows are well-formed and every explicit
    // argument has a unique, matching direct parameter (E0308).
    valid: bool,
    // When every invalid argument is a known E0308, its typed expression.
    // An unprovable argument invalidates the entire list.
    mismatches: ChunkSeq[u32],
}

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

fn proj_param(in proj: Projections, i: u64) -> ProjParam {
    match proj.params.try_get(i) {
        Option::Some(p) => p,
        Option::None => ProjParam { start: 0, end: 0, first: 0, count: 0 },
    }
}

pub fn path_count(in proj: Projections, i: u64) -> u64 {
    proj_param(in proj, i).count
}

fn path_at(in proj: Projections, i: u64, k: u64) -> ProjPath {
    let first = proj_param(in proj, i).first;
    match proj.paths.try_get(first +% k) {
        Option::Some(p) => p,
        Option::None => ProjPath { at: 0, len: 0, pass: TyPass::Inout },
    }
}

pub fn declared_path(in proj: Projections, i: u64, k: u64) -> ChunkSeq[u32] {
    let path = path_at(in proj, i, k);
    let mut symbols: ChunkSeq[u32] = ChunkSeq::new[u32]();
    for j in 0..path.len {
        symbols.push(u32_at(in proj.syms, path.at +% j));
    }
    symbols
}

pub fn overlaps(in a: ChunkSeq[u32], in b: ChunkSeq[u32]) -> bool {
    let shared = if a.len() < b.len() { a.len() } else { b.len() };
    for i in 0..shared {
        if u32_at(in a, i) != u32_at(in b, i) {
            return false;
        }
    }
    true
}

fn covers_use(in proj: Projections, pi: u64, in chain: ChunkSeq[u32]) -> bool {
    for k in 0..path_count(in proj, pi) {
        let path = declared_path(in proj, pi, k);
        if path.len() <= chain.len() && overlaps(in path, in chain) {
            return true;
        }
    }
    false
}

fn forwarded_within(in proj: Projections, pi: u64, in base: ChunkSeq[u32], selected: u64) -> bool {
    if selected == NONE64 || path_count(in proj, selected) == 0 {
        return false;
    }
    let mut chain: ChunkSeq[u32] = ChunkSeq::new[u32]();
    for k in 0..path_count(in proj, selected) {
        chain.clear();
        chain.extend(in base.as_slice());
        let suffix = declared_path(in proj, selected, k);
        chain.extend(in suffix.as_slice());
        if !covers_use(in proj, pi, in chain) {
            return false;
        }
    }
    true
}

```

## Actual source mutations

Every actual mutant checked and emitted separately in pinned Vesper, compiled in Lean, then both the negated original concrete observation and changed expected observation passed by decide. All eight audit reports standard only. Save each modified source as MutNAME.ves, check, emit and compile; in a Lean file importing MutNAME, inside namespace Vesper copy the five sample definitions both, one, shorter, noCaller, obs from ProjectionForwardProof.lean, then append the statements and audits below. Use maxRecDepth 10000 and maxHeartbeats 2000000, close namespace, and run `LEAN_PATH=. lean MutNAMEControl.lean`.

### Length

Change `path.len() <= chain.len()` to `path.len() < chain.len()`.

```sh
vesper check MutLength.ves
vesper emit MutLength.ves --emit lean -o MutLength.lean
lean -o MutLength.olean MutLength.lean
```

```lean
theorem original_false : ¬ (obs both 0 #[1] 1 = some true) := by decide
theorem changed_witness : obs both 0 #[1] 1 = some false := by decide
#print axioms original_false
#print axioms changed_witness
```

### Any

Change `if !covers_use(in proj, pi, in chain) { return false; }` to `if covers_use(in proj, pi, in chain) { return true; } (and final true → false, within forwarded_within only)`.

```sh
vesper check MutAny.ves
vesper emit MutAny.ves --emit lean -o MutAny.lean
lean -o MutAny.olean MutAny.lean
```

```lean
theorem original_false : ¬ (obs one 0 #[1] 1 = some false) := by decide
theorem changed_witness : obs one 0 #[1] 1 = some true := by decide
#print axioms original_false
#print axioms changed_witness
```

### Base

Remove `chain.extend(in base.as_slice());`.

```sh
vesper check MutBase.ves
vesper emit MutBase.ves --emit lean -o MutBase.lean
lean -o MutBase.olean MutBase.lean
```

```lean
theorem original_false : ¬ (obs both 0 #[1] 1 = some true) := by decide
theorem changed_witness : obs both 0 #[1] 1 = some false := by decide
#print axioms original_false
#print axioms changed_witness
```

### Clear

Remove `chain.clear();`.

```sh
vesper check MutClear.ves
vesper emit MutClear.ves --emit lean -o MutClear.lean
lean -o MutClear.olean MutClear.lean
```

```lean
theorem original_false : ¬ (obs one 0 #[1] 1 = some false) := by decide
theorem changed_witness : obs one 0 #[1] 1 = some true := by decide
#print axioms original_false
#print axioms changed_witness
```

