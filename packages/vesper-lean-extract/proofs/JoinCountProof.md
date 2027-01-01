# Chapter 1 — conservative out-destination leaf join and definite count

Refs #7802. Independent of the leaf-claim proof in #12128. Full unchanged production constants, `leaf_at`, `initialized_count`, `maybe_leaves` from `packages/vesper-check-diagnostics/src/out_dest.ves` (main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`, source blob `2ba494c8b5e482df5345d27f1e8a2b09f020798e`; main matched exactly at publication). This concerns the finite extracted array helpers, not layout construction, the caller's overall branch-state merge, all linear ownership, or whole-checker correctness.

## Kernel evidence

All source functions are the normal optimized emission, not hand translations. The emitted finite fuel entries specialized to Option agree with the finite reference recurrences for sufficient fuel. The outer Option represents fuel termination, not the source API. For the actual entry to join use fuel `extra+4+5*a.size`; for count use `extra+5+7*a.size`; the array lengths used as UInt64 are explicitly bounded by 2^64. The loop theorem's accumulator count plus remaining iterations must also be below 2^64.

* `join_loop`, `join_entry`: emitted loop and public entry exactly return the finite reference scan.
* `join_size`, `join_outside`, `join_inside`, `join_entry_observation`: exact output length and elementwise observation of the emitted entry: differing Option reads become 2; identical reads retain the original. The scan touches only the original joined length. A shorter other array therefore makes its missing leaf comparisons disagree; an extension of other beyond the joined length cannot create new cells.
* `leaf_read`, `count_loop`, `count_entry`: actual leaf lookup (missing reads default to 0) and count compute the finite sum of indicators for values exactly 1 or 3 (not 2 or arbitrary other bytes).
* `count_bound`, `count_entry_bounded`: the finite count and the actual emitted return's `toNat` are at most the input length.
* `count_mono`, `join_no_new_definite`, `join_count_bound`: the exact join model cannot create a definite leaf unless both input reads were definite; the finite count of joined leaves is no greater than the original joined input count. Via the source correspondence, this applies to those successful finite emitted operations. This is not an assertion that all reachable compiler states have valid layout rows.

Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) checked all 14 symbolic/source-model theorems and 10 baseline concrete controls, including unequal lengths, empty inputs, differing and equal bits, foreign and maybe counts, arbitrary byte 255, and a composed join/count example. All axiom audits are limited to propext, Classical.choice, Quot.sound (leaf_read only propext); no sorryAx. No claim of no-opt equivalence or full symbolic mutant replay.

## Replay

Use official bootstrap-vesper-4 Linux executable, source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`, archive SHA-256 `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`. Copy the exact source below including final blank line into `JoinCount.ves` in scratch along with the checked-in `JoinCountProof.lean`.

```sh
vesper check JoinCount.ves
vesper emit JoinCount.ves --emit lean -o JoinCountExtract.lean
lean -o JoinCountExtract.olean JoinCountExtract.lean
LEAN_PATH=. lean JoinCountProof.lean
```

Exact tested SHA-256:
* JoinCount.ves: `5ddce723cd1807a45e577a65160612ae8aaa49df6a56638a9952a66b40c271c4`
* JoinCountExtract.lean: `80806378e752d60c6235723882a81a341d516ca4c0782898313bf9d05908c7c3`
* JoinCountProof.lean: `f400a6e99c477c1607aaab2ebe4e3eae4062ff143e527de817332e45d83cf432`

```vesper
const LEAF_MAYBE: u8 = 2;
const LEAF_FOREIGN: u8 = 3;

fn leaf_at(in bits: Slice[u8], i: u64) -> u8 {
    match bits.try_get(i) {
        Option::Some(bit) => bit,
        Option::None => 0,
    }
}

fn initialized_count(in bits: ChunkSeq[u8]) -> u64 {
    let mut count: u64 = 0;
    let mut i: u64 = 0;
    while i < bits.len() {
        let bit = leaf_at(in bits.as_slice(), i);
        if bit == 1 || bit == LEAF_FOREIGN {
            count = count +% 1;
        }
        i = i +% 1;
    }
    count
}

fn maybe_leaves(inout joined: ChunkSeq[u8], in other: Slice[u8]) {
    for i in 0..joined.len() {
        if joined.try_get(i) != other.try_get(i) {
            joined.try_set(i, LEAF_MAYBE);
        }
    }
}


```

## Actual mutation evidence

Each one-change mutant below was independently checked/emitted by Vesper and compiled in Lean. The original concrete observation's negation and changed observation were both kernel-checked using `by decide`, all eight proofs audited with standard axioms only. For each mutation make the exact replacement in the scratch source, save as MutNAME.ves, run check/emit and compile, then import the resulting module and copy the two `observeJoin` and `observeCount` definitions from JoinCountProof.lean within namespace Vesper. Paste the two theorems and audit, close namespace, and run `LEAN_PATH=. lean MutNAMEControl.lean`.

### Guard

Replace `joined.try_get(i) != other.try_get(i)` with `joined.try_get(i) == other.try_get(i)`.

```sh
vesper check MutGuard.ves
vesper emit MutGuard.ves --emit lean -o MutGuard.lean
lean -o MutGuard.olean MutGuard.lean
```

```lean
theorem original_false : ¬ (observeJoin #[0,1,2,3] #[0,1,2,3] = some #[0,1,2,3]) := by decide
theorem changed_witness : observeJoin #[0,1,2,3] #[0,1,2,3] = some #[2,2,2,2] := by decide
#print axioms original_false
#print axioms changed_witness
```

### Mark

Replace `joined.try_set(i, LEAF_MAYBE)` with `joined.try_set(i, 1)`.

```sh
vesper check MutMark.ves
vesper emit MutMark.ves --emit lean -o MutMark.lean
lean -o MutMark.olean MutMark.lean
```

```lean
theorem original_false : ¬ (observeJoin #[0,1,2,3] #[1,1,3,0] = some #[2,1,2,2]) := by decide
theorem changed_witness : observeJoin #[0,1,2,3] #[1,1,3,0] = some #[1,1,1,1] := by decide
#print axioms original_false
#print axioms changed_witness
```

### CountMaybe

Replace `bit == LEAF_FOREIGN` with `bit == LEAF_MAYBE`.

```sh
vesper check MutCountMaybe.ves
vesper emit MutCountMaybe.ves --emit lean -o MutCountMaybe.lean
lean -o MutCountMaybe.olean MutCountMaybe.lean
```

```lean
theorem original_false : ¬ (observeCount #[2,2] = some 0) := by decide
theorem changed_witness : observeCount #[2,2] = some 2 := by decide
#print axioms original_false
#print axioms changed_witness
```

### CountForeign

Replace `bit == 1 || bit == LEAF_FOREIGN` with `bit == 1`.

```sh
vesper check MutCountForeign.ves
vesper emit MutCountForeign.ves --emit lean -o MutCountForeign.lean
lean -o MutCountForeign.olean MutCountForeign.lean
```

```lean
theorem original_false : ¬ (observeCount #[3,3] = some 2) := by decide
theorem changed_witness : observeCount #[3,3] = some 0 := by decide
#print axioms original_false
#print axioms changed_witness
```

