# Chapter 1 — actual effect row and effect-instance identity

Refs #7802. Complete original source `Types.same_row`, row/effect accessors, full Types/TypeNode/RowNode/EffNode records from `packages/vesper-check-data/src/types.ves` (blob `b3222345e83dff5ccdb1f3143fa49781048576cd`), WorkVectors/w/add/u32_at from `packages/vesper-check-data/src/util.ves` (blob `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`), and extractor `same_node` from `packages/vesper-lean-extract/src/gen.ves` (blob `770168242581a36c98d6f17575d2c07de767e0fd`). All full source files matched base main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74` at publication. No projection of the records was necessary, no implementation or gate changes.

## Scope and results

The actual emitted finite functions are specialized to Option; outer some represents successful termination, not a source failure effect. The row scan requires a uniform finite argument arity limit for every visited stored effect (`rowArity`) and the input effect array size below 2^64 for the natural-count interpretation. The inner scan uses a continuation premise, discharged by the actual outer scan induction. Actual source row and effect getters have a zero default and argument addresses use wrapping arithmetic; the theorem explicitly models that behavior. To interpret these as semantic valid rows, require present stored row/effect entries, nonwrapping valid effect and argument ranges, and supplied argument ranges within their arrays. No assertion that all compiler tables meet these conditions; no general hash-consing equality, collision-freedom, transitive requirement deduplication, effect system soundness, or whole extraction proof.

* `node_loop`, `node_entry`, `node_entry_iff`: emitted extractor `same_node` compares label, effect name, argument arity, then every stored ordered argument; actual entry true iff all agree independently of differing storage offsets. Adequate fuel `extra+10+5*(w first.n).toNat`.
* `row_args_loop`, `row_loop`, `row_entry`, `row_entry_iff`: actual `Types.same_row` returns true exactly when row tail and ordered effect count agree and every corresponding effect matches; all arguments checked in order, early mismatch rejects, empty row accepted with matching tail. Adequate fuel `extra+rowBudget limit effs.size.toUInt64.toNat+6`, with `rowBudget limit n = 2+(13+5*limit)*n`.
* `args_iff`, `same_eff_iff`, `row_all`: finite comparisons characterized by the equality of every indexed argument; effect identity additionally compares label/name/arity, all rows checked rather than one.

Ten symbolic/source-model statements plus twelve concrete controls passed Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`): matching content with distinct offsets; separate tail, label, name, arity, argument, count and order refusals; empty row; extractor separate label and argument refusals, identical contents at distinct offsets. All axiom reports standard only: propext, Classical.choice, Quot.sound; no sorryAx. Normal optimized extraction only; no no-opt equivalence or full symbolic mutant replay claimed.

## Replay

Official Linux bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`, archive SHA-256 `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`. Save exact source below (including final blank line) as EffectRow.ves in scratch with EffectRowProof.lean.

```sh
vesper check EffectRow.ves
vesper emit EffectRow.ves --emit lean -o EffectRowExtract.lean
lean -o EffectRowExtract.olean EffectRowExtract.lean
LEAN_PATH=. lean EffectRowProof.lean
```

Exact SHA-256:
* EffectRow.ves `136cf7ab81f145ec5126063ebedd973f35c5cd7de3907ddf899305e50582c397`
* EffectRowExtract.lean `3b4f90ee45e57f2d0fe5460caef5d7096a739ede4e58fe09f3f0c3ae9e399b69`
* EffectRowProof.lean `43ac29d7e5adab8e9c91773aabbc85c87997240afdc3760e5008eec5bbb86e29`

```vesper
pub struct WorkVectors {
    ids: ChunkSeq[ChunkSeq[u32]],
    words: ChunkSeq[ChunkSeq[u64]],
    bytes: ChunkSeq[ChunkSeq[u8]],
    flags: ChunkSeq[ChunkSeq[bool]],
}

pub copy struct TypeNode {
    kind: u8,
    mode: u8,
    // Named: the name. Function: unused.
    name: u32,
    // Named/Tuple: arguments; Function: parameters (items[a..a+n]).
    a: u32,
    n: u32,
    // Function: result type; Function/Row: `r2` is the row id.
    r: u32,
    r2: u32,
    lit: i64,
}

pub copy struct RowNode {
    // effects[a..a+n]
    a: u32,
    n: u32,
    // tail symbol + 1, or 0
    tail: u32,
}

pub copy struct EffNode {
    // label symbol + 1, or 0
    label: u32,
    name: u32,
    // effect arguments: items[a..a+n]
    a: u32,
    n: u32,
}

pub struct Types {
    // For checking passes that own the current heap. Scratch vectors never
    // survive a clone or a rewind and do not participate in type identity.
    work: WorkVectors,
    nodes: ChunkSeq[TypeNode],
    items: ChunkSeq[u32],
    passes: ChunkSeq[u8],
    hashes: ChunkSeq[u64],
    slots: ChunkSeq[u32],
    mask: u64,
    rows: ChunkSeq[RowNode],
    effs: ChunkSeq[EffNode],
    row_hashes: ChunkSeq[u64],
    row_slots: ChunkSeq[u32],
    row_mask: u64,
    // Well-known names, interned at creation.
    s_dyn: u32,
    s_u64: u32,
    s_i64: u32,
    s_i128: u32,
    s_unit: u32,
    s_row_var: u32,
    unit: u32,
    infer: u32,
    empty_row: u32,
    // The kind an unsuffixed literal takes, in place of `i64`, when nothing
    // constrains it (NONE32 for `i64`), and the largest magnitudes of that
    // kind's values and of its negative values.
    literal_kind: u32,
    literal_max: u64,
    literal_min: u64,
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

impl Types {
    pub fn row(in self, row_id: u32) -> RowNode {
        match self.rows.try_get(w(row_id)) {
            Option::Some(row) => row,
            Option::None => RowNode { a: 0, n: 0, tail: 0 },
        }
    }

    pub fn effect_at(in self, i: u64) -> EffNode {
        match self.effs.try_get(i) {
            Option::Some(eff) => eff,
            Option::None => EffNode { label: 0, name: 0, a: 0, n: 0 },
        }
    }

    fn same_row(
        in self,
        id: u32,
        in effs: ChunkSeq[EffNode],
        in args: ChunkSeq[u32],
        tail: u32,
    ) -> bool {
        let row = self.row(id);
        if row.tail != tail || w(row.n) != effs.len() {
            return false;
        }
        for i in 0..effs.len() {
            let stored_eff = self.effect_at(add(w(row.a), i));
            let new_eff = match effs.try_get(i) {
                Option::Some(eff) => eff,
                Option::None => EffNode { label: 0, name: 0, a: 0, n: 0 },
            };
            if stored_eff.label != new_eff.label
                || stored_eff.name != new_eff.name
                || stored_eff.n != new_eff.n
            {
                return false;
            }
            for j in 0..w(stored_eff.n) {
                if u32_at(in self.items, add(w(stored_eff.a), j))
                    != u32_at(in args, add(w(new_eff.a), j))
                {
                    return false;
                }
            }
        }
        true
    }
}

fn same_node(in types: Types, i: u64, j: u64) -> bool {
    let first = types.effect_at(i);
    let second = types.effect_at(j);
    if first.label != second.label || first.name != second.name || first.n != second.n {
        return false;
    }
    for k in 0..w(first.n) {
        if u32_at(in types.items, add(w(first.a), k))
            != u32_at(in types.items, add(w(second.a), k))
        {
            return false;
        }
    }
    true
}

```

## Actual source mutations

Each literal source mutation checked and emitted independently with pinned Vesper; Lean compiled each generated module and checked both the negated unchanged concrete observation and the changed expected observation by decide. All ten audits standard only. Save each mutated source as MutNAME.ves, then check/emit/compile as below. In a Lean file importing MutNAME within namespace Vesper, set maxRecDepth 10000 and maxHeartbeats 2000000, copy four sample definitions testTypes, good, rowObs, nodeObs from EffectRowProof.lean, append statements and audits, close namespace, and run `LEAN_PATH=. lean MutNAMEControl.lean`.

### Tail

Remove `row.tail != tail || ` (including any intervening newline/indentation as it appears in source).

```sh
vesper check MutTail.ves
vesper emit MutTail.ves --emit lean -o MutTail.lean
lean -o MutTail.olean MutTail.lean
```

```lean
theorem original_false : ¬ (rowObs 0 6 good #[7,8,9] = some false) := by decide
theorem changed_witness : rowObs 0 6 good #[7,8,9] = some true := by decide
#print axioms original_false
#print axioms changed_witness
```

### Label

Remove `stored_eff.label != new_eff.label || ` (including any intervening newline/indentation as it appears in source).

```sh
vesper check MutLabel.ves
vesper emit MutLabel.ves --emit lean -o MutLabel.lean
lean -o MutLabel.olean MutLabel.lean
```

```lean
theorem original_false : ¬ (rowObs 0 5 #[⟨9,10,0,2⟩,⟨2,11,2,1⟩] #[7,8,9] = some false) := by decide
theorem changed_witness : rowObs 0 5 #[⟨9,10,0,2⟩,⟨2,11,2,1⟩] #[7,8,9] = some true := by decide
#print axioms original_false
#print axioms changed_witness
```

### Arg

Replace `!= u32_at(in args, add(w(new_eff.a), j))` with `== u32_at(in args, add(w(new_eff.a), j))`.

```sh
vesper check MutArg.ves
vesper emit MutArg.ves --emit lean -o MutArg.lean
lean -o MutArg.olean MutArg.lean
```

```lean
theorem original_false : ¬ (rowObs 0 5 good #[7,8,9] = some true) := by decide
theorem changed_witness : rowObs 0 5 good #[7,8,9] = some false := by decide
#print axioms original_false
#print axioms changed_witness
```

### Arity

Remove `|| stored_eff.n != new_eff.n` (including any intervening newline/indentation as it appears in source).

```sh
vesper check MutArity.ves
vesper emit MutArity.ves --emit lean -o MutArity.lean
lean -o MutArity.olean MutArity.lean
```

```lean
theorem original_false : ¬ (rowObs 0 5 #[⟨1,10,0,3⟩,⟨2,11,2,1⟩] #[7,8,9] = some false) := by decide
theorem changed_witness : rowObs 0 5 #[⟨1,10,0,3⟩,⟨2,11,2,1⟩] #[7,8,9] = some true := by decide
#print axioms original_false
#print axioms changed_witness
```

### NodeLabel

Remove `first.label != second.label || ` (including any intervening newline/indentation as it appears in source).

```sh
vesper check MutNodeLabel.ves
vesper emit MutNodeLabel.ves --emit lean -o MutNodeLabel.lean
lean -o MutNodeLabel.olean MutNodeLabel.lean
```

```lean
theorem original_false : ¬ (nodeObs 0 3 = some false) := by decide
theorem changed_witness : nodeObs 0 3 = some true := by decide
#print axioms original_false
#print axioms changed_witness
```

