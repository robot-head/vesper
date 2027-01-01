# Actual recursive product update and sequential exchange

This source-linked item-7 bridge proves stability over the actual recursive
symbolic source-contract update, then characterizes a returned rebuilt row
and its target/sibling behavior. It changes neither compiler behavior nor
manuscript gates, and does not depend on a pending PR or import.

## Source boundary and premises

`source_proof.ves` stores append-only product child and label rows. Its
`update` recursively selects an old child, obtains its renewed descriptor,
pushes each ancestor's row in order, and calls `make_product`. The exact
production bodies are taken from the source locks below. The reduced
Prover retains all fields read by these bodies; the full fixture has an
explicit finite zero-based AST row-access adapter with the production
missing defaults, not the actual parser/arena extractor. The production
`apply_function` supplies argument mode/shape and solver-constrained
post-values; the fixture instantiates the swap contract with two supplied
saved descriptors. It does not prove the source solver, typed argument
derivation, or semantics of arbitrary postconditions.

### Universal old-root preservation

`Extends p q` asserts actual old kid and label arrays are prefixes of the
returned arrays, not merely that sizes increased. The proof uses the exact
emitted row loop and recursive `update$fuel`: every returning update extends
both pools, even if a recursive call published a suffix before an outer
publication refused. Divergence is not a successful return.
Under `RowValid p root` and `PoolValid p`, the actual emitted named and
ordinal selection and complete finite `project$fuel` on any prior root
and path is unchanged after the actual returning recursive update, for
arbitrary project fuel. This proves old-root version stability, not
all current-holder equality when the holder is actually replaced.

### Exact rebuilt row and sibling preservation

The explicit `fillRows` finite model corresponds to the exact emitted
five-block row iteration. For the real recursive continuation fuel,
known resolved child index and successful recursive child result, the
returning outer update is the resulting actual publication of the
reconstructed row. Under nonzero width at most MAX_KIDS, admitted pool
capacity, nonwrapping word arithmetic, consistent pending label/kid
lengths, and prior row validity, the new root points to the fresh appended
row. Its selected ordinal reads the actual recursively renewed descriptor;
every other in-range ordinal reads its original child descriptor. The
new label row has the original label at each valid ordinal, with aligned
kid/label pool lengths. For any already-resolved sibling ordinal different
from the selected child, arbitrary remaining descendant projection from
the updated root equals the old projection using the actual prior child
and actual pool-prefix preservation. This is conditional per recursive
return step, not a full arbitrary source-to-graph path or shifted named
resolution theorem. It does not prove all recursive successful inputs
satisfy the shape/pool/solver premises.

### Sequential exchange controls

The 24 independent complete-state observations initialize a two-level
product via actual publication, resolve and save the first exclusive
argument, optionally apply an actual intervening update, resolve and save
the second, and execute actual `call_places`. If admitted, the fixture
applies two actual sequential updates. It compares the complete old and
new roots, stored saved/current descriptors, selected and untouched paths,
loan-pool state, fuel and all product/label/pending rows. It includes equal
leaf-valued but separately constructed product occurrences, same-parent
and cross-parent disjoint writes, duplicate/ancestor/whole-root conflicts,
and an intervening change to either a sibling or the earlier saved target.
Mixed-shape and malformed rows are intentional raw admission controls, not
well-typed swaps. An intervening invalid path is a raw fixture
case, not a claim that the actual source argument evaluator accepts a
failed update.

Public source controls separately exercise typed nested exchanges,
copy-product exchange, source move refusal, equal-valued copied products
followed by a one-sided write, and wrong result claims. They are not a
complete checker correctness theorem. The actual per-pair separation
kernel theorem and all-pairs caller theorem remain unproved here.
The model's Version/Fresh mapping still needs an actual interface to the
existing `UpdateCorrespondence` proof, which imports a module with
the same `Vesper.update_same_version` name as the normal extraction;
there is no joint kernel import or claim of graph `Resident`/
occurrence-aware representation, `TyS.call`, complete source reborrow or
move safety, or item-7 closure.

## Exact source locks

- `packages/vesper-check-diagnostics/src/source_proof.ves`: `50c405dba5d549578633d4dd3bfd522c913bd22a`
- `packages/vesper-check-diagnostics/src/update_transfer.ves`: `76a7fd8b30266b80d4fdf332c0256f7ad0824f51`
- `packages/vesper-ast/src/lib.ves`: `f8d1eb63c58bcd933940d3159e73c6b4afa8a43a`
- `packages/vesper-ast/src/generators.ves`: `03f4c107561db525f508dc47fab6816103708c6a`
- `packages/vesper-check-diagnostics/UpdateCorrespondence.lean`: `b475246fd73cf937171b4c918ed18de2d213e622`

## Replay

Use official bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`,
Linux executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`,
and Lean 4.37.1. Copy the exact `CoreEmit.ves` block from
[RecursiveUpdateCoreReplay.md](RecursiveUpdateCoreReplay.md), and the complete
`Exchange.ves` from [RecursiveUpdateExchangeReplay.md](RecursiveUpdateExchangeReplay.md).
Check, evaluate, JIT, and build/run Exchange; each must succeed with result
42. The normal extractor limits fixed-array element reads in loops beyond
48 elements, so for normal Full emission remove the first `// case 0`
marker and everything following, and append only the entry below to the
remaining exact production/observation definitions. Name the file
`FullEmit.ves`.

```vesper
fn main() -> i32 {
    let first = ChunkSeq::new[u32]();
    let second = ChunkSeq::new[u32]();
    let side = ChunkSeq::new[u32]();
    let result = observe_exchange(in first.as_slice(), in second.as_slice(), in side.as_slice(), 0);
    if result.len() > 0 {42} else {1}
}
```

Normally emit CoreEmit and FullEmit to Core.lean and Full.lean and compile
each generated module to its matching .olean in an isolated search path.
Compile `RecursiveUpdatePrefix.lean` to `Prefix.olean` (its module name
for the sibling proof); run `RecursiveUpdateRow.lean` against that checked
module. Run `RecursiveUpdateExchangeProof.lean` against Full.olean
separately to avoid overlapping generated definitions. Every theorem must
kernel-check and each axiom report must contain only propext,
Classical.choice, Quot.sound, or no axioms.

## Source mutation controls

In a copy of Exchange.ves change only the single named production function
hunk below. An actual wrong observation exits with its numbered case rather
than 42. For focused kernel controls also apply the exact hunk to
FullEmit.ves, normally emit `MutationN.lean`, compile to
`MutationN.olean`, and run the corresponding proof. Its two statements
establish an actual returned complete observation and its inequality to
the original expectation.

| Mutation | function | focused kernel case |
|---|---|---|
| 0 | `update` | 0 |
| 1 | `update` | native only |
| 2 | `update` | native only |
| 3 | `update` | 0 |
| 4 | `update` | 0 |
| 5 | `update` | native only |
| 6 | `update` | 0 |
| 7 | `update` | native only |
| 8 | `call_places` | 0 |
| 9 | `call_places` | native only |
| 10 | `call_places` | native only |
| 11 | `update_shared_prefix` | 1 |

### Mutation 0: update

Old:

```vesper
at +% 1, new
```

New:

```vesper
steps.len(), new
```

### Mutation 1: update

Old:

```vesper
let renewed = update(inout p, old, in steps, at +% 1, new);
```

New:

```vesper
let renewed = new;
```

### Mutation 2: update

Old:

```vesper
let child = if i == index { renewed } else { kid(in p, v, i) };
```

New:

```vesper
let child = if i == index { new } else { kid(in p, v, i) };
```

### Mutation 3: update

Old:

```vesper
for i in 0..v.width {
```

New:

```vesper
for i in 0..(v.width -% 1) {
```

### Mutation 4: update

Old:

```vesper
p.labels.try_get(v.at +% i)
```

New:

```vesper
p.labels.try_get(v.at +% index)
```

### Mutation 5: update

Old:

```vesper
make_product(inout p, mark)
```

New:

```vesper
renewed
```

### Mutation 6: update

Old:

```vesper
let child = if i == index { renewed } else { kid(in p, v, i) };
```

New:

```vesper
let child = if i == index { kid(in p, v, i) } else { renewed };
```

### Mutation 7: update

Old:

```vesper
if renewed.kind == V_UNKNOWN {
```

New:

```vesper
if renewed.kind == V_LITERAL {
```

### Mutation 8: call_places

Old:

```vesper
let first = p.loan_path.len();
```

New:

```vesper
p.loan_path.clear();
        let first = p.loan_path.len();
```

### Mutation 9: call_places

Old:

```vesper
for j in 0..loans.len() {
```

New:

```vesper
for j in 0..0u64 {
```

### Mutation 10: call_places

Old:

```vesper
let saved = match old.try_get(i) {
```

New:

```vesper
let saved = match old.try_get(0) {
```

### Mutation 11: update_shared_prefix

Old:

```vesper
left == right
```

New:

```vesper
left != right
```


The public source controls are in [RecursiveUpdatePublicReplay.md](RecursiveUpdatePublicReplay.md).
