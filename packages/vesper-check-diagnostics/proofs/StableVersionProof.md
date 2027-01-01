# Source contract product versions

This source-linked bridge for manuscript item 7 relates the symbolic contract checker's
append-only product pool to a stable earlier path version and to the actual
exclusive-call admission guard. It does not change checker behavior or the
manuscript review gate.

## Scope and assumptions

`source_proof.ves` constructs values as `Val {kind,width,at}`. Its product
rows use a slice of parallel kid and field-label pools; pending suffixes are
appended by `make_product`, leaving a separate descriptor pointing to the
fresh rows. `update` walks the requested projection, copies each ancestor's
row with just the selected child replaced, and publishes the rebuilt root.
`apply_function` captures an exclusive argument before evaluating later
arguments, resolves all argument places after evaluation through
`call_places`, and checks the saved leaf's three-word version against its
current leaf before permitting dependent write-back.

The isolated source projections retain exactly the named production bodies:
`make_product`, `abandon_product`, `kid`, `kid_index`, `project`, `update`,
`lookup`, `read_place`, `place_root`, `place_step`, `call_places`,
`separate_loans`, `spend`, and the scalar functions of `update_transfer.ves`.
The reduced Prover has the actual relevant fields, not the solver or other
unread fields. The full replay uses complete finite zero-based AST expression
and literal rows with the production accessor defaults; the row-access
adapter is explicit, not an extraction of the full arena or parser. Its
argument mode vector is the already-computed input to `call_places` (missing
entries default to writes); the fixture captures the first actual projection,
applies an actual update in the intervening evaluation position, and supplies
the later argument. The underlying leaf values and resolved labels are
supplied; the fixture builds the initial two-level product with actual
`make_product`, not `fresh_typed` or all source initialization.

The symbolic theorem uses the actual admitted `make_product` guard: nonzero
word width at most MAX_KIDS, current word pool size at most MAX_STORE.
For interpretation as valid product rows, the original sizes and offsets
are nonwrapping, parallel pools consistent, pending mark/end legitimate, and
each product row's indexed kid and label ranges are present. `RowValid`
and `PoolValid` state the exact old ranges used by the proof. An arbitrary
old root satisfying these conditions can be traversed at any finite fuel.
The proof preserves its old path after **one admitted publication**, compares
the actual saved/current words, and proves stale exclusive-argument refusal
in the emitted version-check block, with unchanged Prover on failure.
The two-level controls exercise recursive update and whole call admission;
the universal path theorem is not a universal recursive update/write-back
or all-argument caller theorem.

The model's `UpdateCorrespondence.Version` has fields `kind,width,offset`;
these correspond to production `Val.kind,width,at`. For a resolved mutable
argument, accepted version-check block yields equality of these words, the
equality required by `UpdateCorrespondence.Fresh`. The existing model
`check_iff` additionally requires pairwise `Allowed` for the resulting
resolved loans. Full replay invokes actual separation and checks its state
but does not derive arbitrary pairwise `Allowed` from an accepted full
loop. The existing model imports `UpdateExtracted`, which defines
`Vesper.update_same_version`; the normal emitted modules here define the
same name. This is a stated field correspondence, not a combined Lean import
or kernel-checked composition of these two modules. The graph permission
table, occurrence-aware `Resident`/representation, `TyS.call`, source
type/mode resolution, all reborrow/move and backend correctness obligations
remain separate. No full item-7 closure is claimed.

## Source locks

- `packages/vesper-check-diagnostics/src/source_proof.ves`: `50c405dba5d549578633d4dd3bfd522c913bd22a`
- `packages/vesper-check-diagnostics/src/update_transfer.ves`: `76a7fd8b30266b80d4fdf332c0256f7ad0824f51`
- `packages/vesper-ast/src/lib.ves`: `f8d1eb63c58bcd933940d3159e73c6b4afa8a43a`
- `packages/vesper-ast/src/generators.ves`: `03f4c107561db525f508dc47fab6816103708c6a`
- `packages/vesper-check-diagnostics/UpdateCorrespondence.lean`: `b475246fd73cf937171b4c918ed18de2d213e622`

## Replay

Use bootstrap-vesper-4 (source commit
`8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1. Extract the code block from each replay document into the
named standalone Vesper file. Check, evaluate, JIT, and build/run each
program; the check must be clean and complete fixture result 42. The 28 full
and 28 core equations inspect all old/new pool words, pending prefix,
previous and current projected versions, and for full cases the exact
admission decision, fuel/decline, loan ordinal path and complete local
frame. The eight append-only equations isolate primitive publication and
old-path reads.

The pinned extractor limits a loop reading an expected fixed array to 48
elements. For **normal emission only**, remove the first `// case 0` and
everything following it from each native replay, then append the corresponding
entry below. All production and observation definitions before that marker
are unchanged. Name the resulting file `FullEmit.ves`, `CoreEmit.ves`, or
`AppendEmit.ves`, respectively. Emit each using the usual
`vesper emit FILE --emit lean -o Full.lean` (or Core/Append), compile the
actual generated module to its matching .olean, and run corresponding
StableVersion proof files in the same Lean search path. The three generated
modules are imported separately, since they contain the same production names.

### Full

```vesper
fn main() -> i32 {
    let h = ChunkSeq::new[u32]();
    let c = ChunkSeq::new[u32]();
    let result = observe(in h.as_slice(), in c.as_slice(), false, 1);
    if result.len() > 0 {42} else {1}
}
```

### Core

```vesper
fn main() -> i32 {
    let h = ChunkSeq::new[u32]();
    let c = ChunkSeq::new[u32]();
    let result = observe_core(in h.as_slice(), in c.as_slice(), 1);
    if result.len() > 0 {42} else {1}
}
```

### Append

```vesper
fn main() -> i32 {
    let h = ChunkSeq::new[u32]();
    let c = ChunkSeq::new[u32]();
    let result = observe_append(in h.as_slice(), in c.as_slice());
    if result.len() > 0 {42} else {1}
}
```

The symbolic proof files import Core and Full separately.
The direct observations use a named finite fuel of 4000; the symbolic
path and guard proofs quantify over fuel. Every proof must be accepted by
the Lean kernel and every reported axiom must be one of propext,
Classical.choice or Quot.sound (or no axioms).

## Mutation controls

For each indexed row below, within the specified production function only,
replace the exact old fragment with the new fragment once in a copy of
the full native program (and Core for shared rows). The unmodified replay
must return 42; a changed state is detected by its numbered case exit,
or an actual bounds fault. The focused kernel mutation rows also change
the identical hunk in the normal emission input, emit a separate
`MutationN.lean`, compile it to `MutationN.olean` and check the matching
proof. The latter establishes an actual complete observation returns and
differs from its original expected array; it does not treat a compiler
decline as a successful mutation witness.

| N | function | native scope | focused kernel input / case |
|---|---|---|---|
| 0 | `make_product` | Full and Core | Core / 0 |
| 1 | `make_product` | Full and Core | Core / 0 |
| 2 | `make_product` | Full and Core | Core / 0 |
| 3 | `make_product` | Full and Core | native only |
| 4 | `make_product` | Full and Core | native only |
| 5 | `make_product` | Full and Core | native only |
| 6 | `kid` | Full and Core | Core / 0 |
| 7 | `kid_index` | Full and Core | Core / 0 |
| 8 | `kid_index` | Full and Core | native only |
| 9 | `project` | Full and Core | Core / 0 |
| 10 | `update` | Full and Core | Core / 0 |
| 11 | `update` | Full and Core | native only |
| 12 | `update` | Full and Core | Core / 0 |
| 13 | `update` | Full and Core | native only |
| 14 | `update` | Full and Core | native only |
| 15 | `update_same_version` | Full and Core | Core / 24 |
| 16 | `update_same_version` | Full and Core | Core / 25 |
| 17 | `update_same_version` | Full and Core | Core / 1 |
| 18 | `lookup` | Full | native only |
| 19 | `lookup` | Full | native only |
| 20 | `call_places` | Full | Full / 7 |
| 21 | `call_places` | Full | Full / 0 |
| 22 | `call_places` | Full | Full / 1 |
| 23 | `call_places` | Full | native only |
| 24 | `call_places` | Full | native only |
| 25 | `call_places` | Full | native only |
| 26 | `call_places` | Full | Full / 8 |
| 27 | `separate_loans` | Full | Full / 7 |
| 28 | `separate_loans` | Full | native only |
| 29 | `place_step` | Full | native only |
| 30 | `read_place` | Full | native only |
| 31 | `place_root` | Full | Full / 0 |

### Mutation 0: make_product

Old fragment:

```vesper
let at = p.kids.len();
```

New fragment:

```vesper
let at = 0u64;
```

### Mutation 1: make_product

Old fragment:

```vesper
p.kids.extend(in p.pending_kids[mark..end]);
```

New fragment:

```vesper
p.kids.extend(in p.pending_kids[0..end]);
```

### Mutation 2: make_product

Old fragment:

```vesper
p.labels.extend(in p.pending_labels[mark..end]);
```

New fragment:

```vesper
p.labels.extend(in p.pending_labels[0..end]);
```

### Mutation 3: make_product

Old fragment:

```vesper
p.pending_kids.truncate(mark);
```

New fragment:

```vesper
p.pending_kids.truncate(0);
```

### Mutation 4: make_product

Old fragment:

```vesper
p.pending_labels.truncate(mark);
```

New fragment:

```vesper
p.pending_labels.truncate(0);
```

### Mutation 5: make_product

Old fragment:

```vesper
Val { kind: V_PRODUCT, width, at }
```

New fragment:

```vesper
Val { kind: V_PRODUCT, width: width +% 1, at }
```

### Mutation 6: kid

Old fragment:

```vesper
v.at +% index
```

New fragment:

```vesper
index
```

### Mutation 7: kid_index

Old fragment:

```vesper
return i;
```

New fragment:

```vesper
return 0;
```

### Mutation 8: kid_index

Old fragment:

```vesper
MAX_STORE
}
```

New fragment:

```vesper
0
}
```

### Mutation 9: project

Old fragment:

```vesper
current = kid(in p, current, kid_index(in p, current, step));
```

New fragment:

```vesper
current = kid(in p, v, kid_index(in p, v, step));
```

### Mutation 10: update

Old fragment:

```vesper
return new;
```

New fragment:

```vesper
return v;
```

### Mutation 11: update

Old fragment:

```vesper
let renewed = update(inout p, old, in steps, at +% 1, new);
```

New fragment:

```vesper
let renewed = new;
```

### Mutation 12: update

Old fragment:

```vesper
if i == index { renewed } else { kid(in p, v, i) }
```

New fragment:

```vesper
if i != index { renewed } else { kid(in p, v, i) }
```

### Mutation 13: update

Old fragment:

```vesper
p.labels.try_get(v.at +% i)
```

New fragment:

```vesper
p.labels.try_get(i)
```

### Mutation 14: update

Old fragment:

```vesper
if old.kind == V_UNKNOWN
```

New fragment:

```vesper
if old.kind == V_PRODUCT
```

### Mutation 15: update_same_version

Old fragment:

```vesper
old_kind == new_kind && 
```

New fragment:

```vesper

```

### Mutation 16: update_same_version

Old fragment:

```vesper
old_width == new_width && 
```

New fragment:

```vesper

```

### Mutation 17: update_same_version

Old fragment:

```vesper
 && old_at == new_at
```

New fragment:

```vesper

```

### Mutation 18: lookup

Old fragment:

```vesper
while i != 0
```

New fragment:

```vesper
while i > 1
```

### Mutation 19: lookup

Old fragment:

```vesper
return i;
```

New fragment:

```vesper
return 0;
```

### Mutation 20: call_places

Old fragment:

```vesper
p.loan_path.push(index);
```

New fragment:

```vesper
p.loan_path.push(0);
```

### Mutation 21: call_places

Old fragment:

```vesper
if !update_same_version(
```

New fragment:

```vesper
if update_same_version(
```

### Mutation 22: call_places

Old fragment:

```vesper
if writes {
```

New fragment:

```vesper
if false {
```

### Mutation 23: call_places

Old fragment:

```vesper
moved.try_get(i).unwrap_or(true)
```

New fragment:

```vesper
moved.try_get(i).unwrap_or(false)
```

### Mutation 24: call_places

Old fragment:

```vesper
if root == none() && !writes
```

New fragment:

```vesper
if root == none()
```

### Mutation 25: call_places

Old fragment:

```vesper
!spend(inout p) || !separate_loans
```

New fragment:

```vesper
false || !separate_loans
```

### Mutation 26: call_places

Old fragment:

```vesper
!spend(inout p) || !separate_loans(in p.loan_path.as_slice(), prior, next)
```

New fragment:

```vesper
!spend(inout p)
```

### Mutation 27: separate_loans

Old fragment:

```vesper
overlap = update_shared_prefix(overlap, left, right);
```

New fragment:

```vesper
overlap = update_shared_prefix(overlap, left, left);
```

### Mutation 28: separate_loans

Old fragment:

```vesper
!overlap
}
```

New fragment:

```vesper
overlap
}
```

### Mutation 29: place_step

Old fragment:

```vesper
label: e.b
```

New fragment:

```vesper
label: e.a
```

### Mutation 30: read_place

Old fragment:

```vesper
project(in p, l.val, in steps.as_slice())
```

New fragment:

```vesper
l.val
```

### Mutation 31: place_root

Old fragment:

```vesper
let root = place_root(in a, e.a, inout steps);
        steps.push(step);
```

New fragment:

```vesper
steps.push(step);
        let root = place_root(in a, e.a, inout steps);
```


Public contract controls are in [StableVersionPublicReplay.md](StableVersionPublicReplay.md).
