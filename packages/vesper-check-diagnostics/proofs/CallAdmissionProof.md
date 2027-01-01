# Actual source call admission: resolved rows, freshness and packed pairwise permission

This source-linked manuscript item-7 proof concerns ordinary source-contract
`call_places` and its actual generated Lean definitions. It changes no
production checker, language behavior or manuscript review gate.

## Actual source and interpretation boundary

The standalone source projection preserves the exact production functions
from `source_proof.ves` and `update_transfer.ves`. The reduced Prover retains
every field needed by these functions and the product construction/rewrite
fixtures. The full source projection explicitly adapts the finite, zero-based
expression and literal AST row reads with the production missing defaults.
It does not extract the whole AST arena/parser, source type checker, symbolic
solver or backend. `call_places` receives the actual frame, argument AST rows,
saved `old` value descriptors, and already-computed write-mode flags; their
source derivation in `apply_function` and lexical/type/ownership checker is
not assumed proved. Missing write flags default to true. Computed rootless
shared inputs can skip the loan list. Root extraction, local lookup, field
and fixed index recognition, resolved ordinal selection, path append, version
check, pairwise separation and row push are actual source definitions.

The independent complete-state controls use three initial roots (nested
named products, separate named root and ordinal array), source-level
field/index expressions built as finite AST rows, explicit argument
snapshots, and an optional actual intervening product write. They observe
the final decision, fuel and decline, exact ordinal path pool, each old/current
descriptor, local frame, and all kid/label/pending pool state. They exercise
3–5 arguments, late conflicts with first and middle rows, shared/overlap
distinctions, computed shared skip, missing write flags, exact fuel boundaries,
malformed path/roots, named-versus-ordinal path refusal, and stale first
snapshot versus later write to unrelated or not-yet-saved argument. The
malformed and raw-mode controls are not claims of well-typed source input.
Public typed source controls separately exercise actual supported nested
product, same-array ordinal, repeated shared and computed-shared examples.

## Actual accepted trace theorem

The proof is decomposed into five independently replayable proof modules over
the same normal emitted Full module. Each arrow is a property of the actual
known emitted continuation, rather than an alternate evaluator.

- **Pair** proves the actual eleven-block common-prefix step, and by
  arbitrary finite fuel induction the impossibility of returning true for a
  competing common prefix. `actual_separation_allowed` supplies
  `PackedAllowed` for every actual accepted separate_loans test.
- **Inner** proves exact comparison step and exit, including actual spend
  state and fuel, every indexed prior row's actual separation, and the exact
  outgoing outer continuation with the actual next row pushed. It does not
  assume the caller already provided a pairwise-valid next loan.
- **Path** proves an accepted path scan produces a `ResolvedPath` trace
  consisting of actual successful kid-index selection and actual kid reads;
  each ordinal is appended to the real pool. The trace has the exact number
  of scanned steps and exact append-only suffix. The actual exclusive
  finish guard admits a row only when the saved descriptor equals the
  resolved current descriptor; shared admission has no such equality
  requirement. The inner continuation supplies each prior's actual allowed
  result.
- **Outer** proves a full returned successful `call_places$fuel` invocation
  has an actual `CallTrace` from an empty row list and cleared path pool.
  Each argument's actual root extraction, write flag, local lookup and
  successful path trace lead to the actual newly constructed loan row,
  matched old/current exclusive version and each prior comparison.
  The computed-shared branch is a trace step with no pushed row.
  This is an actual existential row list with origin steps, not an
  unconstrained empty or separately supplied list.
- **Invariant** proves the final trace's path and row prefixes, each row's
  packed span validity, every indexed pair's `PackedAllowed`, and an
  actual admitted `RowOrigin` for every row. RowOrigin retains the actual
  step's resolved-current path and old/current saved value evidence.
  `origin_fresh` obtains the exclusive descriptor equality from that
  real origin. `trace_count_bound` derives the word-limit row count
  from the actual argument cursor. Under the explicit returned path pool
  size bound below, `actual_call_pairwise_bounded_path` derives all these
  properties from the actual successful call. Divergence is not acceptance.

The additional word-bound premise is that the actual returned loan_path
length is less than 2^64. Trace prefix and count facts derive the relevant
intermediate pool and loan-array word bounds; an extra arbitrary bound on
an invented final row array is not required. The final row spans are
natural half-open intervals; every common-prefix word read lies within
the actual old packed array and remains unchanged under append.
`PackedAllowed` is the actual row slot and common ordinal-prefix equality
condition implying both rows are shared. This is the operational counterpart
of the main modeled `Allowed`; the modeled `Fresh` condition requires the
same three-word saved/current version equality from actual exclusive origin.
A kernel composition with main `UpdateCorrespondence` is **not** included:
that model imports `UpdateExtracted` declaring the same
`Vesper.update_same_version` as normal emission here. A joint namespace
interface, typed Bool-to-ordinal path mapping, true `TyS.call`, occurrence-aware
`Resident` representation and graph permission construction, all moves and
reborrow/source-checker correspondence remain distinct obligations.
No complete source safety or item-7 closure claim follows from this proof.

## Source locks

- `packages/vesper-check-diagnostics/src/source_proof.ves`: `50c405dba5d549578633d4dd3bfd522c913bd22a`
- `packages/vesper-check-diagnostics/src/update_transfer.ves`: `76a7fd8b30266b80d4fdf332c0256f7ad0824f51`
- `packages/vesper-ast/src/lib.ves`: `f8d1eb63c58bcd933940d3159e73c6b4afa8a43a`
- `packages/vesper-ast/src/generators.ves`: `03f4c107561db525f508dc47fab6816103708c6a`
- `packages/vesper-check-diagnostics/UpdateCorrespondence.lean`: `b475246fd73cf937171b4c918ed18de2d213e622`

## Replay

Use official bootstrap-vesper-4 (source
`8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`) and
Lean 4.37.1. Take the exact [Many source](CallAdmissionManyReplay.md);
check, evaluate, JIT, build/run, each expected 42 for complete fixtures.
The normal emitter limits fixed-array expected-output loop reads beyond
48 elements; for normal emission only, remove the first `// case 0`
marker and everything after it and append the following minimal entry.
The exact production and observer definitions before that marker are unchanged.

```vesper
fn main() -> i32 {
    let rows = ChunkSeq::new[u32]();
    let modes = ChunkSeq::new[bool]();
    let changed = ChunkSeq::new[u32]();
    let result = observe_many(in rows.as_slice(), in modes.as_slice(), 0, in changed.as_slice(), 20);
    if result.len() > 0 {42} else {1}
}
```

Name the resulting file `FullEmit.ves`, normally emit to Full.lean and
compile the exact output to Full.olean. The source proof files are named
CallAdmissionPair.lean etc; compile each to the module name it supplies,
in order Pair.olean, Inner.olean, Path.olean, Outer.olean, then replay
CallAdmissionInvariant.lean. Replay CallAdmissionDirect.lean separately
against the actual emitted Full.olean. All kernel checks must pass with
axiom reports containing only standard propext, Classical.choice,
Quot.sound or no axioms. Direct case equations use explicit named finite
replay fuel; the source traces quantify over fuel.

## Source mutations

A mutation changes one exact hunk only in its named production function in
a copy of Many.ves. The complete-state expectation must detect each
non-equivalent mutation for which a distinguishing control exists. The
unmodified program returns 42; a distinguishing result exits its numbered
case. Mutation 13 changes the shorter-path break to prior.count: on this
corpus, the next span is appended last, and an out-of-span lookup may
refuse conservatively. A distinguishable returned outcome is not established
for this mutation; no kernel mutation observation is asserted for it.
For the focused kernel rows also mutate that same hunk in FullEmit.ves,
normally emit `MutationN.lean`, compile to matching .olean, and replay its
proof. A proof must establish that the actual modified observation returns
and differs from the exact original full output.

| Mutation | Function | Focused kernel case |
|---|---|---|
| 0 | `call_places` | 3 |
| 1 | `call_places` | 2 |
| 2 | `call_places` | native only |
| 3 | `call_places` | native only |
| 4 | `call_places` | 13 |
| 5 | `call_places` | native only |
| 6 | `call_places` | native only |
| 7 | `call_places` | native only |
| 8 | `call_places` | 2 |
| 9 | `call_places` | native only |
| 10 | `update_competes` | 8 |
| 11 | `update_competes` | native only |
| 12 | `update_shared_prefix` | native only |
| 13 | `separate_loans` | no distinguishing case |
| 14 | `spend` | native only |
| 15 | `spend` | native only |
| 16 | `separate_loans` | native only |
| 17 | `separate_loans` | native only |
| 18 | `separate_loans` | 0 |

### Mutation 0: call_places

Old fragment:

```vesper
for j in 0..loans.len() {
```

New fragment:

```vesper
for j in 0..(if loans.len() == 0 {0u64} else {1u64}) {
```

### Mutation 1: call_places

Old fragment:

```vesper
loans.push(next);
```

New fragment:

```vesper
let _ = next;
```

### Mutation 2: call_places

Old fragment:

```vesper
p.loan_path.clear();
```

New fragment:

```vesper
p.loan_path.push(999);
```

### Mutation 3: call_places

Old fragment:

```vesper
p.loan_path.push(index);
```

New fragment:

```vesper
p.loan_path.push(0);
```

### Mutation 4: call_places

Old fragment:

```vesper
moved.try_get(i).unwrap_or(true)
```

New fragment:

```vesper
moved.try_get(i).unwrap_or(false)
```

### Mutation 5: call_places

Old fragment:

```vesper
if root == none() && !writes
```

New fragment:

```vesper
if root == none()
```

### Mutation 6: call_places

Old fragment:

```vesper
if root == none() && !writes
```

New fragment:

```vesper
if root == none() && writes
```

### Mutation 7: call_places

Old fragment:

```vesper
if !spend(inout p) || !separate_loans
```

New fragment:

```vesper
if false || !separate_loans
```

### Mutation 8: call_places

Old fragment:

```vesper
!spend(inout p) || !separate_loans(in p.loan_path.as_slice(), prior, next)
```

New fragment:

```vesper
!spend(inout p)
```

### Mutation 9: call_places

Old fragment:

```vesper
let saved = match old.try_get(i) {
```

New fragment:

```vesper
let saved = match old.try_get(0) {
```

### Mutation 10: update_competes

Old fragment:

```vesper
left == right && (left_writes || right_writes)
```

New fragment:

```vesper
left == right && (left_writes && right_writes)
```

### Mutation 11: update_competes

Old fragment:

```vesper
left == right && (left_writes || right_writes)
```

New fragment:

```vesper
left != right && (left_writes || right_writes)
```

### Mutation 12: update_shared_prefix

Old fragment:

```vesper
overlap && left == right
```

New fragment:

```vesper
overlap && left != right
```

### Mutation 13: separate_loans

Old fragment:

```vesper
if !overlap || i == next.count
```

New fragment:

```vesper
if !overlap || i == prior.count
```

### Mutation 14: spend

Old fragment:

```vesper
p.fuel = p.fuel -% 1;
```

New fragment:

```vesper
p.fuel = p.fuel;
```

### Mutation 15: spend

Old fragment:

```vesper
p.declined = true;
```

New fragment:

```vesper
p.declined = false;
```

### Mutation 16: separate_loans

Old fragment:

```vesper
prior.first +% i
```

New fragment:

```vesper
i
```

### Mutation 17: separate_loans

Old fragment:

```vesper
next.first +% i
```

New fragment:

```vesper
i
```

### Mutation 18: separate_loans

Old fragment:

```vesper
i == next.count
```

New fragment:

```vesper
i +% 1 == next.count
```


Public source controls: [CallAdmissionPublicReplay.md](CallAdmissionPublicReplay.md).
