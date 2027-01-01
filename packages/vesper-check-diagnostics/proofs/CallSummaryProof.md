# Actual modular source call summary and ordered caller writeback

This item-7 source proof concerns the production `apply_function` routine in
`source_proof.ves`. It neither changes the checker nor proves an actual
callee body executes. The routine summarizes calls from their signatures:
it collects and, where required, rechecks old argument descriptors,
runs admission if an inout parameter is present, checks preconditions on
the same old snapshot, and updates selected caller roots in argument
order using fresh postcondition values. A failed later postcondition
returns unknown after earlier successful writebacks; no transaction or
rollback is promised.

## Source locks and projection

Use the exact following Git blobs as source:

| Path | Blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |
| packages/vesper-check-diagnostics/src/update_transfer.ves | 76a7fd8b30266b80d4fdf332c0256f7ad0824f51 |
| packages/vesper-ast/src/lib.ves | f8d1eb63c58bcd933940d3159e73c6b4afa8a43a |
| packages/vesper-ast/src/generators.ves | 03f4c107561db525f508dc47fab6816103708c6a |
| packages/vesper-check-data/src/types.ves | b3222345e83dff5ccdb1f3143fa49781048576cd |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |

The exact production apply_function body is retained, with only its two
arena access expressions adapted to finite zero-based row arrays: parameter
and argument `get(idx_from_raw(...))` become `try_get(widen_u64(...))`.
The list, expression and literal AST reads retain their finite row and
missing defaults. The reduced Prover retains the actual loan path,
kid/label/pending pools, fuel, decline, dirty, post slot and unpacking
fields; extra fixture-only logs observe the supplied pre/post calls.
Production source lookup, root/step recognition, read/project, pool
construction/rebuild, call admission, prefix comparison, spend, concrete
descriptor test, post-slot scan and has-cell/contend recursion are retained.
The cell constructor has its inout projection widened to the reduced
Prover. Its body is unchanged; cell contents are outside the control
corpus and not claimed proved.

The standalone fixture **adapts** symbolic evaluation, the resolved type
shape/refinement/pre/post information, fresh typed values, condition checks
and assumptions, field-invariant verdict and effect-row/self classification.
The supplied type and evaluation tables provide these results and record
the actual old snapshot at each pre/post call. Option guards and scalar-body
classification are fixed fixture boundaries, not proofs of actual type
recognition or solver behavior. A supplied evaluation may perform a real
recursive update of a caller place before returning its value. The extra
summary_writeback helper is a verbatim-loop projection included in the
normal input but not used by the proof: the symbolic theorems concern
the actual emitted **apply_function** blocks.

## Actual source correspondence

The main theorem, `writeback_actual_inout_iteration`, starts at the actual
writeback loop block with an in-range iteration, supplied declaration and
argument read, nonerased inout mode, and actual successful finite root
extraction and local lookup. The source supplies the actual same
`c.old` snapshot to the postcondition hook. Under the returned descriptor,
field and postcondition checks, successful actual recursive update,
existing holder read, and post-slot result, the actual loop continuation
is exactly the next iteration, with the selected caller slot replaced by
the recursively rebuilt root, its lexical name preserved and dirty set
if a postcondition is owed. The other frame indices and complete name map
are unchanged. The theorem names exact generated finite fuel offsets;
it neither assumes a prebuilt output frame nor claims totality for
arbitrary fuel or every source mode.

The auxiliary theorems prove the actual root-resolution, field summary,
good/malformed post guard, actual old-snapshot postcondition call,
post refusal, field invariant and holder publication boundaries. Missing
holder and returned unknown update refuse without publishing the current
slot. The unknown update retains its actual returned Prover state. Earlier
writes are not unwound by this local refusal. Complete arbitrary lexical lookup preservation, source checker derivation
of the input declaration and old facts, and physical graph representation/
custody remain separate. The admitted finite forward caller-loop proof below
establishes full ordered publication for each supplied source trace, not an
inverse classification of every arbitrary return.

## Actual admitted finite writeback trace

The proof separates the actual source loop's exit, erased and read-only
skips, missing parameter/argument returns, holder lookup/recursive update,
and early resolution/guard branches. `actual_holder_decision` covers
actual holder missing, returned unknown update, actual fuel divergence of
update/post_slot, and publication. Refused source state is not rolled back.
The two writable modes (inout and out) follow the precise original
mode branches. `PostPass` is an explicit disjunction of the actual
present-predicate success using `c.old`, or actual absent predicate
(not malformed); it does not posit a fresh current-value snapshot.
`actual_publish_iteration` combines actual source row, root, slot, fresh
summary, field/post/invariant results, actual recursive update and owed-post
result, producing the exact next loop and frame publication. The
`actual_post_refusal_iteration` uses the actual failed postcondition
on the same old snapshot and returns the current frame, retaining the
returned summary state.

`PublicationFacts` and `PostRefusalFacts` supply only the exact per-hook
and metadata computation facts, not an arbitrary final frame or whole-loop
result. `SourceNext` and `SourceTrace` replay any finite admitted sequence
of these source publications, skips, and the represented terminal outcomes
(tail, missing parameter, missing argument, later failed postcondition).
The proof names exact residual fuel: skips spend nine or eleven blocks,
publication spends thirty-four, loop exit one. Actual recursive subcalls
must return at their specified fuel. This is a forward replay over admitted
traces, not a reserve/totality theorem or a proof that every arbitrary
actual returned trace is represented. Other local refusal/divergence
branches are covered by individual cutpoint statements only.

The trace induction proves strictly increasing source event indices,
exact event count, a true tail reaches the bound with all preceding events
if the starting index is in range, unchanged names/reach and every untouched
frame slot. `source_trace_frame` reconstructs the exact terminal frame by
folding the ordered actual events. In particular
`source_trace_refusal_preserves_prefix` establishes the actual unknown
return contains precisely the accumulated prior frame publications, not an
atomic/rollback semantics. The tail records the frame **before** the actual
shared-cell/result tail; no frame preservation claim after the tail,
callee body execution, full source typing or physical custody follows.

## Replay

Copy the exact code block in [CallSummaryReplay.md](CallSummaryReplay.md)
to Summary.ves. With the pinned Vesper executable, check, run, jit and
build/execute; the expected value and native exit code are 42. The
complete-state observations include result descriptor, fuel, decline,
dirty, fresh count, exact path pool, the entire caller frame, all old
pre/post snapshots, ordered check markers and complete kid/label and
pending pools.

For normal extraction, retain the source up to (not including) the
first case comment `// disjoint sibling exclusive`; append exactly:

```vesper
fn main() -> i32 { let rows = ChunkSeq::new[u64](); let result_words = observe_apply(in rows.as_slice(),0); if result_words.len()>0 {42} else {1} }
```

Save as FullEmit.ves and use the normal Vesper emit operation
`emit --emit lean` to write Full.lean. Kernel-check Full.lean and generate
Full.olean with the pinned Lean v4.37.1. Replay CallSummaryDirect.lean and
CallSummarySymbolic.lean against that module; all axiom reports must
contain only standard propext, Classical.choice, Quot.sound or no axioms.
The full direct equations use named finite replay fuel; the symbolic
proof is over arbitrary residual fuel with exact block offsets. Copy
CallSummarySymbolic.lean to Symbolic.lean, and the added
CallSummaryStep.lean, CallSummaryHolder.lean, CallSummaryHooks.lean,
CallSummaryAdmitted.lean, CallSummaryForward.lean to Step.lean, Holder.lean,
Hooks.lean, Admitted.lean, Forward.lean respectively; compile in that order
against the same exact Full.olean, and audit every statement. No pending
proof imports are needed.

The 34 independent expected observations cover:

- 0: disjoint sibling exclusive
- 1: distinct roots exclusive
- 2: duplicate late same leaf
- 3: ancestor and descendant
- 4: mutable shared disjoint
- 5: mutable shared overlap
- 6: shared only twice
- 7: later argument changes earlier exclusive
- 8: later argument changes disjoint sibling
- 9: sink ordinary in marker
- 10: out only
- 11: out mixed exclusive
- 12: pre refusal
- 13: later pre refusal
- 14: post first refusal
- 15: post second partial publication
- 16: fresh second refusal
- 17: fields second refusal
- 18: malformed second post
- 19: field invariant refusal
- 20: ghost not written
- 21: shadow latest slot
- 22: invalid root
- 23: bad effect
- 24: generic decline
- 25: unpacking decline
- 26: refined inout decline
- 27: wrong pass decline
- 28: unsupported pass decline
- 29: unsupported type decline
- 30: malformed pre decline
- 31: disjoint cross product paths
- 32: whole-root mutable
- 33: zero arguments

## Source mutations

Make a separate copy of Summary.ves for each mutation below. Replace the
first exact fragment only **within apply_function**, leaving the other
source definitions, adapters and expected states unchanged. All native
checks expect 42 for the original and a numbered case exit for a
distinguishable mutant. For each focused kernel mutation, apply it to
FullEmit.ves, normally emit MutationN.lean, compile its matching .olean,
and replay CallSummaryMutationNProof.lean. The proof must establish the
modified source observation returns and differs from the original exact
expected state. The other mutations are native only.

| Mutation | Description | Focused kernel control |
|---|---|---|
| 0 | skip actual admission | 0 |
| 1 | incorrect all modes shared | 2 |
| 2 | stale mutable snapshot read changed target | native only |
| 3 | drop old actual snapshots | native only |
| 4 | force admission shared only | native only |
| 5 | pre failed no return | native only |
| 6 | post assume failure ignored | 15 |
| 7 | field invariants ignored | native only |
| 8 | wrong root holder | native only |
| 9 | skip recursive root update | 0 |
| 10 | whole root replaced at root only | native only |
| 11 | wrong frame store slot | native only |
| 12 | stored name replaced by callee name | native only |
| 13 | dirty obligation lost | 0 |
| 14 | dirty regardless slot | native only |
| 15 | post malformed ignored | 18 |
| 16 | fresh refusal predicate fields ignored | native only |
| 17 | skip second parameter write | 0 |
| 18 | skip output write | 10 |
| 19 | skip erased guard | native only |
| 20 | write shared parameters too | native only |
| 21 | out not marked moved | 11 |
| 22 | out snapshot fictitious current | native only |
| 23 | sink mode permission removed | native only |
| 24 | unpacking check disabled | native only |
| 25 | wrong effect predicate | native only |
| 26 | generic guard omitted | native only |
| 27 | refined mutable guard ignored | native only |

### Mutation 0: skip actual admission

Old:

```vesper
if writes
        && !call_places(
```

New:

```vesper
if false
        && !call_places(
```

### Mutation 1: incorrect all modes shared

Old:

```vesper
let _ = moved.try_set(i, pm.pass == TyPass::Inout);
```

New:

```vesper
let _ = moved.try_set(i, false);
```

### Mutation 2: stale mutable snapshot read changed target

Old:

```vesper
value = read_place(in a, in p, in fr, arg.expr);
```

New:

```vesper
value = unknown();
```

### Mutation 3: drop old actual snapshots

Old:

```vesper
old.push(Local { name: pm.name, val: value });
```

New:

```vesper
old.push(Local { name: pm.name, val: unknown() });
```

### Mutation 4: force admission shared only

Old:

```vesper
if writes
        && !call_places(
```

New:

```vesper
if true
        && !call_places(
```

### Mutation 5: pre failed no return

Old:

```vesper
if !check(in a, inout p, fr.reach, in pre, value, in old, e.start, e.end) {
```

New:

```vesper
if false && !check(in a, inout p, fr.reach, in pre, value, in old, e.start, e.end) {
```

### Mutation 6: post assume failure ignored

Old:

```vesper
&& !assume_pred(in a, inout p, fr.reach, in post, renewed, in old)
```

New:

```vesper
&& false && !assume_pred(in a, inout p, fr.reach, in post, renewed, in old)
```

### Mutation 7: field invariants ignored

Old:

```vesper
if !keeps_field_invariant(in a, inout p, fr.reach, in steps.as_slice(), renewed, e) {
```

New:

```vesper
if false && !keeps_field_invariant(in a, inout p, fr.reach, in steps.as_slice(), renewed, e) {
```

### Mutation 8: wrong root holder

Old:

```vesper
let holder = match fr.locals.try_get(index) {
```

New:

```vesper
let holder = match fr.locals.try_get(0) {
```

### Mutation 9: skip recursive root update

Old:

```vesper
let whole = update(inout p, holder.val, in steps, 0, renewed);
```

New:

```vesper
let whole = renewed;
```

### Mutation 10: whole root replaced at root only

Old:

```vesper
let whole = update(inout p, holder.val, in steps, 0, renewed);
```

New:

```vesper
let whole = update(inout p, holder.val, in steps, steps.len(), renewed);
```

### Mutation 11: wrong frame store slot

Old:

```vesper
if whole.kind == V_UNKNOWN || !fr.locals.try_set(index, stored) {
```

New:

```vesper
if whole.kind == V_UNKNOWN || !fr.locals.try_set(0, stored) {
```

### Mutation 12: stored name replaced by callee name

Old:

```vesper
let stored = Local { name: holder.name, val: whole };
```

New:

```vesper
let stored = Local { name: pm.name, val: whole };
```

### Mutation 13: dirty obligation lost

Old:

```vesper
if post_slot(in p, index) {
            p.dirty = true;
```

New:

```vesper
if post_slot(in p, index) {
            p.dirty = false;
```

### Mutation 14: dirty regardless slot

Old:

```vesper
if post_slot(in p, index) {
            p.dirty = true;
```

New:

```vesper
if true {
            p.dirty = true;
```

### Mutation 15: post malformed ignored

Old:

```vesper
if post.state == PRED_BAD {
```

New:

```vesper
if false && post.state == PRED_BAD {
```

### Mutation 16: fresh refusal predicate fields ignored

Old:

```vesper
|| !assume_fields(in a, inout p, fr.reach, renewed, before(in a, pm.ty), 0)
```

New:

```vesper
|| false && !assume_fields(in a, inout p, fr.reach, renewed, before(in a, pm.ty), 0)
```

### Mutation 17: skip second parameter write

Old:

```vesper
erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out)
```

New:

```vesper
i != 0 || erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out)
```

### Mutation 18: skip output write

Old:

```vesper
erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out)
```

New:

```vesper
erased(in a, pm.ty) || pm.pass != TyPass::Inout
```

### Mutation 19: skip erased guard

Old:

```vesper
erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out)
```

New:

```vesper
(pm.pass != TyPass::Inout && pm.pass != TyPass::Out)
```

### Mutation 20: write shared parameters too

Old:

```vesper
erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out)
```

New:

```vesper
erased(in a, pm.ty)
```

### Mutation 21: out not marked moved

Old:

```vesper
let _ = moved.try_set(i, true);
```

New:

```vesper
let _ = moved.try_set(i, false);
```

### Mutation 22: out snapshot fictitious current

Old:

```vesper
old.push(Local { name: pm.name, val: unknown() });
```

New:

```vesper
old.push(Local { name: pm.name, val: read_place(in a, in p, in fr, arg.expr) });
```

### Mutation 23: sink mode permission removed

Old:

```vesper
&& !(pm.pass == TyPass::Sink && arg.pass == TyPass::In)
```

New:

```vesper
&& true
```

### Mutation 24: unpacking check disabled

Old:

```vesper
if reaches_unpacking(in a, in p, arg.expr) {
```

New:

```vesper
if false && reaches_unpacking(in a, in p, arg.expr) {
```

### Mutation 25: wrong effect predicate

Old:

```vesper
!followed_row(in a, f, false)
```

New:

```vesper
false
```

### Mutation 26: generic guard omitted

Old:

```vesper
list_len(in a, f.generics) != 0 ||
```

New:

```vesper
false ||
```

### Mutation 27: refined mutable guard ignored

Old:

```vesper
|| (pm.pass == TyPass::Inout && refined_update(in a, pm.ty))
```

New:

```vesper
|| false
```


The actual public-source cases in
[CallSummaryPublicReplay.md](CallSummaryPublicReplay.md) separately test
reborrow, old value dependencies, copy and linear sink and out parameters.
These are public checker/runtime controls, not proof of the compiler's
modular symbolic summary for actual callee bodies.
