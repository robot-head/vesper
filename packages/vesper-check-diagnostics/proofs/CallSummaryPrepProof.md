# Actual original caller preparation and formal old names

This independent extension to the same original
[CallSummaryProof.md](CallSummaryProof.md) source projection
establishes finite admitted preparation replay and formal-name
metadata, before actual admission and precondition evaluation.

The original `apply_function` first-loop cutpoints read the
selected declared parameter/argument, test unpacking, erased
and mode guards, type compatibility and concrete descriptor,
and append the actual old value with the declared formal name.
The original finite admitted preparation trace covers ghost,
out, inout, ordinary and unmarked sink cases. It derives exact
old count, per-index moved bits (including the original false
default for unprocessed rows), and the aggregate inout-only
admission gate. This is a forward trace of actual successful
branches, not arbitrary returned-execution inversion.

The original recheck loop preserves the caller and lexical old
name array even when a supplied successful shared-cell reread
renews the descriptor. `rechecked_named_old` establishes the
actual selected old row name is its original declared formal
name, not the caller's root or slot spelling. The finite
metadata and effect adapters remain explicit. This extension
does not prove preconditions/solver soundness, real callee
execution, actual cross-frame physical owner identity, or
whole source typing/criterion closure.

Replay using the original pinned Vesper/Lean and exact
FullEmit.ves recipe in CallSummaryProof.md. Copy these
additional repository source files to their scratch basenames
and compile against the original normally emitted Full
under `--trust=0` in the following order:

1. CallSummaryPrepCuts.lean → PrepCuts.lean
2. CallSummaryPrepGuards.lean → PrepGuards.lean
3. CallSummaryPrepTypeGuard.lean → PrepTypeGuard.lean
4. CallSummaryPrepSteps.lean → PrepSteps.lean
5. CallSummaryPrepTrace.lean → PrepTrace.lean
6. CallSummaryPrepFlags.lean → PrepFlags.lean
7. CallSummaryRecheck.lean → Recheck.lean
8. CallSummaryPrepFormalNames.lean → SummaryPrepFormalNames.lean

This slice requires no queued proof imports, nor the
known-result inverse extension. Its source metadata projection
and prior exact fixture/mutation replay are those documented
for CallSummaryProof. The source proof body is unchanged.
The 56 additional statement audits expect only standard Lean
axioms or none. The original unrelocated replay includes the actual
name-preservation theorem.
