# Actual known-result source writeback inversion

This item-7 extension to [CallSummaryProof.md](CallSummaryProof.md)
uses the same original normal-emitted `apply_function` source
projection and exact original writeback-loop state. The earlier
admitted `SourceTrace` theorem proves forward replay. This extension
proves the inverse for an actual finite successful known-result
writeback: the emitted source itself supplies every next event and
the true tail invocation. It does not claim arbitrary source termination,
semantic correctness of a supplied checker/solver adapter, an inverse
classification of every unknown/refusal result, or complete
callee/source-to-runtime correspondence.

The original six source locks, fixture and explicit projection
boundaries are specified in the earlier proof and replay. The
actual copied `source_proof.ves` and `update_transfer.ves`
bodies remain at their original blob identities. The later
AST library and check-data type blobs have changed outside the
selected projection; the copied ExprNode, ArgNode, ParamNode,
FnNode, Lit, selected expression constants, pass constants and
param_pass interface are unchanged. This is an exact locked
source projection, not a claim that all current dependency files
or arbitrary production type metadata are equivalent.

## Actual finite inverse

The inverse proves returned unknown is incompatible with a known
result and accounts for the insufficient fuel cutpoints. The actual
holder read, recursive update, post-slot and dirty checks yield
the exact selected publication only from an actual known result.
The actual invariant and fields branches, present/absent/malformed
post cases and resolution branches are inverted at original block
fuel offsets. Explicit original input state and mode, real
source callback returns and actual emitted branch equations
remain part of the finite source projection.

`writeback_known_next` extracts the next `SourceNext` event
and exact original remainder invocation from the actual in-range
writeback-loop result, for both writable modes or the appropriate
erased/read-only skip. No supplied event list or synthetic
publication records are needed. `actual_known_writeback_trace`
inducts over decreasing actual residual fuel. Its terminal is the
actual source after-writeback invocation, not an assumed success.
`actual_known_writeback_complete` additionally derives the
exact event count and ordered terminal frame when the initial
index is at or before the bound. The terminal frame is the
source state **before** that actual continuation; this proof does
not claim the continuation preserves the frame or that a callee
body actually executed. Refusal behavior remains scoped to the
original forward proof and individual local cutpoints.

## Standalone replay

Use the exact existing `CallSummaryReplay.md` source fixture
and `CallSummaryProof.md` normal-emission recipe. Generate
Full.lean normally from FullEmit.ves, with expected fixture
SHA-256
`7717076fe5b75d21beac39f69057232a88492efd274a53b354467ff4ed4964a0`
and generated source SHA-256
`456646152aa1c1ae2e6822f06083a93d6dc79c607d8811df3056a66d67ac0f7f`.
Use the same pinned Vesper and Lean 4.37.1, in the original
unrelocated namespace and isolated scratch directory. First
kernel-check Full and the original symbolic/step/holder/hooks/admitted/
forward proof modules as in the existing replay. Then copy the
following repository files to their indicated scratch basenames and
kernel-check each using `--trust=0` and the same local module path.

1. CallSummaryInverseHolder.lean → WritebackInverseHolder.lean
2. CallSummaryInverseFieldsInvariant.lean → WritebackInverseFieldsInvariant.lean
3. CallSummaryInversePostOption.lean → WritebackInversePostOption.lean
4. CallSummaryInversePostPresent.lean → WritebackInversePostPresent.lean
5. CallSummaryInversePostAbsent.lean → WritebackInversePostAbsent.lean
6. CallSummaryInversePostMalformed.lean → WritebackInversePostMalformed.lean
7. CallSummaryInversePostSmall.lean → WritebackInversePostSmall.lean
8. CallSummaryInversePostKnown.lean → WritebackInversePostKnown.lean
9. CallSummaryInverseResolve.lean → WritebackInverseResolve.lean
10. CallSummaryInverseOuter.lean → WritebackInverseOuter.lean

The 20 additional statement audits expect only the standard Lean
axioms or none. No other queued proof import is required. The original
34 complete-state source controls and source mutations retain
their existing replay instructions; an inverse theorem is not a
new independent native test or mutant witness.
