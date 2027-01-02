# Direct ordinary inout source-entry and known-return correspondence

The finite source projection in [CallSummaryProof.md](CallSummaryProof.md)
retains the actual ordinary `apply_function` body. For an ordinary
receiver-free call with no method owner, `DirectEntryPlan` exposes exact
indexed declaration and argument reads, matching row counts and the
nongeneric, nonfailing effect-row guard. The emitted entry loops collect
the rows in declaration order without a supplied loop trace or supplied
prefix. Each parameter costs eleven continuation units and each
argument costs five, with exact entry and boundary steps. A missing
indexed declaration or argument returns unknown with the input frame
and prover unchanged.

`InoutSourceReadPlan` exposes actual successful fuel-indexed reads of
ordinary nonerased inout arguments, their type/shape compatibility,
absence of unpacking and the concrete descriptor checks. For every
finite admitted plan, the actual preparation loop derives its own old
formal-name/value rows, moved bits and admission gate. The nonshared
recheck loop retains those rows. The absent-precondition plan retains
the explicit accepted source hook; it is not production solver
soundness. The actual `call_places` success remains an explicit premise.
The pointwise read plan and admission observation are not inferred from
diagnostic-empty source or from the presence of a returned value.

`actual_direct_inout_known_return` joins the ordinary source entry,
preparation, recheck, precondition loop and writeback inversion. Given
the actual full emitted function's known return under these premises,
it constructs the exact ordered writeback event trace, its count and
pre-tail caller frame, and the real terminal continuation producing the
observed result. Neither the event list nor the final pre-tail frame
is supplied as a premise. No claim is made that the terminal continuation
preserves the frame, arbitrary calls terminate, a real callee body
executes, arbitrary parser/type decisions are sound, or that wire
descriptors alone establish physical ownership. Receiver methods,
special types, shared/erased/out/sink routes and present-precondition
semantics are outside the joined direct ordinary inout theorem.

## Source boundary

The original source-lock table in CallSummaryProof specifies the
finite fixture projection. The following inspected source blobs have
the same selected co-named declaration spans as those locks (77 in
source_proof, 3 in update_transfer, 17 in the AST library, 1 each in
generators and check-data, 3 in terms). These comparisons do not
assert equality of adapted fixture bodies or unrelated declarations.

| Path | Inspected blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | ebcef5d697e19146b1140dcabeb9eba37220748e |
| packages/vesper-check-diagnostics/src/update_transfer.ves | 76a7fd8b30266b80d4fdf332c0256f7ad0824f51 |
| packages/vesper-ast/src/lib.ves | af43d5baf5619a4b8d7da38c68defec8810ac30f |
| packages/vesper-ast/src/generators.ves | e1093c0bec6224310412a6a6fb2acfea8cf7ff86 |
| packages/vesper-check-data/src/types.ves | 66ece8be531b7b05f630f6bf6371e39d1141a24f |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |

The selected original full `apply_function` body in the inspected
source is identical to the locked original. In the actual replay
fixture its only body changes are the two arena lookup adapters
described in CallSummaryProof. The remaining finite source metadata,
type/solver and callback adaptations are the original explicit
fixture boundaries.

## Standalone kernel replay

Use the existing normal-emission recipe and official pinned Vesper
and Lean 4.37.1 in CallSummaryProof. Check the original full
`Summary.ves` through checker/evaluator/JIT/native; the expected
result is 42. Extract FullEmit.ves and normally emit Full.lean,
then use the original symbolic and preparation modules in
[CallSummaryPrepProof.md](CallSummaryPrepProof.md) and the known-result
inverse modules in [CallSummaryInverseProof.md](CallSummaryInverseProof.md).
Copy and compile these additional files to the corresponding scratch
basenames under trust zero:

1. CallSummaryPrecheckForward.lean → PrecheckForward.lean
2. CallSummaryAllInoutPlan.lean → AllInoutPlan.lean
3. CallSummaryAllInoutBoundary.lean → AllInoutBoundary.lean
4. CallSummaryAllInoutEntry.lean → AllInoutEntry.lean

The four files contain 27 named axiom audits, which require only the
standard Lean axioms or none. The existing direct control 0 gives an
independently specified complete observation vector for disjoint sibling
exclusive arguments.

## Source mutation controls

In separate scratch module directories, change exactly one actual
entry-loop expression in both Summary.ves and FullEmit.ves.

For the declaration-index mutation, replace:

```vesper
a.params.try_get(widen_u64(list_at(in a, f.params, i)))
```

with:

```vesper
a.params.try_get(widen_u64(list_at(in a, f.params, 0)))
```

For the argument-index mutation, replace:

```vesper
a.args.try_get(widen_u64(list_at(in a, e.c, i)))
```

with:

```vesper
a.args.try_get(widen_u64(list_at(in a, e.c, 0)))
```

Each modified full source must build and reject the independent
complete-state control 0 (native exit 100). Normally emit each modified
FullEmit.ves to its own Full.lean, kernel-check it in isolation, and
replay the corresponding control
CallSummaryEntryParamMutationControl.lean or
CallSummaryEntryArgMutationControl.lean against the modified Full.
Each proves inequality to the original independent complete-state
oracle, not merely the refusal of an artificial proof premise.
The original direct control checks equality to that same oracle.
