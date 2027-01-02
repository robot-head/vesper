# Direct ordinary cell-free unit source return

This proof extends [CallSummaryAllInoutPlanProof.md](CallSummaryAllInoutPlanProof.md)
through the original emitted shared-cell inspection and return tail.
It applies to the ordinary receiver-free admitted inout route.
For each actually reached argument subplace, the pointwise
`ScalarTailReads` witnesses an actual successful indexed argument,
root, holder, projection and false `has_cell` result at the precise
remaining emitted helper fuel. The original cell-free branch consumes
fourteen continuation units per argument and does not change the
caller frame or prover. For a unit or erased result the actual
terminal branch returns unit, with the same frame and prover.

`actual_direct_inout_scalar_unit_return` obtains the source's
actual ordered events, terminal frame and residual fuel from the
full emitted function's known return, with the ordinary entry,
pointwise initial reads, actual admission and precondition premises.
If the pointwise cell-free tail completion condition holds for
those derived terminal witnesses, the returned caller frame is the
fold of the actual writeback events starting with its original frame,
the returned prover is the terminal prover and the returned value
is unit. Neither the event list, the final frame, nor a tail
frame-equality certificate is supplied. The finite tail fuel bound and
successful helper observations remain explicit; this is not arbitrary
source/solver/physical ownership correspondence or a proof for a
cell-containing projection, general nonunit results or receiver-method
admission.

## Replay

Use the same normal emitted Full and the exact proof-module replay
in CallSummaryAllInoutPlanProof.md. Copy CallSummaryAllInoutScalarTail.lean
to AllInoutScalarTail.lean and kernel-check under trust zero.
Seven named axiom audits require only standard Lean axioms or none.

For the independent source negative, insert the following check
immediately before the real tail's `if has_cell(in p, reached, 0)`
branch in both Summary.ves and FullEmit.ves:

```vesper
if !has_cell(in p, reached, 0) { return unknown(); }
```

The actual modified full fixture must build and reject the same
independent complete-state control 0 with native exit 100.
Normally emit and kernel-check the modified Full in its own scratch
directory, then replay CallSummaryScalarTailMutationControl.lean
against that artifact. It proves inequality to the independent
original complete-state oracle; the original Direct control proves
equality to that same oracle.
