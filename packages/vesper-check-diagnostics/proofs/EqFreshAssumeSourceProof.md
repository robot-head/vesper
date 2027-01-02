# Actual source fresh allocation and reached scalar equality

This item-7 proof extends [EqSourceProof.md](EqSourceProof.md) in an
isolated second extraction of the original finite source projection.
It combines actual source fresh-allocation, checked equality and
assumption state, not an independent asserted numeric swap.
No compiler behavior, solver implementation, or manuscript gate is changed.

## Source and projection

The exact [EqFreshAssumeReplay.md](EqFreshAssumeReplay.md) fixture
retains the source bodies and explicit adapters described in the first
projection. Its additional original function bodies are `opaque`,
`fresh`, `fresh_val`, `either`, `lit_implies`,
`assume_literal`, `assume_under`, and `assume_pred`. The additional
source lock is packages/vesper-sundance/src/dpll.ves
(996728abdc85d9a4c71f23c0725ada9986a7477a). All twelve original source
locks are unchanged. The finite ordinary scalar source metadata/query
adapters and observation-only exit callback remain explicit.
In particular, the actual assumption branch updates the actual
accumulated wire, not an observation-only Boolean pretending to be a
solver verdict.

The finite fixture tests 321 controls for reached/unreached assumption
branches, actual fresh allocation failure, and wrong old-entry or new
word assignments. The independent graph interpreter evaluates actual
returned gate arrays on supplied input valuations. The source-level
fixture does not establish arbitrary SAT soundness, the whole source
checker, or general caller/callee correspondence.

## Actual finite source proofs

The first eight new proof modules establish actual term gather and
arena words, source assumption cutpoints and held assumptions, and
fresh allocation in this same Eq state universe. The 15 fresh arena
statements are integrated here because the Eq and fresh functions share
one actual generated state type; these are not an independent claim of
15 new conceptual allocation laws.

The remaining sixteen modules prove actual singleton AND rewrite
order (identity, zeros, ones, complement or refusal), checked AND
fallback, and original gate prefix preservation. Source name operand
and scalar Eq encoding are linked to actual predicate and arena
state, including the actual held conjunction. Four interleaved real
successful scalar allocations are linked by the actual old/new arena
prefix and the actual two assumption events. Actual implication
and assumption preserve the preceding held goal under an explicit
valid final graph valuation satisfying the accumulated assumption and
the reach wire.

Actual literal and reflexive source cutpoints and the checked low-word
producer are separately replayed. The final
`actual_ordered_low_source_swap` statement derives equality of the
two original gathered source word pairs in that one actual valuation.
It targets initialized ordinary unsigned widths up to 64 bits and
the admitted real checked low-word certificate path. Explicit actual
source loop, Eq operand, conjunction/certificate and guard trace
premises remain. The proof does not claim inversion of all possible
successful source execution, checked higher-limb semantics, actual
SAT/refutation soundness, arbitrary production solver results, or the
whole item-7 source-to-runtime theorem. Wide source native controls
are not a general symbolic theorem.

## Separate replay universes

Keep the original EqFull fixture and ten original proof modules
unmodified in their original replay. For this second replay, use an
isolated scratch directory. Generate EqFreshAssume.lean normally
from the exact new Vesper fixture, and compile under Lean 4.37.1
with `--trust=0`. Copy the ten original proof modules into the
scratch directory unchanged, except for the single root import in
each of EqGateMeaning.lean and EqSelector.lean: replace
`import EqFull` by `import EqFreshAssume`. Compile the original
modules in their documented order, then the 24 additional modules
in the following order. The source proof definitions are unchanged:
the two root imports select the new exact emitted state universe.
Do not load the two generated state universes into the same Lean
process or share their compiled module caches.

1. EqCommonGatherPrefix
2. EqCommonArenaWord
3. EqActualAssumeCuts
4. EqCommonAssumptionMeaning
5. EqCommonIndexedSwapGoals
6. EqFreshArenaProof
7. EqFreshArenaRead
8. EqFreshArenaSegments
9. EqActualAndRewrite
10. EqActualConjunction
11. EqActualGatePrefix
12. EqCommonEncodeFull
13. EqActualBinaryPrefix
14. EqActualScalarEq
15. EqActualFourAllocation
16. EqScalarAssumptionEvent
17. EqActualGuardedAssumption
18. EqEventReached
19. EqCommonReflexive
20. EqCommonLiteralRecord
21. EqActualCheckedProducer
22. EqActualCheckedLow
23. EqFinalLowGoal
24. EqActualOrderedLowSwap

The additional 93 statement audits (37 in the first eight, 56 in
the remaining sixteen) expect only standard Lean axioms or none.
Replaying earlier proof statements in the new extraction does not
count as additional new statements. No private Summary graph or
version-map source is required.
