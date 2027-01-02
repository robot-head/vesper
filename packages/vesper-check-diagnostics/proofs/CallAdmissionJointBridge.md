# Actual source call rows to the main update and borrowed-call model

This item-7 bridge extends [CallAdmissionProof.md](CallAdmissionProof.md). It
does not change production checking, lowering, the graph representation, or
the manuscript completion gate.

## Statement and assumptions

`source_call_model_admission` starts from the actual returned successful
`call_places$fuel` invocation, with its source-contract frame, argument AST
rows, saved old descriptors and precomputed write flags, and a final
loan-path pool length below 2^64. It constructs an actual admitted row
list and an occurrence-indexed decoded list. Each decoded entry retains
its actual argument index, old descriptor, resolved current descriptor,
root/local lookup, resolved ordinal path and actual packed row origin.
The decoded words occupy the exact Stored span in the final actual pool.
For exclusive loans, the actual old/current equality guard proves model
Fresh. Shared saved values are not overwritten or assumed fresh. The
actual pairwise PackedAllowed relation proves main Allowed using actual
pool reads at common-prefix positions. This derives main `checked` and
`checkSlices` for the admitted list, with no pre-supplied permitted row list.

Rows are indexed by occurrence, not deduplicated by path or value. The
model `Actual` address and result callbacks are universally supplied
parameters; admission is independent of these. `decoded_certificate_iff`
states that the main graph certificate succeeds exactly when the supplied
actual graph `verifyLoan` predicates succeed on each row. It constructs no
graph address, initial representation, Resident proof, or result geometry.

For binary ordinal paths only (each word is 0 or 1), `binary_path_words`
proves exact round trip to the model Bool path. `packed_binary_compat` and
`decoded_allCompat` establish actual admitted pairs imply model compatibility
when the supplied declared borrow mode matches the actual raw write bit.
The source slot is preserved as the model owned root. Given the existing
model's function lookup, empty sink list, matching borrowed signature and
BorsOK, `decoded_borrow_tys` then derives the main TyS.call rule, with
unchanged typing context. This does not establish those signature/BorsOK
premises from the full source checker, source initialization, reborrow
custody, physical aliases, sink evaluation or backend execution.
`fieldOf_mutable_loan` constructs the main FieldArgument loan equal to the
actual decoded mutable loan only when binary ordinals and mode agreement
hold; it uses the genuine saved/current equality rather than assuming the
model's duplicated version is fresh by construction. N-ary source ordinals
are not silently interpreted as binary paths.

## Exact joint kernel replay

Use the source locks and actual normal emission input from
[CallAdmissionProof.md](CallAdmissionProof.md), with the repository's official
Vesper bootstrap and Lean v4.37.1. Generate the original normal Full Lean
module and preserve that raw file. The normal emitter currently puts both
this source and the main update-transfer extraction in namespace Vesper.
Joint imports must not overwrite names or change semantics.

Make an isolated scratch copy of the normal Full module. Replace exactly
its sole complete line `namespace «Vesper»` with
`namespace «VesperActualAdmission»`, and its sole complete line
`end «Vesper»` with `end «VesperActualAdmission»`. Confirm there are no
other `«Vesper»` occurrences or explicit `Vesper.` qualifiers in the raw
file. Reverse those two complete-line changes in a scratch copy; its
bytes must compare equal to the preserved raw original. This is **not**
a source or emitted definition rewrite. Keep all other text, including
the existing VesperDiverge declarations, unchanged.

Follow the same reversible two-complete-line namespace relocation for the
original Pair, Inner, Path, Outer, Invariant and Direct proof files,
changing only `namespace Vesper` and `end Vesper` to the
VesperActualAdmission spelling (no additional qualified names are present).
Keep the original imports and module basenames from the original replay
procedure (Full, Pair, Inner, Path, Outer, Invariant, Direct); reverse each
relocation and compare exact original bytes. Check Full followed by Pair,
Inner, Path, Outer, Invariant and Direct with Lean, generating matching
.olean files under the scratch module search path. Independently replay
the original unrelocated proof in its original namespace as documented.

The following main sources stay in their original namespace and use their
exact source bytes:

| Path | Git blob |
|---|---|
| `lean/StrongUpdate.lean` | `23b37fd57170f7d2ff1ee5b9051d89986ee7b456` |
| `lean/MetatheoryPlaces.lean` | `3aeca58034d2f29c7e86c72228349c92200400f8` |
| `lean/EffectPlaces.lean` | `0b4f943e88bccc5696e6fd54c5a8a3212fe3aa0d` |
| `lean/RefinementPlaces.lean` | `db749ea0731b21ce5782746eba83a3025b413fad` |
| `lean/TypedPlaceRefinements.lean` | `0c7d03f53c97b58b3e18584e5ab9f5e9fa4ef698` |
| `packages/vesper-check-diagnostics/UpdateCorrespondence.lean` | `b475246fd73cf937171b4c918ed18de2d213e622` |
| `packages/vesper-check-diagnostics/src/update_transfer.ves` | `76a7fd8b30266b80d4fdf332c0256f7ad0824f51` |

Normally emit `update_transfer.ves` directly to `UpdateExtracted.lean`
with the same Vesper `emit --emit lean` operation as Full. Compile in
dependency order StrongUpdate, MetatheoryPlaces, EffectPlaces,
RefinementPlaces, TypedPlaceRefinements, UpdateExtracted,
UpdateCorrespondence. The actual main UpdateExtracted file stays untouched.

Copy the new proof files to scratch as follows:

| Repository file | Scratch module |
|---|---|
| CallAdmissionJointOrigin.lean | JointOrigin.lean |
| CallAdmissionJointModel.lean | JointModel.lean |
| CallAdmissionJointTyped.lean | JointTyped.lean |
| CallAdmissionJointConcrete.lean | JointConcrete.lean |

Compile these modules in order with the scratch module search path, matching
.olean basenames. Expected axiom reports contain only standard propext,
Classical.choice, Quot.sound or no axioms. The original Direct module
contains the actual multi-argument source acceptance/refusal complete-state
controls. The new Concrete module deliberately checks the model-interface
distinction: a different root preserves compatibility, collapsing roots
causes conflict, changing the mutable saved/current version causes refusal,
a nonbinary ordinal cannot round-trip, and a false packed offset cannot
satisfy Stored. They are model controls, not modified production source
tests. The unchanged Vesper and source mutation replay procedures from
CallAdmissionProof.md continue to apply.

The typed theorem is deliberately conditional, not a proof of arbitrary
source-to-graph or source-to-backend behavior.
