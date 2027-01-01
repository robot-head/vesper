# Direct ordinal local frame and stack preservation

Chapter 1 item 7. This local admitted transition model builds on
[FreshInitializerOrdinalProof.md](FreshInitializerOrdinalProof.md).
It retains the direct finite field ordinals, with no virtual binary
suffix nodes and no changes to compiler behavior or the existing binary
metatheory.

## Scope and boundary

Cell carries initialized scalar leaves or vacant scalar leaves and a
direct product of its actual declared child count. CellOK relates this
tree to an ordinal type. Cells can retain a vacant product's entire
declared shape, allowing a valid later initialization at any field.
CellRead requires every selected leaf to be initialized; full subtree
read, typed path, replacement, selected read-after-write and disjoint
read preservation follow from the finite direct-ordinal tree.

FrameOK types registered local roots, not physical addresses. LocalTy
requires a registered root and actual (direct ordinal) type-path lookup.
EnterArg and ReturnArg model the finite admitted local boundary:
shared arguments read an initialized local; their returned local cell
must equal the entry cell. Inout parks the original caller subtree in
a typed vacant state, sink takes the initialized value and requires
a vacant returned parameter (its external discharge is not modeled),
and out starts at a vacant subtree. Inout/out return a fully initialized
typed value to the exact parked target. This local sink case models
ownership-taking sinks, not ordinary copy-passing source sugar.

EnterRows and ReturnRows preserve typing through ordered finite
parameter lists. A nonshared compatible earlier parameter is disjoint
from each later caller path: enter_rows_head_parked and
return_rows_head_written prove actual earlier parking and returned
local value remain observable after all later compatible rows.
The shared/shared case is separately allowed; actual physical
aliasing, overlap, unique loans, graph authority and sink consumption
require their own correspondence proofs.

Parameter frame roots are declaration ordinals. Push suspends the
caller with its ordered argument records and initial callee cells.
ReborrowOK refuses nonshared reborrow from a shared active parameter.
Pop reads the finite active parameter rows from the typed active frame,
so no independent return-row typing premise is assumed, and returns
only to the head suspended caller. A local replace is admitted only
with writable mode, a typed value and either scalar-copy type nat
or an exactly vacant destination. Move observes an initialized value
before replacing the typed subtree with vacancy. Its external
destination/consumption is not modeled. The finite machine trace
preserves FrameOK and suspended frame typing; it does not prove global
linear custody/conservation, full typing progress, arbitrary source
callee execution or physical runtime safety. Pairwise Compatible,
ReborrowOK and valid local paths are premises, not a theorem of
arbitrary compiler source admission. The model does not replace existing
binary typing rules.

## Actual source initialization interface

actual_ordinal_initial_frame combines the existing exact emitted
ordinary source OrdInitShape and actual repeated kid projection with
typed local frame selection. A separately supplied VT interpretation
of ordinary symbolic scalar leaves is required: source wire
identifiers are not actual concrete values or physical graph addresses.
The same resolved ordinal path produces the selected actual source
shape and a typed local cell. This is not a proof of the entire
source-to-machine transition, arbitrary parser/type metadata, or the
physical owner/loan bridge.

The concrete local controls use a three-field direct product with
distinct values 10, 11, 12. An outer call parks the product, an inner
mutable reborrow takes ordinal 2, changes it to 42 and returns twice;
ordinals 0 and 1 retain 10 and 11. The sink/out control starts at
ordinal 2, moves it to vacancy and restores 42, preserving a sibling.
The shared-reborrow and moved-read controls refuse. Real public Vesper
inputs in [FreshInitializerOrdinalFramePublicReplay.md](FreshInitializerOrdinalFramePublicReplay.md)
check the corresponding boundary examples; these examples do not
establish an arbitrary source/model correspondence.

## Replay

Use the exact pinned compiler and Lean versions in FreshInitializerProof.md.
Reproduce Full.lean and compile the exact prior modules through
OrdinalPlaces.lean and OrdinalBridge.lean as described in
FreshInitializerOrdinalProof.md. Copy FreshInitializerOrdinalFrame.lean
to OrdinalFrame.lean and compile it against OrdinalPlaces.olean;
copy FreshInitializerOrdinalFrameBridge.lean to OrdinalFrameBridge.lean
and compile it against those two modules and OrdinalBridge.olean.
Use Lean trust level 0. Every axiom audit must be standard
propext/Classical.choice/Quot.sound or axiom-free. Existing source
locks, emission, dependency-delta notes and prior mutation controls
are unchanged; this addition does not copy or modify any actual
production source functions.
