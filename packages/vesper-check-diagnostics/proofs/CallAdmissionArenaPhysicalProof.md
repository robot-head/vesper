# Actual call admission, unchanged arenas, and occurrence-addressed publication

This proof extends [CallAdmissionJointBridge.md](CallAdmissionJointBridge.md)
with actual source arena preservation and the occurrence-aware ownership
model. The actual emitted successful comparison/finish/outer continuation
constructs an `ArenaTrace`, which retains the original accepted trace and
proves that every intermediate admitted row originates from the same
entry kid, label and pending arenas. The final arena is equal to the
entry arena; the actual loan-path pool and spend state may change.
`ArenaDecodeEvidence` retains the exact source argument, local binding,
resolved ordinal path and saved/current descriptor evidence in that
stable arena, including the actual exclusive version guard.

The initial ordinary binary descriptor tree relates scalar descriptors
to a supplied semantic scalar interpretation and products to the actual
two source kid reads. This is not a numeric interpretation of arbitrary
wire identifiers. Under that initial tree relation, actual successful
source path resolution derives binary ordinals and the corresponding
model subvalue, including the saved descriptor for an exclusive loan.
The original source-to-model root association is explicit in
`InitialPhysicalDescriptors`: source slot IDs must already name the
appropriate physical owner root in the finite `RootTable`. Projected
reborrow prefixes, moved/partial descriptor-tree reconstruction and
arbitrary n-ary products remain outside this direct ordinary tree
bridge. The model partial store is occurrence-addressed, not an
extensional Val-to-Node map. Equal-valued products at distinct slots or
paths retain distinct physical addresses.

`actual_call_occurrence_certificate` constructs the complete actual
graph permission certificate and snapshot from source admission,
the initial descriptor/owner-root relation and the occurrence model.
No supplied per-argument address, binary ordinal or graph certificate
is needed. The actual source loan rows and versions are preserved.
`actual_call_occurrence_publication` applies the existing graph
publication theorem to these rows. Dependent result functions and
initial/target graph validity conditions are explicit model inputs;
the proof does not establish actual callee execution, arbitrary source
solver semantics, whole compiler safety, or criterion completion.

## Replay

Use the exact source, pinned Vesper bootstrap, normal emission and
reversible namespace relocation procedure in CallAdmissionJointBridge.
The original source projection retains the selected actual call_places,
kid, kid_index, spend, lookup, place_root, place_step and separate_loans
bodies. The inspected source_proof blob is
ebcef5d697e19146b1140dcabeb9eba37220748e; the original update_transfer
and UpdateCorrespondence locks in the joint proof remain the same.
The occurrence model source is
`packages/vesper-check-diagnostics/OccurrenceRepresentation.lean`
(blob 8a13a35dab6bcc3b357dee4ccee99176e4c0a9f5), compiled in its
original namespace. The original source projection's finite AST adapters
remain in force.

After the existing joint modules and OccurrenceRepresentation,
copy the four files below to their scratch basenames and compile with
Lean 4.37.1 trust zero:

1. CallAdmissionArenaStable.lean → ArenaAdmission.lean
2. CallAdmissionArenaOrigin.lean → ArenaOrigin.lean
3. CallAdmissionArenaDescriptor.lean → ArenaDescriptor.lean
4. CallAdmissionArenaPhysical.lean → ArenaPhysical.lean

The four modules contain 27 named audits; only the standard Lean axioms
or none are permitted. The independent original Many fixture must
check and return 42 through evaluator, JIT and native execution.

## Genuine source mutation

In copies of both Many.ves and FullEmit.ves, insert the following two
lines immediately after the actual call_places loan-path clear, before
its argument loop:

```vesper
p.kids.push(unknown());
p.labels.push(none());
```

This appends an unreferenced pair of arena entries without rewriting any
existing descriptor or path. The modified actual full fixture must
build and reject independent case 0 (native exit 100); successful
admission alone does not detect the arena mutation. Normally emit the
mutated Full in an isolated directory in its original namespace and
kernel-check CallAdmissionArenaMutationControl.lean against it. Both
the changed complete-state observation and still-accepted decision
must hold, distinguishing unchanged arena evidence from mere
acceptance. The original Direct control independently establishes
the original exact observation.
