# Actual source call admission in a fixed product pool

This extends the actual admission trace and main-model correspondence in
[CallAdmissionProof.md](CallAdmissionProof.md) and
[CallAdmissionJointBridge.md](CallAdmissionJointBridge.md). No production
source, extraction definition body, or model is changed.

The old CallTraceStep relation alone constrains its actual appended row
and loan path but does not require every abstract intermediate Prover
witness to share the same product pools. The stronger CallPoolTrace
requires SamePools for each step and constructs its witnesses directly
from the actual emitted accepted comparison, path, finish and outer
continuations. It is not an inference from an arbitrary old trace.

The actual comparison step can only replace fuel and decline fields
through spentState, and the actual ResolvedPath pushes ordinal words only.
The accepted finish and outer theorems retain the same chosen successor
state. The full actual CallPoolTrace proof preserves all four arrays:
kids, labels, pending_kids and pending_labels. The initial loan path
clear does not affect these arrays. The final accepted trace carries
both the same fixed-pool invariant and the actual pairwise packed-row
checks. This result is for actual accepted returned call_places, not
arbitrary rejected/partial calls or the subsequent caller-summary
writeback.

Each final PoolDecodeEvidence preserves the exact previous row-origin
witness, source slot, arg expression, actual lexical lookup, resolved
path, saved/current descriptor, and additionally SamePools for that same
source state and its resolved path state. The actual ordinal path can
then be read with the actual kid function in the unchanged final pool
or original input pool. `source_call_model_pool_admission`
derives the existing main Stored/Fresh/Allowed/checked/checkSlices
admission over exactly these stronger decoded occurrences. The
`pool_decoded_entry_path` theorem exposes the actual caller binding at
the row's actual slot and its actual OrdinalPath in the original source
pool. This is a fixed source **descriptor** relation; it does not claim
physical graph occurrence/address, shape/type alignment, arbitrary
source initialization, reborrow graph ownership, BorsOK, or callee-body
execution.

## Replay

Follow the exact source locks and normal Full emission instructions from
CallAdmissionProof.md. Copy CallAdmissionPools.lean to scratch as
Pools.lean, and compile it under the unmodified raw Vesper namespace
after Full, Pair, Inner, Path, Outer and Invariant. The stronger actual
source origin and comparison induction is independent of the model.

Follow the complete reversible namespace-only joint import procedure in
CallAdmissionJointBridge.md, adding the same exact two complete-line
namespace changes to Pools.lean. Confirm the reverse transformation
matches all original bytes. Compile the resulting relocated Pools.lean
alongside the existing exact relocated modules, retaining the unmodified
main model dependencies and exact actual UpdateExtracted emission.
Copy CallAdmissionJointPools.lean to scratch as JointPools.lean and
kernel-check it after Pools and JointTyped. Expected axiom reports
contain only standard propext, Classical.choice, Quot.sound or no axioms.

## Product-pool mutation controls

In separate copies of the exact Many.ves input from
CallAdmissionManyReplay.md, insert one of the following statements
immediately after `p.loan_path.clear();` **inside call_places**. Keep all
other definitions and complete expected state controls unchanged.

### 0: kids

```vesper
p.kids.push(unknown());
```

### 1: labels

```vesper
let _ = p.labels.try_set(8, 999);
```

### 2: pending_kids

```vesper
p.pending_kids.push(unknown());
```

### 3: pending_labels

```vesper
let _ = p.pending_labels.try_set(0, 999);
```


For the native fixtures, expected original result remains 42; a modified
source that changes this pool must fail the numbered complete-state
control even if the admission itself returns true. The label mutations
target an already present unrelated label slot and the pending prefix
label. The existing observer records labels paired with child entries,
not independent unpaired label-array lengths, so append-only extra label
entries are outside that observer's distinguishing scope.

For the focused kernel witnesses, insert the identical statement into
separate copies of FullEmit.ves, normally emit PoolMutationN.lean,
compile to the matching .olean and replay
CallAdmissionPoolMutationNProof.lean. Each proof must establish that
the actual modified four-row observation still returns an accepted flag
but differs from its original complete expected state. This explicitly
distinguishes a legitimate selected path and accepted call from an
unlawful write to otherwise untouched product-pool data.
