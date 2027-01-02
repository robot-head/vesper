# Actual scalar admission mapped through reborrows and partial roots

This extends [CallAdmissionArenaPhysicalProof.md](CallAdmissionArenaPhysicalProof.md)
to logical source locals mapped to owned or borrowed model places
with existing projection prefixes. The finite lexical mapping is
explicit: two distinct live source slots name distinct logical model
roots, and each entry descriptor has a partial source/model tree
interpretation. A vacant symbolic descriptor carries an explicit
move-provenance predicate; an unknown descriptor alone is not
evidence of a move. Scalar semantics are supplied separately from
wire identities.

The actual source admission on the unchanged entry arenas derives
the relative ordinal paths, binary ordinals and selected model value.
The partial tree admits an uninitialized sibling. Actual successful
source scalar descriptors (known and nonproduct) select initialized
model scalar values. The converse of the existing typed frame read
theorem recovers the PCG type from the actual selected value, including
reads through an older borrow owner and reads through a partially
moved owned root. Hence BorsOK is not supplied as a premise.
The initial logical-root mapping and mutable mode authority remain
explicit inputs; projection prefixes cancel in the permission proof,
so actual source logical admission derives AllCompat. Given the
identified borrowed-only scalar callee declaration, the original model
T-CallProj rule then follows.

Resolved logical model places use the existing real resolve function:
a projected borrow maps to its original owner frame/local and the
concatenation of the inherited and argument paths. The finite root
table's actual owner completeness derives injectivity on the resolved
owner set. Stack soundness transfers source logical permission to
physical permission, including different logical borrow slots sharing
one physical owner. Each normalized loan preserves the actual source
saved and current versions; shared saved versions are not made
artificially fresh. The partial occurrence tree gives actual field
addresses, live graph nodes and representation at the resolved path.
The original source packed span is not reused for the longer physical
path: a new normalized finite pool is packed and certified. The
existing checked publication theorem derives compatible publication,
validity obligations, unchanged nodes and output observations with
explicit semantic result callbacks.

The joined theorem is for the admitted ordinary scalar call slice
under the lexical source/model association, explicit moved provenance,
typed stack/frame, source mutation authority, scalar-result guard,
root representation and finite normalized-pool bound. It does not
derive the association, move provenance, mutability authority or callee
identity from arbitrary parsed checker input, nor does it prove solver
soundness/actual callee execution or full criterion closure.

## Replay

Use the exact unchanged original emitted Full, joint model and
ArenaPhysical proof procedures. Compile the current main
`packages/vesper-check-diagnostics/PhysicalCallPermissions.lean`
(blob baa0959075283c4c690ed0bb36617575e031b01e) in its original
namespace. Copy the following additional files to their scratch
basenames, compile in order under Lean 4.37.1 trust zero:

1. CallAdmissionArenaPartialDescriptor.lean → ArenaPartialDescriptor.lean
2. CallAdmissionArenaMappedRead.lean → ArenaMappedRead.lean
3. CallAdmissionArenaMappedLocals.lean → ArenaMappedLocals.lean
4. CallAdmissionArenaNormalized.lean → ArenaNormalized.lean
5. CallAdmissionArenaNormalizedCall.lean → ArenaNormalizedCall.lean
6. CallAdmissionArenaReborrowConcrete.lean → ArenaReborrowConcrete.lean

The six files contain 48 named audits; only standard axioms or none.
The finite concrete proof uses actual emitted source acceptance,
actual source path and snapshot reads, a logical source scalar mapped
to the older model reborrow root, and the initialized right field of a
partial source product. The moved neighbor is absent from the actual
model graph. This finite fixture declares move provenance explicitly.

Replace the minimal normal FullEmit.ves entry function with the
following source controls. Check, evaluator, JIT and native each expect
42. The five controls cover exclusive equal-version acceptance,
exclusive stale refusal, shared stale acceptance, a live subplace
beside a moved descriptor and refusal of the vacant subplace.

```vesper
fn reborrow_boundary(saved: u64, writes: bool, accepted: bool) -> bool {
    let mut p = fresh_fixture();
    p.loan_path.push(999);
    let mut fr = Frame { locals: ChunkSeq::new[Local](), reach: 0 };
    fr.locals.push(Local { name: 10, val: leaf(28) });
    let mut a = Ast { exprs: ChunkSeq::new[ExprNode](), lits: ChunkSeq::new[Lit]() };
    a.exprs.push(ExprNode { kind: EX_NAME, start: 0, end: 0, a: 10, b: 0, c: 0, d: 0, e: 0 });
    let mut args = ChunkSeq::new[ArgNode]();
    args.push(ArgNode { pass: 1, explicit: true, expr: 0, projections: 0 });
    let mut old = ChunkSeq::new[Local]();
    old.push(Local { name: 100, val: leaf(saved) });
    let mut modes = ChunkSeq::new[bool]();
    modes.push(writes);
    let ok = call_places(in a, inout p, in fr, in args.as_slice(), in old.as_slice(), in modes.as_slice());
    ok == accepted && p.loan_path.len() == 0 && p.kids.len() == 0 && p.labels.len() == 0
        && p.pending_kids.len() == 0 && p.pending_labels.len() == 0 && p.fuel == 20 && !p.declined
}

fn moved_product_boundary(right: bool, accepted: bool) -> bool {
    let mut p = fresh_fixture();
    let root = product(inout p, unknown(), leaf(28), 21, 22);
    p.loan_path.push(999);
    let mut fr = Frame { locals: ChunkSeq::new[Local](), reach: 0 };
    fr.locals.push(Local { name: 10, val: root });
    let mut a = Ast { exprs: ChunkSeq::new[ExprNode](), lits: ChunkSeq::new[Lit]() };
    a.exprs.push(ExprNode { kind: EX_NAME, start: 0, end: 0, a: 10, b: 0, c: 0, d: 0, e: 0 });
    a.exprs.push(ExprNode { kind: EX_FIELD, start: 0, end: 0, a: 0, b: if right {22} else {21}, c: 0, d: 0, e: 0 });
    let mut args = ChunkSeq::new[ArgNode]();
    args.push(ArgNode { pass: 1, explicit: true, expr: 1, projections: 0 });
    let mut old = ChunkSeq::new[Local]();
    old.push(Local { name: 100, val: if right {leaf(28)} else {unknown()} });
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    let ok = call_places(in a, inout p, in fr, in args.as_slice(), in old.as_slice(), in modes.as_slice());
    let path_ok = if accepted {
        p.loan_path.len() == 1 && p.loan_path.try_get(0) == Option::Some(1)
    } else { p.loan_path.len() == 0 };
    ok == accepted && path_ok && p.kids.len() == 2 && p.labels.len() == 2
        && kid(in p, root, 0).kind == V_UNKNOWN && kid(in p, root, 1).at == 28
        && p.pending_kids.len() == 0 && p.pending_labels.len() == 0 && !p.declined
}

fn main() -> i32 {
    if !reborrow_boundary(28, true, true) { return 100; }
    if !reborrow_boundary(27, true, false) { return 101; }
    if !reborrow_boundary(27, false, true) { return 102; }
    if !moved_product_boundary(true, true) { return 103; }
    if !moved_product_boundary(false, false) { return 104; }
    42
}
```

For the genuine stale-guard negative, in both this complete control
source and a separate copy of the normal FullEmit.ves replace the
exact one call_places guard prefix:

```vesper
if !update_same_version(
```

with:

```vesper
if false && !update_same_version(
```

The modified full control source must check, build, and reject the
exclusive stale control (native exit 101). Normally emit the modified
FullEmit.ves in its own scratch module directory, kernel-check it in
the original namespace, and replay
CallAdmissionArenaReborrowMutationControl.lean. The actual modified
source accepts the exact stale exclusive fixture, in contrast to the
original finite concrete theorem's rejection.
