# Actual ordinary symbolic parameter initialization

Chapter 1 item 7. The ordinary scalar/product symbolic path uses the real fresh
input cursor, wire intern operation, recursive child dispatch, ordered kid/label
publication and pending mark restoration. The first parameter-entry loop of
verify_pass creates identical named rows in the entry snapshot and local frame.
The next phase checks supplied pre/postcondition facts and records post slots.
ContractVerified is a phase marker, not a full checker verdict.

## Source locks and projection

| Source | Git blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |
| packages/vesper-check-diagnostics/src/source_contracts.ves | a99ec19764a78386f7e7873bdd01b7460d2ec433 |
| packages/vesper-ast/src/lib.ves | f8d1eb63c58bcd933940d3159e73c6b4afa8a43a |
| packages/vesper-check-data/src/types.ves | b3222345e83dff5ccdb1f3143fa49781048576cd |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |
| packages/vesper-sundance/src/word_proof.ves | a894623f805d4beca76055c38df4d481fc4fe7f6 |
| packages/vesper-sundance/src/dpll.ves | 996728abdc85d9a4c71f23c0725ada9986a7477a |

The finite AST adapter supplies resolved base/before/after/type shape, field
metadata, erased/mode/refinement facts and finite parameter rows. Production
find_struct/element_type/element_label accesses are mapped to equivalent
zero-based finite rows. The ordinary fresh_typed body, actual fresh, fresh_val,
intern, input_bit, opposite, make_product, abandon_product and kid routines
retain their production logic. The reduced Context retains input capacity, next
input cursor and falsity state only. The first verify_pass loop and following
setup loops are separately callable verbatim-loop projections with finite
parameter row reads. Special producers, solver evaluation and predicate
encodings are supplied fixture boundaries. No checker behavior changes.

## Kernel statements

InitMetadata supplies resolved ordinary type observations, excluding special
product branches. InitShape describes a scalar interned wire span or two actual
ordered child descriptors and labels with pool bounds and nonwrapping offset.
InitPrefix and InitArenaPrefix state append-only arena evolution; the former
also preserves pending stacks. Shape persistence uses actual kid lookups.

actual_fresh_pair_shape composes two actual child evaluations in order, their
supplied recursive shape witnesses and actual arena-prefix assumptions with
the actual parent make_product return. Pending mark, balanced label/kid
length, capacity, ordinary dispatch and finite fuel premises are explicit.
actual_fresh_atom_intern establishes actual scalar intern publication under
the returned term width/kind premises. These are compositional ordinary binary-tree steps. The finite recursive
schedule below discharges their child result/shape/prefix premises for
ordinary admitted plans, not for arbitrary source ASTs or arbitrary fuel.

init_entry_known proves the actual ordinary parameter iteration publishes
the same named descriptor to both entry and frame locals in modes 0, 1, 2,
given actual successful fresh_typed and metadata results, with the refined
inout refusal excluded by premise. init_entry_ghost uses actual unit
publication; init_entry_exit is the actual phase exit. init_rows_replay
inducts over any finite successful row trace with actual per-row premises.
initialized_rows_paired proves equal initial rows remain equal in the
final entry and local frame, ordered appends are exact, and reach is
unchanged. This is a forward trace replay, not an inverse classification of
every successful arbitrary run. Connecting symbolic descriptors to physical occurrence trees and general
source typing remains separate.

### Complete admitted finite ordinary recursion

The independent atomTerm and atomContext model the ascending symbolic input
bits and cursor. fresh_wire_loop inducts over the actual emitted loop for
arbitrary nonwrapping remaining length and exact fuel; actual_fresh_dispatch
proves its actual capacity/wrap/width/bool guards, actual_fresh_atom derives the
term and updated context, and actual_fresh_val_atom derives the actual
projected intern/writeback. The concrete scalar fuel threshold is
3 * width + 24 at fresh_val; the outer ordinary fresh_typed dispatch adds 11.
The guard requires nonzero typed width ≤128, width1 for bool, available
capacity without wrap and a representable initial wire offset.

InitSchedule is a finite recursive plan of resolved actual metadata reads at
exact block fuel offsets, independently calculated arena states, admissible
ordinary depth, balanced/pending and pool capacity bounds. It has **no**
child fresh_typed-return, child shape or child prefix premise. The actual
atomic source theorem discharges the AtomCorrespondence interface in
ordinary_recursive_initialization, whose induction establishes the entire
planned result descriptor, final shape and append-only pool/pending relation.
This proves every supplied admitted plan, not existence of such a plan for
every checker-accepted AST. Special producers and opaque leaves are excluded.

PlannedEntryRows consumes these plans, including all actual row metadata/erased
mode checks. ordinary_planned_paired_frame derives the actual phase replay,
paired ordered snapshots and every runtime row's symbolic InitShape at the
final pool, carrying earlier shapes through all later arena growth; ghost
rows have exact unit values. No caller-wide source typing, solver, runtime
physical owner or complete verifier theorem is claimed.

The concrete nested_initializer_plan uses the same exact emitted fixture
row builders with only the five needed type rows, a nonzero cursor, pre-existing
wire prefix and pending mark. The actual recursive theorem produces a nested
named product with exact cursor and ordered labels/wires. Six actual atomic
observations distinguish successful bit sequences from capacity, wrap,
malformed bool and zero-width refusals.

## Replay

Copy the Vesper block in [FreshInitializerReplay.md](FreshInitializerReplay.md)
to Init.ves, check, run, jit and build/execute with the pinned Vesper compiler;
expected result and native exit are 42. Independent expected states inspect
descriptors, wire bits and cursor, kid/label pools, independent pending
lengths and contents, entry/local snapshots, post markers and reach.

For normal Lean extraction retain Init.ves up to (not including) the first
case comment `// u8 atomic bit range`, then append exactly:

```vesper
fn main()->i32 { let got=observe_fresh(5,0,4096,0,true,false); if got.len()>0 {42} else {1} }
```

Save as FullEmit.ves, normally emit Lean to Full.lean with `emit --emit lean`,
and compile exact Full.lean to Full.olean using Lean v4.37.1 with maxRecDepth
32000. Raw emitted SHA256:
`37aed27331ad7235f6bea11b52ed04936860a48b11cf9f0ac905ff543f052bca`.
Copy FreshInitializerShape.lean to Shape.lean, Publish to Publish.lean,
Recursion to Recursion.lean, Composition to Composition.lean, Entry to
Entry.lean; kernel compile in dependency order, then check
FreshInitializerDirect.lean. Next copy FreshInitializerSchedule.lean to
Schedule.lean, FreshInitializerAtom.lean to Atom.lean, and compile both in
that order. Check FreshInitializerNested.lean and FreshInitializerAtomControls.lean
against these actual modules. All audited statements must use only propext,
Classical.choice, Quot.sound or none. Named replay fuel is finite; symbolic
statements express exact block offsets and explicit trace assumptions.

The 48 independent states are:

- 0: u8 atomic bit range
- 1: bool one input
- 2: u16 nonzero cursor prefix
- 3: i8 signed kind
- 4: named binary pair
- 5: nested named pair
- 6: binary tuple ordinal
- 7: nested mixed tuple
- 8: repeated binary product distinct occurrence
- 9: nary source outside binary proof
- 10: empty product refused
- 11: cyclic tuple depth refusal
- 12: boolean invalid width
- 13: zero word width
- 14: opaque outside scalar proof
- 15: resolved alias outer
- 16: base refinement leaf
- 17: maximum word width
- 18: oversized word width
- 19: missing named declaration
- 20: input budget exact
- 21: input budget shortage after first child
- 22: input budget shortage nested
- 23: nonwrapping input counter
- 24: product depth exact refusal
- 25: product depth last level
- 26: nested depth refusal partial
- 27: prefix-free product
- 28: empty entry
- 29: all admitted modes
- 30: ghost unit with out ignored
- 31: refined inout refusal after first
- 32: out blocked after first
- 33: escrow mode blocked
- 34: unsupported type
- 35: missing type row
- 36: before wrapper pair
- 37: alias and subset row
- 38: duplicate lexical names retained
- 39: later fresh budget refusal preserves first row
- 40: setup ordinary no cells
- 41: setup pre and post same snapshot
- 42: setup pre false
- 43: setup encode refusal preserves entry
- 44: setup malformed predicate
- 45: setup ghost plus valid
- 46: setup post placeholder budget refusal
- 47: all fresh occurrences independent

## Source mutations

Use a separate Init.ves copy per mutation. Replace the first fragment only
within the named function. Native baseline must return 42 and each modified
source a numbered case failure. For focused kernel controls 3, 6, 15, 29,
35 apply the same mutation to FullEmit.ves, normally emit KernelMutN.lean,
compile exactly to KernelMutN.olean and check FreshInitializerWitnessN.lean.
The modified observation must return and differ from the independent original
expected state. The additional atomic witnesses for mutations 13 and 15 use
those identical source changes on FullEmit.ves; normally emit each to
AtomicMutN.lean, compile exact AtomicMutN.olean, then kernel-check
FreshInitializerAtomicWitnessN.lean. The exact changed state and difference
from the original state are both required; all remaining unlisted mutations
are native-only.

### 0: fresh_typed

Original:
```vesper
if leaf(s) {
```

Replace with:
```vesper
if false && leaf(s) {
```

### 1: fresh_typed

Original:
```vesper
if s.kind != V_PRODUCT || depth >= PRODUCT_DEPTH {
        return unknown();
    }
    let count
```

Replace with:
```vesper
if s.kind != V_PRODUCT || depth > PRODUCT_DEPTH {
        return unknown();
    }
    let count
```

### 2: fresh_typed

Original:
```vesper
let count = element_count(in a, ty);
```

Replace with:
```vesper
let count = 1u64;
```

### 3: fresh_typed

Original:
```vesper
element_type(in a, ty, i), depth +% 1
```

Replace with:
```vesper
element_type(in a, ty, 0), depth +% 1
```

### 4: fresh_typed

Original:
```vesper
element_type(in a, ty, i), depth +% 1
```

Replace with:
```vesper
element_type(in a, ty, i), depth +% PRODUCT_DEPTH
```

### 5: fresh_typed

Original:
```vesper
p.pending_kids.push(item);
```

Replace with:
```vesper
p.pending_kids.push(unknown());
```

### 6: fresh_typed

Original:
```vesper
p.pending_labels.push(element_label(in a, ty, i));
```

Replace with:
```vesper
p.pending_labels.push(none());
```

### 7: fresh_typed

Original:
```vesper
return abandon_product(inout p, mark);
```

Replace with:
```vesper
return unknown();
```

### 8: fresh_typed

Original:
```vesper
let mark = p.pending_kids.len();
```

Replace with:
```vesper
let mark = 0u64;
```

### 9: fresh_typed

Original:
```vesper
let ty = base(in a, resolve(in a, written));
```

Replace with:
```vesper
let ty = written;
```

### 10: fresh

Original:
```vesper
if wires == 0
```

Replace with:
```vesper
if false
```

### 11: fresh

Original:
```vesper
|| wires > MAX_TERM_WIDTH
```

Replace with:
```vesper
|| false
```

### 12: fresh

Original:
```vesper
|| (kind == KIND_BOOL && width != 1)
```

Replace with:
```vesper
|| false
```

### 13: fresh

Original:
```vesper
|| (ctx.next +% wires) > ctx.g.inputs
```

Replace with:
```vesper
|| false
```

### 14: fresh

Original:
```vesper
|| (ctx.next +% wires) < ctx.next
```

Replace with:
```vesper
|| false
```

### 15: fresh

Original:
```vesper
bits.push(input_bit(ctx.next +% i));
```

Replace with:
```vesper
bits.push(input_bit(ctx.next));
```

### 16: fresh

Original:
```vesper
ctx.next = ctx.next +% wires;
```

Replace with:
```vesper
ctx.next = ctx.next;
```

### 17: intern

Original:
```vesper
let at = p.wires.len();
```

Replace with:
```vesper
let at = 0u64;
```

### 18: intern

Original:
```vesper
p.wires.extend(in t.bits.as_slice());
```

Replace with:
```vesper
let _ = t.kind;
```

### 19: intern

Original:
```vesper
width: t.bits.len()
```

Replace with:
```vesper
width: 0
```

### 20: make_product

Original:
```vesper
p.kids.extend(in p.pending_kids[mark..end]);
```

Replace with:
```vesper
let _ = end;
```

### 21: make_product

Original:
```vesper
p.labels.extend(in p.pending_labels[mark..end]);
```

Replace with:
```vesper
let _ = end;
```

### 22: make_product

Original:
```vesper
p.pending_kids.truncate(mark);
```

Replace with:
```vesper
p.pending_kids.truncate(0);
```

### 23: make_product

Original:
```vesper
p.pending_labels.truncate(mark);
```

Replace with:
```vesper
p.pending_labels.truncate(0);
```

### 24: init_parameters

Original:
```vesper
if erased(in a, pm.ty) {
```

Replace with:
```vesper
if false && erased(in a, pm.ty) {
```

### 25: init_parameters

Original:
```vesper
pm.pass != TyPass::Sink)
```

Replace with:
```vesper
pm.pass != TyPass::Sink && pm.pass != TyPass::Out)
```

### 26: init_parameters

Original:
```vesper
|| (pm.pass == TyPass::Inout && refined_update(in a, pm.ty))
```

Replace with:
```vesper
|| false
```

### 27: init_parameters

Original:
```vesper
let v = fresh_typed(in a, inout p, before(in a, pm.ty), 0);
```

Replace with:
```vesper
let v = fresh_typed(in a, inout p, pm.ty, 0);
```

### 28: init_parameters

Original:
```vesper
if v.kind == V_UNKNOWN {
```

Replace with:
```vesper
if false && v.kind == V_UNKNOWN {
```

### 29: init_parameters

Original:
```vesper
fr.locals.push(Local { name: pm.name, val: v });
```

Replace with:
```vesper
fr.locals.push(Local { name: pm.name, val: unknown() });
```

### 30: init_parameters

Original:
```vesper
entry.push(Local { name: pm.name, val: v });
```

Replace with:
```vesper
entry.push(Local { name: none(), val: v });
```

### 31: setup_parameters

Original:
```vesper
if pre.state == PRED_BAD || post.state == PRED_BAD {
```

Replace with:
```vesper
if false {
```

### 32: setup_parameters

Original:
```vesper
if pre.state == PRED_OK && !assume_pred(in a, inout p, fr.reach, in pre, v, in entry) {
```

Replace with:
```vesper
if false && !assume_pred(in a, inout p, fr.reach, in pre, v, in entry) {
```

### 33: setup_parameters

Original:
```vesper
if post.state == PRED_OK && pm.pass == TyPass::Inout {
```

Replace with:
```vesper
if false {
```

### 34: setup_parameters

Original:
```vesper
p.posts.push(Post { name: pm.name, slot: i, pred: post });
```

Replace with:
```vesper
p.posts.push(Post { name: pm.name, slot: 99, pred: post });
```

### 35: setup_parameters

Original:
```vesper
|| !encode_ok(in a, inout p, in post, placeholder, in entry)
```

Replace with:
```vesper
|| false
```

Public source boundaries are in [FreshInitializerPublicReplay.md](FreshInitializerPublicReplay.md).

## Arbitrary direct ordinary product rows

[FreshInitializerNaryProof.md](FreshInitializerNaryProof.md) provides a separate
actual direct ordinal packing and finite child-trace correspondence for all
admitted ordinary row widths 1–256; per-child returned result/prefix facts
remain explicit. The existing binary recursive Shape proof and physical
model limitations are unchanged.
