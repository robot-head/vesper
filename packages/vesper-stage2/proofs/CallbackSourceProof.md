# Callback lexical lookup and consumption decisions

This proof connects the actual Stage 2 callback type/owner selection
in [linear.ves](../src/linear.ves) to the extracted lexical stack, type
table and expression-span lookup decisions.

The callback type uses the most recently visible local binding's callable
type rather than relying exclusively on an expression-span annotation.
A non-name expression, absent local or local non-callable type instead
uses the actual World expression-type lookup. This matters when a sink
callback has a declared linear or affine modality but its invocation
does not carry a separate expression type. The callback observation
adapter preserves the actual value-call and owned/non-copy decision
expressions from walk_call, with the resolved direct callee name
supplied explicitly. It is not an extracted complete walk_call.

## Scope and premises

The binding stack, resolved symbols, type rows, AST rows and expression
span table are inputs supplied by the checker. They use stable lexical
identities, valid finite array lengths and representable word indices;
the finite root and reverse-binding traversal proofs require completed
trace witnesses and their corresponding extraction fuel.

The span-position and source-base lemmas specify the actual binary search
steps, branch decisions and packed-key construction. The span table is
assumed sorted by (start,end) with source-base rows in order; the source
offsets, file slots, and their arithmetic must fit the representations.
This proof does not prove sorting, arbitrary-input termination, global
lower-bound completeness, maximum binding index uniqueness, or source
resolution. Concrete observations distinguish duplicates, missing
entries, packed and local spans, and shadowed names.

The owned-value source helper sees the actual field-root trace and
binding kind. Its non-place or unresolved-root result does not itself
grant a source permission; it is used only with the caller's other
checks. The observation adapter proves the value-call decision from
supplied name/type/root results. Existing `use_whole` decisions specify
an owned move, its subsequent reuse, and a borrowed read. They do not
establish that the complete source checker follows every evaluation
path or that native execution implements the same ownership behavior.

## Source projection

Copy the following unchanged production declarations in order into a
standalone Vesper source module.

1. `NONE32`, `NONE64`, `X_NAME`, `X_FIELD` from
   [linear.ves](../src/linear.ves), `X_FOREIGN` from
   [ast.ves](../../vesper-place-ir-lower/src/ast.ves),
   `SOURCE_OFFSET_BITS`, `SOURCE_OFFSET_MASK` from
   [world.ves](../../vesper-check-data/src/world.ves), and
   `FILL_UNKNOWN` from [drain.ves](../../vesper-check-data/src/drain.ves).
2. `Own` and `use_whole` from
   [linear_transfer.ves](../src/linear_transfer.ves).
3. `TyKind`, `TyMode`, `TyPass`, `TypeNode` from
   [types.ves](../../vesper-check-data/src/types.ves).
4. `BindingKind`, `parameter_kind`, `Lb` from linear.ves;
   `Ex` from ast.ves; `SpanRow` from world.ves;
   `n32` and `u64_at` from [util.ves](../../vesper-check-data/src/util.ves).
5. `span_position`, `find_span`, `span_row` from world.ves.
6. The state projection below, with the unchanged methods shown after
   the projection. Only observed fields are retained; types, payloads,
   indices, and spans of retained rows are unchanged.
7. `find`, `binding`, `place_root`, `owned_value`,
   `callback_type` from linear.ves.

```vesper
struct Types {
    nodes: ChunkSeq[TypeNode],
}

struct World {
    expr_types: ChunkSeq[SpanRow],
    source_bases: ChunkSeq[u64],
}

struct Ctx {
    types: Types,
    world: World,
}

struct Ast {
    exs: ChunkSeq[Ex],
}

struct Lc {
    env: ChunkSeq[Lb],
}
```

Include `impl Types` with the complete unchanged `node` and `kind`
methods from types.ves; `impl World` with the complete unchanged
`expr_key`, `expr_type_index`, `expr_type` methods from world.ves;
and `impl Ast` with the complete unchanged `ex` method from ast.ves.
The exact source blobs are:

| Source | Blob SHA |
| --- | --- |
| linear.ves | dcf4a44ff3a11017c41a5269554b1f66cc59a763 |
| linear_transfer.ves | 99f33982c0af48986205563240ff1ef87d719618 |
| types.ves | b3222345e83dff5ccdb1f3143fa49781048576cd |
| world.ves | b68baf215c9d3e868a6c2ab19a9d955879d2a88c |
| ast.ves | 8bb521bbaf2440318e7a616deef7563c80b5ee61 |
| util.ves | f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25 |
| drain.ves | e074062fb49fe9a4553cd19806911335c0297614 |

Append this observation adapter (not a production function). Its supplied
name is the resolved direct callee name or NONE32, and its expressions
are the existing value-call and owned non-copy decision in walk_call.

```vesper
fn observed_take(in c: Ctx, in lc: Lc, in a: Ast, id: u64, name: u32) -> bool {
    let callee = a.ex(id);
    let value_type = callback_type(in c, in lc, callee);
    let value_call = name == NONE32 && c.types.kind(value_type) == TyKind::Fn;
    value_call
        && c.types.node(value_type).mode != TyMode::Copy
        && owned_value(in lc, in a, id)
}
```

Append the following executable observations to the source projection.
They distinguish local-only callable types, noncallable/absent local
types, named/global and field fallback, duplicate sorted span rows,
packed source offsets, absent spans and nodes, shadowed bindings,
field/nonplace roots, all parameter modes and owned move/reuse.

```vesper
const OBS_CASES: u64 = 22;
const PACKED_FILE: u64 = 4294967296;

fn make_type(kind: u8, mode: u8) -> TypeNode {
    TypeNode { kind, mode, name: 0, a: 0, n: 0, r: 0, r2: 0, lit: 0 }
}

fn make_binding(name: u32, ty: u32, pass: u8) -> Lb {
    Lb { name, owner_type: 0, continuation: false, tracked: true, stream: false,
        strict_linear: false, required: true, region: false, ty, kind: parameter_kind(pass), lent: false,
        state: Own::Live, fill: FILL_UNKNOWN, s0: 0, s1: 0 }
}

fn make_expr(kind: u8, a: u64, s0: u64, s1: u64) -> Ex {
    Ex { kind, s0, s1, a, b: NONE64, c: NONE64, n: 0, m: 0, x: 0 }
}

fn ctx(packed: bool) -> Ctx {
    let mut c = Ctx { types: Types { nodes: ChunkSeq::new[TypeNode]() },
        world: World { expr_types: ChunkSeq::new[SpanRow](), source_bases: ChunkSeq::new[u64]() } };
    c.types.nodes.push(make_type(TyKind::Named, TyMode::Copy));
    c.types.nodes.push(make_type(TyKind::Fn, TyMode::Linear));
    c.types.nodes.push(make_type(TyKind::Fn, TyMode::Copy));
    c.types.nodes.push(make_type(TyKind::Fn, TyMode::Affine));
    c.types.nodes.push(make_type(TyKind::Fn, TyMode::Linear));
    if packed {
        c.world.source_bases.push(0);
        c.world.source_bases.push(100);
        c.world.source_bases.push(200);
        c.world.expr_types.push(SpanRow { start: 10, end: 12, ty: 2 });
        c.world.expr_types.push(SpanRow { start: PACKED_FILE +% 10, end: 12, ty: 4 });
        c.world.expr_types.push(SpanRow { start: PACKED_FILE +% 10, end: 12, ty: 1 });
        c.world.expr_types.push(SpanRow { start: PACKED_FILE +% 10, end: 13, ty: 2 });
        c.world.expr_types.push(SpanRow { start: PACKED_FILE *% 2 +% 10, end: 12, ty: 3 });
    } else {
        c.world.expr_types.push(SpanRow { start: 10, end: 12, ty: 2 });
        c.world.expr_types.push(SpanRow { start: 20, end: 22, ty: 4 });
        c.world.expr_types.push(SpanRow { start: 20, end: 22, ty: 1 });
        c.world.expr_types.push(SpanRow { start: 20, end: 23, ty: 3 });
    }
    c
}

fn bindings() -> Lc {
    let mut l = Lc { env: ChunkSeq::new[Lb]() };
    l.env.push(make_binding(7, 2, TyPass::In));
    l.env.push(make_binding(8, 1, TyPass::Sink));
    l.env.push(make_binding(7, 3, TyPass::Sink));
    l.env.push(make_binding(9, NONE32, TyPass::Sink));
    l.env.push(make_binding(10, 0, TyPass::Sink));
    l.env.push(make_binding(11, 1, TyPass::Inout));
    l.env.push(make_binding(12, 2, TyPass::Sink));
    l.env.push(make_binding(13, 99, TyPass::Sink));
    l
}

fn fixture(c: u64) -> bool {
    let l = bindings();
    let tc = ctx(c >= 13 && c <= 16);
    let mut a = Ast { exs: ChunkSeq::new[Ex]() };
    let symbol: u64 = if c == 21 { 13 } else if c == 1 || c == 18 { 8 } else if c == 2 || c == 19 { 11 } else if c == 3 { 12 }
        else if c == 4 { 9 } else if c == 5 { 10 } else if c == 6 || c == 7 || c == 8 || c >= 13 { 19 }
        else { 7 };
    let start: u64 = if c == 20 { 99 } else if c == 1 || c == 2 || c == 3 { 30 } else if c == 7 { 20 }
        else if c == 13 { 110 } else if c == 14 { 210 } else if c == 15 { PACKED_FILE +% 10 }
        else if c == 16 { 110 } else { 10 };
    let end: u64 = if c == 15 { start -% PACKED_FILE +% 2 } else if c == 16 { 13 } else { start +% 2 };
    // Case 16 uses the same package start with a different local end.
    let end = if c == 16 { 113 } else { end };
    let root = make_expr(X_NAME, symbol, start, end);
    a.exs.push(root);
    a.exs.push(make_expr(X_FIELD, 0, 20, 22));
    a.exs.push(make_expr(X_FIELD, 1, 20, 22));
    a.exs.push(make_expr(X_FOREIGN, 0, 30, 32));

    if c == 9 { return find(in l, 7) == 2 && find(in l, 99) == NONE64; }
    if c == 10 { return place_root(in a, 2) == 7 && owned_value(in l, in a, 2); }
    if c == 11 { return place_root(in a, 3) == NONE32 && owned_value(in l, in a, 3); }
    if c == 12 { return place_root(in a, 99) == NONE32; }
    if c == 17 {
        return parameter_kind(TyPass::Sink) == BindingKind::Owned
            && parameter_kind(TyPass::In) == BindingKind::BorrowedParameter
            && parameter_kind(TyPass::Inout) == BindingKind::BorrowedParameter
            && parameter_kind(TyPass::Out) == BindingKind::BorrowedParameter
            && parameter_kind(TyPass::Escrow) == BindingKind::BorrowedParameter;
    }
    if c == 18 || c == 19 {
        let take = observed_take(in tc, in l, in a, 0, NONE32);
        let (state, first_reuse) = use_whole(Own::Live, take);
        let (again, second_reuse) = use_whole(state, take);
        if c == 18 { return state == Own::Moved && !first_reuse && again == Own::Unknown && second_reuse; }
        return state == Own::Live && !first_reuse && again == Own::Live && !second_reuse;
    }
    if c == 20 { return callback_type(in tc, in l, root) == NONE32 && !observed_take(in tc, in l, in a, 0, NONE32); }
    if c == 21 { return callback_type(in tc, in l, root) == 2 && !observed_take(in tc, in l, in a, 0, NONE32); }
    let value = if c == 8 { a.ex(2) } else { root };
    let ty = callback_type(in tc, in l, value);
    let expected: u32 = if c == 0 || c == 14 { 3 } else if c == 1 || c == 2 { 1 }
        else if c == 7 || c == 8 || c == 13 || c == 15 { 4 } else { 2 };
    if ty != expected { return false; }
    if c >= 13 { return true; }
    let name: u32 = if c == 7 { 19 } else { NONE32 };
    let index: u64 = if c == 8 { 2 } else { 0 };
    observed_take(in tc, in l, in a, index, name) == (c == 0 || c == 1 || c == 8)
}

fn main() -> i32 {
    for c in 0..OBS_CASES { if !fixture(c) { return wrapping_i32(c +% 1); } }
    42
}
```

The standalone source must check and return 42 in the evaluator, JIT
and native executable. Emit it as `CallbackSourceExtract.lean` using
`vesper emit --emit lean`, compile the module to
`CallbackSourceExtract.olean`, and check
[CallbackSourceProof.lean](CallbackSourceProof.lean) with the emitted
module on Lean's search path. The named concrete `replayFuel` is
separate from the quantified exact costs of the source-step lemmas.
The proof module includes axiom inspections.

## Production-source mutation controls

Apply one change to the indicated production declaration in the projection,
without changing the observation adapter or fixture. The targeted
observation is expected to return false instead of true. The native
fixture can stop at an earlier failed observation.

| Mutation | Targeted fixture case |
| --- | --- |
| Restart lexical scan at first rather than preceding row | 9 |
| Skip named local callable type | 0 |
| Ignore local type kind | 5 |
| Skip packed source-key conversion | 13 |
| Advance past equal start in span lower bound | 7 |
| Stop at the field instead of following its base | 10 |
| Invert owned binding-kind decision | 0 |
| Give ownership to In rather than Sink parameter | 17 |
| Leave the consumed state live | 18 |
| Default missing type row to Fn | 21 |
| Default missing span to type zero | 20 |

## Public source boundary

The following actual source consumer distinguishes one consumed linear
callback from an unused or repeated use.

```vesper
linear struct Ticket { value: u64 }
fn close(sink t: Ticket) -> u64 { let Ticket { value } = t; value }
fn call(sink f: fn @linear() -> u64) -> u64 { f() }
pub fn main() -> u64 {
    let t = Ticket { value: 42 };
    let f = || close(sink t);
    call(sink f)
}
```

Invoking the callback twice should be rejected (E0303). Not invoking it
should be rejected (E0302). The generic equivalent below should be
accepted by the frontend/evaluator.

```vesper
linear struct Ticket { value: u64 }
linear struct Held[T: mod linear] { value: T }
fn invoke[T: mod linear, e: eff](sink f: fn @linear() -> T eff [e]) -> Held[T] eff [e] { Held { value: f() } }
fn take(sink t: Ticket) -> u64 { let Ticket { value } = t; value }
pub fn main() -> u64 {
    let t = Ticket { value: 42 };
    let f = || t;
    let Held { value } = invoke(sink f);
    take(sink value)
}
```

The pinned bootstrap compiler's native builder may refuse these accepted
higher-order definitions; the standalone extracted decision proof is
not a native whole-caller correspondence. The earlier refusal of
`Nursery::spawn` in the Pulse dependency at the pinned version is not
proof that current main has the same gap: the current callback type
helper includes the local declaration lookup, and this proof does not
claim a rebuilt current compiler result.
