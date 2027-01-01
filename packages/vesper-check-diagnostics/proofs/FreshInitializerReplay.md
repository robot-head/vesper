# Finite actual ordinary initialization replay

Copy the exact complete fixture below to Init.ves. See [FreshInitializerProof.md](FreshInitializerProof.md) for source locks, boundaries and extraction.

```vesper
const KIND_BOOL: u64 = 0;
const KIND_UNSIGNED: u64 = 1;
const KIND_SIGNED: u64 = 2;
const V_UNKNOWN: u64 = 5;
const V_UNIT: u64 = 4;
const V_PRODUCT: u64 = 7;
const V_OPAQUE: u64 = 8;
const PRODUCT_DEPTH: u64 = 6;
const MAX_KIDS: u64 = 256;
const MAX_STORE: u64 = 65536;
const MAX_TERM_WIDTH: u64 = 128;
const LITERAL_RADIX: u64 = 2;
const CELL_ARGS: u64 = 1;
const CELL_LABEL: u32 = 4294967294;
const CONTENDED_LABEL: u32 = 4294967293;
const BOX_LABEL: u32 = 4294967292;
const RESULT_OK_ARG: u64 = 0;
const RESULT_ERR_ARG: u64 = 1;
const TYPE_TUPLE: u8 = 2;
const TYPE_NAMED: u8 = 1;
const PRED_NONE: u64 = 0;
const PRED_OK: u64 = 1;
const PRED_BAD: u64 = 2;
const ABSENT: u32 = 4294967295;
fn none() -> u32 { ABSENT }
enum TyPass: _ { In=0, Inout=1, Sink=2, Out=3, Escrow=4 }

copy struct TypeNode {
    kind: u8,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

copy struct AdtNode {
    name: u32,
    mode: u8,
    generics: u32,
    variants: u32,
    is_enum: bool,
    tiled: bool,
    tile_width: u32,
    wire: bool,
    start: u32,
    end: u32,
}

copy struct VariantNode {
    name: u32,
    fields: u32,
    named: bool,
}

copy struct FieldNode {
    name: u32,
    ty: u32,
    modality: u8,
    temperature: u8,
}

copy struct ListRef {
    first: u32,
    len: u32,
}

copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}

copy struct FnNode {
    name: u32,
    fip: bool,
    generics: u32,
    params: u32,
    result: u32,
    effects: u32,
    body: u32,
    start: u32,
    end: u32,
}
copy struct Val {
    kind: u64,
    width: u64,
    at: u64,
}

copy struct Local {
    name: u32,
    val: Val,
}

copy struct Shape {
    kind: u64,
    width: u64,
}

copy struct Pred {
    // 0 none, 1 well-formed, 2 malformed.
    state: u64,
    binder: u32,
    expr: u32,
    shape: Shape,
    ty: u32,
}

copy struct Post {
    name: u32,
    slot: u64,
    pred: Pred,
}
copy struct Builder { inputs: u64 }
copy struct Context { g: Builder, next: u64, falsity: u64 }
struct Term { kind: u64, bits: ChunkSeq[u64], defined: u64 }
copy struct EnumInfo { at: u64, name: u32, args: u32 }
copy struct TypeMeta {
    resolved: u32, base_ty: u32, before_ty: u32, after_ty: u32,
    shape: Shape, erased: bool, refined: bool, special: u64,
    option_payload: u32, sequence_element: u32, ok: u32, err: u32,
    pred: u64, allow_option: bool, allow_pred: bool, allow_encode: bool,
}
struct Ast {
    types: ChunkSeq[TypeNode], meta: ChunkSeq[TypeMeta],
    adts: ChunkSeq[AdtNode], variants: ChunkSeq[VariantNode], fields: ChunkSeq[FieldNode],
    lists: ChunkSeq[ListRef], pool: ChunkSeq[u32], params: ChunkSeq[ParamNode],
}
struct Prover {
    ctx: Context, wires: ChunkSeq[u64],
    kids: ChunkSeq[Val], labels: ChunkSeq[u32],
    pending_kids: ChunkSeq[Val], pending_labels: ChunkSeq[u32],
    posts: ChunkSeq[Post], seen: ChunkSeq[Local],
}
struct Frame { locals: ChunkSeq[Local], reach: u64 }
pub copy enum Decision {
    ContractVerified,
    ContractUnsupported,
    MissingOutput(ParamNode),
    RepeatedOutput(u32, u32),
    ReadOutput(u32, u32),
    CapturedOutput(u32, u32, u32, u32),
    InvalidTransition(ParamNode),
    FailedProof(u32, u32, u32),
    // Neither proved nor refuted. The flag: a counterexample was found, over
    // a summarised state that need not be a run of the program. Without it the
    // solver reached a work limit.
    UnprovedRefinement(u32, u32, u32, bool),
}

fn type_at(in a: Ast, ty: u32) -> TypeNode {
    a.types.try_get(widen_u64(ty)).unwrap_or(TypeNode {kind:0,a:0,b:0,c:0,d:0})
}
fn type_meta(in a: Ast, ty: u32) -> TypeMeta {
    a.meta.try_get(widen_u64(ty)).unwrap_or(TypeMeta {
        resolved:ty,base_ty:ty,before_ty:ty,after_ty:ty,shape:unknown_shape(),
        erased:false,refined:false,special:0,option_payload:none(),sequence_element:none(),ok:none(),err:none(),
        pred:PRED_BAD,allow_option:false,allow_pred:false,allow_encode:false,
    })
}
fn resolve(in a: Ast, ty: u32) -> u32 { type_meta(in a,ty).resolved }
fn base(in a: Ast, ty: u32) -> u32 { type_meta(in a,ty).base_ty }
fn before(in a: Ast, ty: u32) -> u32 { type_meta(in a,ty).before_ty }
fn after(in a: Ast, ty: u32) -> u32 { type_meta(in a,ty).after_ty }
fn type_shape(in a: Ast, ty: u32) -> Shape { type_meta(in a,ty).shape }
fn erased(in a: Ast, ty: u32) -> bool { type_meta(in a,ty).erased }
fn refined_update(in a: Ast, ty: u32) -> bool { type_meta(in a,ty).refined }
fn option_payload(in a: Ast, ty: u32) -> u32 { type_meta(in a,ty).option_payload }
fn sequence_element(in a: Ast, ty: u32) -> u32 { type_meta(in a,ty).sequence_element }
fn result_arg(in a: Ast, ty: u32, index: u64) -> u32 { let row=type_meta(in a,ty); if index==0 {row.ok} else {row.err} }
fn result_type(in a: Ast, ty: u32) -> bool { result_arg(in a,ty,RESULT_OK_ARG)!=none() }
fn enum_of_type_at(in a: Ast, ty: u32, depth: u64) -> Option[EnumInfo] {
    if type_meta(in a,ty).special==1 && depth<PRODUCT_DEPTH { Option::Some(EnumInfo {at:0,name:ty,args:none()}) } else { Option::None }
}
fn cell_type(in a: Ast, ty: u32) -> bool { type_meta(in a,ty).special==2 }
fn box_type(in a: Ast, ty: u32) -> bool { type_meta(in a,ty).special==3 }
fn option_pack(inout p: Prover, tag: Val, item: Val) -> Val { unknown() }
fn enum_fresh(in a: Ast, inout p: Prover, info: EnumInfo, depth: u64) -> Val { unknown() }
fn sequence_value(inout p: Prover, ty: u32) -> Val { unknown() }
fn result_pack(inout p: Prover, tag: Val, ok: Val, err: Val) -> Val { unknown() }

fn list_len(in a: Ast, list: u32) -> u64 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => widen_u64(r.len),
        Option::None => 0,
    }
}
fn list_at(in a: Ast, list: u32, i: u64) -> u32 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => a.pool.try_get(widen_u64(r.first) +% i).unwrap_or(none()),
        Option::None => none(),
    }
}
fn find_struct(in a: Ast, name: u32) -> Option[AdtNode] {
    for i in 0..a.adts.len() {
        if let Option::Some(adt) = a.adts.try_get(i) {
            if adt.name == name {
                if adt.is_enum
                    || list_len(in a, adt.generics) != 0
                    || list_len(in a, adt.variants) != 1
                {
                    return Option::None;
                }
                return Option::Some(adt);
            }
        }
    }
    Option::None
}
fn struct_variant(in a: Ast, adt: AdtNode) -> Option[VariantNode] {
    a.variants.try_get(widen_u64(list_at(in a, adt.variants, 0)))
}
fn element_count(in a: Ast, ty: u32) -> u64 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_TUPLE {
        return list_len(in a, node.a);
    }
    if cell_type(in a, ty) || box_type(in a, ty) {
        return CELL_ARGS;
    }
    match find_struct(in a, node.a) {
        Option::Some(adt) => match struct_variant(in a, adt) {
            Option::Some(v) => list_len(in a, v.fields),
            Option::None => 0,
        },
        Option::None => 0,
    }
}
fn element_type(in a: Ast, ty: u32, index: u64) -> u32 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_TUPLE {
        return list_at(in a, node.a, index);
    }
    if cell_type(in a, ty) || box_type(in a, ty) {
        return list_at(in a, node.b, 0);
    }
    match find_struct(in a, node.a) {
        Option::Some(adt) => match struct_variant(in a, adt) {
            Option::Some(v) =>
                match a.fields.try_get(widen_u64(list_at(in a, v.fields, index)))
            {
                Option::Some(f) => f.ty,
                Option::None => none(),
            },
            Option::None => none(),
        },
        Option::None => none(),
    }
}
fn element_label(in a: Ast, ty: u32, index: u64) -> u32 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_TUPLE {
        return none();
    }
    if cell_type(in a, ty) {
        return CELL_LABEL;
    }
    if box_type(in a, ty) {
        return BOX_LABEL;
    }
    match find_struct(in a, node.a) {
        Option::Some(adt) => match struct_variant(in a, adt) {
            Option::Some(v) =>
                match a.fields.try_get(widen_u64(list_at(in a, v.fields, index)))
            {
                Option::Some(f) => f.name,
                Option::None => none(),
            },
            Option::None => none(),
        },
        Option::None => none(),
    }
}

fn unknown() -> Val {
    Val { kind: V_UNKNOWN, width: 0, at: 0 }
}

fn unknown_shape() -> Shape {
    shape(V_UNKNOWN, 0)
}

fn opaque() -> Val {
    Val { kind: V_OPAQUE, width: 0, at: 0 }
}

fn unit() -> Val {
    Val { kind: V_UNIT, width: 0, at: 0 }
}

fn shape(kind: u64, width: u64) -> Shape {
    Shape { kind, width }
}

fn shape_of(v: Val) -> Shape {
    shape(v.kind, v.width)
}

fn typed(s: Shape) -> bool {
    s.kind == KIND_BOOL || s.kind == KIND_UNSIGNED || s.kind == KIND_SIGNED
}

fn leaf(s: Shape) -> bool {
    typed(s) || s.kind == V_OPAQUE
}

fn supported(s: Shape) -> bool {
    leaf(s) || s.kind == V_PRODUCT
}

fn abandon_product(inout p.{pending_kids, pending_labels}: Prover, mark: u64) -> Val {
    p.pending_kids.truncate(mark);
    p.pending_labels.truncate(mark);
    unknown()
}

fn make_product(inout p.{kids, labels, pending_kids, pending_labels}: Prover, mark: u64) -> Val {
    let end = p.pending_kids.len();
    let width = end -% mark;
    if width == 0 || width > MAX_KIDS || p.kids.len() > MAX_STORE {
        return abandon_product(inout p, mark);
    }
    let at = p.kids.len();
    p.kids.extend(in p.pending_kids[mark..end]);
    p.labels.extend(in p.pending_labels[mark..end]);
    p.pending_kids.truncate(mark);
    p.pending_labels.truncate(mark);
    Val { kind: V_PRODUCT, width, at }
}

fn kid(in p: Prover, v: Val, index: u64) -> Val {
    if v.kind != V_PRODUCT || index >= v.width {
        return unknown();
    }
    p.kids.try_get(v.at +% index).unwrap_or(unknown())
}

fn intern(inout p.{wires}: Prover, in t: Term) -> Val {
    let at = p.wires.len();
    p.wires.extend(in t.bits.as_slice());
    Val { kind: t.kind, width: t.bits.len(), at }
}

fn fresh_val(inout p.{ctx, wires}: Prover, s: Shape) -> Val {
    if s.kind == V_OPAQUE {
        return opaque();
    }
    if !typed(s) {
        return unknown();
    }
    match fresh(inout p.ctx, s.kind, s.width) {
        Option::Some(t) => intern(inout p, in t),
        Option::None => unknown(),
    }
}
fn input_bit(index: u64) -> u64 {
    (index +% 1) *% LITERAL_RADIX
}

fn opposite(lit: u64) -> u64 {
    lit ^ 1
}
fn truth(in ctx: Context) -> u64 {
    opposite(ctx.falsity)
}

fn make(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    Term { kind, bits, defined }
}

fn fresh(inout ctx: Context, kind: u64, width: u64) -> Option[Term] {
    let wires = if kind == KIND_BOOL { 1 } else { width };
    if wires == 0
        || wires > MAX_TERM_WIDTH
        || (kind == KIND_BOOL && width != 1)
        || (ctx.next +% wires) > ctx.g.inputs
        || (ctx.next +% wires) < ctx.next
    {
        return Option::None;
    }
    let mut bits = ChunkSeq::new[u64]();
    for i in 0..wires {
        bits.push(input_bit(ctx.next +% i));
    }
    ctx.next = ctx.next +% wires;
    Option::Some(make(kind, sink bits, truth(in ctx)))
}
fn fresh_typed(in a: Ast, inout p: Prover, written: u32, depth: u64) -> Val {
    let ty = base(in a, resolve(in a, written));
    let s = type_shape(in a, ty);
    let payload = option_payload(in a, ty);
    if payload != none() {
        if s.kind != V_PRODUCT || depth >= PRODUCT_DEPTH {
            return unknown();
        }
        let tag = fresh_val(inout p, shape(KIND_BOOL, 1));
        let item = fresh_typed(in a, inout p, payload, depth +% 1);
        if tag.kind == V_UNKNOWN || item.kind == V_UNKNOWN {
            return unknown();
        }
        return option_pack(inout p, tag, item);
    }
    if let Option::Some(info) = enum_of_type_at(in a, ty, depth) {
        return enum_fresh(in a, inout p, info, depth);
    }
    if sequence_element(in a, ty) != none() {
        if s.kind != V_PRODUCT {
            return unknown();
        }
        return sequence_value(inout p, sequence_element(in a, ty));
    }
    if result_type(in a, ty) {
        if s.kind != V_PRODUCT || depth >= PRODUCT_DEPTH {
            return unknown();
        }
        let tag = fresh_val(inout p, shape(KIND_BOOL, 1));
        let ok = fresh_typed(in a, inout p, result_arg(in a, ty, RESULT_OK_ARG), depth +% 1);
        let err = fresh_typed(in a, inout p, result_arg(in a, ty, RESULT_ERR_ARG), depth +% 1);
        if tag.kind == V_UNKNOWN || ok.kind == V_UNKNOWN || err.kind == V_UNKNOWN {
            return unknown();
        }
        return result_pack(inout p, tag, ok, err);
    }
    if leaf(s) {
        return fresh_val(inout p, s);
    }
    if s.kind != V_PRODUCT || depth >= PRODUCT_DEPTH {
        return unknown();
    }
    let count = element_count(in a, ty);
    let mark = p.pending_kids.len();
    for i in 0..count {
        let item = fresh_typed(in a, inout p, element_type(in a, ty, i), depth +% 1);
        if item.kind == V_UNKNOWN {
            return abandon_product(inout p, mark);
        }
        p.pending_kids.push(item);
        p.pending_labels.push(element_label(in a, ty, i));
    }
    make_product(inout p, mark)
}
fn has_cell(in p: Prover, v: Val, depth: u64) -> bool {
    if v.kind != V_PRODUCT {
        return false;
    }
    if depth >= PRODUCT_DEPTH {
        return true;
    }
    if is_cell(in p, v) {
        return true;
    }
    for i in 0..v.width {
        if has_cell(in p, kid(in p, v, i), depth +% 1) {
            return true;
        }
    }
    false
}

fn is_cell(in p: Prover, v: Val) -> bool {
    v.kind == V_PRODUCT
        && v.width == CELL_ARGS
        && (p.labels.try_get(v.at) == Option::Some(CELL_LABEL)
            || p.labels.try_get(v.at) == Option::Some(CONTENDED_LABEL))
}

fn exclusive_cell(in p: Prover, v: Val) -> bool {
    is_cell(in p, v) && p.labels.try_get(v.at) == Option::Some(CELL_LABEL)
}

fn cell_of(
    inout p.{kids, labels, pending_kids, pending_labels}: Prover,
    content: Val,
    label: u32,
) -> Val {
    let mark = p.pending_kids.len();
    p.pending_kids.push(content);
    p.pending_labels.push(label);
    make_product(inout p, mark)
}

fn contend(inout p: Prover, v: Val, depth: u64) -> Val {
    if !has_cell(in p, v, depth) {
        return v;
    }
    if depth >= PRODUCT_DEPTH {
        return unknown();
    }
    if is_cell(in p, v) {
        // Its content is already unknowable: no read ever uses the old term.
        if !exclusive_cell(in p, v) {
            return v;
        }
        let renewed = fresh_val(inout p, shape_of(kid(in p, v, 0)));
        if renewed.kind == V_UNKNOWN {
            return unknown();
        }
        return cell_of(inout p, renewed, CONTENDED_LABEL);
    }
    let mark = p.pending_kids.len();
    for i in 0..v.width {
        let item = contend(inout p, kid(in p, v, i), depth +% 1);
        if item.kind == V_UNKNOWN {
            return abandon_product(inout p, mark);
        }
        p.pending_kids.push(item);
        p.pending_labels.push(p.labels.try_get(v.at +% i).unwrap_or(none()));
    }
    make_product(inout p, mark)
}

fn pred_of(in a: Ast, ty: u32) -> Pred {
    let m=type_meta(in a,ty);
    Pred {state:m.pred,binder:none(),expr:none(),shape:m.shape,ty}
}
fn assume_option(in a: Ast, inout p: Prover, reach: u64, v: Val, ty: u32, in entry: ChunkSeq[Local]) -> bool {
    type_meta(in a,ty).allow_option
}
fn assume_pred(in a: Ast, inout p: Prover, reach: u64, in pred: Pred, v: Val, in entry: ChunkSeq[Local]) -> bool {
    p.seen.extend(in entry.as_slice());
    type_meta(in a,pred.ty).allow_pred
}
fn encode_ok(in a: Ast, inout p: Prover, in pred: Pred, v: Val, in entry: ChunkSeq[Local]) -> bool {
    p.seen.extend(in entry.as_slice());
    type_meta(in a,pred.ty).allow_encode
}

fn init_parameters(in a: Ast, f: FnNode, inout p: Prover, inout entry: ChunkSeq[Local], inout fr: Frame) -> Decision {
    let unsupported = Decision::ContractUnsupported;
    for i in 0..list_len(in a, f.params) {
        let pm = match a.params.try_get(widen_u64(list_at(in a, f.params, i))) {
            Option::Some(v) => v,
            Option::None => return unsupported,
        };
        // A ghost parameter holds no runtime value; the body sees a unit.
        if erased(in a, pm.ty) {
            entry.push(Local { name: pm.name, val: unit() });
            fr.locals.push(Local { name: pm.name, val: unit() });
            continue;
        }
        let s = type_shape(in a, before(in a, pm.ty));
        // A `sink` parameter holds a value from outside, as an `in` one does.
        if !supported(s)
            || (pm.pass != TyPass::In && pm.pass != TyPass::Inout && pm.pass != TyPass::Sink)
            || (pm.pass == TyPass::Inout && refined_update(in a, pm.ty))
        {
            return unsupported;
        }
        let v = fresh_typed(in a, inout p, before(in a, pm.ty), 0);
        if v.kind == V_UNKNOWN {
            return unsupported;
        }
        entry.push(Local { name: pm.name, val: v });
        fr.locals.push(Local { name: pm.name, val: v });
    }
    Decision::ContractVerified
}
fn setup_parameters(in a: Ast, f: FnNode, inout p: Prover, in entry: ChunkSeq[Local], inout fr: Frame) -> Decision {
    let unsupported = Decision::ContractUnsupported;
    for i in 0..list_len(in a, f.params) {
        let pm = match a.params.try_get(widen_u64(list_at(in a, f.params, i))) {
            Option::Some(v) => v,
            Option::None => return unsupported,
        };
        if erased(in a, pm.ty) {
            continue;
        }
        let pre = pred_of(in a, before(in a, pm.ty));
        let post = pred_of(in a, after(in a, pm.ty));
        if pre.state == PRED_BAD || post.state == PRED_BAD {
            return unsupported;
        }
        let v = entry.try_get(i).unwrap_or(Local { name: none(), val: unknown() }).val;
        // An option's predicate may name a later parameter, so it is assumed once every
        // parameter is in `entry`.
        if !assume_option(in a, inout p, fr.reach, v, before(in a, pm.ty), in entry) {
            return unsupported;
        }
        if pre.state == PRED_OK && !assume_pred(in a, inout p, fr.reach, in pre, v, in entry) {
            return unsupported;
        }
        if post.state == PRED_OK && pm.pass == TyPass::Inout {
            // Each exit must prove it, and the predicate must be well formed.
            let placeholder = fresh_typed(in a, inout p, post.ty, 0);
            if placeholder.kind == V_UNKNOWN
                || !encode_ok(in a, inout p, in post, placeholder, in entry)
            {
                return unsupported;
            }
            p.posts.push(Post { name: pm.name, slot: i, pred: post });
        }
    }
    // A shared view of a cell may be one that workers hold: whoever called
    // this function proved the precondition against the contended view
    // (`worker_call`), and nothing here may rely on a cell keeping that
    // content. The entry snapshot, which predicates name, keeps it.
    for i in 0..list_len(in a, f.params) {
        let pm = match a.params.try_get(widen_u64(list_at(in a, f.params, i))) {
            Option::Some(v) => v,
            Option::None => return unsupported,
        };
        if pm.pass != TyPass::In || erased(in a, pm.ty) {
            continue;
        }
        if let Option::Some(l) = fr.locals.try_get(i) {
            let renewed = contend(inout p, l.val, 0);
            let stored = Local { name: l.name, val: renewed };
            if renewed.kind == V_UNKNOWN || !fr.locals.try_set(i, stored) {
                return unsupported;
            }
        }
    }
    Decision::ContractVerified
}

fn fixture_empty_ast() -> Ast {
    Ast {
        types: ChunkSeq::new[TypeNode](), meta: ChunkSeq::new[TypeMeta](),
        adts: ChunkSeq::new[AdtNode](), variants: ChunkSeq::new[VariantNode](), fields: ChunkSeq::new[FieldNode](),
        lists: ChunkSeq::new[ListRef](), pool: ChunkSeq::new[u32](), params: ChunkSeq::new[ParamNode](),
    }
}
fn fixture_list(inout a: Ast, in words: Slice[u32]) -> u32 {
    let first=wrapping_u32(a.pool.len());
    a.pool.extend(in words);
    let at=wrapping_u32(a.lists.len());
    a.lists.push(ListRef {first,len:wrapping_u32(words.len())});
    at
}
fn fixture_list_one(inout a: Ast, word: u32) -> u32 {
    let mut words=ChunkSeq::new[u32](); words.push(word); fixture_list(inout a,in words.as_slice())
}
fn fixture_list_two(inout a: Ast, left: u32, right: u32) -> u32 {
    let mut words=ChunkSeq::new[u32](); words.push(left); words.push(right); fixture_list(inout a,in words.as_slice())
}
fn fixture_type(inout a: Ast, node: TypeNode, s: Shape) -> u32 {
    let ty=wrapping_u32(a.types.len());
    a.types.push(node);
    a.meta.push(TypeMeta {resolved:ty,base_ty:ty,before_ty:ty,after_ty:ty,shape:s,
        erased:false,refined:false,special:0,option_payload:none(),sequence_element:none(),ok:none(),err:none(),
        pred:PRED_NONE,allow_option:true,allow_pred:true,allow_encode:true});
    ty
}
fn fixture_scalar(inout a: Ast, kind:u64,width:u64) -> u32 {
    let name=500+% wrapping_u32(a.types.len());
    fixture_type(inout a,TypeNode {kind:TYPE_NAMED,a:name,b:none(),c:0,d:0},shape(kind,width))
}
fn fixture_tuple(inout a: Ast, in types: Slice[u32]) -> u32 {
    let list=fixture_list(inout a,in types);
    fixture_type(inout a, TypeNode {kind:TYPE_TUPLE,a:list,b:0,c:0,d:0},shape(V_PRODUCT,0))
}
fn fixture_pair_tuple(inout a: Ast,left:u32,right:u32) -> u32 {
    let mut types=ChunkSeq::new[u32]();types.push(left);types.push(right);
    fixture_tuple(inout a,in types.as_slice())
}
fn fixture_struct(inout a: Ast, first:u32,second:u32,left:u32,right:u32) -> u32 {
    let name=1000+% wrapping_u32(a.adts.len());
    let fi=wrapping_u32(a.fields.len());
    a.fields.push(FieldNode {name:left,ty:first,modality:0,temperature:0});
    a.fields.push(FieldNode {name:right,ty:second,modality:0,temperature:0});
    let fields=fixture_list_two(inout a,fi,fi+%1);
    let vi=wrapping_u32(a.variants.len());
    a.variants.push(VariantNode {name,fields,named:true});
    let variants=fixture_list_one(inout a,vi);
    a.adts.push(AdtNode {name,mode:0,generics:none(),variants,is_enum:false,tiled:false,tile_width:0,wire:false,start:0,end:0});
    fixture_type(inout a,TypeNode {kind:TYPE_NAMED,a:name,b:none(),c:0,d:0},shape(V_PRODUCT,0))
}
fn fixture_meta(in a:Ast,ty:u32)->TypeMeta { type_meta(in a,ty) }
fn fixture_types() -> Ast {
    let mut a=fixture_empty_ast();
    let u8ty=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let boolty=fixture_scalar(inout a,KIND_BOOL,1);
    let u16ty=fixture_scalar(inout a,KIND_UNSIGNED,16);
    let i8ty=fixture_scalar(inout a,KIND_SIGNED,8);
    let pair=fixture_struct(inout a,u8ty,u16ty,101,102);
    let outer=fixture_struct(inout a,pair,boolty,201,202);
    let tp=fixture_pair_tuple(inout a,boolty,i8ty);
    let nested=fixture_pair_tuple(inout a,pair,tp);
    let repeated=fixture_pair_tuple(inout a,pair,pair);
    let mut three=ChunkSeq::new[u32](); three.push(u8ty);three.push(boolty);three.push(i8ty);
    let nary=fixture_tuple(inout a,in three.as_slice());
    let empty=ChunkSeq::new[u32]();
    let emptyty=fixture_tuple(inout a,in empty.as_slice());
    let cycleid=wrapping_u32(a.types.len());
    let cycle=fixture_pair_tuple(inout a,boolty,cycleid);
    let badbool=fixture_scalar(inout a,KIND_BOOL,2);
    let zero=fixture_scalar(inout a,KIND_UNSIGNED,0);
    let opaque_ty=fixture_scalar(inout a,V_OPAQUE,0);
    let before_pair=fixture_scalar(inout a,V_PRODUCT,0);
    let mut m=fixture_meta(in a,before_pair);m.before_ty=pair;m.after_ty=pair;
    let _=a.meta.try_set(widen_u64(before_pair),m);
    let ghost=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mg=fixture_meta(in a,ghost);mg.erased=true;
    let _=a.meta.try_set(widen_u64(ghost),mg);
    let refined=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mr=fixture_meta(in a,refined);mr.refined=true;mr.before_ty=u8ty;mr.after_ty=u8ty;mr.resolved=u8ty;
    let _=a.meta.try_set(widen_u64(refined),mr);
    let bad=fixture_scalar(inout a,V_UNKNOWN,0);
    let wide=fixture_scalar(inout a,KIND_UNSIGNED,128);
    let too_wide=fixture_scalar(inout a,KIND_UNSIGNED,129);
    let missing=fixture_type(inout a,TypeNode {kind:TYPE_NAMED,a:9999,b:none(),c:0,d:0},shape(V_PRODUCT,0));
    let alias=fixture_scalar(inout a,V_PRODUCT,0);
    let mut ma=fixture_meta(in a,alias);ma.resolved=outer;let _=a.meta.try_set(widen_u64(alias),ma);
    let subset=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut ms=fixture_meta(in a,subset);ms.base_ty=u8ty;let _=a.meta.try_set(widen_u64(subset),ms);
    let pre=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mp=fixture_meta(in a,pre);mp.pred=PRED_OK;let _=a.meta.try_set(widen_u64(pre),mp);
    let post=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mq=fixture_meta(in a,post);mq.pred=PRED_OK;let _=a.meta.try_set(widen_u64(post),mq);
    let contract=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mc=fixture_meta(in a,contract);mc.before_ty=pre;mc.after_ty=post;let _=a.meta.try_set(widen_u64(contract),mc);
    let deny_pre=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut md=fixture_meta(in a,deny_pre);md.pred=PRED_OK;md.allow_pred=false;let _=a.meta.try_set(widen_u64(deny_pre),md);
    let deny_post=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mz=fixture_meta(in a,deny_post);mz.pred=PRED_OK;mz.allow_encode=false;let _=a.meta.try_set(widen_u64(deny_post),mz);
    let badcontract=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mb=fixture_meta(in a,badcontract);mb.before_ty=pre;mb.after_ty=deny_post;let _=a.meta.try_set(widen_u64(badcontract),mb);
    let malformed=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut mm=fixture_meta(in a,malformed);mm.pred=PRED_BAD;let _=a.meta.try_set(widen_u64(malformed),mm);
    a
}
fn fixture_prover(budget:u64,next:u64,pending:bool,wire_prefix:bool) -> Prover {
    let mut p=Prover {
        ctx:Context {g:Builder {inputs:budget},next,falsity:2},
        wires:ChunkSeq::new[u64](),kids:ChunkSeq::new[Val](),labels:ChunkSeq::new[u32](),
        pending_kids:ChunkSeq::new[Val](),pending_labels:ChunkSeq::new[u32](),
        posts:ChunkSeq::new[Post](),seen:ChunkSeq::new[Local](),
    };
    if pending { p.pending_kids.push(Val {kind:KIND_BOOL,width:1,at:90});p.pending_labels.push(90); }
    if wire_prefix { p.wires.push(100);p.wires.push(102); }
    p
}
fn fixture_record_val(inout words:ChunkSeq[u64],v:Val) {
    words.push(v.kind); words.push(v.width); words.push(v.at);
}
fn fixture_record_pool(inout words:ChunkSeq[u64],in p:Prover) {
    words.push(p.ctx.next);words.push(p.wires.len());words.extend(in p.wires.as_slice());
    words.push(p.kids.len());
    for i in 0..p.kids.len() {fixture_record_val(inout words,p.kids.try_get(i).unwrap_or(unknown()));}
    words.push(p.labels.len());
    for i in 0..p.labels.len() {words.push(widen_u64(p.labels.try_get(i).unwrap_or(none())));}
    words.push(p.pending_kids.len());
    for i in 0..p.pending_kids.len() {fixture_record_val(inout words,p.pending_kids.try_get(i).unwrap_or(unknown()));}
    words.push(p.pending_labels.len());
    for i in 0..p.pending_labels.len() {words.push(widen_u64(p.pending_labels.try_get(i).unwrap_or(none())));}
}
fn fixture_record_locals(inout words:ChunkSeq[u64],in locals:Slice[Local]) {
    words.push(locals.len());
    for i in 0..locals.len() {
        let item=locals.try_get(i).unwrap_or(Local {name:none(),val:unknown()});
        words.push(widen_u64(item.name));fixture_record_val(inout words,item.val);
    }
}
fn fixture_record_setup(inout words:ChunkSeq[u64],in p:Prover,in fr:Frame,in entry:ChunkSeq[Local]) {
    fixture_record_pool(inout words,in p);
    fixture_record_locals(inout words,in entry.as_slice());
    fixture_record_locals(inout words,in fr.locals.as_slice());
    words.push(fr.reach);
    words.push(p.posts.len());
    for i in 0..p.posts.len() {
        if let Option::Some(post)=p.posts.try_get(i) {words.push(widen_u64(post.name));words.push(post.slot);words.push(post.pred.state);words.push(widen_u64(post.pred.ty));}
    }
    fixture_record_locals(inout words,in p.seen.as_slice());
}
fn fixture_decision(d:Decision)->u64 { match d { Decision::ContractVerified=>1, _=>0 } }
fn observe_fresh(ty:u32,depth:u64,budget:u64,next:u64,pending:bool,wire_prefix:bool)->ChunkSeq[u64] {
    let a=fixture_types();
    let mut p=fixture_prover(budget,next,pending,wire_prefix);
    let v=fresh_typed(in a,inout p,ty,depth);
    let mut words=ChunkSeq::new[u64]();
    fixture_record_val(inout words,v);
    fixture_record_pool(inout words,in p);
    words
}
const PARAM_ROW_WORDS:u64=3;
fn observe_entry(in rows:Slice[u32],budget:u64,next:u64,setup:bool,pending:bool,wire_prefix:bool)->ChunkSeq[u64] {
    let mut a=fixture_types();
    let mut names=ChunkSeq::new[u32]();
    for i in 0..rows.len()/PARAM_ROW_WORDS {
        let at=i*% PARAM_ROW_WORDS;
        let ty=rows.try_get(at).unwrap_or(none());
        let pass=wrapping_u8(widen_u64(rows.try_get(at+%1).unwrap_or(4)));
        let name=rows.try_get(at+%2).unwrap_or(none());
        names.push(wrapping_u32(a.params.len()));
        a.params.push(ParamNode {name,pass,projections:0,projection_passes:0,ty,start:0,end:0});
    }
    let params=fixture_list(inout a,in names.as_slice());
    let f=FnNode {name:1,fip:false,generics:none(),params,result:0,effects:none(),body:0,start:0,end:0};
    let mut p=fixture_prover(budget,next,pending,wire_prefix);
    let mut entry=ChunkSeq::new[Local]();
    let mut fr=Frame {locals:ChunkSeq::new[Local](),reach:truth(in p.ctx)};
    let d=init_parameters(in a,f,inout p,inout entry,inout fr);
    let mut result=ChunkSeq::new[u64]();
    result.push(fixture_decision(d));
    if setup && fixture_decision(d)==1 {
        let next_d=setup_parameters(in a,f,inout p,in entry,inout fr);
        result.push(fixture_decision(next_d));
    } else { result.push(2); }
    fixture_record_setup(inout result,in p,in fr,in entry);
    result
}
// u8 atomic bit range
fn fresh_case_0() -> bool {
    let observed=observe_fresh(0u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;21]=[1u64, 8u64, 0u64, 8u64, 8u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// bool one input
fn fresh_case_1() -> bool {
    let observed=observe_fresh(1u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;14]=[0u64, 1u64, 0u64, 1u64, 1u64, 2u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// u16 nonzero cursor prefix
fn fresh_case_2() -> bool {
    let observed=observe_fresh(2u32,0u64,100u64,7u64,true,true);
    let expected:[u64;31]=[1u64, 16u64, 2u64, 23u64, 18u64, 100u64, 102u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// i8 signed kind
fn fresh_case_3() -> bool {
    let observed=observe_fresh(3u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;21]=[2u64, 8u64, 0u64, 8u64, 8u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// named binary pair
fn fresh_case_4() -> bool {
    let observed=observe_fresh(4u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;45]=[7u64, 2u64, 0u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// nested named pair
fn fresh_case_5() -> bool {
    let observed=observe_fresh(5u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;54]=[7u64, 2u64, 2u64, 25u64, 25u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 4u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 7u64, 2u64, 0u64, 0u64, 1u64, 24u64, 4u64, 101u64, 102u64, 201u64, 202u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// binary tuple ordinal
fn fresh_case_6() -> bool {
    let observed=observe_fresh(6u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;30]=[7u64, 2u64, 0u64, 9u64, 9u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 2u64, 0u64, 1u64, 0u64, 2u64, 8u64, 1u64, 2u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// nested mixed tuple
fn fresh_case_7() -> bool {
    let observed=observe_fresh(7u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;70]=[7u64, 2u64, 4u64, 33u64, 33u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 6u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 0u64, 1u64, 24u64, 2u64, 8u64, 25u64, 7u64, 2u64, 0u64, 7u64, 2u64, 2u64, 6u64, 101u64, 102u64, 4294967295u64, 4294967295u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// repeated binary product distinct occurrence
fn fresh_case_8() -> bool {
    let observed=observe_fresh(8u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;85]=[7u64, 2u64, 4u64, 48u64, 48u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 68u64, 70u64, 72u64, 74u64, 76u64, 78u64, 80u64, 82u64, 84u64, 86u64, 88u64, 90u64, 92u64, 94u64, 96u64, 6u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 1u64, 8u64, 24u64, 1u64, 16u64, 32u64, 7u64, 2u64, 0u64, 7u64, 2u64, 2u64, 6u64, 101u64, 102u64, 101u64, 102u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// nary source outside binary proof
fn fresh_case_9() -> bool {
    let observed=observe_fresh(9u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;42]=[7u64, 3u64, 0u64, 17u64, 17u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 3u64, 1u64, 8u64, 0u64, 0u64, 1u64, 8u64, 2u64, 8u64, 9u64, 3u64, 4294967295u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// empty product refused
fn fresh_case_10() -> bool {
    let observed=observe_fresh(10u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// cyclic tuple depth refusal
fn fresh_case_11() -> bool {
    let observed=observe_fresh(11u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;19]=[5u64, 0u64, 0u64, 6u64, 6u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// boolean invalid width
fn fresh_case_12() -> bool {
    let observed=observe_fresh(12u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// zero word width
fn fresh_case_13() -> bool {
    let observed=observe_fresh(13u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// opaque outside scalar proof
fn fresh_case_14() -> bool {
    let observed=observe_fresh(14u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[8u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// resolved alias outer
fn fresh_case_15() -> bool {
    let observed=observe_fresh(22u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;54]=[7u64, 2u64, 2u64, 25u64, 25u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 4u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 7u64, 2u64, 0u64, 0u64, 1u64, 24u64, 4u64, 101u64, 102u64, 201u64, 202u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// base refinement leaf
fn fresh_case_16() -> bool {
    let observed=observe_fresh(23u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;21]=[1u64, 8u64, 0u64, 8u64, 8u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// maximum word width
fn fresh_case_17() -> bool {
    let observed=observe_fresh(19u32,0u64,128u64,0u64,true,false);
    let expected:[u64;141]=[1u64, 128u64, 0u64, 128u64, 128u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 68u64, 70u64, 72u64, 74u64, 76u64, 78u64, 80u64, 82u64, 84u64, 86u64, 88u64, 90u64, 92u64, 94u64, 96u64, 98u64, 100u64, 102u64, 104u64, 106u64, 108u64, 110u64, 112u64, 114u64, 116u64, 118u64, 120u64, 122u64, 124u64, 126u64, 128u64, 130u64, 132u64, 134u64, 136u64, 138u64, 140u64, 142u64, 144u64, 146u64, 148u64, 150u64, 152u64, 154u64, 156u64, 158u64, 160u64, 162u64, 164u64, 166u64, 168u64, 170u64, 172u64, 174u64, 176u64, 178u64, 180u64, 182u64, 184u64, 186u64, 188u64, 190u64, 192u64, 194u64, 196u64, 198u64, 200u64, 202u64, 204u64, 206u64, 208u64, 210u64, 212u64, 214u64, 216u64, 218u64, 220u64, 222u64, 224u64, 226u64, 228u64, 230u64, 232u64, 234u64, 236u64, 238u64, 240u64, 242u64, 244u64, 246u64, 248u64, 250u64, 252u64, 254u64, 256u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// oversized word width
fn fresh_case_18() -> bool {
    let observed=observe_fresh(20u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// missing named declaration
fn fresh_case_19() -> bool {
    let observed=observe_fresh(21u32,0u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// input budget exact
fn fresh_case_20() -> bool {
    let observed=observe_fresh(4u32,0u64,24u64,0u64,true,false);
    let expected:[u64;45]=[7u64, 2u64, 0u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// input budget shortage after first child
fn fresh_case_21() -> bool {
    let observed=observe_fresh(4u32,0u64,23u64,0u64,true,false);
    let expected:[u64;21]=[5u64, 0u64, 0u64, 8u64, 8u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// input budget shortage nested
fn fresh_case_22() -> bool {
    let observed=observe_fresh(5u32,0u64,24u64,0u64,true,false);
    let expected:[u64;45]=[5u64, 0u64, 0u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// nonwrapping input counter
fn fresh_case_23() -> bool {
    let observed=observe_fresh(0u32,0u64,18446744073709551615u64,18446744073709551612u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 18446744073709551612u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// product depth exact refusal
fn fresh_case_24() -> bool {
    let observed=observe_fresh(4u32,6u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// product depth last level
fn fresh_case_25() -> bool {
    let observed=observe_fresh(4u32,5u64,4096u64,0u64,true,false);
    let expected:[u64;45]=[7u64, 2u64, 0u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// nested depth refusal partial
fn fresh_case_26() -> bool {
    let observed=observe_fresh(5u32,5u64,4096u64,0u64,true,false);
    let expected:[u64;13]=[5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// prefix-free product
fn fresh_case_27() -> bool {
    let observed=observe_fresh(4u32,0u64,4096u64,0u64,false,false);
    let expected:[u64;41]=[7u64, 2u64, 0u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// empty entry
fn fresh_case_28() -> bool {
    let mut rows=ChunkSeq::new[u32]();

    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;17]=[1u64, 2u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 0u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// all admitted modes
fn fresh_case_29() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(4u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(5u32);
    rows.push(1u32);
    rows.push(20u32);
    rows.push(6u32);
    rows.push(2u32);
    rows.push(30u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;131]=[1u64, 2u64, 58u64, 58u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 68u64, 70u64, 72u64, 74u64, 76u64, 78u64, 80u64, 82u64, 84u64, 86u64, 88u64, 90u64, 92u64, 94u64, 96u64, 98u64, 100u64, 102u64, 104u64, 106u64, 108u64, 110u64, 112u64, 114u64, 116u64, 8u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 1u64, 8u64, 24u64, 1u64, 16u64, 32u64, 7u64, 2u64, 2u64, 0u64, 1u64, 48u64, 0u64, 1u64, 49u64, 2u64, 8u64, 50u64, 8u64, 101u64, 102u64, 101u64, 102u64, 201u64, 202u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 3u64, 10u64, 7u64, 2u64, 0u64, 20u64, 7u64, 2u64, 4u64, 30u64, 7u64, 2u64, 6u64, 3u64, 10u64, 7u64, 2u64, 0u64, 20u64, 7u64, 2u64, 4u64, 30u64, 7u64, 2u64, 6u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// ghost unit with out ignored
fn fresh_case_30() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(16u32);
    rows.push(3u32);
    rows.push(10u32);
    rows.push(4u32);
    rows.push(1u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;65]=[1u64, 2u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 4u64, 0u64, 0u64, 20u64, 7u64, 2u64, 0u64, 2u64, 10u64, 4u64, 0u64, 0u64, 20u64, 7u64, 2u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// refined inout refusal after first
fn fresh_case_31() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(0u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(17u32);
    rows.push(1u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;33]=[0u64, 2u64, 8u64, 8u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 1u64, 10u64, 1u64, 8u64, 0u64, 1u64, 10u64, 1u64, 8u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// out blocked after first
fn fresh_case_32() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(4u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(0u32);
    rows.push(3u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;57]=[0u64, 2u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 1u64, 10u64, 7u64, 2u64, 0u64, 1u64, 10u64, 7u64, 2u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// escrow mode blocked
fn fresh_case_33() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(0u32);
    rows.push(4u32);
    rows.push(10u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;17]=[0u64, 2u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 0u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// unsupported type
fn fresh_case_34() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(18u32);
    rows.push(0u32);
    rows.push(10u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;17]=[0u64, 2u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 0u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// missing type row
fn fresh_case_35() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(999u32);
    rows.push(0u32);
    rows.push(10u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;17]=[0u64, 2u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 0u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// before wrapper pair
fn fresh_case_36() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(15u32);
    rows.push(1u32);
    rows.push(10u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;57]=[1u64, 2u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 1u64, 10u64, 7u64, 2u64, 0u64, 1u64, 10u64, 7u64, 2u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// alias and subset row
fn fresh_case_37() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(22u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(23u32);
    rows.push(2u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;82]=[1u64, 2u64, 33u64, 33u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 4u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 7u64, 2u64, 0u64, 0u64, 1u64, 24u64, 4u64, 101u64, 102u64, 201u64, 202u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 7u64, 2u64, 2u64, 20u64, 1u64, 8u64, 25u64, 2u64, 10u64, 7u64, 2u64, 2u64, 20u64, 1u64, 8u64, 25u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// duplicate lexical names retained
fn fresh_case_38() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(0u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(4u32);
    rows.push(1u32);
    rows.push(10u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,false,true,false);
    let expected:[u64;73]=[1u64, 2u64, 32u64, 32u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 2u64, 1u64, 8u64, 8u64, 1u64, 16u64, 16u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 1u64, 8u64, 0u64, 10u64, 7u64, 2u64, 0u64, 2u64, 10u64, 1u64, 8u64, 0u64, 10u64, 7u64, 2u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// later fresh budget refusal preserves first row
fn fresh_case_39() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(4u32);
    rows.push(1u32);
    rows.push(10u32);
    rows.push(5u32);
    rows.push(0u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),25u64,0u64,false,true,false);
    let expected:[u64;57]=[0u64, 2u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 1u64, 10u64, 7u64, 2u64, 0u64, 1u64, 10u64, 7u64, 2u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup ordinary no cells
fn fresh_case_40() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(4u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(5u32);
    rows.push(1u32);
    rows.push(20u32);
    rows.push(6u32);
    rows.push(2u32);
    rows.push(30u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;131]=[1u64, 1u64, 58u64, 58u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 68u64, 70u64, 72u64, 74u64, 76u64, 78u64, 80u64, 82u64, 84u64, 86u64, 88u64, 90u64, 92u64, 94u64, 96u64, 98u64, 100u64, 102u64, 104u64, 106u64, 108u64, 110u64, 112u64, 114u64, 116u64, 8u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 1u64, 8u64, 24u64, 1u64, 16u64, 32u64, 7u64, 2u64, 2u64, 0u64, 1u64, 48u64, 0u64, 1u64, 49u64, 2u64, 8u64, 50u64, 8u64, 101u64, 102u64, 101u64, 102u64, 201u64, 202u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 3u64, 10u64, 7u64, 2u64, 0u64, 20u64, 7u64, 2u64, 4u64, 30u64, 7u64, 2u64, 6u64, 3u64, 10u64, 7u64, 2u64, 0u64, 20u64, 7u64, 2u64, 4u64, 30u64, 7u64, 2u64, 6u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup pre and post same snapshot
fn fresh_case_41() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(26u32);
    rows.push(1u32);
    rows.push(10u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;77]=[1u64, 1u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 3u64, 1u64, 10u64, 0u64, 1u64, 25u64, 4u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup pre false
fn fresh_case_42() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(27u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(0u32);
    rows.push(1u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;57]=[1u64, 0u64, 16u64, 16u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 3u64, 0u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup encode refusal preserves entry
fn fresh_case_43() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(29u32);
    rows.push(1u32);
    rows.push(10u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;73]=[1u64, 0u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 3u64, 0u64, 4u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup malformed predicate
fn fresh_case_44() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(30u32);
    rows.push(0u32);
    rows.push(10u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;33]=[1u64, 0u64, 8u64, 8u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 1u64, 10u64, 1u64, 8u64, 0u64, 1u64, 10u64, 1u64, 8u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup ghost plus valid
fn fresh_case_45() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(16u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(4u32);
    rows.push(1u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;65]=[1u64, 1u64, 24u64, 24u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 2u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 2u64, 101u64, 102u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 4u64, 0u64, 0u64, 20u64, 7u64, 2u64, 0u64, 2u64, 10u64, 4u64, 0u64, 0u64, 20u64, 7u64, 2u64, 0u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// setup post placeholder budget refusal
fn fresh_case_46() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(26u32);
    rows.push(1u32);
    rows.push(10u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),16u64,0u64,true,true,false);
    let expected:[u64;57]=[1u64, 0u64, 16u64, 16u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 0u64, 0u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64, 3u64, 0u64, 2u64, 10u64, 1u64, 8u64, 0u64, 20u64, 1u64, 8u64, 8u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}

// all fresh occurrences independent
fn fresh_case_47() -> bool {
    let mut rows=ChunkSeq::new[u32]();
    rows.push(8u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(8u32);
    rows.push(1u32);
    rows.push(20u32);
    let observed=observe_entry(in rows.as_slice(),4096u64,0u64,true,true,false);
    let expected:[u64;177]=[1u64, 1u64, 96u64, 96u64, 2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64, 18u64, 20u64, 22u64, 24u64, 26u64, 28u64, 30u64, 32u64, 34u64, 36u64, 38u64, 40u64, 42u64, 44u64, 46u64, 48u64, 50u64, 52u64, 54u64, 56u64, 58u64, 60u64, 62u64, 64u64, 66u64, 68u64, 70u64, 72u64, 74u64, 76u64, 78u64, 80u64, 82u64, 84u64, 86u64, 88u64, 90u64, 92u64, 94u64, 96u64, 98u64, 100u64, 102u64, 104u64, 106u64, 108u64, 110u64, 112u64, 114u64, 116u64, 118u64, 120u64, 122u64, 124u64, 126u64, 128u64, 130u64, 132u64, 134u64, 136u64, 138u64, 140u64, 142u64, 144u64, 146u64, 148u64, 150u64, 152u64, 154u64, 156u64, 158u64, 160u64, 162u64, 164u64, 166u64, 168u64, 170u64, 172u64, 174u64, 176u64, 178u64, 180u64, 182u64, 184u64, 186u64, 188u64, 190u64, 192u64, 12u64, 1u64, 8u64, 0u64, 1u64, 16u64, 8u64, 1u64, 8u64, 24u64, 1u64, 16u64, 32u64, 7u64, 2u64, 0u64, 7u64, 2u64, 2u64, 1u64, 8u64, 48u64, 1u64, 16u64, 56u64, 1u64, 8u64, 72u64, 1u64, 16u64, 80u64, 7u64, 2u64, 6u64, 7u64, 2u64, 8u64, 12u64, 101u64, 102u64, 101u64, 102u64, 4294967295u64, 4294967295u64, 101u64, 102u64, 101u64, 102u64, 4294967295u64, 4294967295u64, 1u64, 0u64, 1u64, 90u64, 1u64, 90u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 3u64, 0u64, 0u64];
    if observed.len()!=expected.len() {return false;}
    for j in 0..expected.len() { if observed.try_get(j)!=Option::Some(expected[j]) {return false;} }
    true
}
fn main() -> i32 {
    if !fresh_case_0() {return 100;}
    if !fresh_case_1() {return 101;}
    if !fresh_case_2() {return 102;}
    if !fresh_case_3() {return 103;}
    if !fresh_case_4() {return 104;}
    if !fresh_case_5() {return 105;}
    if !fresh_case_6() {return 106;}
    if !fresh_case_7() {return 107;}
    if !fresh_case_8() {return 108;}
    if !fresh_case_9() {return 109;}
    if !fresh_case_10() {return 110;}
    if !fresh_case_11() {return 111;}
    if !fresh_case_12() {return 112;}
    if !fresh_case_13() {return 113;}
    if !fresh_case_14() {return 114;}
    if !fresh_case_15() {return 115;}
    if !fresh_case_16() {return 116;}
    if !fresh_case_17() {return 117;}
    if !fresh_case_18() {return 118;}
    if !fresh_case_19() {return 119;}
    if !fresh_case_20() {return 120;}
    if !fresh_case_21() {return 121;}
    if !fresh_case_22() {return 122;}
    if !fresh_case_23() {return 123;}
    if !fresh_case_24() {return 124;}
    if !fresh_case_25() {return 125;}
    if !fresh_case_26() {return 126;}
    if !fresh_case_27() {return 127;}
    if !fresh_case_28() {return 128;}
    if !fresh_case_29() {return 129;}
    if !fresh_case_30() {return 130;}
    if !fresh_case_31() {return 131;}
    if !fresh_case_32() {return 132;}
    if !fresh_case_33() {return 133;}
    if !fresh_case_34() {return 134;}
    if !fresh_case_35() {return 135;}
    if !fresh_case_36() {return 136;}
    if !fresh_case_37() {return 137;}
    if !fresh_case_38() {return 138;}
    if !fresh_case_39() {return 139;}
    if !fresh_case_40() {return 140;}
    if !fresh_case_41() {return 141;}
    if !fresh_case_42() {return 142;}
    if !fresh_case_43() {return 143;}
    if !fresh_case_44() {return 144;}
    if !fresh_case_45() {return 145;}
    if !fresh_case_46() {return 146;}
    if !fresh_case_47() {return 147;}
    42
}
```
