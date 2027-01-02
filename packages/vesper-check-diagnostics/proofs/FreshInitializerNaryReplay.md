# Actual n-ary complete-state source fixture

Copy the exact block below to NaryReplay.ves. See [FreshInitializerNaryProof.md](FreshInitializerNaryProof.md).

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

// Standalone bounded ordinary n-ary construction. The oracle computes
// cursor, row kinds/widths/offsets and wires independently from inputs.
const NARY_CASE_MAX:u64=257;
fn nary_source_case(count:u64,budget:u64)->bool {
    let mut a=fixture_empty_ast();
    let bt=fixture_scalar(inout a,KIND_BOOL,1);
    let ut=fixture_scalar(inout a,KIND_UNSIGNED,8);
    let mut elems=ChunkSeq::new[u32]();
    for i in 0..count { elems.push(if i % 2 == 0 {bt}else{ut}); }
    let ty=fixture_tuple(inout a,in elems.as_slice());
    let mut p=fixture_prover(budget,7,true,true);
    let v=fresh_typed(in a,inout p,ty,0);
    let mut expected_cursor=7u64;
    let mut completed=0u64;
    for i in 0..count {
        let width=if i%2==0 {1u64}else{8u64};
        if expected_cursor+%width>budget {break;}
        expected_cursor=expected_cursor+%width;
        completed=completed+%1;
    }
    let admitted=completed==count && count>0 && count<=MAX_KIDS;
    if p.ctx.next!=expected_cursor || p.wires.len()!=expected_cursor-%7+%2
        || p.wires.try_get(0)!=Option::Some(100)
        || p.wires.try_get(1)!=Option::Some(102)
        || p.pending_kids.len()!=1 || p.pending_labels.len()!=1
        || p.pending_labels.try_get(0)!=Option::Some(90) {return false;}
    let pending=p.pending_kids.try_get(0).unwrap_or(unknown());
    if pending.kind!=KIND_BOOL || pending.width!=1 || pending.at!=90 {return false;}
    for i in 0..expected_cursor-%7 {
        if p.wires.try_get(i+%2)!=Option::Some((i+%8)*%2) {return false;}
    }
    if !admitted {
        return v.kind==V_UNKNOWN && v.width==0 && v.at==0 && p.kids.len()==0 && p.labels.len()==0;
    }
    if v.kind!=V_PRODUCT || v.width!=count || v.at!=0 || p.kids.len()!=count || p.labels.len()!=count {return false;}
    let mut at=2u64;
    for i in 0..count {
        let kind=if i%2==0 {KIND_BOOL}else{KIND_UNSIGNED};
        let width=if i%2==0 {1u64}else{8u64};
        let observed=kid(in p,v,i);
        if observed.kind!=kind || observed.width!=width || observed.at!=at
            || p.labels.try_get(i)!=Option::Some(none()) {return false;}
        at=at+%width;
    }
    kid(in p,v,count).kind==V_UNKNOWN
}
fn nary_store_guard()->bool {
    let mut p=fixture_prover(4096,7,true,true);
    let item=Val{kind:KIND_BOOL,width:1,at:90};
    for _ in 0..MAX_STORE {p.kids.push(item);p.labels.push(none());}
    p.pending_kids.push(item);p.pending_labels.push(77);
    let ok=make_product(inout p,1);
    if ok.kind!=V_PRODUCT || ok.width!=1 || ok.at!=MAX_STORE || p.kids.len()!=MAX_STORE+%1
        || p.labels.len()!=MAX_STORE+%1 || p.labels.try_get(MAX_STORE)!=Option::Some(77)
        || p.pending_kids.len()!=1 || p.pending_labels.len()!=1 {return false;}
    p.pending_kids.push(item);p.pending_labels.push(88);
    let refused=make_product(inout p,1);
    refused.kind==V_UNKNOWN && p.kids.len()==MAX_STORE+%1 && p.labels.len()==MAX_STORE+%1
        && p.pending_kids.len()==1 && p.pending_labels.len()==1
        && p.pending_labels.try_get(0)==Option::Some(90)
}
fn nary_neighbor_read()->bool {
    let mut p=fixture_prover(4096,7,true,true);
    let item=Val{kind:KIND_BOOL,width:1,at:90};
    p.pending_kids.push(item);p.pending_labels.push(none());
    let first=make_product(inout p,1);
    p.pending_kids.push(Val{kind:KIND_UNSIGNED,width:8,at:5});p.pending_labels.push(none());
    let second=make_product(inout p,1);
    first.kind==V_PRODUCT && second.kind==V_PRODUCT && first.at==0 && second.at==1
        && kid(in p,first,0).kind==KIND_BOOL && kid(in p,second,0).kind==KIND_UNSIGNED
        && kid(in p,first,1).kind==V_UNKNOWN
}
fn main()->i32 {
    if !nary_source_case(0,4096){return 100;}
    if !nary_source_case(1,4096){return 101;}
    if !nary_source_case(2,4096){return 102;}
    if !nary_source_case(3,4096){return 103;}
    if !nary_source_case(7,4096){return 104;}
    if !nary_source_case(16,4096){return 105;}
    if !nary_source_case(255,4096){return 106;}
    if !nary_source_case(256,4096){return 107;}
    if !nary_source_case(NARY_CASE_MAX,4096){return 108;}
    if !nary_source_case(3,16){return 109;}
    if !nary_store_guard(){return 110;}
    if !nary_neighbor_read(){return 111;}
    42
}
```
