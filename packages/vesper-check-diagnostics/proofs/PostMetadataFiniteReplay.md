# Finite source post-metadata replay

The small source core contains the original selected source contract functions and finite row adapters. Save its exact contents as Metadata.ves with the final newline. Its SHA-256 is `3ca87374a67e4073ba698e3232ff4faa91c9bd985f8542a4a8c6874141dab315`.

Check it with `vesper check Metadata.ves`. Generate Metadata.lean with `vesper emit Metadata.ves --emit lean -o Metadata.lean`. The exact generated SHA-256 is `0889b8fa59a517a4424088afd8599ed8da1ef02e6d1588ebda88046927d2e114`. The emitted partial Shape result requires a type-only `Nonempty Shape` instance; the proof replay instructions in [PostMetadataSourceProof.md](PostMetadataSourceProof.md) give the single insertion and the reverse byte check.

The separate table replay contains the identical finite source functions and the eight selected rows from [the actual native parsed observer](PostMetadataObserverReplay.md). Save the full table replay contents as Replay.ves, including its final newline. SHA-256 `a40ec32974ca3e83767fbc9d8a29f68f12887f19c3c734ee6328d4750ad6b308`. Check, evaluate, JIT, and build it without optimization with the same pinned compiler. Expected evaluator/JIT output and native exit status are 42. The case-specific exits 100 through 103 identify a discrepant selected metadata row.

## Metadata.ves

```vesper
// Finite metadata projection: actual selected source functions from source_proof/
// source_contracts; finite rows populated by real native AST observation.
pub const TYPE_NAMED: u8 = 1;
pub const TYPE_TUPLE: u8 = 2;
pub const TYPE_PART_I_EXPR: u8 = 7;
pub const STRONG_UPDATE_TYPE_NAME: Str = "$strong_update";
pub const SUBSET_REFINEMENT_TYPE_NAME: Str = "$subset_refinement";
pub const EX_BINARY: u8 = 11;
pub const EX_NAME: u8 = 2;
pub const ABSENT_CHILD: u32 = 4294967295;
const EQUAL:Str="==";
pub copy struct TypeNode {
    kind: u8,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

pub copy struct ExprNode {
    kind: u8,
    start: u32,
    end: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
}

pub copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}
copy struct TypeAliasNode {name:u32,params:u32,ty:u32}
copy struct AdtNode {name:u32,is_enum:bool,generics:u32,variants:u32}
copy struct ListRef {first:u32,len:u32}
copy struct NameRow {first:u64,len:u64}
struct Ast {
    names:ChunkSeq[NameRow],
    name_bytes:ChunkSeq[u8],
    types:ChunkSeq[TypeNode],
    exprs:ChunkSeq[ExprNode],
    type_aliases:ChunkSeq[TypeAliasNode],
    adts:ChunkSeq[AdtNode],
    lists:ChunkSeq[ListRef],
    pool:ChunkSeq[u32],
    suffixes:ChunkSeq[u32],
}
fn none()->u32 {ABSENT_CHILD}
// Exact finite row reads; missing-row defaults follow the actual AST accessor.
fn list_len(in a:Ast,list:u32)->u64 {
    match a.lists.try_get(widen_u64(list)){Option::Some(r)=>widen_u64(r.len),Option::None=>0}
}
fn list_at(in a:Ast,list:u32,i:u64)->u32 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r)=>match a.pool.try_get(widen_u64(r.first)+%i){Option::Some(v)=>v,Option::None=>none()},
        Option::None=>none(),
    }
}
fn type_at(in a:Ast,i:u32)->TypeNode {
    a.types.try_get(widen_u64(i)).unwrap_or(TypeNode{kind:0,a:0,b:0,c:0,d:0})
}
fn type_name(in a:Ast,t:u32)->u32 {
    let n=type_at(in a,t);if n.kind==1{n.a}else{none()}
}
fn expr_at(in a:Ast,i:u32)->ExprNode {
    a.exprs.try_get(widen_u64(i)).unwrap_or(ExprNode{kind:0,start:0,end:0,a:0,b:0,c:0,d:0,e:0})
}
fn fold_integer_suffix_kind(in a:Ast,i:u32)->Option[u32]{
    let value=a.suffixes.try_get(widen_u64(i)).unwrap_or(none());
    if value==none(){Option::None}else{Option::Some(value)}
}
// Actual interner semantics for a finite observed table: byte identity
// and the corresponding source raw ID are obtained from the same rows.
// Native observer validates complete actual lookup/resolve roundtrip.
fn row_spells(in a:Ast,row:NameRow,in text:Str)->bool{
    let bytes=text.as_bytes();
    if row.len!=bytes.len() || row.first+%row.len<row.first || row.first+%row.len>a.name_bytes.len(){return false;}
    for i in 0..row.len {
        if a.name_bytes.try_get(row.first+%i)!=bytes.try_get(i){return false;}
    }
    true
}
fn lookup_name(in a:Ast,in text:Str)->Option[u32]{
    for i in 0..a.names.len(){
        if let Option::Some(row)=a.names.try_get(i){
            if row_spells(in a,row,in text){return Option::Some(wrapping_u32(i));}
        }
    }
    Option::None
}
const KIND_BOOL:u64=0;
const KIND_UNSIGNED:u64=1;
const KIND_SIGNED:u64=2;
const PACKED_OPTION_ARGS:u32=2;
const SEQUENCE_NAME:Str="ChunkSeq";
const MAGIC:u64=73819044217;

const BOOL_NAME: Str = "bool";
const STR_NAME: Str = "Str";
const F32_NAME: Str = "f32";
const F64_NAME: Str = "f64";
const U8_NAME: Str = "u8";
const USIZE_NAME: Str = "usize";
const ISIZE_NAME: Str = "isize";
const U16_NAME: Str = "u16";
const U32_NAME: Str = "u32";
const U64_NAME: Str = "u64";
const I8_NAME: Str = "i8";
const I16_NAME: Str = "i16";
const I32_NAME: Str = "i32";
const I64_NAME: Str = "i64";
const U128_NAME: Str = "u128";
const I128_NAME: Str = "i128";
const BYTE_BITS: u64 = 8;
const HALF_BITS: u64 = 16;
const SINGLE_BITS: u64 = 32;
const DOUBLE_BITS: u64 = 64;
const QUAD_BITS: u64 = 128;
const SUBSET_ARGS: u64 = 3;
const PREDICATE_ARG: u64 = 2;
const BINDER_ARG: u64 = 1;
const ALIAS_DEPTH: u64 = 8;
const V_UNKNOWN: u64 = 5;
const V_PRODUCT: u64 = 7;
const V_OPAQUE: u64 = 8;
const PRODUCT_DEPTH: u64 = 6;
const MAX_STORE: u64 = 65536;
const OPTION_NAME: Str = "Option";
const RESULT_NAME: Str = "Result";
pub const RESULT_ARGS: u64 = 2;
const RESULT_OK_ARG: u64 = 0;
const RESULT_ERR_ARG: u64 = 1;
const ATOMIC_TYPE: Str = "Atomic";
const CELL_ARGS: u64 = 1;
const BOX_ARGS: u64 = 1;
const BOX_TYPE: Str = "Box";
const PRED_NONE: u64 = 0;
const PRED_OK: u64 = 1;
const PRED_BAD: u64 = 2;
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

copy struct EnumInfo {
    at: u64,
    name: u32,
    args: u32,
}

pub fn named(in a: Ast, name: u32, in spelling: Str) -> bool {
    match lookup_name(in a, in spelling) {
        Option::Some(s) => s == name,
        Option::None => false,
    }
}

pub fn base(in a: Ast, ty: u32) -> u32 {
    if named(in a, type_name(in a, ty), in SUBSET_REFINEMENT_TYPE_NAME) {
        list_at(in a, type_at(in a, ty).b, 0)
    } else {
        ty
    }
}

pub fn before(in a: Ast, ty: u32) -> u32 {
    if named(in a, type_name(in a, ty), in STRONG_UPDATE_TYPE_NAME) {
        list_at(in a, type_at(in a, ty).b, 0)
    } else {
        ty
    }
}

pub fn after(in a: Ast, ty: u32) -> u32 {
    if before(in a, ty) != ty {
        list_at(in a, type_at(in a, ty).b, 1)
    } else {
        ty
    }
}

pub fn resolve(in a: Ast, ty: u32) -> u32 {
    let mut current = ty;
    for step in 0..ALIAS_DEPTH {
        let node = type_at(in a, current);
        if node.kind != TYPE_NAMED || list_len(in a, node.b) != 0 {
            break;
        }
        let mut next = current;
        for i in 0..a.type_aliases.len() {
            if let Option::Some(alias) = a.type_aliases.try_get(i) {
                if alias.name == node.a && list_len(in a, alias.params) == 0 {
                    next = alias.ty;
                }
            }
        }
        if next == current {
            break;
        }
        current = next;
    }
    current
}

fn shape(kind: u64, width: u64) -> Shape {
    Shape { kind, width }
}

fn unknown_shape() -> Shape {
    shape(V_UNKNOWN, 0)
}

fn typed(s: Shape) -> bool {
    s.kind == KIND_BOOL || s.kind == KIND_UNSIGNED || s.kind == KIND_SIGNED
}

fn leaf(s: Shape) -> bool {
    typed(s) || s.kind == V_OPAQUE
}

fn integer(kind: u64, width: u64) -> Shape {
    shape(kind, width)
}

fn spelled_shape(in a: Ast, sym: u32) -> Shape {
    if named(in a, sym, in BOOL_NAME) {
        return shape(KIND_BOOL, 1);
    }
    if named(in a, sym, in U8_NAME) {
        return integer(KIND_UNSIGNED, BYTE_BITS);
    }
    if named(in a, sym, in U16_NAME) {
        return integer(KIND_UNSIGNED, HALF_BITS);
    }
    if named(in a, sym, in U32_NAME) {
        return integer(KIND_UNSIGNED, SINGLE_BITS);
    }
    if named(in a, sym, in U64_NAME) || named(in a, sym, in USIZE_NAME) {
        return integer(KIND_UNSIGNED, DOUBLE_BITS);
    }
    if named(in a, sym, in I8_NAME) {
        return integer(KIND_SIGNED, BYTE_BITS);
    }
    if named(in a, sym, in I16_NAME) {
        return integer(KIND_SIGNED, HALF_BITS);
    }
    if named(in a, sym, in I32_NAME) {
        return integer(KIND_SIGNED, SINGLE_BITS);
    }
    if named(in a, sym, in I64_NAME) || named(in a, sym, in ISIZE_NAME) {
        return integer(KIND_SIGNED, DOUBLE_BITS);
    }
    if named(in a, sym, in U128_NAME) {
        return integer(KIND_UNSIGNED, QUAD_BITS);
    }
    if named(in a, sym, in I128_NAME) {
        return integer(KIND_SIGNED, QUAD_BITS);
    }
    if named(in a, sym, in STR_NAME)
        || named(in a, sym, in F32_NAME)
        || named(in a, sym, in F64_NAME)
    {
        return shape(V_OPAQUE, 0);
    }
    unknown_shape()
}

fn type_shape(in a: Ast, ty: u32) -> Shape {
    type_shape_at(in a, ty, 0)
}

fn type_shape_at(in a: Ast, ty: u32, depth: u64) -> Shape {
    let plain = base(in a, resolve(in a, ty));
    let payload = option_payload(in a, plain);
    if payload != none() {
        // A scalar payload, a plain struct whose fields carry the predicates
        // (`NonZeroU64`) or another `Option` of one of these: a tuple or a cell is
        // not modelled.
        let held = base(in a, resolve(in a, payload));
        if depth < PRODUCT_DEPTH
            && (leaf(type_shape_at(in a, payload, depth +% 1))
                || enum_of_type_at(in a, held, depth +% 1).is_some()
                || (type_at(in a, held).kind == TYPE_TUPLE
                    && supported(type_shape_at(in a, payload, depth +% 1)))
                || (option_payload(in a, held) != none()
                    && supported(type_shape_at(in a, payload, depth +% 1)))
                || (!cell_type(in a, held)
                    && type_at(in a, held).kind == TYPE_NAMED
                    && option_payload(in a, held) == none()
                    && product_struct(in a, held)
                    && supported(type_shape_at(in a, payload, depth +% 1))))
        {
            return shape(V_PRODUCT, 0);
        }
        return unknown_shape();
    }
    if let Option::Some(_) = enum_of_type_at(in a, plain, depth) {
        return shape(V_PRODUCT, 0);
    }
    let element = sequence_element(in a, plain);
    if element != none() {
        if sequence_modelled(in a, element, depth +% 1) {
            return shape(V_PRODUCT, 0);
        }
        return unknown_shape();
    }
    if result_type(in a, plain) {
        let ok = result_arg(in a, plain, RESULT_OK_ARG);
        let err = result_arg(in a, plain, RESULT_ERR_ARG);
        if depth < PRODUCT_DEPTH
            && leaf(type_shape_at(in a, ok, depth +% 1))
            && leaf(type_shape_at(in a, err, depth +% 1))
        {
            return shape(V_PRODUCT, 0);
        }
        return unknown_shape();
    }
    if type_at(in a, plain).kind == TYPE_TUPLE || product_struct(in a, plain) {
        // Entered from an option, a box or a sum element, the walk goes on at this depth, so a
        // type that contains itself through one runs out of depth instead of starting over.
        let mut budget = MAX_STORE;
        if product_type(in a, plain, depth, inout budget) {
            return shape(V_PRODUCT, 0);
        }
        return unknown_shape();
    }
    spelled_shape(in a, type_name(in a, plain))
}

fn supported(s: Shape) -> bool {
    leaf(s) || s.kind == V_PRODUCT
}

fn sequence_element(in a: Ast, ty: u32) -> u32 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_NAMED
        && list_len(in a, node.b) == 1
        && named(in a, node.a, in SEQUENCE_NAME)
    {
        return list_at(in a, node.b, 0);
    }
    none()
}

fn product_struct(in a: Ast, ty: u32) -> bool {
    let node = type_at(in a, ty);
    if cell_type(in a, ty) || box_type(in a, ty) {
        return true;
    }
    if node.kind != TYPE_NAMED || list_len(in a, node.b) != 0 {
        return false;
    }
    match find_struct(in a, node.a) {
        Option::Some(_) => true,
        Option::None => false,
    }
}

fn cell_type(in a: Ast, ty: u32) -> bool {
    let node = type_at(in a, ty);
    if node.kind != TYPE_NAMED
        || list_len(in a, node.b) != CELL_ARGS
        || !named(in a, node.a, in ATOMIC_TYPE)
    {
        return false;
    }
    let inner = type_at(in a, list_at(in a, node.b, 0));
    inner.kind == TYPE_NAMED && list_len(in a, inner.b) == 0 && typed(spelled_shape(in a, inner.a))
}

fn box_type(in a: Ast, ty: u32) -> bool {
    let node = type_at(in a, ty);
    node.kind == TYPE_NAMED
        && list_len(in a, node.b) == BOX_ARGS
        && named(in a, node.a, in BOX_TYPE)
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

fn option_args(count: u64) -> bool {
    count == 1 || count == widen_u64(PACKED_OPTION_ARGS)
}

pub fn option_payload(in a: Ast, ty: u32) -> u32 {
    let plain = base(in a, resolve(in a, ty));
    let node = type_at(in a, plain);
    if node.kind == TYPE_NAMED
        && named(in a, node.a, in OPTION_NAME)
        && option_args(list_len(in a, node.b))
    {
        return list_at(in a, node.b, 0);
    }
    none()
}

fn enum_of_type_at(in a: Ast, ty: u32, depth: u64) -> Option[EnumInfo] {
    if depth >= PRODUCT_DEPTH {
        return Option::None;
    }
    let plain = base(in a, resolve(in a, ty));
    let node = type_at(in a, plain);
    if node.kind != TYPE_NAMED {
        return Option::None;
    }
    for i in 0..a.adts.len() {
        if let Option::Some(adt) = a.adts.try_get(i) {
            if adt.name == node.a && adt.is_enum {
                let generics = list_len(in a, adt.generics);
                if list_len(in a, node.b) != generics {
                    return Option::None;
                }
                let info = EnumInfo {
                    at: i,
                    name: adt.name,
                    args: if generics == 0 { none() } else { node.b },
                };
                if enum_valid(in a, adt, info, depth) {
                    return Option::Some(info);
                }
                return Option::None;
            }
        }
    }
    Option::None
}

pub fn result_arg(in a: Ast, ty: u32, index: u64) -> u32 {
    let plain = base(in a, resolve(in a, ty));
    let node = type_at(in a, plain);
    if node.kind == TYPE_NAMED
        && named(in a, node.a, in RESULT_NAME)
        && list_len(in a, node.b) == RESULT_ARGS
    {
        return list_at(in a, node.b, index);
    }
    none()
}

fn result_type(in a: Ast, ty: u32) -> bool {
    result_arg(in a, ty, RESULT_OK_ARG) != none()
}

fn pred_of(in a: Ast, written: u32) -> Pred {
    let none_pred = Pred {
        state: PRED_NONE,
        binder: none(),
        expr: none(),
        shape: unknown_shape(),
        ty: none()
    };
    let ty = resolve(in a, written);
    if base(in a, ty) == ty {
        return none_pred;
    }
    let args = type_at(in a, ty).b;
    let node = type_at(in a, list_at(in a, args, PREDICATE_ARG));
    let s = type_shape(in a, ty);
    if list_len(in a, args) != SUBSET_ARGS
        || node.kind != TYPE_PART_I_EXPR
        || !supported(s)
        || s.kind == V_OPAQUE
    {
        return Pred { state: PRED_BAD, binder: none(), expr: none(), shape: s, ty: none() };
    }
    Pred {
        state: PRED_OK,
        binder: type_name(in a, list_at(in a, args, BINDER_ARG)),
        expr: node.a,
        shape: s,
        ty: list_at(in a, args, 0)
    }
}

// Explicit unsupported aggregate branches. ordinary_scalar below
// establishes these are unreachable on the selected metadata path.
fn enum_valid(in a:Ast,adt:AdtNode,info:EnumInfo,depth:u64)->bool {let _=depth;false}
fn sequence_modelled(in a:Ast,element:u32,depth:u64)->bool {let _=element;let _=depth;false}
fn product_type(in a:Ast,ty:u32,depth:u64,inout budget:u64)->bool {let _=ty;let _=depth;false}

fn scalar_metadata_path(in a:Ast,ty:u32)->bool {
    let plain=base(in a,resolve(in a,ty));
    if plain==none(){return false;}
    let node=type_at(in a,plain);
    if node.kind!=TYPE_NAMED || list_len(in a,node.b)!=0
        || !typed(spelled_shape(in a,node.a)) {return false;}
    // No source enum or struct with this actual name: all aggregate
    // adapter branches are excluded independently by actual Ast.
    for i in 0..a.adts.len(){
        let d=match a.adts.try_get(i){Option::Some(v)=>v,Option::None=>return false,};
        if d.name==node.a{return false;}
    }
    option_payload(in a,plain)==none()
        && sequence_element(in a,plain)==none()
        && !result_type(in a,plain)
        && !product_struct(in a,plain)
}


// The real source metadata and two proof fixture views share one
// producer. The Summary row has a synthetic ordinal type ID (not
// the original source type ID); both projections retain the same
// actual source name IDs. Fresh version/arena offsets are separate.
copy struct MetadataViews {
    formal:u32,
    other_formal:u32,
    source_type:u32,
    before_type:u32,
    after_type:u32,
    summary_type:u32,
    before_shape:Shape,
    post:Pred,
    eq_root:ExprNode,
    eq_left:ExprNode,
    eq_right:ExprNode,
    eq_operator_code:u32,
}
fn has_name(in a:Ast,name:u32)->bool{
    if name==none(){return false;}
    a.names.try_get(widen_u64(name)).is_some()
}
pub fn project_metadata(in a:Ast,i:u64,pm:ParamNode,other:ParamNode)->Option[MetadataViews]{
    if i>=2 || pm.pass!=1 || pm.name==other.name || !has_name(in a,pm.name) || !has_name(in a,other.name){return Option::None;}
    let pre=before(in a,pm.ty);let post=after(in a,pm.ty);
    if pre==pm.ty || post==pm.ty || !scalar_metadata_path(in a,pre) || !scalar_metadata_path(in a,post){return Option::None;}
    let pre_shape=type_shape(in a,pre);let pre_pred=pred_of(in a,pre);let after_pred=pred_of(in a,post);
    if pre_pred.state!=PRED_NONE || after_pred.state!=PRED_OK
        || pre_shape.kind!=KIND_UNSIGNED || after_pred.shape.kind!=KIND_UNSIGNED
        || pre_shape.width!=after_pred.shape.width || pre_shape.width>64 {return Option::None;}
    if after_pred.binder==other.name || !has_name(in a,after_pred.binder){return Option::None;}
    let root=expr_at(in a,after_pred.expr);
    if root.kind!=EX_BINARY || !named(in a,root.a,in EQUAL)
        || fold_integer_suffix_kind(in a,after_pred.expr).is_some(){return Option::None;}
    let left=expr_at(in a,root.b);let right=expr_at(in a,root.c);
    if left.kind!=EX_NAME || right.kind!=EX_NAME || left.a!=after_pred.binder
        || right.a!=other.name || fold_integer_suffix_kind(in a,root.b).is_some()
        || fold_integer_suffix_kind(in a,root.c).is_some(){return Option::None;}
    Option::Some(MetadataViews {
        formal:pm.name,other_formal:other.name,source_type:pm.ty,before_type:pre,after_type:post,
        summary_type:wrapping_u32(i+%1),before_shape:pre_shape,post:after_pred,
        eq_root:root,eq_left:left,eq_right:right,eq_operator_code:36
    })
}
fn main()->i32 {42}

```

## Table fixture

In the exact source above, replace the final line `fn main()->i32 {42}` and its following whitespace with the exact Vesper code block in [PostMetadataTableReplay.md](PostMetadataTableReplay.md). Preserve the entire earlier prefix and the trailing newline of the body; the reconstructed Replay.ves has the SHA-256 specified above.
