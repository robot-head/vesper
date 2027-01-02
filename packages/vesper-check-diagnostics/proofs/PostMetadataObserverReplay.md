# Parsed source post-metadata observer

Use the official bootstrap-vesper-4 compiler and the repository package sources. In a scratch copy of the checkout, make a sibling package `packages/post-metadata-observer` with `Loom.toml` and `src/main.ves` containing the following exact text, including the final newline in each file.

Check and build the package with `vesper check packages/post-metadata-observer` and `vesper build packages/post-metadata-observer --no-opt -o observer`. Execute the observer and capture its binary stdout without text conversion. Its expected exit status is 42. The source includes four ordinary strong-update metadata samples and six negative metadata classifications. These classifications are not assertions that the full checker rejects the source.

Expected native stdout length: 38,976 bytes. SHA-256: `3505e081ad62f9b72cc703b377b5acc82e31571c15d671df51abea2daa384939`. The observer source SHA-256 is `41dc48a18ac8be95c0489a5c6e08d73da2ce44a18aa6a793427e73b94fd8c42b`.

The stream is little-endian unsigned 64-bit words. The header is magic 73819044217, format version 1, and payload length 4869 words. Each payload record has a tag, sample number, and payload count. Tag 0 contains 31 words for an admitted formal parameter, in the order emitted by `emit_param`. Tags 1 through 6 contain complete source name, type, list, expression, alias and ADT tables, respectively, in source index order. Name bytes preserve the real interner's spelling; no synthetic numeric operator code is substituted in the native stream.

[The finite replay](PostMetadataFiniteReplay.md) uses the resulting complete typed tables. Its expected rows match the observed source indices, raw fields and names; the Summary synthetic ordinal type index and the Eq spelling adapter code are separate fields, not source ids.

## Loom.toml

```toml
[package]
name = "@local/post-metadata-observer"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail","Alloc","Ffi[StdFs]"]

[dependencies]
"@vesper/ast" = { version = "^0.1", path = "../vesper-ast" }
"@vesper-std/arena" = { version = "^0.1", path = "../vesper-std/arena" }
"@vesper-std/intern" = { version = "^0.1", path = "../vesper-std/intern" }
"@vesper-std/fs" = { version = "^0.1", path = "../vesper-std/fs" }

```

## src/main.ves

```vesper
// Scratch native observer: actual parsed Ast and selected exact source bodies.
// The ordinary scalar guard excludes every branch requiring the three
// explicit aggregate refusal adapters below. This is not a general prover.
use @vesper/ast::{Ast, TypeNode, TypeAliasNode, ListRef, ExprNode, FnNode, ParamNode, AdtNode, EX_BINARY, EX_NAME, TYPE_NAMED, TYPE_TUPLE, TYPE_PART_I_EXPR, STRONG_UPDATE_TYPE_NAME, SUBSET_REFINEMENT_TYPE_NAME, none, type_at, type_name, list_at, list_len, expr_at};
use @vesper/ast::lower::{lower_source,fold_integer_suffix_kind};
use @vesper/ast::refined_values::EQUAL;
use @vesper-std/arena::idx_from_raw;
use @vesper-std/intern::symbol_from_id;
use @vesper-std/fs::{IoError,write_stdout};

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
    match a.names.lookup(in spelling) {
        Option::Some(s) => s.id() == name,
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
            if let Option::Some(alias) = a.type_aliases.at(i) {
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
        if let Option::Some(adt) = a.adts.at(i) {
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
        if let Option::Some(adt) = a.adts.at(i) {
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
        let d=match a.adts.at(i){Option::Some(v)=>v,Option::None=>return false,};
        if d.name==node.a{return false;}
    }
    option_payload(in a,plain)==none()
        && sequence_element(in a,plain)==none()
        && !result_type(in a,plain)
        && !product_struct(in a,plain)
}

fn actual_symbol(in a:Ast,sym:u32)->bool{
    if !a.names.contains(symbol_from_id(sym)){return false;}
    let mut text=String::new();
    if !a.names.resolve_into(symbol_from_id(sym),inout text){return false;}
    match a.names.lookup(in text.as_str()){
        Option::Some(v)=>v.id()==sym,
        Option::None=>false,
    }
}

fn word(inout rows:ChunkSeq[u64],x:u32){rows.push(widen_u64(x));}
fn header(inout rows:ChunkSeq[u64],tag:u64,case:u64,payload:u64){
    rows.push(tag);rows.push(case);rows.push(payload);
}
fn expr_fields(inout rows:ChunkSeq[u64],e:ExprNode){
    rows.push(widen_u64(e.kind));word(inout rows,e.start);word(inout rows,e.end);
    word(inout rows,e.a);word(inout rows,e.b);word(inout rows,e.c);word(inout rows,e.d);word(inout rows,e.e);
}
fn emit_tables(in a:Ast,case:u64,inout rows:ChunkSeq[u64])->bool{
    if a.names.len()>=65536 || a.types.len()>=65536 || a.exprs.len()>=65536
        || a.lists.len()>=65536 || a.type_aliases.len()>=65536{return false;}
    for i in 0..a.names.len(){
        let id=wrapping_u32(i);
        let mut spelling=String::new();
        if !actual_symbol(in a,id) || !a.names.resolve_into(symbol_from_id(id),inout spelling){return false;}
        let bytes=spelling.as_bytes();
        header(inout rows,1,case,2+%bytes.len());
        rows.push(i);rows.push(bytes.len());
        for j in 0..bytes.len(){rows.push(widen_u64(bytes.try_get(j).unwrap_or(0)));}
    }
    for i in 0..a.types.len(){
        let t=match a.types.at(i){Option::Some(v)=>v,Option::None=>return false,};
        header(inout rows,2,case,6);
        rows.push(i);rows.push(widen_u64(t.kind));
        word(inout rows,t.a);word(inout rows,t.b);word(inout rows,t.c);word(inout rows,t.d);
    }
    for i in 0..a.lists.len(){
        let id=wrapping_u32(i);let count=list_len(in a,id);
        header(inout rows,3,case,2+%count);
        rows.push(i);rows.push(count);
        for j in 0..count{word(inout rows,list_at(in a,id,j));}
    }
    for i in 0..a.exprs.len(){
        let id=wrapping_u32(i);let e=expr_at(in a,id);
        header(inout rows,4,case,10);
        rows.push(i);expr_fields(inout rows,e);
        let suffix=match fold_integer_suffix_kind(in a,id){Option::Some(v)=>v,Option::None=>none()};
        word(inout rows,suffix);
    }
    for i in 0..a.type_aliases.len(){
        let alias=match a.type_aliases.at(i){Option::Some(v)=>v,Option::None=>return false,};
        header(inout rows,5,case,4);
        rows.push(i);word(inout rows,alias.name);word(inout rows,alias.params);word(inout rows,alias.ty);
    }
    for i in 0..a.adts.len(){
        let d=match a.adts.at(i){Option::Some(v)=>v,Option::None=>return false,};
        header(inout rows,6,case,5);
        rows.push(i);word(inout rows,d.name);rows.push(if d.is_enum{1}else{0});
        word(inout rows,d.generics);word(inout rows,d.variants);
    }
    true
}
fn emit_param(in a:Ast,case:u64,fid:u64,i:u64,raw:u32,pm:ParamNode,other:ParamNode,
    inout rows:ChunkSeq[u64])->bool {
    if pm.pass!=1 || pm.name==other.name || !actual_symbol(in a,pm.name) || !actual_symbol(in a,other.name){return false;}
    let pre=before(in a,pm.ty);let post=after(in a,pm.ty);
    if pre==pm.ty || post==pm.ty || !scalar_metadata_path(in a,pre) || !scalar_metadata_path(in a,post){return false;}
    let pre_shape=type_shape(in a,pre);let pre_pred=pred_of(in a,pre);
    let after_pred=pred_of(in a,post);
    if pre_pred.state!=PRED_NONE || after_pred.state!=PRED_OK
        || pre_shape.kind!=KIND_UNSIGNED || after_pred.shape.kind!=KIND_UNSIGNED
        || pre_shape.width!=after_pred.shape.width || pre_shape.width>64 {return false;}
    if after_pred.binder==other.name || !actual_symbol(in a,after_pred.binder){return false;}
    let root=expr_at(in a,after_pred.expr);
    if root.kind!=EX_BINARY || !named(in a,root.a,in EQUAL)
        || fold_integer_suffix_kind(in a,after_pred.expr).is_some(){return false;}
    let left=expr_at(in a,root.b);let right=expr_at(in a,root.c);
    if left.kind!=EX_NAME || right.kind!=EX_NAME || left.a!=after_pred.binder
        || right.a!=other.name || fold_integer_suffix_kind(in a,root.b).is_some()
        || fold_integer_suffix_kind(in a,root.c).is_some(){return false;}
    // All IDs are actual source indices from ONE real Ast. Neither
    // the Summary synthetic type ID nor Eq adapter code is claimed
    // to be the raw source ID.
    header(inout rows,0,case,31);
    rows.push(fid);rows.push(i);word(inout rows,raw);word(inout rows,pm.name);
    rows.push(widen_u64(pm.pass));word(inout rows,pm.ty);
    word(inout rows,pre);word(inout rows,post);
    word(inout rows,resolve(in a,post));word(inout rows,base(in a,resolve(in a,post)));
    rows.push(pre_pred.state);rows.push(pre_shape.kind);rows.push(pre_shape.width);
    rows.push(after_pred.state);word(inout rows,after_pred.binder);word(inout rows,after_pred.expr);
    rows.push(after_pred.shape.kind);rows.push(after_pred.shape.width);word(inout rows,after_pred.ty);
    word(inout rows,root.a);word(inout rows,root.b);word(inout rows,root.c);
    rows.push(widen_u64(left.kind));word(inout rows,left.a);
    rows.push(widen_u64(right.kind));word(inout rows,right.a);
    word(inout rows,other.name);
    word(inout rows,pm.projections);word(inout rows,pm.projection_passes);
    word(inout rows,pm.start);word(inout rows,pm.end);
    true
}

fn observe(in source:Str,case:u64,inout rows:ChunkSeq[u64])->bool {
    let parsed=lower_source(in source);
    if !parsed.p.d.code.is_empty(){return false;}
    let a=parsed.ast;
    if !a.constants.is_empty(){return false;}
    let mut count:u64=0;
    let mut fid:u64=0;
    for i in 0..a.fns.len(){
        let f=match a.fns.at(i){Option::Some(x)=>x,Option::None=>return false,};
        if named(in a,f.name,in "swap"){count=count+%1;fid=i;}
    }
    if count!=1{return false;}
    let f=match a.fns.at(fid){Option::Some(x)=>x,Option::None=>return false,};
    if list_len(in a,f.generics)!=0 || list_len(in a,f.params)!=2{return false;}
    let r0=list_at(in a,f.params,0);let r1=list_at(in a,f.params,1);
    let pm0=match a.params.get(idx_from_raw[ParamNode](r0)){Option::Some(x)=>x,Option::None=>return false,};
    let pm1=match a.params.get(idx_from_raw[ParamNode](r1)){Option::Some(x)=>x,Option::None=>return false,};
    let mut candidate=ChunkSeq::new[u64]();
    if !emit_param(in a,case,fid,0,r0,pm0,pm1,inout candidate)
        || !emit_param(in a,case,fid,1,r1,pm1,pm0,inout candidate)
        || !emit_tables(in a,case,inout candidate){return false;}
    rows.extend(in candidate.as_slice());
    true
}
fn push_word(inout bytes:ChunkSeq[u8],x:u64){
    for i in 0..8 { bytes.push(wrapping_u8(wrapping_shr_u64(x,wrapping_u32(i*%8)))); }
}
fn answer(in bytes:Slice[u8])->i32 eff [Ffi[StdFs]]{
    handle Fail[IoError] in {write_stdout(in bytes);42} with {return v=>v,raise(e,_)=>98,}
}

fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    if !observe(in "struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",0,inout rows){return 20;}
    if !observe(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",1,inout rows){return 21;}
    if !observe(in "fn swap(inout left: u64 ~> { result: u64 | result == right }, inout right: u64 ~> { result: u64 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u64; let mut y=42u64; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",2,inout rows){return 22;}
    if !observe(in "type Byte = u8; fn swap(inout left: Byte ~> { result: u8 | result == right }, inout right: Byte ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",3,inout rows){return 23;}
    if observe(in "fn swap(inout left: u8 ~> { result: u8 | result == left }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",4,inout rows){return 24;}
    if observe(in "fn swap(inout left: u8 ~> { result: u8 | result != right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",5,inout rows){return 25;}
    if observe(in "fn swap(inout left: u8 ~> { right: u8 | right == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",6,inout rows){return 26;}
    if observe(in "fn swap(inout left: u8, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",7,inout rows){return 27;}
    if observe(in "fn swap(inout left: u8 ~> { result: u16 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",8,inout rows){return 28;}
    if observe(in "fn swap(inout left: u128 ~> { result: u128 | result == right }, inout right: u128 ~> { result: u128 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u128; let mut y=42u128; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",9,inout rows){return 29;}
    let mut bytes=ChunkSeq::new[u8]();
    push_word(inout bytes,MAGIC);push_word(inout bytes,1);push_word(inout bytes,rows.len());
    for i in 0..rows.len(){push_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    answer(in bytes.as_slice())
}

```
