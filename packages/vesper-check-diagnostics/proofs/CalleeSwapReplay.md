# Ordinary scalar callee complete-state replay

Copy the exact Vesper block to `CalleeFull.ves`. This finite projection
retains the original scalar callee evaluator, block and assignment control
flow, lexical and product arena operations, and term reads. The read-only AST
and unrelated source paths are explicitly adapted as described in
[CalleeSwapProof.md](CalleeSwapProof.md). The independent full-state control
expects 42.

```vesper
// Exact production encoder leaf functions; only Context's read-only falsity projection, not the SMT context.
const V_LITERAL: u64 = 3;
const V_UNKNOWN: u64 = 5;
const V_PRODUCT: u64 = 7;
const NEGATIVE: u64 = 1;
const WIDE_POSITIVE: u64 = 3;
const WIDE_NEGATIVE: u64 = 4;
const DOUBLE_BITS: u64 = 64;
const U64_ALL_ONES: u64 = 18446744073709551615;
pub const MAX_TERM_WIDTH: u64 = 128;
const LIMB_BITS: u64 = 64;
pub const KIND_BOOL: u64 = 0;
pub const KIND_UNSIGNED: u64 = 1;
pub const KIND_SIGNED: u64 = 2;
pub const LIT_INT: u8 = 1;
pub const LIT_WIDE_INT: u8 = 5;
copy struct Shape {
    kind: u64,
    width: u64,
}
copy struct Val {
    kind: u64,
    width: u64,
    at: u64,
}
copy struct WideLit {
    lo: u64,
    hi: u64,
}
pub copy struct Lit {
    kind: u8,
    neg: bool,
    bits: u64,
    hi: u64,
}
pub struct Term {
    pub kind: u64,
    // Least significant bit first; a Boolean has exactly one wire.
    pub bits: ChunkSeq[u64],
    // True exactly when every checked operation inside the term is defined.
    pub defined: u64,
}
copy struct Context { falsity:u64 }
struct Prover {
    fuel:u64, declined:bool, dirty:bool, posts:ChunkSeq[Post], owned:ChunkSeq[OwnedLocal], adapter_hits:u64,
    ctx: Context,
    wires: ChunkSeq[u64],
    wide_lits: ChunkSeq[WideLit],
    kids: ChunkSeq[Val],
    labels: ChunkSeq[u32],
    pending_kids: ChunkSeq[Val],
    pending_labels: ChunkSeq[u32],
    loan_path: ChunkSeq[u64],
    marker: u64,
}
fn unknown() -> Val {
    Val { kind: V_UNKNOWN, width: 0, at: 0 }
}

fn intern(inout p.{wires}: Prover, in t: Term) -> Val {
    let at = p.wires.len();
    p.wires.extend(in t.bits.as_slice());
    Val { kind: t.kind, width: t.bits.len(), at }
}

fn fit(inout p.{wires, ctx, wide_lits}: Prover, v: Val, want: Shape) -> Val {
    if v.kind != V_LITERAL {
        return v;
    }
    if want.kind != KIND_UNSIGNED && want.kind != KIND_SIGNED {
        return unknown();
    }
    if v.width == WIDE_POSITIVE || v.width == WIDE_NEGATIVE {
        if let Option::Some(wl) = p.wide_lits.try_get(v.at) {
            if want.width <= DOUBLE_BITS {
                return unknown();
            }
            let high_bits = want.width -% DOUBLE_BITS;
            let high_mask = if high_bits == DOUBLE_BITS {
                U64_ALL_ONES
            } else {
                wrapping_shl_u64(1, wrapping_u32(high_bits)) -% 1
            };
            let high_top = wrapping_shl_u64(1, wrapping_u32(high_bits -% 1));
            let negative = v.width == WIDE_NEGATIVE;
            let (pattern, above) = if want.kind == KIND_UNSIGNED {
                if negative || wl.hi > high_mask {
                    return unknown();
                }
                (wl.lo, wl.hi)
            } else if negative {
                if wl.hi > high_top || (wl.hi == high_top && wl.lo != 0) {
                    return unknown();
                }
                let neg_lo = 0 -% wl.lo;
                let borrow = if wl.lo == 0 { 0u64 } else { 1u64 };
                let neg_hi = (0 -% wl.hi -% borrow) & high_mask;
                (neg_lo, neg_hi)
            } else {
                if wl.hi >= high_top {
                    return unknown();
                }
                (wl.lo, wl.hi)
            };
            return match wide_constant(in p.ctx, want.kind, want.width, pattern, above) {
                Option::Some(t) => intern(inout p, in t),
                Option::None => unknown(),
            };
        }
        return unknown();
    }
    let negative = v.width == NEGATIVE;
    let magnitude = v.at;
    // A literal's magnitude is one limb, so it always fits a wider word, and
    // only a negative one has bits in the limb above.
    let wide = want.width > DOUBLE_BITS;
    let bits = if wide { DOUBLE_BITS } else { want.width };
    let mask = if bits == DOUBLE_BITS {
        U64_ALL_ONES
    } else {
        wrapping_shl_u64(1, wrapping_u32(bits)) -% 1
    };
    let top = wrapping_shl_u64(1, wrapping_u32(bits -% 1));
    let pattern = if want.kind == KIND_UNSIGNED {
        if negative || magnitude > mask {
            return unknown();
        }
        magnitude
    } else if negative {
        if !wide && magnitude > top {
            return unknown();
        }
        (0 -% magnitude) & mask
    } else {
        if !wide && magnitude >= top {
            return unknown();
        }
        magnitude
    };
    let above = if negative && magnitude != 0 {
        U64_ALL_ONES
    } else {
        0
    };
    match wide_constant(in p.ctx, want.kind, want.width, pattern, above) {
        Option::Some(t) => intern(inout p, in t),
        Option::None => unknown(),
    }
}

fn lit_to_val(inout p.{wide_lits}: Prover, lit: Lit) -> Val {
    if lit.kind != LIT_INT && lit.kind != LIT_WIDE_INT {
        return unknown();
    }
    if lit.hi == 0 {
        return Val { kind: V_LITERAL, width: if lit.neg { NEGATIVE } else { 0 }, at: lit.bits };
    }
    let idx = p.wide_lits.len();
    p.wide_lits.push(WideLit { lo: lit.bits, hi: lit.hi });
    Val {
        kind: V_LITERAL,
        width: if lit.neg {
            WIDE_NEGATIVE
        } else {
            WIDE_POSITIVE
        },
        at: idx,
    }
}

fn lit(in ctx: Context, value: bool) -> u64 {
    if value {
        opposite(ctx.falsity)
    } else {
        ctx.falsity
    }
}

pub fn truth(in ctx: Context) -> u64 {
    opposite(ctx.falsity)
}

fn make(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    Term { kind, bits, defined }
}

pub fn wide_constant(in ctx: Context, kind: u64, width: u64, low: u64, high: u64) -> Option[Term] {
    if width == 0 || width > MAX_TERM_WIDTH || kind == KIND_BOOL {
        return Option::None;
    }
    let mut bits = ChunkSeq::new[u64]();
    for i in 0..width {
        let limb = if i < LIMB_BITS { low } else { high };
        bits.push(lit(in ctx, (wrapping_shr_u64(limb, wrapping_u32(i % LIMB_BITS)) & 1) == 1));
    }
    Option::Some(make(kind, sink bits, truth(in ctx)))
}

pub fn opposite(lit: u64) -> u64 {
    lit ^ 1
}

const V_OPAQUE: u64 = 8;

const ABSENT_PAYLOAD: u64 = 2;

const MAX_KIDS: u64 = 256;

const MAX_STORE: u64 = 65536;

// In the admitted typed scalar branch below, fresh is unreachable. This
// is an explicitly unreachable Context-only adapter, not production fresh.
fn fresh(inout ctx:Context,kind:u64,width:u64)->Option[Term] {wide_constant(in ctx,kind,width,0,0)}
fn none()->u32 {4294967295}
fn shape(kind: u64, width: u64) -> Shape {
    Shape { kind, width }
}


fn shape_of(v: Val) -> Shape {
    shape(v.kind, v.width)
}


fn same_shape(a: Shape, b: Shape) -> bool {
    a.kind == b.kind && a.width == b.width
}


fn typed(s: Shape) -> bool {
    s.kind == KIND_BOOL || s.kind == KIND_UNSIGNED || s.kind == KIND_SIGNED
}


fn opaque() -> Val {
    Val { kind: V_OPAQUE, width: 0, at: 0 }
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


fn settle_like(inout p: Prover, v: Val, model: Val) -> Val {
    if model.kind != V_PRODUCT {
        // A side the new value does not hold: any value of the slot's type stands in.
        if v.kind == V_LITERAL && v.width == ABSENT_PAYLOAD {
            return fresh_val(inout p, shape_of(model));
        }
        let fitted = fit(inout p, v, shape_of(model));
        if same_shape(shape_of(fitted), shape_of(model)) {
            return fitted;
        }
        return unknown();
    }
    // A product the new value does not hold: any value of the model's shape stands in.
    let absent = v.kind == V_LITERAL && v.width == ABSENT_PAYLOAD;
    if !absent && (v.kind != V_PRODUCT || v.width != model.width) {
        return unknown();
    }
    let mark = p.pending_kids.len();
    for i in 0..model.width {
        let part = if absent { v } else { kid(in p, v, i) };
        let item = settle_like(inout p, part, kid(in p, model, i));
        if item.kind == V_UNKNOWN {
            return abandon_product(inout p, mark);
        }
        p.pending_kids.push(item);
        p.pending_labels.push(p.labels.try_get(model.at +% i).unwrap_or(none()));
    }
    make_product(inout p, mark)
}


fn term_of(in p: Prover, v: Val) -> Option[Term] {
    if v.kind != KIND_BOOL && v.kind != KIND_UNSIGNED && v.kind != KIND_SIGNED {
        return Option::None;
    }
    let mut bits = ChunkSeq::new[u64]();
    for i in 0..v.width {
        bits.push(p.wires.try_get(v.at +% i)?);
    }
    Option::Some(term(v.kind, sink bits, truth(in p.ctx)))
}

pub fn term(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    make(kind, sink bits, defined)
}


// Exact finite AST row schema from actual ast lib/generators source.
// Only the AST arena read and unrelated query boundaries are adapted.
const V_UNIT:u64=4;
const V_NEVER:u64=6;
const DEPTH_LIMIT:u64=64;
const PRED_NONE:u64=0;
const PRED_OK:u64=1;
const PRED_BAD:u64=2;
const SET:Str="=";
const SHIFT_LEFT_ASSIGN:Str="<<=";
const SHIFT_RIGHT_ASSIGN:Str=">>=";
const NEVER_TYPE:Str="Never";
const OUT_STORAGE:Str="$out_storage";
const GHOST_EXPR_OPERATOR:Str="$ghost";
const GHOST_LET_OPERATOR:Str="$ghost_let";
const EX_LITERAL:u8=1;
const EX_NAME:u8=2;
const EX_TUPLE:u8=3;
const EX_STRUCT:u8=4;
const EX_BLOCK:u8=5;
const EX_CALL:u8=6;
const EX_FIELD:u8=7;
const EX_INDEX:u8=8;
const EX_TRY:u8=9;
const EX_UNARY:u8=10;
const EX_BINARY:u8=11;
const EX_ASSIGN:u8=12;
const EX_IF:u8=13;
const EX_MATCH:u8=14;
const EX_LOOP:u8=17;
const EX_FOR:u8=18;
const EX_RETURN:u8=21;
const STMT_LET:u8=1;
const STMT_EXPR:u8=2;
const PAT_WILD:u8=1;
const PAT_BIND:u8=2;
const PAT_TUPLE:u8=4;
const INFERRED_TYPE:u8=5;
const LIT_BOOL:u8=3;
const LIT_STRING:u8=4;
const LIT_FLOAT:u8=2;
copy struct Local {name:u32,val:Val}
struct Frame {locals:ChunkSeq[Local],reach:u64}
copy struct Step {label:u32,index:u64}
copy struct Pred {state:u64,binder:u32,expr:u32,shape:Shape,ty:u32}
copy struct Post {name:u32,slot:u64,pred:Pred}
copy struct OwnedLocal {name:u32,index:u64}
copy struct ExprNode {kind:u8,start:u32,end:u32,a:u32,b:u32,c:u32,d:u32,e:u32}
copy struct StmtNode {kind:u8,pat:u32,ty:u32,value:u32,mutable:bool}
copy struct PatNode {kind:u8,start:u32,end:u32,a:u32,b:u32,c:u32}
copy struct TypeNode {kind:u8,a:u32,b:u32,c:u32,d:u32}
copy struct ListRef {first:u32,len:u32}
copy enum FieldDecl {FieldPlain,FieldDeclared(u32),FieldAmbiguous}
copy enum Op {TermAdd}
struct StmtRows {rows:ChunkSeq[StmtNode]}
impl StmtRows {fn get(in self,index:u64)->Option[StmtNode]{self.rows.try_get(index)}}
fn idx_from_raw[T](index:u32)->u64 {widen_u64(index)}
struct Ast {
    exprs:ChunkSeq[ExprNode], lits:ChunkSeq[Lit], stmts:StmtRows,
    pats:ChunkSeq[PatNode], types:ChunkSeq[TypeNode],
    lists:ChunkSeq[ListRef], pool:ChunkSeq[u32],
    suffixes:ChunkSeq[u32], ghost:ChunkSeq[bool], ghost_let:ChunkSeq[bool],
    ghost_runtime:ChunkSeq[bool], dropped:ChunkSeq[bool], refined:ChunkSeq[bool],
    obligations:bool,
}
fn expr_at(in a:Ast,id:u32)->ExprNode {
    a.exprs.try_get(widen_u64(id)).unwrap_or(ExprNode{kind:0,start:0,end:0,a:0,b:0,c:0,d:0,e:0})
}
fn lit_at(in a:Ast,id:u32)->Lit {
    a.lits.try_get(widen_u64(id)).unwrap_or(Lit{kind:0,neg:false,bits:0,hi:0})
}
fn type_at(in a:Ast,id:u32)->TypeNode {
    a.types.try_get(widen_u64(id)).unwrap_or(TypeNode{kind:0,a:0,b:0,c:0,d:0})
}
fn pat_at(in a:Ast,id:u32)->PatNode {
    a.pats.try_get(widen_u64(id)).unwrap_or(PatNode{kind:0,start:0,end:0,a:0,b:0,c:0})
}
fn list_len(in a:Ast,id:u32)->u64 {
    match a.lists.try_get(widen_u64(id)){Option::Some(l)=>widen_u64(l.len),Option::None=>0}
}
fn list_at(in a:Ast,id:u32,i:u64)->u32 {
    match a.lists.try_get(widen_u64(id)){Option::Some(l)=>a.pool.try_get(widen_u64(l.first)+%i).unwrap_or(none()),Option::None=>none()}
}
fn same_spelling(in a:Str,in b:Str)->bool {
    let aa=a.as_bytes(); let bb=b.as_bytes();
    if aa.len()!=bb.len(){return false;}
    for i in 0..aa.len(){if aa.try_get(i)!=bb.try_get(i){return false;}}
    true
}
fn named(in a:Ast,sym:u32,in spelling:Str)->bool {
    
    match sym {
        0=>same_spelling(in spelling,in SET),
        1=>same_spelling(in spelling,in SHIFT_LEFT_ASSIGN),
        2=>same_spelling(in spelling,in SHIFT_RIGHT_ASSIGN),
        3=>same_spelling(in spelling,in NEVER_TYPE),
        4=>same_spelling(in spelling,in OUT_STORAGE),
        _=>false
    }
}
fn fold_integer_suffix_kind(in a:Ast,id:u32)->Option[u32] {
    let x=a.suffixes.try_get(widen_u64(id)).unwrap_or(none());
    if x==none(){Option::None}else{Option::Some(x)}
}
fn marked(in a:Ast,id:u32,in spelling:Str)->bool {
    if same_spelling(in spelling,in GHOST_EXPR_OPERATOR){a.ghost.try_get(widen_u64(id)).unwrap_or(false)}
    else if same_spelling(in spelling,in GHOST_LET_OPERATOR){a.ghost_let.try_get(widen_u64(id)).unwrap_or(false)}
    else {false}
}
fn runtime_ghost_call(in a:Ast,id:u32)->bool {a.ghost_runtime.try_get(widen_u64(id)).unwrap_or(false)}
fn dropped_exchange(in a:Ast,s:StmtNode)->bool {a.dropped.try_get(widen_u64(s.value)).unwrap_or(false)}
fn obligation_within(in a:Ast,start:u32,end:u32)->bool {let _=start;let _=end;a.obligations}
fn refined_type(in a:Ast,ty:u32)->bool {a.refined.try_get(widen_u64(ty)).unwrap_or(false)}
fn refined_option(in a:Ast,ty:u32)->bool {refined_type(in a,ty)}
fn type_name(in a:Ast,ty:u32)->u32 {let t=type_at(in a,ty);if t.kind==1 {t.a}else{none()}}
fn type_shape(in a:Ast,ty:u32)->Shape {let _=ty;unknown_shape()}
fn spelled_shape(in a:Ast,sym:u32)->Shape {let _=sym;unknown_shape()}
fn field_decl(in a:Ast,label:u32)->FieldDecl {let _=label;FieldDecl::FieldAmbiguous}
fn pred_of(in a:Ast,ty:u32)->Pred {let _=ty;Pred{state:PRED_BAD,binder:none(),expr:none(),shape:unknown_shape(),ty:none()}}
fn compound_of(in a:Ast,sym:u32)->Option[Op] {let _=sym;Option::None}
fn term_of_bool(inout p:Prover,value:bool)->Option[Val] {let _=value;p.adapter_hits=p.adapter_hits+%1;p.declined=true;Option::None}

fn step(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    id: u32,
    want: Shape,
    depth: u64,
) -> Val {
    if id == none() {
        return unit();
    }
    if depth >= DEPTH_LIMIT || !spend(inout p) {
        return unknown();
    }
    let next = depth +% 1;
    let e = expr_at(in a, id);
    if let Option::Some(suffix) = fold_integer_suffix_kind(in a, id) {
        let s = spelled_shape(in a, suffix);
        if !typed(s) || s.kind == KIND_BOOL {
            return unknown();
        }
        let inner = evaluate(in a, inout p, inout fr, in entry, e.b, s, next);
        return fit(inout p, inner, s);
    }
    if e.kind == EX_LITERAL {
        let lit = lit_at(in a, e.a);
        if lit.kind == LIT_BOOL {
            return match term_of_bool(inout p, lit.bits != 0) {
                Option::Some(v) => v,
                Option::None => unknown(),
            };
        }
        if lit.kind == LIT_STRING || lit.kind == LIT_FLOAT {
            return opaque();
        }
        let v = literal_value(in a, inout p, e);
        if want.kind == V_LITERAL {
            // A tuple element waits for the type that the context gives it.
            return v;
        }
        return fit(inout p, v, want);
    }
    if e.kind == EX_NAME {
        let index = lookup(in fr.locals.as_slice(), e.a);
        return match fr.locals.try_get(index) {
            Option::Some(l) => l.val,
            Option::None => absent_value(in a, inout p, e),
        };
    }
    if e.kind == EX_MATCH {
        return match_value(in a, inout p, inout fr, in entry, e, want, next);
    }
    if e.kind == EX_UNARY {
        return unary_value(in a, inout p, inout fr, in entry, e, want, next);
    }
    if e.kind == EX_BINARY {
        return binary_value(in a, inout p, inout fr, in entry, id, want, next);
    }
    if e.kind == EX_CALL {
        return call_value(in a, inout p, inout fr, in entry, e, want, next);
    }
    if e.kind == EX_ASSIGN {
        return assign_value(in a, inout p, inout fr, in entry, e, next);
    }
    if e.kind == EX_IF {
        return if_value(in a, inout p, inout fr, in entry, e, want, next);
    }
    if e.kind == EX_LOOP {
        return while_value(in a, inout p, inout fr, in entry, e, next).unwrap_or(unknown());
    }
    if e.kind == EX_RETURN {
        return return_value(in a, inout p, inout fr, in entry, e, next);
    }
    if e.kind == EX_BLOCK {
        return block_value(in a, inout p, inout fr, in entry, e, want, next);
    }
    if e.kind == EX_FOR {
        return for_value(in a, inout p, inout fr, in entry, e, next);
    }
    if e.kind == EX_FIELD || e.kind == EX_INDEX {
        return read_place(in a, in p, in fr, id);
    }
    if e.kind == EX_STRUCT {
        return struct_value(in a, inout p, inout fr, in entry, e, next);
    }
    if e.kind == EX_TUPLE {
        return tuple_value(in a, inout p, inout fr, in entry, e, next);
    }
    if e.kind == EX_TRY {
        return try_value(in a, inout p, inout fr, in entry, e, next);
    }
    unknown()
}

fn evaluate(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    id: u32,
    want: Shape,
    depth: u64,
) -> Val {
    let v = step(in a, inout p, inout fr, in entry, id, want, depth);
    if v.kind == V_UNKNOWN {
        p.declined = true;
    }
    v
}

fn assign_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Val {
    let mut steps = ChunkSeq::new[Step]();
    let root = place_root(in a, e.b, inout steps);
    if root == none() {
        return unknown();
    }
    let first = match fr.locals.try_get(lookup(in fr.locals.as_slice(), root)) {
        Option::Some(l) => project(in p, l.val, in steps.as_slice()),
        Option::None => return unknown(),
    };
    let s = shape_of(first);
    if !supported(s) {
        return unknown();
    }
    let mut value = evaluate(in a, inout p, inout fr, in entry, e.c, s, depth);
    if p.declined {
        return unknown();
    }
    // The right side runs first, so the place is read after it.
    let index = lookup(in fr.locals.as_slice(), root);
    let local = match fr.locals.try_get(index) {
        Option::Some(l) => l,
        Option::None => return unknown(),
    };
    let current = project(in p, local.val, in steps.as_slice());
    if named(in a, e.a, in SET) {
        value = settle_like(inout p, value, current);
        if value.kind == V_UNKNOWN {
            return unknown();
        }
    } else if s.kind == V_OPAQUE {
        // `x += y` of a float.
        value = opaque();
    } else {
        if !typed(s) {
            return unknown();
        }
        if named(in a, e.a, in SHIFT_LEFT_ASSIGN) || named(in a, e.a, in SHIFT_RIGHT_ASSIGN) {
            value = opaque_value(inout p, s, !literal_below(in a, e.c, s.width));
        } else {
            value = fit(inout p, value, s);
            let op = match compound_of(in a, e.a) {
                Option::Some(v) => v,
                Option::None => return unknown(),
            };
            value = apply(inout p, op, current, value, fr.reach, none());
        }
        if !same_shape(shape_of(value), s) {
            return unknown();
        }
    }
    if !keeps_field_invariant(in a, inout p, fr.reach, in steps.as_slice(), value, e) {
        return unknown();
    }
    let renewed = update(inout p, local.val, in steps, 0, value);
    if renewed.kind == V_UNKNOWN {
        return unknown();
    }
    let stored = Local { name: local.name, val: renewed };
    if !fr.locals.try_set(index, stored) {
        return unknown();
    }
    if post_slot(in p, index) {
        p.dirty = true;
    }
    unit()
}

fn block_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    want: Shape,
    depth: u64,
) -> Val {
    let saved = fr.locals.len();
    for i in 0..list_len(in a, e.a) {
        let stmt = match a.stmts.get(idx_from_raw[StmtNode](list_at(in a, e.a, i))) {
            Option::Some(s) => s,
            Option::None => return unknown(),
        };
        if dropped_exchange(in a, stmt) {
            let site = expr_at(in a, stmt.value);
            let callee = expr_at(in a, site.a);
            let v = cell_method(in a, inout p, inout fr, in entry, site, callee, true, depth);
            if v.kind == V_UNKNOWN {
                p.declined = true;
                return unknown();
            }
            continue;
        }
        // Ghost statements are about no runtime value. `let ghost P = f(..)` of a
        // runtime function still runs the call (#8176).
        if marked(in a, stmt.value, GHOST_EXPR_OPERATOR)
            || (marked(in a, stmt.value, GHOST_LET_OPERATOR)
                && !runtime_ghost_call(in a, stmt.value))
        {
            // Skipped for what it computes, not for what it demands: a call to a
            // function with a contract inside it still owes its obligations.
            let site = expr_at(in a, stmt.value);
            if obligation_within(in a, site.start, site.end)
                || (stmt.kind == STMT_LET && refined_type(in a, stmt.ty))
            {
                return unknown();
            }
            continue;
        }
        if runtime_ghost_call(in a, stmt.value) {
            // The ghost result is not modeled, so a refined binding of it cannot be proved.
            if stmt.kind == STMT_LET && refined_type(in a, stmt.ty) {
                return unknown();
            }
            let call = expr_at(in a, stmt.value).b;
            let _ = evaluate(in a, inout p, inout fr, in entry, call, unknown_shape(), depth);
            if p.declined {
                return unknown();
            }
            continue;
        }
        if stmt.kind != STMT_LET {
            let v = evaluate(in a, inout p, inout fr, in entry, stmt.value, unknown_shape(), depth);
            if p.declined {
                return unknown();
            }
            let _ = v;
            continue;
        }
        let pat = pat_at(in a, stmt.pat);
        if pat.kind == PAT_TUPLE {
            if !bind_tuple(in a, inout p, inout fr, in entry, stmt, pat, depth) {
                return unknown();
            }
            continue;
        }
        // `let _ = e;` runs `e`, which owes what it owes, and binds nothing.
        if pat.kind == PAT_WILD && type_at(in a, stmt.ty).kind == INFERRED_TYPE {
            let _ = evaluate(in a, inout p, inout fr, in entry, stmt.value, unknown_shape(), depth);
            if p.declined {
                return unknown();
            }
            continue;
        }
        if pat.kind != PAT_BIND {
            return unknown();
        }
        let inferred = type_at(in a, stmt.ty).kind == INFERRED_TYPE;
        // `let x: Never = ..;` binds nothing: its value leaves the function, as the `else`
        // of a `let else` does, and nothing after it runs.
        if !inferred && named(in a, type_name(in a, stmt.ty), in NEVER_TYPE) {
            let v = evaluate(in a, inout p, inout fr, in entry, stmt.value, unknown_shape(), depth);
            if p.declined || (v.kind != V_NEVER && fr.reach != p.ctx.falsity) {
                return unknown();
            }
            fr.locals.truncate(saved);
            return Val { kind: V_NEVER, width: 0, at: 0 };
        }
        let declared = if inferred {
            unknown_shape()
        } else {
            type_shape(in a, stmt.ty)
        };
        if !inferred && !supported(declared) {
            return unknown();
        }
        // `let mut slot: T;` is a destination: some value until an `out`
        // call gives it one (its initializer is the storage marker).
        let mut value = if !inferred && destination_marker(in a, expr_at(in a, stmt.value)) {
            fresh_typed(in a, inout p, stmt.ty, 0)
        } else {
            evaluate(in a, inout p, inout fr, in entry, stmt.value, declared, depth)
        };
        if p.declined {
            return unknown();
        }
        if declared.kind == V_PRODUCT {
            value = settle(in a, inout p, value, stmt.ty, 0);
        } else {
            value = fit(inout p, value, declared);
        }
        if !concrete(in p, value) || (!inferred && !compatible(value, declared)) {
            return unknown();
        }
        let pred = if inferred {
            Pred {
                state: PRED_NONE,
                binder: none(),
                expr: none(),
                shape: unknown_shape(),
                ty: none()
            }
        } else {
            pred_of(in a, stmt.ty)
        };
        if pred.state == PRED_BAD || (pred.state == PRED_OK && stmt.mutable) {
            return unknown();
        }
        // A binding's predicate speaks of the locals in scope at the `let`, not of
        // the values the parameters had on entry.
        if pred.state == PRED_OK {
            let site = expr_at(in a, stmt.value);
            if !check(in a, inout p, fr.reach, in pred, value, in fr.locals, site.start, site.end) {
                return unknown();
            }
        }
        if !inferred && refined_option(in a, stmt.ty) {
            let site = expr_at(in a, stmt.value);
            if stmt.mutable
                || !check_option(
                    in a,
                    inout p,
                    fr.reach,
                    value,
                    stmt.ty,
                    in fr.locals,
                    site.start,
                    site.end,
                )
            {
                return unknown();
            }
        }
        disown(inout p, pat.a);
        p.owned.push(OwnedLocal { name: pat.a, index: fr.locals.len() });
        fr.locals.push(Local { name: pat.a, val: value });
    }
    // A `ghost ..` tail is the ghost result of a runtime function (#8176): it
    // computes no runtime value, and owes what a call inside it demands.
    if e.b != none() && marked(in a, e.b, GHOST_EXPR_OPERATOR) {
        let site = expr_at(in a, e.b);
        fr.locals.truncate(saved);
        if obligation_within(in a, site.start, site.end) {
            return unknown();
        }
        return unit();
    }
    let result = evaluate(in a, inout p, inout fr, in entry, e.b, want, depth);
    fr.locals.truncate(saved);
    result
}

fn read_place(in a: Ast, in p: Prover, in fr: Frame, id: u32) -> Val {
    let mut steps = ChunkSeq::new[Step]();
    let root = place_root(in a, id, inout steps);
    if root == none() {
        return unknown();
    }
    match fr.locals.try_get(lookup(in fr.locals.as_slice(), root)) {
        Option::Some(l) => project(in p, l.val, in steps.as_slice()),
        Option::None => unknown(),
    }
}

fn lookup(in locals: Slice[Local], name: u32) -> u64 {
    let mut i = locals.len();
    while i != 0 {
        i = i -% 1;
        if let Option::Some(l) = locals.try_get(i) {
            if l.name == name {
                return i;
            }
        }
    }
    locals.len()
}

fn place_root(in a: Ast, id: u32, inout steps: ChunkSeq[Step]) -> u32 {
    let e = expr_at(in a, id);
    if e.kind == EX_NAME {
        return e.a;
    }
    if let Option::Some(step) = place_step(in a, e) {
        let root = place_root(in a, e.a, inout steps);
        steps.push(step);
        return root;
    }
    none()
}

fn place_step(in a: Ast, e: ExprNode) -> Option[Step] {
    if e.kind == EX_FIELD {
        return Option::Some(Step { label: e.b, index: 0 });
    }
    if e.kind == EX_INDEX {
        let position = expr_at(in a, e.b);
        if position.kind == EX_LITERAL {
            let lit = lit_at(in a, position.a);
            if lit.kind == LIT_INT && !lit.neg && lit.hi == 0 && lit.bits < MAX_KIDS {
                return Option::Some(Step { label: none(), index: lit.bits });
            }
        }
    }
    Option::None
}

fn project(in p: Prover, v: Val, in steps: Slice[Step]) -> Val {
    let mut current = v;
    for i in 0..steps.len() {
        let step = steps.try_get(i).unwrap_or(Step { label: none(), index: 0 });
        current = kid(in p, current, kid_index(in p, current, step));
    }
    current
}

fn kid_index(in p: Prover, v: Val, step: Step) -> u64 {
    if v.kind != V_PRODUCT {
        return MAX_STORE;
    }
    if step.label == none() {
        // A position names an element of a tuple or array, never a field.
        if v.width != 0 && p.labels.try_get(v.at) != Option::Some(none()) {
            return MAX_STORE;
        }
        return step.index;
    }
    for i in 0..v.width {
        if p.labels.try_get(v.at +% i) == Option::Some(step.label) {
            return i;
        }
    }
    MAX_STORE
}

fn update(inout p: Prover, v: Val, in steps: ChunkSeq[Step], at: u64, new: Val) -> Val {
    if at == steps.len() {
        return new;
    }
    let step = steps.try_get(at).unwrap_or(Step { label: none(), index: 0 });
    let index = kid_index(in p, v, step);
    let old = kid(in p, v, index);
    if old.kind == V_UNKNOWN {
        return unknown();
    }
    let renewed = update(inout p, old, in steps, at +% 1, new);
    if renewed.kind == V_UNKNOWN {
        return unknown();
    }
    let mark = p.pending_kids.len();
    for i in 0..v.width {
        let child = if i == index { renewed } else { kid(in p, v, i) };
        p.pending_kids.push(child);
        p.pending_labels.push(p.labels.try_get(v.at +% i).unwrap_or(none()));
    }
    make_product(inout p, mark)
}

fn disown(inout p.{owned}: Prover, name: u32) {
    let mut kept = 0u64;
    for i in 0..p.owned.len() {
        if let Option::Some(o) = p.owned.try_get(i) {
            if o.name != name {
                let _ = p.owned.try_set(kept, o);
                kept = kept +% 1;
            }
        }
    }
    p.owned.truncate(kept);
}

fn post_slot(in p: Prover, slot: u64) -> bool {
    for i in 0..p.posts.len() {
        if let Option::Some(post) = p.posts.try_get(i) {
            if post.slot == slot {
                return true;
            }
        }
    }
    false
}

fn spend(inout p.{declined, fuel}: Prover) -> bool {
    if p.fuel == 0 {
        p.declined = true;
        return false;
    }
    p.fuel = p.fuel -% 1;
    true
}

fn supported(s: Shape) -> bool {
    leaf(s) || s.kind == V_PRODUCT
}

fn concrete(in p: Prover, v: Val) -> bool {
    let mut budget = MAX_STORE;
    concrete_at(in p, v, inout budget)
}

fn concrete_at(in p: Prover, v: Val, inout budget: u64) -> bool {
    if budget == 0 {
        return false;
    }
    budget = budget -% 1;
    if v.kind == V_PRODUCT {
        for i in 0..v.width {
            if !concrete_at(in p, kid(in p, v, i), inout budget) {
                return false;
            }
        }
        return true;
    }
    leaf(shape_of(v))
}

fn leaf(s: Shape) -> bool {
    typed(s) || s.kind == V_OPAQUE
}

fn compatible(v: Val, s: Shape) -> bool {
    if s.kind == V_PRODUCT {
        return v.kind == V_PRODUCT;
    }
    same_shape(shape_of(v), s)
}

fn destination_marker(in a: Ast, e: ExprNode) -> bool {
    // Only these kinds keep a symbol in `a`; a call's `a` is its callee.
    (e.kind == EX_UNARY || e.kind == EX_NAME) && named(in a, e.a, in OUT_STORAGE)
}

fn keeps_field_invariant(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    in steps: Slice[Step],
    value: Val,
    e: ExprNode,
) -> bool {
    if steps.is_empty() {
        return true;
    }
    // A predicate on a field that holds a struct (`{ v: P | v.n < 10 }`)
    // covers the fields below it: assigning one of them is not checked here.
    let ancestors = steps.len() -% 1;
    for i in 0..ancestors {
        let step = steps.try_get(i).unwrap_or(Step { label: none(), index: 0 });
        if step.label == none() {
            continue;
        }
        match field_decl(in a, step.label) {
            FieldDecl::FieldPlain => {},
            _ => return false,
        }
    }
    let last = steps.try_get(ancestors).unwrap_or(Step { label: none(), index: 0 });
    if last.label == none() {
        return true;
    }
    let ty = match field_decl(in a, last.label) {
        FieldDecl::FieldPlain => return true,
        FieldDecl::FieldAmbiguous => return false,
        FieldDecl::FieldDeclared(ty) => ty,
    };
    if refined_option(in a, ty) {
        let no_names = ChunkSeq::new[Local]();
        return check_option(in a, inout p, reach, value, ty, in no_names, e.start, e.end);
    }
    let pred = pred_of(in a, ty);
    if pred.state == PRED_BAD {
        return false;
    }
    if pred.state != PRED_OK {
        return true;
    }
    let no_names = ChunkSeq::new[Local]();
    check(in a, inout p, reach, in pred, value, in no_names, e.start, e.end)
}

fn unit() -> Val {
    Val { kind: V_UNIT, width: 0, at: 0 }
}

fn literal_value(in a: Ast, inout p.{wide_lits}: Prover, e: ExprNode) -> Val {
    lit_to_val(inout p, lit_at(in a, e.a))
}

fn literal_below(in a: Ast, id: u32, width: u64) -> bool {
    let e = expr_at(in a, id);
    if e.kind != EX_LITERAL {
        return false;
    }
    let lit = lit_at(in a, e.a);
    lit.kind == LIT_INT && !lit.neg && lit.hi == 0 && lit.bits < width
}

fn unknown_shape() -> Shape {
    shape(V_UNKNOWN, 0)
}
fn absent_value(in a: Ast, inout p: Prover, e: ExprNode) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn match_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    want: Shape,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn unary_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    want: Shape,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn binary_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    id: u32,
    want: Shape,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn call_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    want: Shape,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn if_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    want: Shape,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn while_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Option[Val] {p.adapter_hits=p.adapter_hits+%1;p.declined=true;Option::None}
fn return_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn for_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn struct_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn tuple_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn try_value(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn bind_tuple(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    stmt: StmtNode,
    pat: PatNode,
    depth: u64,
) -> bool {p.adapter_hits=p.adapter_hits+%1;p.declined=true;false}
fn cell_method(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    callee: ExprNode,
    discard: bool,
    depth: u64,
) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn check_option(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
    start: u32,
    end: u32,
) -> bool {p.adapter_hits=p.adapter_hits+%1;p.declined=true;false}
fn check(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
    start: u32,
    end: u32,
) -> bool {p.adapter_hits=p.adapter_hits+%1;p.declined=true;false}
fn settle(in a: Ast, inout p: Prover, v: Val, written: u32, depth: u64) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn fresh_typed(in a: Ast, inout p: Prover, written: u32, depth: u64) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn apply(inout p: Prover, op: Op, l: Val, r: Val, guard: u64, id: u32) -> Val {p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}
fn opaque_value(inout p:Prover,s:Shape,fallible:bool)->Val {let _=s;let _=fallible;p.adapter_hits=p.adapter_hits+%1;p.declined=true;unknown()}


// Finite source AST fixture for:
//   fn exchange(inout a: u8, inout b: u8) {
//       let tmp = a; a = b; b = tmp;
//   }
// No mutable evaluator callback is supplied for any of these nodes.
const A_NAME:u32=10;
const B_NAME:u32=11;
const TMP_NAME:u32=12;
const OTHER_NAME:u32=13;
const NAME_A_ID:u32=0;
const NAME_B_ID:u32=1;
const NAME_TMP_ID:u32=2;
const SET_A_ID:u32=3;
const SET_B_ID:u32=4;
const BLOCK_ID:u32=5;
const MIN_SWAP_WORK:u64=6;
const REPLAY_FUEL:u64=30;

fn fixture_expr(kind:u8,a:u32,b:u32,c:u32)->ExprNode {
    ExprNode{kind,start:0,end:1,a,b,c,d:none(),e:none()}
}
fn fixture_ast()->Ast {
    let mut a=Ast{exprs:ChunkSeq::new[ExprNode](),lits:ChunkSeq::new[Lit](),
        stmts:StmtRows{rows:ChunkSeq::new[StmtNode]()},pats:ChunkSeq::new[PatNode](),
        types:ChunkSeq::new[TypeNode](),lists:ChunkSeq::new[ListRef](),
        pool:ChunkSeq::new[u32](),suffixes:ChunkSeq::new[u32](),
        ghost:ChunkSeq::new[bool](),ghost_let:ChunkSeq::new[bool](),
        ghost_runtime:ChunkSeq::new[bool](),dropped:ChunkSeq::new[bool](),
        refined:ChunkSeq::new[bool](),obligations:false};
    a.exprs.push(fixture_expr(EX_NAME,A_NAME,none(),none()));
    a.exprs.push(fixture_expr(EX_NAME,B_NAME,none(),none()));
    a.exprs.push(fixture_expr(EX_NAME,TMP_NAME,none(),none()));
    a.exprs.push(fixture_expr(EX_ASSIGN,0,NAME_A_ID,NAME_B_ID));
    a.exprs.push(fixture_expr(EX_ASSIGN,0,NAME_B_ID,NAME_TMP_ID));
    a.exprs.push(fixture_expr(EX_BLOCK,0,none(),none()));
    a.pats.push(PatNode{kind:PAT_BIND,start:0,end:1,a:TMP_NAME,b:none(),c:none()});
    a.types.push(TypeNode{kind:INFERRED_TYPE,a:none(),b:none(),c:none(),d:none()});
    a.stmts.rows.push(StmtNode{kind:STMT_LET,pat:0,ty:0,value:NAME_A_ID,mutable:false});
    a.stmts.rows.push(StmtNode{kind:STMT_EXPR,pat:none(),ty:none(),value:SET_A_ID,mutable:false});
    a.stmts.rows.push(StmtNode{kind:STMT_EXPR,pat:none(),ty:none(),value:SET_B_ID,mutable:false});
    a.lists.push(ListRef{first:0,len:3});
    a.pool.push(0);a.pool.push(1);a.pool.push(2);
    a
}
fn same_val(a:Val,b:Val)->bool {a.kind==b.kind && a.width==b.width && a.at==b.at}
fn row_matches(in fr:Frame,index:u64,name:u32,value:Val)->bool {
    match fr.locals.try_get(index){Option::Some(l)=>l.name==name && same_val(l.val,value),Option::None=>false}
}
fn fixture_prover(width:u64,fuel:u64,post_mask:u64)->Prover {
    let mut p=Prover{ctx:Context{falsity:2},wires:ChunkSeq::new[u64](),wide_lits:ChunkSeq::new[WideLit](),
        kids:ChunkSeq::new[Val](),labels:ChunkSeq::new[u32](),pending_kids:ChunkSeq::new[Val](),
        pending_labels:ChunkSeq::new[u32](),loan_path:ChunkSeq::new[u64](),marker:723,
        fuel,declined:false,dirty:false,posts:ChunkSeq::new[Post](),owned:ChunkSeq::new[OwnedLocal](),adapter_hits:0};
    for i in 0..(width*%4) {p.wires.push(2+%(i*%2));}
    p.kids.push(Val{kind:KIND_BOOL,width:1,at:0});p.labels.push(1001);
    p.pending_kids.push(Val{kind:KIND_UNSIGNED,width:8,at:9});p.pending_labels.push(1002);
    p.loan_path.push(12);
    p.wide_lits.push(WideLit{lo:123,hi:456});
    p.owned.push(OwnedLocal{name:TMP_NAME,index:99});
    p.owned.push(OwnedLocal{name:OTHER_NAME,index:2});
    let pred=Pred{state:PRED_NONE,binder:none(),expr:none(),shape:unknown_shape(),ty:none()};
    if (post_mask&1)!=0 {p.posts.push(Post{name:A_NAME,slot:0,pred});}
    if (post_mask&2)!=0 {p.posts.push(Post{name:B_NAME,slot:1,pred});}
    if (post_mask&4)!=0 {p.posts.push(Post{name:OTHER_NAME,slot:2,pred});}
    p
}
fn fixture_frame(kind:u64,width:u64,shadow:bool,other_width:u64)->Frame {
    let mut fr=Frame{locals:ChunkSeq::new[Local](),reach:3};
    fr.locals.push(Local{name:A_NAME,val:Val{kind,width,at:0}});
    fr.locals.push(Local{name:B_NAME,val:Val{kind,width:other_width,at:width}});
    fr.locals.push(Local{name:OTHER_NAME,val:Val{kind,width,at:width*%2}});
    if shadow {fr.locals.push(Local{name:TMP_NAME,val:Val{kind,width,at:width*%3}});}
    fr
}
fn copy_entry(in fr:Frame)->ChunkSeq[Local] {
    let mut entry=ChunkSeq::new[Local]();
    for i in 0..fr.locals.len(){if let Option::Some(l)=fr.locals.try_get(i){entry.push(l);}}
    entry
}
fn unchanged_arena(in p:Prover,width:u64)->bool {
    if p.ctx.falsity!=2 || p.marker!=723 || p.wires.len()!=width*%4
        || p.kids.len()!=1 || p.labels.len()!=1 || p.pending_kids.len()!=1 || p.pending_labels.len()!=1
        || p.loan_path.len()!=1 || p.wide_lits.len()!=1 || p.adapter_hits!=0 {return false;}
    for i in 0..p.wires.len(){if p.wires.try_get(i)!=Option::Some(2+%(i*%2)){return false;}}
    same_val(p.kids.try_get(0).unwrap_or(unknown()),Val{kind:KIND_BOOL,width:1,at:0})
        && p.labels.try_get(0)==Option::Some(1001)
        && same_val(p.pending_kids.try_get(0).unwrap_or(unknown()),Val{kind:KIND_UNSIGNED,width:8,at:9})
        && p.pending_labels.try_get(0)==Option::Some(1002)
        && p.loan_path.try_get(0)==Option::Some(12)
}
fn term_matches(in p:Prover,value:Val,offset:u64)->bool {
    let t=match term_of(in p,value){Option::Some(t)=>t,Option::None=>return false};
    if t.kind!=value.kind || t.defined!=truth(in p.ctx) || t.bits.len()!=value.width {return false;}
    for i in 0..value.width {
        if t.bits.try_get(i)!=Option::Some(2+%((offset+%i)*%2)){return false;}
    }
    true
}
fn ownership_matches(in p:Prover,tmp_index:u64)->bool {
    if p.owned.len()!=2 {return false;}
    let first=p.owned.try_get(0).unwrap_or(OwnedLocal{name:none(),index:0});
    let second=p.owned.try_get(1).unwrap_or(OwnedLocal{name:none(),index:0});
    first.name==OTHER_NAME && first.index==2 && second.name==TMP_NAME && second.index==tmp_index
}
fn success_control(kind:u64,width:u64,post_mask:u64,shadow:bool)->bool {
    let a=fixture_ast();
    let mut p=fixture_prover(width,REPLAY_FUEL,post_mask);
    let mut fr=fixture_frame(kind,width,shadow,width);
    let entry=copy_entry(in fr);
    let original_size=fr.locals.len();
    let old_a=Val{kind,width,at:0};let old_b=Val{kind,width,at:width};
    let other=Val{kind,width,at:width*%2};let old_tmp=Val{kind,width,at:width*%3};
    let result=evaluate(in a,inout p,inout fr,in entry,BLOCK_ID,unknown_shape(),0);
    same_val(result,unit()) && !p.declined && p.fuel==REPLAY_FUEL-%MIN_SWAP_WORK
        && p.dirty==((post_mask&3)!=0) && fr.locals.len()==original_size && fr.reach==3
        && row_matches(in fr,0,A_NAME,old_b) && row_matches(in fr,1,B_NAME,old_a)
        && row_matches(in fr,2,OTHER_NAME,other)
        && (!shadow || row_matches(in fr,3,TMP_NAME,old_tmp))
        && ownership_matches(in p,original_size) && unchanged_arena(in p,width)
        && term_matches(in p,fr.locals.try_get(0).unwrap_or(Local{name:none(),val:unknown()}).val,width)
        && term_matches(in p,fr.locals.try_get(1).unwrap_or(Local{name:none(),val:unknown()}).val,0)
}
fn short_control(fuel:u64)->bool {
    let a=fixture_ast();let width=8;let kind=KIND_UNSIGNED;
    let mut p=fixture_prover(width,fuel,1);
    let mut fr=fixture_frame(kind,width,false,width);
    let entry=copy_entry(in fr);
    let result=evaluate(in a,inout p,inout fr,in entry,BLOCK_ID,unknown_shape(),0);
    let old_a=Val{kind,width,at:0};let old_b=Val{kind,width,at:width};
    // If final RHS can't spend, first assignment already published.
    let first_written=fuel>=4;
    let tmp_bound=fuel>=2;
    result.kind==V_UNKNOWN && p.declined && p.fuel==0 && p.adapter_hits==0
        && row_matches(in fr,0,A_NAME,if first_written{old_b}else{old_a})
        && row_matches(in fr,1,B_NAME,old_b) && p.dirty==first_written
        && fr.locals.len()==(if tmp_bound{4}else{3})
        && (!tmp_bound || row_matches(in fr,3,TMP_NAME,old_a))
}
fn mismatch_control()->bool {
    let a=fixture_ast();let width=8;let kind=KIND_UNSIGNED;
    let mut p=fixture_prover(width,REPLAY_FUEL,1);
    let mut fr=fixture_frame(kind,width,false,16);
    let entry=copy_entry(in fr);
    let result=evaluate(in a,inout p,inout fr,in entry,BLOCK_ID,unknown_shape(),0);
    result.kind==V_UNKNOWN && p.declined && !p.dirty && p.adapter_hits==0
        && p.fuel==REPLAY_FUEL-%4 && fr.locals.len()==4
        && row_matches(in fr,0,A_NAME,Val{kind,width,at:0})
        && row_matches(in fr,1,B_NAME,Val{kind,width:16,at:width})
        && row_matches(in fr,3,TMP_NAME,Val{kind,width,at:0})
}
fn depth_control()->bool {
    let a=fixture_ast();let width=8;let kind=KIND_UNSIGNED;
    let mut p=fixture_prover(width,REPLAY_FUEL,1);
    let mut fr=fixture_frame(kind,width,false,width);
    let entry=copy_entry(in fr);
    let result=evaluate(in a,inout p,inout fr,in entry,BLOCK_ID,unknown_shape(),DEPTH_LIMIT);
    result.kind==V_UNKNOWN && p.declined && p.fuel==REPLAY_FUEL && fr.locals.len()==3 && !p.dirty
}
fn main()->i32 {
    for kind in 1..3 {
        for width in 1..129 {
            for mask in 0..8 {
                if !success_control(kind,width,mask,false){return 101;}
                if !success_control(kind,width,mask,true){return 102;}
            }
        }
    }
    for fuel in 0..MIN_SWAP_WORK {if !short_control(fuel){return 103;}}
    if !mismatch_control(){return 104;}
    if !depth_control(){return 105;}
    42
}
```
