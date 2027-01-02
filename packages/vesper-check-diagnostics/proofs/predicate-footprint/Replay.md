# Symbolic predicate protected-state replay

The complete standalone finite AST and Context fixture is below. Follow
`Proof.md` for the source locks, proof input and replay instructions.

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
copy struct Builder { inputs:u64 }
copy struct Context {
    falsity:u64,token:u64,accept:bool,answer_kind:u64,answer_width:u64,answer_wire:u64,
    products:bool,next_products:bool,hold_ok:bool,hold_wire:u64,assume_ok:bool,
    verdict_first:u64,verdict_second:u64,call_count:u64,
    and_ok:bool,and_wire:u64,g:Builder,next:u64,
}
copy struct OwnedLocal {
    name: u32,
    index: u64,
}

struct Prover {
    ctx: Context,
    wires: ChunkSeq[u64],
    wide_lits: ChunkSeq[WideLit],
    kids: ChunkSeq[Val],
    labels: ChunkSeq[u32],
    pending_kids: ChunkSeq[Val],
    pending_labels: ChunkSeq[u32],
    loan_path: ChunkSeq[u64],
    marker: u64,
    owned:ChunkSeq[OwnedLocal],
    unpacking:ChunkSeq[u32],
    proofs:u64,declined:bool,quiet:bool,approximate:bool,while_proof:u8,failure:Option[Decision],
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


const WRAP_ADD: Str = "wrapping_add";

const WRAP_SUB: Str = "wrapping_sub";

const WRAP_MUL: Str = "wrapping_mul";

const COMPLEMENT: Str = "~";

const ADD: Str = "+";

const SUB: Str = "-";

const MUL: Str = "*";

const DIV: Str = "/";

const REM: Str = "%";

const BIT_AND: Str = "&";

const BIT_OR: Str = "|";

const BIT_XOR: Str = "^";

const WRAP_PLUS: Str = "+%";

const WRAP_MINUS: Str = "-%";

const WRAP_TIMES: Str = "*%";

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
pub const NOT: Str = "!";

pub const MINUS: Str = "-";

pub const AND: Str = "&&";

pub const OR: Str = "||";

pub const EQUAL: Str = "==";

pub const DISTINCT: Str = "!=";

pub const LESS: Str = "<";

pub const AT_MOST: Str = "<=";

pub const GREATER: Str = ">";

pub const AT_LEAST: Str = ">=";
const BYTE_BITS: u64 = 8;

const HALF_BITS: u64 = 16;

const SINGLE_BITS: u64 = 32;

const QUAD_BITS: u64 = 128;

const V_OPAQUE: u64 = 8;

copy struct Pred {
    // 0 none, 1 well-formed, 2 malformed.
    state: u64,
    binder: u32,
    expr: u32,
    shape: Shape,
    ty: u32,
}


copy struct Local {
    name: u32,
    val: Val,
}

pub const EX_LITERAL: u8 = 1;

pub const EX_NAME: u8 = 2;

pub const EX_FIELD: u8 = 7;

pub const EX_UNARY: u8 = 10;

pub const EX_BINARY: u8 = 11;

pub const LIT_BOOL: u8 = 3;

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


pub copy struct ConstantDecl {
    name: u32,
    ty: u32,
    initializer: u32,
    literal: u32,
    untyped: bool,
    public: bool,
    exported: bool,
    start: u32,
    end: u32,
}

pub const EX_INDEX: u8 = 8;
pub copy enum Op {
    TermAnd,
    TermOr,
    TermEq,
    TermNe,
    TermLt,
    TermLe,
    TermGt,
    TermGe,
    TermAdd,
    TermSub,
    TermMul,
    TermDiv,
    TermRem,
    TermBitAnd,
    TermBitOr,
    TermBitXor,
    TermWrapAdd,
    TermWrapSub,
    TermWrapMul,
}


/* Read-only query boundary: values from the selected AST tables, suffix,
   name/type/shape and place resolution are input data. No assertion that
   these rows constitute a genuine compiler AST or correct name resolution.
   The original encode recursion and its leaf writers remain unchanged. */
struct Ast {
    exprs:ChunkSeq[ExprNode],
    lits:ChunkSeq[Lit],
    constants:ChunkSeq[ConstantDecl],
    suffixes:ChunkSeq[u32],
    names:ChunkSeq[u32],
    type_names:ChunkSeq[u32],
    shapes:ChunkSeq[Shape],
    places:ChunkSeq[Val],
    types:ChunkSeq[TypeNode],lists:ChunkSeq[ListRef],pool:ChunkSeq[u32],
    fields:FieldRows,adts:ChunkSeq[AdtNode],variants:ChunkSeq[VariantNode],
    metadata:ChunkSeq[TypeQuery],enum_types:ChunkSeq[EnumInfo],
    generic_field_types:ChunkSeq[GenericFieldQuery],
}
fn none()->u32 {4294967295}
fn default_expr()->ExprNode {ExprNode{kind:0,start:0,end:0,a:none(),b:none(),c:none(),d:none(),e:none()}}
fn expr_at(in a:Ast,id:u32)->ExprNode {a.exprs.try_get(widen_u64(id)).unwrap_or(default_expr())}
fn lit_at(in a:Ast,id:u32)->Lit {a.lits.try_get(widen_u64(id)).unwrap_or(Lit{kind:0,neg:false,bits:0,hi:0})}
fn fold_integer_suffix_kind(in a:Ast,id:u32)->Option[u32] {
    let x=a.suffixes.try_get(widen_u64(id)).unwrap_or(none());
    if x==none(){Option::None}else{Option::Some(x)}
}
fn type_name(in a:Ast,id:u32)->u32 {a.type_names.try_get(widen_u64(id)).unwrap_or(none())}
fn type_shape(in a:Ast,id:u32)->Shape {a.shapes.try_get(widen_u64(id)).unwrap_or(unknown_shape())}
fn place_value(in a:Ast,in p:Prover,in pred:Pred,value:Val,in old:ChunkSeq[Local],id:u32)->Val {
    a.places.try_get(widen_u64(id)).unwrap_or(unknown())
}
fn same_spelling(in a:Str,in b:Str)->bool {
    let aa=a.as_bytes();let bb=b.as_bytes();
    if aa.len()!=bb.len(){return false;}
    for i in 0..aa.len(){if aa.try_get(i)!=bb.try_get(i){return false;}}
    true
}
fn named(in a:Ast,sym:u32,in spelling:Str)->bool {
    match a.names.try_get(widen_u64(sym)).unwrap_or(none()) {
        1=>same_spelling(in spelling,in WRAP_ADD),
        2=>same_spelling(in spelling,in WRAP_SUB),
        3=>same_spelling(in spelling,in WRAP_MUL),
        4=>same_spelling(in spelling,in COMPLEMENT),
        5=>same_spelling(in spelling,in ADD),
        6=>same_spelling(in spelling,in SUB),
        7=>same_spelling(in spelling,in MUL),
        8=>same_spelling(in spelling,in DIV),
        9=>same_spelling(in spelling,in REM),
        10=>same_spelling(in spelling,in BIT_AND),
        11=>same_spelling(in spelling,in BIT_OR),
        12=>same_spelling(in spelling,in BIT_XOR),
        13=>same_spelling(in spelling,in WRAP_PLUS),
        14=>same_spelling(in spelling,in WRAP_MINUS),
        15=>same_spelling(in spelling,in WRAP_TIMES),
        16=>same_spelling(in spelling,in BOOL_NAME),
        17=>same_spelling(in spelling,in STR_NAME),
        18=>same_spelling(in spelling,in F32_NAME),
        19=>same_spelling(in spelling,in F64_NAME),
        20=>same_spelling(in spelling,in U8_NAME),
        21=>same_spelling(in spelling,in USIZE_NAME),
        22=>same_spelling(in spelling,in ISIZE_NAME),
        23=>same_spelling(in spelling,in U16_NAME),
        24=>same_spelling(in spelling,in U32_NAME),
        25=>same_spelling(in spelling,in U64_NAME),
        26=>same_spelling(in spelling,in I8_NAME),
        27=>same_spelling(in spelling,in I16_NAME),
        28=>same_spelling(in spelling,in I32_NAME),
        29=>same_spelling(in spelling,in I64_NAME),
        30=>same_spelling(in spelling,in U128_NAME),
        31=>same_spelling(in spelling,in I128_NAME),
        32=>same_spelling(in spelling,in NOT),
        33=>same_spelling(in spelling,in MINUS),
        34=>same_spelling(in spelling,in AND),
        35=>same_spelling(in spelling,in OR),
        36=>same_spelling(in spelling,in EQUAL),
        37=>same_spelling(in spelling,in DISTINCT),
        38=>same_spelling(in spelling,in LESS),
        39=>same_spelling(in spelling,in AT_MOST),
        40=>same_spelling(in spelling,in GREATER),
        41=>same_spelling(in spelling,in AT_LEAST),
        42=>same_spelling(in spelling,in OPTION_NAME),
        43=>same_spelling(in spelling,in RESULT_NAME),
        44=>same_spelling(in spelling,in BOX_TYPE),
        _=>false,
    }
}
/* Context-only response adapter, not the production SAT/gate builder.
   Arbitrary response parameters are kept in Context; no product/pending/
   lexical data is given to this operation. Actual negate remains original. */
fn binary(inout ctx:Context,op:Op,in a:Term,in b:Term)->Option[Term] {
    ctx.token=ctx.token+%1;
    if !ctx.accept || ctx.answer_width>128 {return Option::None;}
    let mut bits=ChunkSeq::new[u64]();
    for i in 0..ctx.answer_width {bits.push(ctx.answer_wire);}
    Option::Some(make(ctx.answer_kind,sink bits,truth(in ctx)))
}
pub fn boolean(in ctx: Context, value: bool) -> Term {
    let mut bits = ChunkSeq::new[u64]();
    bits.push(lit(in ctx, value));
    make(KIND_BOOL, sink bits, truth(in ctx))
}


pub fn term(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    make(kind, sink bits, defined)
}


pub fn logical_not(in a: Term) -> Option[Term] {
    if a.kind != KIND_BOOL {
        return Option::None;
    }
    let mut bits = ChunkSeq::new[u64]();
    bits.push(opposite(a.bits.try_get(0)?));
    Option::Some(make(KIND_BOOL, sink bits, a.defined))
}


fn complement(in bits: Slice[u64]) -> ChunkSeq[u64] {
    let mut flipped = ChunkSeq::new[u64]();
    for wire in bits {
        flipped.push(opposite(wire));
    }
    flipped
}


pub fn bit_not(in a: Term) -> Option[Term] {
    if a.kind == KIND_BOOL {
        return Option::None;
    }
    let flipped = complement(in a.bits.as_slice());
    Option::Some(make(a.kind, sink flipped, a.defined))
}


pub fn constant(in ctx: Context, kind: u64, width: u64, value: u64) -> Option[Term] {
    wide_constant(in ctx, kind, width, value, 0)
}


pub fn negate(inout ctx: Context, in a: Term) -> Option[Term] {
    let zero = constant(in ctx, a.kind, a.bits.len(), 0)?;
    binary(inout ctx, Op::TermSub, in zero, in a)
}

fn shape(kind: u64, width: u64) -> Shape {
    Shape { kind, width }
}


fn shape_of(v: Val) -> Shape {
    shape(v.kind, v.width)
}


fn integer(kind: u64, width: u64) -> Shape {
    shape(kind, width)
}


fn unknown_shape() -> Shape {
    shape(V_UNKNOWN, 0)
}


fn typed(s: Shape) -> bool {
    s.kind == KIND_BOOL || s.kind == KIND_UNSIGNED || s.kind == KIND_SIGNED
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


fn pointer_sized(in a: Ast, sym: u32) -> bool {
    named(in a, sym, in USIZE_NAME) || named(in a, sym, in ISIZE_NAME)
}


fn op_of(in a: Ast, sym: u32) -> Option[Op] {
    if named(in a, sym, in AND) {
        return Option::Some(Op::TermAnd);
    }
    if named(in a, sym, in OR) {
        return Option::Some(Op::TermOr);
    }
    if named(in a, sym, in EQUAL) {
        return Option::Some(Op::TermEq);
    }
    if named(in a, sym, in DISTINCT) {
        return Option::Some(Op::TermNe);
    }
    if named(in a, sym, in LESS) {
        return Option::Some(Op::TermLt);
    }
    if named(in a, sym, in AT_MOST) {
        return Option::Some(Op::TermLe);
    }
    if named(in a, sym, in GREATER) {
        return Option::Some(Op::TermGt);
    }
    if named(in a, sym, in AT_LEAST) {
        return Option::Some(Op::TermGe);
    }
    if named(in a, sym, in ADD) {
        return Option::Some(Op::TermAdd);
    }
    if named(in a, sym, in SUB) {
        return Option::Some(Op::TermSub);
    }
    if named(in a, sym, in MUL) {
        return Option::Some(Op::TermMul);
    }
    if named(in a, sym, in DIV) {
        return Option::Some(Op::TermDiv);
    }
    if named(in a, sym, in REM) {
        return Option::Some(Op::TermRem);
    }
    if named(in a, sym, in BIT_AND) {
        return Option::Some(Op::TermBitAnd);
    }
    if named(in a, sym, in BIT_OR) {
        return Option::Some(Op::TermBitOr);
    }
    if named(in a, sym, in BIT_XOR) {
        return Option::Some(Op::TermBitXor);
    }
    if named(in a, sym, in WRAP_PLUS) || named(in a, sym, in WRAP_ADD) {
        return Option::Some(Op::TermWrapAdd);
    }
    if named(in a, sym, in WRAP_MINUS) || named(in a, sym, in WRAP_SUB) {
        return Option::Some(Op::TermWrapSub);
    }
    if named(in a, sym, in WRAP_TIMES) || named(in a, sym, in WRAP_MUL) {
        return Option::Some(Op::TermWrapMul);
    }
    Option::None
}


fn literal_value(in a: Ast, inout p.{wide_lits}: Prover, e: ExprNode) -> Val {
    lit_to_val(inout p, lit_at(in a, e.a))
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


fn place_shape(
    in a: Ast,
    in p: Prover,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
    id: u32,
) -> Shape {
    let e = expr_at(in a, id);
    if e.kind != EX_NAME && e.kind != EX_FIELD && e.kind != EX_INDEX {
        return unknown_shape();
    }
    let v = place_value(in a, in p, in pred, value, in old, id);
    if v.kind == KIND_UNSIGNED || v.kind == KIND_SIGNED {
        return shape_of(v);
    }
    unknown_shape()
}


fn constant_term(in a: Ast, inout p: Prover, e: ExprNode, want: Shape) -> Option[Term] {
    for i in 0..a.constants.len() {
        let c = a.constants.try_get(i)?;
        if c.name != e.a {
            continue;
        }
        if c.literal == none() {
            return Option::None;
        }
        let lit_kind = lit_at(in a, c.literal).kind;
        if lit_kind != LIT_INT && lit_kind != LIT_WIDE_INT {
            return Option::None;
        }
        let value = ExprNode {
            kind: EX_LITERAL,
            start: e.start,
            end: e.end,
            a: c.literal,
            b: none(),
            c: none(),
            d: none(),
            e: none(),
        };
        let declared = type_shape(in a, c.ty);
        let s = if typed(declared) { declared } else { want };
        let lit_val = literal_value(in a, inout p, value);
        let v = fit(inout p, lit_val, s);
        return term_of(in p, v);
    }
    Option::None
}


fn encode(
    in a: Ast,
    inout p: Prover,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
    id: u32,
    want: Shape,
    inout nodes: u64,
) -> Option[Term] {
    if nodes == 0 {
        return Option::None;
    }
    nodes = nodes -% 1;
    let e = expr_at(in a, id);
    if let Option::Some(suffix) = fold_integer_suffix_kind(in a, id) {
        let s = spelled_shape(in a, suffix);
        if s.kind != KIND_UNSIGNED && s.kind != KIND_SIGNED {
            return Option::None;
        }
        // A suffix names a type of its own: `1u64` does not bound a `usize`
        // even though both model as 64-bit words.
        if pred.ty != none()
            && type_name(in a, pred.ty) != suffix
            && (pointer_sized(in a, suffix) || pointer_sized(in a, type_name(in a, pred.ty)))
        {
            return Option::None;
        }
        let inner = expr_at(in a, e.b);
        if inner.kind != EX_LITERAL {
            return Option::None;
        }
        let lit_val = literal_value(in a, inout p, inner);
        let v = fit(inout p, lit_val, s);
        return term_of(in p, v);
    }
    if e.kind == EX_LITERAL {
        let lit = lit_at(in a, e.a);
        if lit.kind == LIT_BOOL {
            return Option::Some(boolean(in p.ctx, lit.bits != 0));
        }
        let lit_val = literal_value(in a, inout p, e);
        let v = fit(inout p, lit_val, want);
        return term_of(in p, v);
    }
    if e.kind == EX_NAME {
        if let Option::Some(t) = constant_term(in a, inout p, e, want) {
            return Option::Some(t);
        }
    }
    if e.kind == EX_NAME || e.kind == EX_FIELD || e.kind == EX_INDEX {
        return term_of(in p, place_value(in a, in p, in pred, value, in old, id));
    }
    if e.kind == EX_UNARY {
        let x = encode(in a, inout p, in pred, value, in old, e.b, want, inout nodes)?;
        if named(in a, e.a, in NOT) {
            return logical_not(in x);
        }
        if named(in a, e.a, in COMPLEMENT) {
            return bit_not(in x);
        }
        if named(in a, e.a, in MINUS) {
            return negate(inout p.ctx, in x);
        }
        return Option::None;
    }
    if e.kind == EX_BINARY {
        let op = op_of(in a, e.a)?;
        let mut width = place_shape(in a, in p, in pred, value, in old, e.b);
        if !typed(width) {
            width = place_shape(in a, in p, in pred, value, in old, e.c);
        }
        if !typed(width) {
            width = want;
        }
        let x = encode(in a, inout p, in pred, value, in old, e.b, width, inout nodes)?;
        let next = if x.kind == KIND_UNSIGNED || x.kind == KIND_SIGNED {
            shape(x.kind, x.bits.len())
        } else {
            width
        };
        let y = encode(in a, inout p, in pred, value, in old, e.c, next, inout nodes)?;
        return binary(inout p.ctx, op, in x, in y);
    }
    Option::None
}

const PRED_OK: u64 = 1;

const PRED_NONE: u64 = 0;

const PRED_BAD: u64 = 2;

const MAX_PROOFS: u64 = 128;

const MAX_PREDICATE_NODES: u64 = 256;

const PRODUCT_DEPTH: u64 = 6;

const BOX_ARGS: u64 = 1;

const RESULT_KIDS: u64 = 3;

const RESULT_OK: u64 = 1;

const RESULT_ERR: u64 = 2;

const RESULT_OK_ARG: u64 = 0;

const OPTION_TAG: u64 = 0;

const OPTION_PAYLOAD: u64 = 1;

const OPTION_LABEL: u32 = 4294967290;

const SEQ_LABEL: u32 = 4294967291;

const SUBSET_ARGS: u64 = 3;

const PREDICATE_ARG: u64 = 2;

const BINDER_ARG: u64 = 1;

const MAX_KIDS: u64 = 256;

const MAX_STORE: u64 = 65536;

const ABSENT_PAYLOAD: u64 = 2;

enum WhileProof: _ {
    Infer = 0,
    Summarized = 1,
    RefutedSummary = 2,
    CheckExits = 3,
}


enum FieldDecl {
    // No field of that name has a predicate.
    FieldPlain,
    // Exactly one field has that name, with this declared type.
    FieldDeclared(u32),
    // Several fields share the name and one has a predicate: the place's
    // struct is unknown, so its predicate is too.
    FieldAmbiguous,
}


copy struct EnumInfo {
    at: u64,
    name: u32,
    args: u32,
}


copy struct Step {
    label: u32,
    index: u64,
}


pub const RESULT_ARGS: u64 = 2;
const RESULT_ERR_ARG: u64 = 1;

const OPTION_NAME: Str = "Option";

const RESULT_NAME: Str = "Result";

const BOX_TYPE: Str = "Box";
pub copy struct TypeNode {
    kind: u8,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}


pub copy struct FieldNode {
    name: u32,
    ty: u32,
    modality: u8,
    temperature: u8,
}


pub copy struct AdtNode {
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


pub copy struct VariantNode {
    name: u32,
    fields: u32,
    named: bool,
}


pub copy struct ListRef {
    first: u32,
    len: u32,
}


pub const TYPE_NAMED: u8 = 1;

pub const TYPE_PART_I_EXPR: u8 = 7;

pub copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}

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


pub const DEFAULT_PROOF_BUDGET: u64 = 1048576;

pub const PRODUCT_PROOF_BUDGET: u64 = 8388608;

pub const PROVED: u64 = 0;

pub const REFUTED: u64 = 1;

pub const UNPROVED: u64 = 2;

pub const MAX_QUERY_GATES: u64 = 65536;

copy struct TypeQuery {
    resolved:u32,base:u32,product:bool,sequence_refined:bool,sequence_element:u32,
    elements:u32,labels:u32,
}
copy struct GenericFieldQuery {args:u32,ty:u32,result:u32}
struct FieldRows {rows:ChunkSeq[FieldNode]}
impl FieldRows {
    fn len(in self)->u64 {self.rows.len()}
    fn at(in self,index:u64)->Option[FieldNode] {self.rows.try_get(index)}
}
fn default_type()->TypeNode {TypeNode{kind:0,a:none(),b:none(),c:none(),d:none()}}
fn type_at(in a:Ast,id:u32)->TypeNode {a.types.try_get(widen_u64(id)).unwrap_or(default_type())}
fn list_len(in a:Ast,id:u32)->u64 {
    match a.lists.try_get(widen_u64(id)) {Option::Some(l)=>widen_u64(l.len),Option::None=>0,}
}
fn list_at(in a:Ast,id:u32,i:u64)->u32 {
    let row=match a.lists.try_get(widen_u64(id)){Option::Some(l)=>l,Option::None=>return none(),};
    if i>=widen_u64(row.len){return none();}
    a.pool.try_get(widen_u64(row.first)+%i).unwrap_or(none())
}
fn query(in a:Ast,id:u32)->TypeQuery {
    a.metadata.try_get(widen_u64(id)).unwrap_or(TypeQuery{resolved:id,base:id,product:false,
        sequence_refined:false,sequence_element:none(),elements:none(),labels:none()})
}
fn resolve(in a:Ast,ty:u32)->u32 {query(in a,ty).resolved}
fn base(in a:Ast,ty:u32)->u32 {query(in a,ty).base}
fn product_struct(in a:Ast,ty:u32)->bool {query(in a,ty).product}
fn refined_sequence(in a:Ast,ty:u32)->bool {query(in a,ty).sequence_refined}
fn sequence_element(in a:Ast,ty:u32)->u32 {query(in a,ty).sequence_element}
fn element_count(in a:Ast,ty:u32)->u64 {list_len(in a,query(in a,ty).elements)}
fn element_type(in a:Ast,ty:u32,i:u64)->u32 {list_at(in a,query(in a,ty).elements,i)}
fn element_label(in a:Ast,ty:u32,i:u64)->u32 {list_at(in a,query(in a,ty).labels,i)}
fn enum_of_type_at(in a:Ast,ty:u32,depth:u64)->Option[EnumInfo] {
    if depth>=PRODUCT_DEPTH {return Option::None;}
    let info=match a.enum_types.try_get(widen_u64(ty)){Option::Some(e)=>e,Option::None=>return Option::None,};
    if info.name==none(){Option::None}else{Option::Some(info)}
}
fn enum_adt(in a:Ast,info:EnumInfo)->Option[AdtNode]{a.adts.try_get(info.at)}
fn enum_variant(in a:Ast,adt:AdtNode,v:u64)->Option[VariantNode] {
    a.variants.try_get(widen_u64(list_at(in a,adt.variants,v)))
}
fn enum_field(in a:Ast,adt:AdtNode,v:u64,f:u64)->Option[FieldNode] {
    let variant=enum_variant(in a,adt,v)?;
    a.fields.at(widen_u64(list_at(in a,variant.fields,f)))
}
fn enum_field_ty(in a:Ast,info:EnumInfo,ty:u32)->u32 {
    for i in 0..a.generic_field_types.len() {
        let q=match a.generic_field_types.try_get(i){Option::Some(x)=>x,Option::None=>return none(),};
        if q.args==info.args && q.ty==ty {return q.result;}
    }
    ty
}
fn lit_and(inout ctx:Context,reach:u64,wire:u64)->Option[u64] {
    ctx.token=ctx.token+%reach+%wire;
    if ctx.and_ok {Option::Some(ctx.and_wire)}else{Option::None}
}
fn holds(inout ctx: Context, in t: Term) -> Option[u64] {
    ctx.token=ctx.token+%17;
    if ctx.hold_ok {Option::Some(ctx.hold_wire)} else {Option::None}
}


fn assume_under(inout ctx: Context, reach: u64, fact: u64) -> bool {
    ctx.token=ctx.token+%reach+%fact;
    ctx.assume_ok
}


fn prove_under_within(inout ctx: Context, reach: u64, in goal: Term, max_gates: u64, budget: u64) -> u64 {
    ctx.token=ctx.token+%reach+%max_gates+%budget;
    let verdict=if ctx.call_count==0 {ctx.verdict_first}else{ctx.verdict_second};
    ctx.call_count=ctx.call_count+%1;
    ctx.products=ctx.next_products;
    verdict
}

fn same_shape(a: Shape, b: Shape) -> bool {
    a.kind == b.kind && a.width == b.width
}


fn compatible(v: Val, s: Shape) -> bool {
    if s.kind == V_PRODUCT {
        return v.kind == V_PRODUCT;
    }
    same_shape(shape_of(v), s)
}


fn encode_pred(
    in a: Ast,
    inout p: Prover,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
) -> Option[Term] {
    if !compatible(value, pred.shape) {
        return Option::None;
    }
    let mut nodes = MAX_PREDICATE_NODES;
    let goal = encode(in a, inout p, in pred, value, in old, pred.expr, pred.shape, inout nodes)?;
    if goal.kind != KIND_BOOL {
        return Option::None;
    }
    Option::Some(goal)
}


fn check(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
    start: u32,
    end: u32,
) -> bool {
    if pred.state != PRED_OK || (!p.quiet && p.proofs >= MAX_PROOFS) {
        p.declined = true;
        return false;
    }
    if !p.quiet {
        p.proofs = p.proofs +% 1;
    }
    let goal = match encode_pred(in a, inout p, in pred, value, in old) {
        Option::Some(t) => t,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    if p.quiet {
        // Inference only needs what the path may rely on afterwards: the
        // real pass over the settled invariant proves this obligation.
        let fact = match holds(inout p.ctx, in goal) {
            Option::Some(w) => w,
            Option::None => {
                p.declined = true;
                return false;
            },
        };
        return assume_under(inout p.ctx, reach, fact);
    }
    let mut verdict = prove_under_within(
        inout p.ctx,
        reach,
        in goal,
        MAX_QUERY_GATES,
        DEFAULT_PROOF_BUDGET,
    );
    if verdict == UNPROVED && p.ctx.products {
        verdict = prove_under_within(
            inout p.ctx,
            reach,
            in goal,
            MAX_QUERY_GATES,
            PRODUCT_PROOF_BUDGET,
        );
    }
    if verdict == PROVED {
        return true;
    }
    if verdict == REFUTED && !p.approximate {
        p.failure = Option::Some(Decision::FailedProof(start, end, pred.expr));
    } else {
        // A counterexample to a summarised state need not be a run of the
        // program, so it refutes nothing.
        let summarised = verdict == REFUTED;
        p.failure = Option::Some(
            Decision::UnprovedRefinement(start, end, pred.expr, summarised),
        );
        if summarised && p.while_proof == WhileProof::Summarized {
            p.while_proof = WhileProof::RefutedSummary;
        }
    }
    false
}


fn assume_pred(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
) -> bool {
    if pred.state != PRED_OK {
        p.declined = true;
        return false;
    }
    let goal = match encode_pred(in a, inout p, in pred, value, in old) {
        Option::Some(t) => t,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    let fact = match holds(inout p.ctx, in goal) {
        Option::Some(w) => w,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    if !assume_under(inout p.ctx, reach, fact) {
        p.declined = true;
        return false;
    }
    true
}


fn kid(in p: Prover, v: Val, index: u64) -> Val {
    if v.kind != V_PRODUCT || index >= v.width {
        return unknown();
    }
    p.kids.try_get(v.at +% index).unwrap_or(unknown())
}


fn option_wire(in p: Prover, v: Val) -> Option[u64] {
    if v.kind != V_PRODUCT || v.width == 0 || v.width > RESULT_KIDS {
        return Option::None;
    }
    let tag = term_of(in p, kid(in p, v, OPTION_TAG))?;
    tag.bits.try_get(0)
}


fn leaf(s: Shape) -> bool {
    typed(s) || s.kind == V_OPAQUE
}


fn supported(s: Shape) -> bool {
    leaf(s) || s.kind == V_PRODUCT
}


pub fn refined_type(in a: Ast, ty: u32) -> bool {
    let plain = resolve(in a, ty);
    base(in a, plain) != plain
}


fn refined_option(in a: Ast, ty: u32) -> bool {
    let payload = option_payload(in a, ty);
    if payload != none() {
        return refined_type(in a, payload);
    }
    let plain = base(in a, resolve(in a, ty));
    if box_type(in a, plain) {
        return refined_type(in a, list_at(in a, type_at(in a, plain).b, 0));
    }
    result_type(in a, ty)
        && (refined_type(in a, result_arg(in a, ty, RESULT_OK_ARG))
            || refined_type(in a, result_arg(in a, ty, RESULT_ERR_ARG)))
}


fn refined_field(in a: Ast, ty: u32) -> bool {
    refined_type(in a, ty) || refined_option(in a, ty) || refined_sequence(in a, ty)
}


fn refined_fields(in a: Ast, written: u32, depth: u64) -> bool {
    let ty = base(in a, resolve(in a, written));
    if depth >= PRODUCT_DEPTH {
        return false;
    }
    if let Option::Some(info) = enum_of_type_at(in a, ty, depth) {
        return enum_refines_fields(in a, info);
    }
    if !product_struct(in a, ty) {
        return false;
    }
    for i in 0..element_count(in a, ty) {
        let field = element_type(in a, ty, i);
        if refined_field(in a, field) || refined_fields(in a, field, depth +% 1) {
            return true;
        }
    }
    false
}


fn enum_refines_fields(in a: Ast, info: EnumInfo) -> bool {
    let adt = match enum_adt(in a, info) {
        Option::Some(v) => v,
        Option::None => return false,
    };
    for v in 0..list_len(in a, adt.variants) {
        for f in 0..enum_arity(in a, adt, v) {
            if let Option::Some(field) = enum_field(in a, adt, v, f) {
                let held = enum_field_ty(in a, info, field.ty);
                if refined_field(in a, held) {
                    return true;
                }
            }
        }
    }
    false
}


fn enum_kids(in a: Ast, adt: AdtNode) -> u64 {
    enum_slot(in a, adt, list_len(in a, adt.variants), 0)
}


fn enum_slot(in a: Ast, adt: AdtNode, v: u64, f: u64) -> u64 {
    let mut at = list_len(in a, adt.variants) -% 1;
    for k in 0..v {
        at = at +% enum_arity(in a, adt, k);
    }
    at +% f
}


fn enum_arity(in a: Ast, adt: AdtNode, v: u64) -> u64 {
    match enum_variant(in a, adt, v) {
        Option::Some(variant) => list_len(in a, variant.fields),
        Option::None => 0,
    }
}


fn enum_is(in a: Ast, inout p: Prover, scrutinee: Val, count: u64, v: u64) -> Option[u64] {
    let mut lit = truth(in p.ctx);
    for j in 0..v {
        let term = term_of(in p, kid(in p, scrutinee, j))?;
        let wire = term.bits.try_get(0)?;
        lit = lit_and(inout p.ctx, lit, opposite(wire))?;
    }
    if v < count -% 1 {
        let term = term_of(in p, kid(in p, scrutinee, v))?;
        let wire = term.bits.try_get(0)?;
        lit = lit_and(inout p.ctx, lit, wire)?;
    }
    Option::Some(lit)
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


fn box_type(in a: Ast, ty: u32) -> bool {
    let node = type_at(in a, ty);
    node.kind == TYPE_NAMED
        && list_len(in a, node.b) == BOX_ARGS
        && named(in a, node.a, in BOX_TYPE)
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


fn check_box(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
    start: u32,
    end: u32,
) -> bool {
    let plain = base(in a, resolve(in a, written));
    let pred = pred_of(in a, list_at(in a, type_at(in a, plain).b, 0));
    if pred.state == PRED_NONE {
        return true;
    }
    if v.kind != V_PRODUCT || v.width != BOX_ARGS || pred.state != PRED_OK {
        p.declined = true;
        return false;
    }
    check(in a, inout p, reach, in pred, kid(in p, v, 0), in old, start, end)
}


fn check_result(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
    start: u32,
    end: u32,
) -> bool {
    if v.kind != V_PRODUCT || v.width != RESULT_KIDS {
        p.declined = true;
        return false;
    }
    let wire = match option_wire(in p, v) {
        Option::Some(w) => w,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    for side in 0..RESULT_ARGS {
        let ok_side = side == RESULT_OK_ARG;
        let pred = pred_of(in a, result_arg(in a, written, side));
        if pred.state == PRED_NONE {
            continue;
        }
        let held = if ok_side { wire } else { opposite(wire) };
        let present = match lit_and(inout p.ctx, reach, held) {
            Option::Some(r) => r,
            Option::None => {
                p.declined = true;
                return false;
            },
        };
        let slot = if ok_side { RESULT_OK } else { RESULT_ERR };
        if !check(in a, inout p, present, in pred, kid(in p, v, slot), in old, start, end) {
            return false;
        }
    }
    true
}


fn check_option(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
    start: u32,
    end: u32,
) -> bool {
    if result_type(in a, written) {
        return check_result(in a, inout p, reach, v, written, in old, start, end);
    }
    if box_type(in a, base(in a, resolve(in a, written))) {
        return check_box(in a, inout p, reach, v, written, in old, start, end);
    }
    let payload = option_payload(in a, written);
    if payload == none() {
        return true;
    }
    let pred = pred_of(in a, payload);
    if pred.state == PRED_NONE {
        return true;
    }
    let wire = match option_wire(in p, v) {
        Option::Some(w) => w,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    let present = match lit_and(inout p.ctx, reach, wire) {
        Option::Some(r) => r,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    check(in a, inout p, present, in pred, kid(in p, v, OPTION_PAYLOAD), in old, start, end)
}


fn assume_box(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
) -> bool {
    let plain = base(in a, resolve(in a, written));
    let payload = list_at(in a, type_at(in a, plain).b, 0);
    // A struct payload carries its fields' predicates.
    if refined_fields(in a, payload, 0) {
        if v.kind != V_PRODUCT || v.width != BOX_ARGS {
            p.declined = true;
            return false;
        }
        if !assume_fields(in a, inout p, reach, kid(in p, v, 0), payload, 0) {
            return false;
        }
    }
    let pred = pred_of(in a, payload);
    if pred.state == PRED_NONE {
        return true;
    }
    if v.kind != V_PRODUCT || v.width != BOX_ARGS || pred.state != PRED_OK {
        p.declined = true;
        return false;
    }
    assume_pred(in a, inout p, reach, in pred, kid(in p, v, 0), in old)
}


fn assume_fields(in a: Ast, inout p: Prover, reach: u64, v: Val, written: u32, depth: u64) -> bool {
    if !refined_fields(in a, written, depth) {
        return true;
    }
    let ty = base(in a, resolve(in a, written));
    if let Option::Some(info) = enum_of_type_at(in a, ty, depth) {
        return assume_enum(in a, inout p, reach, v, info);
    }
    if v.kind != V_PRODUCT || v.width != element_count(in a, ty) {
        p.declined = true;
        return false;
    }
    let no_names = ChunkSeq::new[Local]();
    for i in 0..v.width {
        let field = element_type(in a, ty, i);
        let item = kid(in p, v, i);
        let pred = pred_of(in a, field);
        if pred.state == PRED_BAD {
            p.declined = true;
            return false;
        }
        if pred.state == PRED_OK && !assume_pred(in a, inout p, reach, in pred, item, in no_names) {
            return false;
        }
        if refined_option(in a, field)
            && !assume_option(in a, inout p, reach, item, field, in no_names)
        {
            return false;
        }
        if !assume_fields(in a, inout p, reach, item, field, depth +% 1) {
            return false;
        }
    }
    true
}


fn assume_option(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
) -> bool {
    if result_type(in a, written) {
        return assume_result(in a, inout p, reach, v, written, in old);
    }
    if box_type(in a, base(in a, resolve(in a, written))) {
        return assume_box(in a, inout p, reach, v, written, in old);
    }
    if !assume_fields(in a, inout p, reach, v, written, 0) {
        return false;
    }
    let payload = option_payload(in a, written);
    if payload == none() {
        return true;
    }
    let pred = pred_of(in a, payload);
    // A struct payload carries its fields' predicates wherever the option
    // holds one, however many options are around it.
    let fielded = refined_fields(in a, payload, 0);
    let nested = option_payload(in a, payload) != none();
    if pred.state == PRED_NONE && !fielded && !nested {
        return true;
    }
    let wire = match option_wire(in p, v) {
        Option::Some(w) => w,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    let present = match lit_and(inout p.ctx, reach, wire) {
        Option::Some(r) => r,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    let item = kid(in p, v, OPTION_PAYLOAD);
    if fielded && !assume_fields(in a, inout p, present, item, payload, 0) {
        return false;
    }
    if nested && !assume_option(in a, inout p, present, item, payload, in old) {
        return false;
    }
    if pred.state == PRED_NONE {
        return true;
    }
    assume_pred(in a, inout p, present, in pred, item, in old)
}


fn assume_result(
    in a: Ast,
    inout p: Prover,
    reach: u64,
    v: Val,
    written: u32,
    in old: ChunkSeq[Local],
) -> bool {
    if v.kind != V_PRODUCT || v.width != RESULT_KIDS {
        p.declined = true;
        return false;
    }
    let wire = match option_wire(in p, v) {
        Option::Some(w) => w,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    for side in 0..RESULT_ARGS {
        let ok_side = side == RESULT_OK_ARG;
        let pred = pred_of(in a, result_arg(in a, written, side));
        if pred.state == PRED_NONE {
            continue;
        }
        let held = if ok_side { wire } else { opposite(wire) };
        let present = match lit_and(inout p.ctx, reach, held) {
            Option::Some(r) => r,
            Option::None => {
                p.declined = true;
                return false;
            },
        };
        let slot = if ok_side { RESULT_OK } else { RESULT_ERR };
        if !assume_pred(in a, inout p, present, in pred, kid(in p, v, slot), in old) {
            return false;
        }
    }
    true
}


fn assume_enum(in a: Ast, inout p: Prover, reach: u64, v: Val, info: EnumInfo) -> bool {
    let adt = match enum_adt(in a, info) {
        Option::Some(x) => x,
        Option::None => {
            p.declined = true;
            return false;
        },
    };
    if v.kind != V_PRODUCT || v.width != enum_kids(in a, adt) {
        p.declined = true;
        return false;
    }
    let count = list_len(in a, adt.variants);
    let no_names = ChunkSeq::new[Local]();
    for k in 0..count {
        let is = match enum_is(in a, inout p, v, count, k) {
            Option::Some(x) => x,
            Option::None => {
                p.declined = true;
                return false;
            },
        };
        let present = match lit_and(inout p.ctx, reach, is) {
            Option::Some(x) => x,
            Option::None => {
                p.declined = true;
                return false;
            },
        };
        for f in 0..enum_arity(in a, adt, k) {
            let field = match enum_field(in a, adt, k, f) {
                Option::Some(x) => x,
                Option::None => {
                    p.declined = true;
                    return false;
                },
            };
            let pred = pred_of(in a, field.ty);
            if pred.state == PRED_BAD {
                p.declined = true;
                return false;
            }
            if pred.state == PRED_OK
                && !assume_pred(
                    in a,
                    inout p,
                    present,
                    in pred,
                    kid(in p, v, enum_slot(in a, adt, k, f)),
                    in no_names,
                )
            {
                return false;
            }
            if refined_option(in a, field.ty)
                && !assume_option(
                    in a,
                    inout p,
                    present,
                    kid(in p, v, enum_slot(in a, adt, k, f)),
                    field.ty,
                    in no_names,
                )
            {
                return false;
            }
        }
    }
    true
}


fn field_decl(in a: Ast, label: u32) -> FieldDecl {
    let mut count: u64 = 0;
    let mut refined: u64 = 0;
    let mut declared = none();
    for i in 0..a.fields.len() {
        if let Option::Some(f) = a.fields.at(i) {
            if f.name == label {
                count = count +% 1;
                declared = f.ty;
                if refined_type(in a, f.ty) || refined_option(in a, f.ty) {
                    refined = refined +% 1;
                }
            }
        }
    }
    if refined == 0 {
        return FieldDecl::FieldPlain;
    }
    if count == 1 {
        return FieldDecl::FieldDeclared(declared);
    }
    FieldDecl::FieldAmbiguous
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


fn abandon_product(inout p.{pending_kids, pending_labels}: Prover, mark: u64) -> Val {
    p.pending_kids.truncate(mark);
    p.pending_labels.truncate(mark);
    unknown()
}


fn option_pack(
    inout p.{kids, labels, pending_kids, pending_labels}: Prover,
    tag: Val,
    item: Val,
) -> Val {
    let mark = p.pending_kids.len();
    p.pending_kids.push(tag);
    p.pending_kids.push(item);
    p.pending_labels.push(OPTION_LABEL);
    p.pending_labels.push(none());
    make_product(inout p, mark)
}


fn result_pack(
    inout p.{kids, labels, pending_kids, pending_labels}: Prover,
    tag: Val,
    ok: Val,
    err: Val,
) -> Val {
    let mark = p.pending_kids.len();
    p.pending_kids.push(tag);
    p.pending_kids.push(ok);
    p.pending_kids.push(err);
    p.pending_labels.push(none());
    p.pending_labels.push(none());
    p.pending_labels.push(none());
    make_product(inout p, mark)
}


fn sequence_value(
    inout p.{ctx, kids, labels, pending_kids, pending_labels, wires}: Prover,
    element: u32,
) -> Val {
    let mark = p.pending_kids.len();
    let marker = fresh_val(inout p, shape(KIND_BOOL, 1));
    let elements = fresh_val(inout p, shape(KIND_BOOL, 1));
    if marker.kind == V_UNKNOWN || elements.kind == V_UNKNOWN {
        return unknown();
    }
    p.pending_kids.push(marker);
    p.pending_labels.push(SEQ_LABEL);
    p.pending_kids.push(elements);
    p.pending_labels.push(element);
    make_product(inout p, mark)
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


fn enum_fresh(in a: Ast, inout p: Prover, info: EnumInfo, depth: u64) -> Val {
    let adt = match enum_adt(in a, info) {
        Option::Some(x) => x,
        Option::None => return unknown(),
    };
    if depth >= PRODUCT_DEPTH {
        return unknown();
    }
    let count = list_len(in a, adt.variants);
    let mark = p.pending_kids.len();
    for _ in 0..count -% 1 {
        let tag = fresh_val(inout p, shape(KIND_BOOL, 1));
        if tag.kind == V_UNKNOWN {
            return abandon_product(inout p, mark);
        }
        p.pending_kids.push(tag);
        p.pending_labels.push(none());
    }
    for k in 0..count {
        for f in 0..enum_arity(in a, adt, k) {
            let field = match enum_field(in a, adt, k, f) {
                Option::Some(x) => x,
                Option::None => return abandon_product(inout p, mark),
            };
            let held = fresh_typed(in a, inout p, enum_field_ty(in a, info, field.ty), depth +% 1);
            if held.kind == V_UNKNOWN {
                return abandon_product(inout p, mark);
            }
            p.pending_kids.push(held);
            p.pending_labels.push(none());
        }
    }
    make_product(inout p, mark)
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


fn input_bit(index: u64) -> u64 {
    (index +% 1) *% LITERAL_RADIX
}


pub const PACKED_OPTION_ARGS: u32 = 2;
const LITERAL_RADIX: u64 = 2;

fn fixture_type(kind:u8,a:u32,b:u32)->TypeNode {TypeNode{kind,a,b,c:none(),d:none()}}
fn fixture_expr(kind:u8,a:u32,b:u32,c:u32)->ExprNode {ExprNode{kind,start:0,end:1,a,b,c,d:none(),e:none()}}
fn fixture_query(id:u32)->TypeQuery {
    TypeQuery{resolved:id,base:id,product:false,sequence_refined:false,sequence_element:none(),elements:none(),labels:none()}
}
fn fixture_field(name:u32,ty:u32)->FieldNode {FieldNode{name,ty,modality:0,temperature:0}}
fn fixture_list(inout a:Ast,in ids:Slice[u32])->u32 {
    let id=wrapping_u32(a.lists.len());
    let first=wrapping_u32(a.pool.len());
    a.pool.extend(in ids);
    a.lists.push(ListRef{first,len:wrapping_u32(ids.len())});
    id
}
fn fixture_ast()->Ast {
    let mut a=Ast{exprs:ChunkSeq::new[ExprNode](),lits:ChunkSeq::new[Lit](),constants:ChunkSeq::new[ConstantDecl](),
        suffixes:ChunkSeq::new[u32](),names:ChunkSeq::new[u32](),type_names:ChunkSeq::new[u32](),shapes:ChunkSeq::new[Shape](),places:ChunkSeq::new[Val](),
        types:ChunkSeq::new[TypeNode](),lists:ChunkSeq::new[ListRef](),pool:ChunkSeq::new[u32](),fields:FieldRows{rows:ChunkSeq::new[FieldNode]()},
        adts:ChunkSeq::new[AdtNode](),variants:ChunkSeq::new[VariantNode](),metadata:ChunkSeq::new[TypeQuery](),
        enum_types:ChunkSeq::new[EnumInfo](),generic_field_types:ChunkSeq::new[GenericFieldQuery]()};
    // name symbol numbers: u8=0, Option=1, Result=2, Box=3, binder=4.
    a.names.push(20);a.names.push(42);a.names.push(43);a.names.push(44);a.names.push(none());
    let empty=ChunkSeq::new[u32]();let l_empty=fixture_list(inout a,in empty.as_slice());
    let mut arg_ref=ChunkSeq::new[u32]();arg_ref.push(0u32);arg_ref.push(2);arg_ref.push(3);let l_ref=fixture_list(inout a,in arg_ref.as_slice());
    let mut arg_one=ChunkSeq::new[u32]();arg_one.push(1u32);let l_one=fixture_list(inout a,in arg_one.as_slice());
    let mut arg_two=ChunkSeq::new[u32]();arg_two.push(1u32);arg_two.push(1);let l_two=fixture_list(inout a,in arg_two.as_slice());
    let mut fields=ChunkSeq::new[u32]();fields.push(1u32);fields.push(4);let l_fields=fixture_list(inout a,in fields.as_slice());
    let mut labels=ChunkSeq::new[u32]();labels.push(100u32);labels.push(101);let l_labels=fixture_list(inout a,in labels.as_slice());
    let mut box_labels=ChunkSeq::new[u32]();box_labels.push(4294967292u32);let l_box=fixture_list(inout a,in box_labels.as_slice());
    let mut ev0=ChunkSeq::new[u32]();ev0.push(4u32);let mut ev1=ChunkSeq::new[u32]();ev1.push(5u32);let l_ev0=fixture_list(inout a,in ev0.as_slice());let l_ev1=fixture_list(inout a,in ev1.as_slice());
    let mut variants=ChunkSeq::new[u32]();variants.push(0u32);variants.push(1);let l_variants=fixture_list(inout a,in variants.as_slice());
    a.types.push(fixture_type(TYPE_NAMED,0,l_empty)); //0 plain
    a.types.push(fixture_type(TYPE_NAMED,99,l_ref)); //1 refined, base query=0
    a.types.push(fixture_type(TYPE_NAMED,4,l_empty)); //2 binder
    a.types.push(fixture_type(TYPE_PART_I_EXPR,0,none())); //3 predicate expression
    a.types.push(fixture_type(TYPE_NAMED,1,l_one)); //4 Option(refined)
    a.types.push(fixture_type(TYPE_NAMED,99,l_empty)); //5 ordinary product
    a.types.push(fixture_type(TYPE_NAMED,2,l_two)); //6 Result
    a.types.push(fixture_type(TYPE_NAMED,3,l_one)); //7 Box
    a.types.push(fixture_type(TYPE_NAMED,99,l_empty)); //8 sequence projection
    a.types.push(fixture_type(TYPE_NAMED,99,l_empty)); //9 enum projection
    a.type_names.push(0);a.type_names.push(99);a.type_names.push(4);a.type_names.push(none());
    a.exprs.push(fixture_expr(EX_LITERAL,0,none(),none()));a.lits.push(Lit{kind:LIT_BOOL,neg:false,bits:1,hi:0});
    a.fields.rows.push(fixture_field(100,1));a.fields.rows.push(fixture_field(101,4));
    a.fields.rows.push(fixture_field(102,1));a.fields.rows.push(fixture_field(102,0));
    a.fields.rows.push(fixture_field(200,1));a.fields.rows.push(fixture_field(201,1));a.fields.rows.push(fixture_field(103,0));
    a.adts.push(AdtNode{name:99,mode:0,generics:l_empty,variants:l_variants,is_enum:true,tiled:false,tile_width:0,wire:false,start:0,end:1});
    a.variants.push(VariantNode{name:300,fields:l_ev0,named:true});a.variants.push(VariantNode{name:301,fields:l_ev1,named:true});
    for id in 0..10 {
        let mut q=fixture_query(wrapping_u32(id));
        if id==1 {q.base=0;}
        if id==5 {q.product=true;q.elements=l_fields;q.labels=l_labels;}
        if id==7 {q.product=true;q.elements=l_one;q.labels=l_box;}
        if id==8 {q.sequence_element=0;}
        a.metadata.push(q);
        a.shapes.push(if id<4 {Shape{kind:KIND_UNSIGNED,width:8}}else{Shape{kind:V_PRODUCT,width:if id==5 || id==4 || id==8 {2}else if id==7 {1}else{3}}});
        a.enum_types.push(if id==9 {EnumInfo{at:0,name:99,args:none()}}else{EnumInfo{at:0,name:none(),args:none()}});
    }
    a
}
fn fixture_prover(budget:u64,accept:bool,and_ok:bool)->Prover {
    let ctx=Context{falsity:2,token:0,accept,answer_kind:KIND_BOOL,answer_width:1,answer_wire:3,
        products:false,next_products:false,hold_ok:accept,hold_wire:3,assume_ok:accept,
        verdict_first:if accept{PROVED}else{REFUTED},verdict_second:UNPROVED,call_count:0,and_ok,and_wire:3,
        g:Builder{inputs:budget},next:0};
    let mut p=Prover{ctx,wires:ChunkSeq::new[u64](),wide_lits:ChunkSeq::new[WideLit](),
        kids:ChunkSeq::new[Val](),labels:ChunkSeq::new[u32](),pending_kids:ChunkSeq::new[Val](),pending_labels:ChunkSeq::new[u32](),
        loan_path:ChunkSeq::new[u64](),marker:723,owned:ChunkSeq::new[OwnedLocal](),unpacking:ChunkSeq::new[u32](),
        proofs:0,declined:false,quiet:false,approximate:false,while_proof:WhileProof::Summarized,failure:Option::None};
    p.wires.push(99);p.wide_lits.push(WideLit{lo:123,hi:456});p.kids.push(Val{kind:KIND_BOOL,width:1,at:0});p.labels.push(1001);
    p.pending_kids.push(Val{kind:KIND_UNSIGNED,width:8,at:9});p.pending_labels.push(1002);
    p.loan_path.push(12);p.owned.push(OwnedLocal{name:55,index:11});p.unpacking.push(8);p
}
fn fixture_custody(in p:Prover)->bool {
    let own=p.owned.try_get(0).unwrap_or(OwnedLocal{name:0,index:0});
    p.marker==723 && p.loan_path.len()==1 && p.loan_path.try_get(0)==Option::Some(12)
      && p.owned.len()==1 && own.name==55 && own.index==11 && p.unpacking.len()==1 && p.unpacking.try_get(0)==Option::Some(8)
}
fn fixture_prefix(in p:Prover)->bool {
    let k=p.kids.try_get(0).unwrap_or(unknown());let q=p.pending_kids.try_get(0).unwrap_or(unknown());
    fixture_custody(in p) && p.kids.len()>=1 && p.labels.len()>=1 && k.kind==KIND_BOOL && k.width==1 && k.at==0
      && p.labels.try_get(0)==Option::Some(1001) && p.pending_kids.len()==1 && p.pending_labels.len()==1
      && q.kind==KIND_UNSIGNED && q.width==8 && q.at==9 && p.pending_labels.try_get(0)==Option::Some(1002)
      && p.wires.try_get(0)==Option::Some(99)
}
fn fixture_check(in a:Ast,ty:u32,budget:u64,accept:bool,and_ok:bool)->bool {
    let mut p=fixture_prover(budget,accept,and_ok);
    let v=fresh_typed(in a,inout p,ty,0);
    if !fixture_prefix(in p) {return false;}
    let needed=if ty==4 {9}else if ty==7 {8}else if ty==8 {2}else{17};
    if budget<needed {return v.kind==V_UNKNOWN;}
    let expected_width=if ty==4 || ty==5 || ty==8 {2}else if ty==7 {1}else{3};
    if v.kind!=V_PRODUCT || v.width!=expected_width || p.ctx.next!=needed {return false;}
    if ty==5 && (p.labels.try_get(v.at)!=Option::Some(100) || p.labels.try_get(v.at+%1)!=Option::Some(101)){return false;}
    if ty==4 && p.labels.try_get(v.at)!=Option::Some(OPTION_LABEL){return false;}
    if ty==8 && p.labels.try_get(v.at)!=Option::Some(SEQ_LABEL){return false;}
    let k=p.kids.len();let l=p.labels.len();
    let old=ChunkSeq::new[Local]();
    let _=assume_fields(in a,inout p,3,v,ty,0);
    if !fixture_prefix(in p) || p.kids.len()!=k || p.labels.len()!=l {return false;}
    let _=assume_option(in a,inout p,3,v,ty,in old);
    if !fixture_prefix(in p) || p.kids.len()!=k || p.labels.len()!=l {return false;}
    let _=check_option(in a,inout p,3,v,ty,in old,11,12);
    fixture_prefix(in p) && p.kids.len()==k && p.labels.len()==l
}
fn fixture_names(in a:Ast)->bool {
    let mut p=fixture_prover(100,true,true);
    p.ctx.verdict_second=PROVED;
    let v=fresh_typed(in a,inout p,1,0);
    let e=fixture_expr(EX_LITERAL,0,none(),none());
    let mut steps=ChunkSeq::new[Step]();
    if !keeps_field_invariant(in a,inout p,3,in steps.as_slice(),v,e){return false;}
    steps.push(Step{label:100,index:0});
    if !keeps_field_invariant(in a,inout p,3,in steps.as_slice(),v,e){return false;}
    steps.push(Step{label:none(),index:0});
    if keeps_field_invariant(in a,inout p,3,in steps.as_slice(),v,e){return false;}
    steps.clear();steps.push(Step{label:102,index:0});
    if keeps_field_invariant(in a,inout p,3,in steps.as_slice(),v,e){return false;}
    steps.clear();steps.push(Step{label:103,index:0});
    if !keeps_field_invariant(in a,inout p,3,in steps.as_slice(),v,e){return false;}
    steps.push(Step{label:100,index:0});
    if !keeps_field_invariant(in a,inout p,3,in steps.as_slice(),v,e){return false;}
    fixture_prefix(in p)
}
fn main()->i32 {
    let a=fixture_ast();
    if !fixture_names(in a){return 101;}
    for ty in 4..10 {
        for budget in 0..40 {
            for response in 0..4 {
                if !fixture_check(in a,wrapping_u32(ty),budget,(response&1)!=0,(response&2)!=0){return 100;}
            }
        }
    }
    42
}
```
