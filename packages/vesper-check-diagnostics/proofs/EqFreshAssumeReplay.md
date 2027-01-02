# Standalone actual source fresh/assumption replay

Save the following exact Vesper source as EqFreshAssume.ves,
including its final newline. Official bootstrap-vesper-4 and
Lean 4.37.1 are the same pins as the original Eq proof.

Fixture SHA-256:
`b7c889c06e5d24f1071ec085d9b6f17bf6653b4d9bf0d6f30e5ea9217438b7d5`.
Normal generated source SHA-256:
`07068565a5d8d9e943c5b0f5f6ff0f9fda63821d9014ac8a0a35749150048281`.
Check the fixture, build without optimization, and execute the native
artifact; expected exit 42. Use
`vesper emit EqFreshAssume.ves --emit lean` for the generated module.
Use the separate replay order in [EqFreshAssumeSourceProof.md](EqFreshAssumeSourceProof.md).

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
struct Context {
    g: Builder,
    next: u64,
    falsity: u64,
    assumed: u64,
    products: bool,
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
    posts:ChunkSeq[Post],
    result_ty:u32,
    result_pred:Pred,
    declined:bool,
    observations:ChunkSeq[PostObservation],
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
copy struct Step {label:u32,index:u64}
const MAX_KIDS:u64=256;
const MAX_STORE:u64=65536;
const CELL_LABEL:u32=4294967294;
const CONTENDED_LABEL:u32=4294967293;
const CELL_ARGS:u64=1;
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

fn project(in p: Prover, v: Val, in steps: Slice[Step]) -> Val {
    let mut current = v;
    for i in 0..steps.len() {
        let step = steps.try_get(i).unwrap_or(Step { label: none(), index: 0 });
        current = kid(in p, current, kid_index(in p, current, step));
    }
    current
}

fn kid(in p: Prover, v: Val, index: u64) -> Val {
    if v.kind != V_PRODUCT || index >= v.width {
        return unknown();
    }
    p.kids.try_get(v.at +% index).unwrap_or(unknown())
}

fn is_cell(in p: Prover, v: Val) -> bool {
    v.kind == V_PRODUCT
        && v.width == CELL_ARGS
        && (p.labels.try_get(v.at) == Option::Some(CELL_LABEL)
            || p.labels.try_get(v.at) == Option::Some(CONTENDED_LABEL))
}

fn read_content(in p: Prover, v: Val) -> Val {
    if is_cell(in p, v) {
        return kid(in p, v, 0);
    }
    v
}

fn env_value(in pred: Pred, value: Val, in old: ChunkSeq[Local], sym: u32) -> Val {
    if sym == pred.binder {
        return value;
    }
    match old.try_get(lookup(in old.as_slice(), sym)) {
        Option::Some(l) => l.val,
        Option::None => unknown(),
    }
}

fn place_value(
    in a: Ast,
    in p: Prover,
    in pred: Pred,
    value: Val,
    in old: ChunkSeq[Local],
    id: u32,
) -> Val {
    let mut steps = ChunkSeq::new[Step]();
    let root = place_root(in a, id, inout steps);
    if root == none() {
        return unknown();
    }
    read_content(in p, project(in p, env_value(in pred, value, in old, root), in steps.as_slice()))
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
        _=>false,
    }
}
/* Context-only response adapter, not the production SAT/gate builder.
   Arbitrary response parameters are kept in Context; no product/pending/
   lexical data is given to this operation. Actual negate remains original. */
pub fn binary(inout ctx: Context, op: Op, in a: Term, in b: Term) -> Option[Term] {
    if a.kind != b.kind || a.bits.len() != b.bits.len() || a.bits.is_empty() {
        return Option::None;
    }
    if a.kind == KIND_BOOL {
        return boolean_binary(inout ctx, op, in a, in b);
    }
    let signed = a.kind == KIND_SIGNED;
    if (op == Op::TermMul || op == Op::TermWrapMul)
        && known_factor(in ctx, in a).is_none()
        && known_factor(in ctx, in b).is_none()
    {
        ctx.products = true;
    }
    let defined = both(inout ctx, a.defined, b.defined)?;
    let compared = match op {
        Op::TermEq => Option::Some(words_equal(inout ctx.g, in a.bits, in b.bits)?),
        Op::TermNe => Option::Some(opposite(words_equal(inout ctx.g, in a.bits, in b.bits)?)),
        Op::TermLt => Option::Some(words_less(inout ctx.g, in a.bits, in b.bits, signed)?),
        Op::TermGt => Option::Some(words_less(inout ctx.g, in b.bits, in a.bits, signed)?),
        Op::TermLe =>
            Option::Some(opposite(words_less(inout ctx.g, in b.bits, in a.bits, signed)?)),
        Op::TermGe =>
            Option::Some(opposite(words_less(inout ctx.g, in a.bits, in b.bits, signed)?)),
        _ => Option::None,
    };
    if let Option::Some(wire) = compared {
        return Option::Some(from_literal(in ctx, wire, defined));
    }
    if let Option::Some((bits, fits)) = folded_arithmetic(in ctx, op, in a, in b) {
        let wraps = op == Op::TermWrapAdd || op == Op::TermWrapSub || op == Op::TermWrapMul;
        let holds_in_kind = both(inout ctx, defined, lit(in ctx, wraps || fits))?;
        return Option::Some(make(a.kind, sink bits, holds_in_kind));
    }
    match op {
        Op::TermBitAnd => return word_op(inout ctx, in a, in b, Operator::WordAnd, defined),
        Op::TermBitOr => return word_op(inout ctx, in a, in b, Operator::WordOr, defined),
        Op::TermBitXor => return word_op(inout ctx, in a, in b, Operator::WordXor, defined),
        Op::TermWrapAdd => return word_op(inout ctx, in a, in b, Operator::WordAdd, defined),
        Op::TermWrapSub => return word_op(inout ctx, in a, in b, Operator::WordSub, defined),
        Op::TermWrapMul => return word_op(inout ctx, in a, in b, Operator::WordMultiply, defined),
        Op::TermDiv => return division(inout ctx, in a, in b, false),
        Op::TermRem => return division(inout ctx, in a, in b, true),
        _ => {},
    }
    let operator = match op {
        Op::TermAdd => Operator::WordAdd,
        Op::TermSub => Operator::WordSub,
        Op::TermMul => Operator::WordMultiply,
        _ => return Option::None,
    };
    let bits = words_combine(inout ctx.g, ctx.falsity, in a.bits, in b.bits, operator)?;
    let fits = no_overflow(inout ctx, op, in a, in b, in bits)?;
    Option::Some(make(a.kind, sink bits, both(inout ctx, defined, fits)?))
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


const MAX_PREDICATE_NODES:u64=256;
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

// Actual finite AIG equality projection. Source declarations are copied;
// qualified calls are flattened to their named local source equivalents.
// Builder operation records are observed separately; no SAT oracle is simulated.
const MAX_INPUTS:u64=1048576;
const MAX_GATES:u64=1048576;
const MAX_WIDTH:u64=64;
const GATE_ALLOWANCE_PER_BIT:u64=10;
const CERT_BIT_AND:u64=0;
const CERT_BIT_OR:u64=1;
const CERT_BIT_XOR:u64=2;
const LITERAL_RADIX:u64=2;
copy struct EqRecord {width:u64,wire:u64}
struct Builder {
    inputs:u64,
    left:ChunkSeq[u64],
    right:ChunkSeq[u64],
    records:ChunkSeq[EqRecord],
    refused:u64,
}
copy enum Operator {
    WordAdd,WordSub,WordMultiply,WordDiv,WordRemainder,WordShiftLeft,WordShiftRight,
    WordSaturatingAdd,WordSaturatingSub,WordAnd,WordOr,WordXor,
}
copy enum RangeOp {UnsignedLess,WordEquality,Sum,Difference}
fn record(inout g:Builder,op:RangeOp,in a:ChunkSeq[u64],in b:ChunkSeq[u64],in bits:ChunkSeq[u64]) {
    if op==RangeOp::WordEquality {
        g.records.push(EqRecord{width:a.len(),wire:bits.try_get(0).unwrap_or(0)});
    } else {g.refused=g.refused+%1;}
}
fn record_quotient(inout g:Builder,in a:ChunkSeq[u64],in b:ChunkSeq[u64],in bits:ChunkSeq[u64]) {
    g.refused=g.refused+%1;
}
fn new(inputs:u64)->Option[Builder] {
    if inputs>MAX_INPUTS {return Option::None;}
    Option::Some(Builder{inputs,left:ChunkSeq::new[u64](),right:ChunkSeq::new[u64](),records:ChunkSeq::new[EqRecord](),refused:0})
}

pub fn at(in values: ChunkSeq[u64], index: u64) -> u64 {
    values.try_get(index).unwrap_or(0)
}

pub fn c_negate(lit: u64) -> u64 {
    lit ^ 1
}

pub fn first_consumer(inputs: u64, a: u64, b: u64) -> u64 {
    let newest = (if a > b { a } else { b }) / 2;
    if newest > inputs { newest -% inputs } else { 0 }
}

fn and_gate(inputs: u64, in left: ChunkSeq[u64], in right: ChunkSeq[u64], a: u64, b: u64) -> u64 {
    if a < 2 || b < 2 {
        return 0;
    }
    if a == b {
        return a;
    }
    for i in first_consumer(inputs, a, b)..left.len() {
        let l = at(in left, i);
        let r = at(in right, i);
        if (l == a && r == b) || (l == b && r == a) {
            return ((inputs +% i) +% 1) *% 2;
        }
    }
    0
}

fn or_gate(inputs: u64, in left: ChunkSeq[u64], in right: ChunkSeq[u64], a: u64, b: u64) -> u64 {
    let both_not = and_gate(inputs, in left, in right, c_negate(a), c_negate(b));
    if both_not == 0 { 0 } else { c_negate(both_not) }
}

fn xor_gate(inputs: u64, in left: ChunkSeq[u64], in right: ChunkSeq[u64], a: u64, b: u64) -> u64 {
    let x = and_gate(inputs, in left, in right, a, c_negate(b));
    let y = and_gate(inputs, in left, in right, c_negate(a), b);
    if x == 0 || y == 0 {
        return 0;
    }
    let both_not = and_gate(inputs, in left, in right, c_negate(x), c_negate(y));
    if both_not == 0 { 0 } else { c_negate(both_not) }
}

fn valid_words(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    in output: ChunkSeq[u64],
) -> bool {
    let width = a.len();
    if inputs > MAX_INPUTS
        || left.len() > MAX_GATES
        || left.len() != right.len()
        || width == 0
        || width > MAX_WIDTH
        || width != b.len()
        || width != output.len()
    {
        return false;
    }
    for i in 0..left.len() {
        let l = at(in left, i);
        let r = at(in right, i);
        let variable = (inputs +% i) +% 1;
        if l < 2 || r < 2 || l / 2 >= variable || r / 2 >= variable {
            return false;
        }
    }
    let max_var = inputs +% left.len();
    for i in 0..width {
        let x = at(in a, i);
        let y = at(in b, i);
        let z = at(in output, i);
        if x < 2 || y < 2 || z < 2 || x / 2 > max_var || y / 2 > max_var || z / 2 > max_var {
            return false;
        }
    }
    true
}

fn different_wire(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
) -> u64 {
    let mut different = xor_gate(inputs, in left, in right, at(in a, 0), at(in b, 0));
    if different == 0 {
        return 0;
    }
    for i in 1..a.len() {
        let bit = xor_gate(inputs, in left, in right, at(in a, i), at(in b, i));
        if bit == 0 {
            return 0;
        }
        different = or_gate(inputs, in left, in right, different, bit);
        if different == 0 {
            return 0;
        }
    }
    different
}

pub fn check_equal(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    output: u64,
) -> bool {
    if a.is_empty() || a.len() > MAX_WIDTH || a.len() != b.len() {
        return false;
    }
    let mut word = ChunkSeq::new[u64]();
    word.extend(in a.as_slice());
    if !word.try_set(0, output) || !valid_words(inputs, in left, in right, in a, in b, in word) {
        return false;
    }
    let different = different_wire(inputs, in left, in right, in a, in b);
    different != 0 && c_negate(different) == output
}

pub fn false_wire(inputs: u64, in left: ChunkSeq[u64], in right: ChunkSeq[u64]) -> Option[u64] {
    if left.is_empty() || (at(in left, 0) ^ 1) != at(in right, 0) {
        return Option::None;
    }
    Option::Some((inputs +% 1) *% LITERAL_RADIX)
}

fn word_from_literals(in bits: Slice[u64], zero: u64) -> Option[u64] {
    if bits.is_empty() || bits.len() > MAX_WIDTH {
        return Option::None;
    }
    let mut value = 0u64;
    for i in 0..bits.len() {
        let wire = bits.try_get(i)?;
        if wire == c_negate(zero) {
            value = value | wrapping_shl_u64(1, wrapping_u32(i));
        } else if wire != zero {
            return Option::None;
        }
    }
    Option::Some(value)
}

pub fn literal_predicate(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    less: bool,
) -> Option[u64] {
    let zero = false_wire(inputs, in left, in right)?;
    let x = word_from_literals(in a.as_slice(), zero)?;
    let y = word_from_literals(in b.as_slice(), zero)?;
    if !valid_words(inputs, in left, in right, in a, in b, in a) {
        return Option::None;
    }
    let holds = if less { x < y } else { x == y };
    Option::Some(if holds { c_negate(zero) } else { zero })
}

fn uniform(in bits: Slice[u64], wire: u64) -> bool {
    for bit in bits {
        if bit != wire {
            return false;
        }
    }
    true
}

pub fn reflexive_predicate(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    less: bool,
) -> Option[u64] {
    if !valid_words(inputs, in left, in right, in a, in b, in a) {
        return Option::None;
    }
    if less {
        match false_wire(inputs, in left, in right) {
            Option::Some(z) =>
                if uniform(in b.as_slice(), z) || uniform(in a.as_slice(), c_negate(z))
            {
                return Option::Some(z);
            },
            Option::None => return Option::None,
        }
    }
    for i in 0..a.len() {
        if at(in a, i) != at(in b, i) {
            return Option::None;
        }
    }
    match false_wire(inputs, in left, in right) {
        Option::Some(z) => Option::Some(if less { z } else { c_negate(z) }),
        Option::None => Option::None,
    }
}

pub fn rewrite_bitwise(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    op: u64,
) -> Option[ChunkSeq[u64]] {
    if !valid_words(inputs, in left, in right, in a, in b, in a) {
        return Option::None;
    }
    let Option::Some(z) = false_wire(inputs, in left, in right) else {
        return Option::None;
    };
    let mut bits = ChunkSeq::new[u64]();
    for i in 0..a.len() {
        let x = at(in a, i);
        let y = at(in b, i);
        if x == y && (op == CERT_BIT_AND || op == CERT_BIT_OR) {
            bits.push(x);
        } else if x == y && op == CERT_BIT_XOR {
            bits.push(z);
        } else if x == z || y == z {
            if op == CERT_BIT_AND {
                bits.push(z);
            } else if op == CERT_BIT_OR || op == CERT_BIT_XOR {
                bits.push(if x == z { y } else { x });
            } else {
                return Option::None;
            }
        } else if x == c_negate(z) || y == c_negate(z) {
            let other = if x == c_negate(z) { y } else { x };
            if op == CERT_BIT_AND {
                bits.push(other);
            } else if op == CERT_BIT_OR {
                bits.push(c_negate(z));
            } else if op == CERT_BIT_XOR {
                bits.push(c_negate(other));
            } else {
                return Option::None;
            }
        } else if x == c_negate(y) {
            if op == CERT_BIT_AND {
                bits.push(z);
            } else if op == CERT_BIT_OR || op == CERT_BIT_XOR {
                bits.push(c_negate(z));
            } else {
                return Option::None;
            }
        } else {
            return Option::None;
        }
    }
    Option::Some(bits)
}

pub fn check_bitwise(
    inputs: u64,
    in left: ChunkSeq[u64],
    in right: ChunkSeq[u64],
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    in output: ChunkSeq[u64],
    op: u64,
) -> bool {
    if op != CERT_BIT_AND && op != CERT_BIT_OR && op != CERT_BIT_XOR {
        return false;
    }
    if !valid_words(inputs, in left, in right, in a, in b, in output) {
        return false;
    }
    for i in 0..a.len() {
        let x = at(in a, i);
        let y = at(in b, i);
        let bit = if op == CERT_BIT_AND {
            and_gate(inputs, in left, in right, x, y)
        } else if op == CERT_BIT_OR {
            or_gate(inputs, in left, in right, x, y)
        } else {
            xor_gate(inputs, in left, in right, x, y)
        };
        if bit == 0 || bit != at(in output, i) {
            return false;
        }
    }
    true
}
pub fn g_negate(lit: u64) -> u64 {
    if lit % 2 == 0 { lit +% 1 } else { lit -% 1 }
}

fn valid(in graph: Builder, lit: u64) -> bool {
    graph.left.len() == graph.right.len()
        && lit >= 2
        && lit / 2 <= (graph.inputs +% graph.left.len())
}

fn gate(inout graph.{left, right, inputs}: Builder, a: u64, b: u64) -> u64 {
    // AND is idempotent and commutative. Reuse existing gates so equivalent
    // bit-vector operations do not duplicate entire AIG subgraphs.
    if a == b {
        return a;
    }
    let left = if a < b { a } else { b };
    let right = if a < b { b } else { a };
    for i in first_consumer(graph.inputs, left, right)..graph.left.len() {
        if graph.left.try_get(i).unwrap_or(0) == left
            && graph.right.try_get(i).unwrap_or(0) == right
        {
            return ((graph.inputs +% i) +% 1) *% 2;
        }
    }
    graph.left.push(left);
    graph.right.push(right);
    ((graph.inputs +% graph.left.len()) *% 2)
}

fn or(inout graph.{inputs, left, right}: Builder, a: u64, b: u64) -> u64 {
    g_negate(gate(inout graph, g_negate(a), g_negate(b)))
}

fn xor(inout graph.{inputs, left, right}: Builder, a: u64, b: u64) -> u64 {
    let a_only = gate(inout graph, a, g_negate(b));
    let b_only = gate(inout graph, g_negate(a), b);
    g_negate(gate(inout graph, g_negate(a_only), g_negate(b_only)))
}

fn all_valid(in graph: Builder, in a: Slice[u64], in b: Slice[u64]) -> bool {
    for i in 0..a.len() {
        if !valid(in graph, a.try_get(i).unwrap_or(0))
            || !valid(in graph, b.try_get(i).unwrap_or(0))
        {
            return false;
        }
    }
    true
}

fn operands_ok(in graph: Builder, in a: ChunkSeq[u64], in b: ChunkSeq[u64]) -> bool {
    let width = a.len();
    if width == 0
        || width > MAX_WIDTH
        || width != b.len()
        || graph.left.len() != graph.right.len()
        || graph.inputs > MAX_INPUTS
        || graph.left.len() > (MAX_GATES -% (width *% GATE_ALLOWANCE_PER_BIT))
    {
        return false;
    }
    all_valid(in graph, in a.as_slice(), in b.as_slice())
}

pub fn equal(inout graph: Builder, in a: ChunkSeq[u64], in b: ChunkSeq[u64]) -> Option[u64] {
    let width = a.len();
    if !operands_ok(in graph, in a, in b) {
        return Option::None;
    }
    let mut different = xor(inout graph, a.try_get(0).unwrap_or(0), b.try_get(0).unwrap_or(0));
    for i in 1..width {
        let bit = xor(inout graph, a.try_get(i).unwrap_or(0), b.try_get(i).unwrap_or(0));
        different = or(inout graph, different, bit);
    }
    Option::Some(g_negate(different))
}

pub fn bitwise(
    inout graph: Builder,
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    op: u64,
) -> Option[ChunkSeq[u64]] {
    let width = a.len();
    if op != CERT_BIT_AND && op != CERT_BIT_OR && op != CERT_BIT_XOR {
        return Option::None;
    }
    if !operands_ok(in graph, in a, in b) {
        return Option::None;
    }
    let mut output = ChunkSeq::new[u64]();
    for i in 0..width {
        let x = a.try_get(i).unwrap_or(0);
        let y = b.try_get(i).unwrap_or(0);
        let bit = if op == CERT_BIT_AND {
            gate(inout graph, x, y)
        } else if op == CERT_BIT_OR {
            or(inout graph, x, y)
        } else {
            xor(inout graph, x, y)
        };
        output.push(bit);
    }
    Option::Some(output)
}
// Actual selected bitwise tail of build_word, with explicit non-bitwise refusal.
fn build_word(inout g:Builder,in a:ChunkSeq[u64],in b:ChunkSeq[u64],op:Operator)->Option[ChunkSeq[u64]] {
    let code = match op {
        Operator::WordAnd => CERT_BIT_AND,
        Operator::WordOr => CERT_BIT_OR,
        Operator::WordXor => CERT_BIT_XOR,
        Operator::WordAdd => return Option::None,
        Operator::WordSub => return Option::None,
        Operator::WordMultiply => return Option::None,
        Operator::WordDiv => return Option::None,
        Operator::WordRemainder => return Option::None,
        Operator::WordShiftLeft => return Option::None,
        Operator::WordShiftRight => return Option::None,
        Operator::WordSaturatingAdd => return Option::None,
        Operator::WordSaturatingSub => return Option::None,
    };
    match rewrite_bitwise(g.inputs, in g.left, in g.right, in a, in b, code) {
        Option::Some(v) => return Option::Some(v),
        Option::None => {},
    }
    let Option::Some(v) = bitwise(inout g, in a, in b, code) else {
        return Option::None;
    };
    if check_bitwise(g.inputs, in g.left, in g.right, in a, in b, in v, code) {
        Option::Some(v)
    } else {
        Option::None
    }
}
// Less-than and non-equality arithmetic do not enter the admitted Eq branch.
// Calls outside that branch refuse or increment the projection refusal count.
copy struct BoundaryTest {choose_left:bool,endpoint:u64,inverted:bool}
fn order_boundary(inputs:u64,in left:ChunkSeq[u64],in right:ChunkSeq[u64],in a:ChunkSeq[u64],in b:ChunkSeq[u64])->Option[BoundaryTest] {Option::None}
fn unsigned_less(inout g:Builder,in a:ChunkSeq[u64],in b:ChunkSeq[u64])->Option[u64] {g.refused=g.refused+%1;Option::None}
fn check_unsigned_less(inputs:u64,in left:ChunkSeq[u64],in right:ChunkSeq[u64],in a:ChunkSeq[u64],in b:ChunkSeq[u64],wire:u64)->bool {false}
fn boolean_binary(inout ctx:Context,op:Op,in a:Term,in b:Term)->Option[Term] {ctx.g.refused=ctx.g.refused+%1;Option::None}
fn known_factor(in ctx:Context,in value:Term)->Option[u64] {Option::None}
fn folded_arithmetic(in ctx:Context,op:Op,in a:Term,in b:Term)->Option[(ChunkSeq[u64],bool)] {Option::None}
fn word_op(inout ctx:Context,in a:Term,in b:Term,op:Operator,defined:u64)->Option[Term] {Option::None}
fn division(inout ctx:Context,in a:Term,in b:Term,remainder:bool)->Option[Term] {ctx.g.refused=ctx.g.refused+%1;Option::None}
fn words_less(inout g:Builder,in a:ChunkSeq[u64],in b:ChunkSeq[u64],signed:bool)->Option[u64] {g.refused=g.refused+%1;Option::None}
fn words_combine(inout g:Builder,falsity:u64,in a:ChunkSeq[u64],in b:ChunkSeq[u64],op:Operator)->Option[ChunkSeq[u64]] {g.refused=g.refused+%1;Option::None}
fn no_overflow(inout ctx:Context,op:Op,in a:Term,in b:Term,in result:ChunkSeq[u64])->Option[u64] {ctx.g.refused=ctx.g.refused+%1;Option::None}

fn has_constant(in g: Builder, in word: Slice[u64]) -> bool {
    let Option::Some(zero) = false_wire(
        g.inputs,
        in g.left,
        in g.right,
    ) else {
        return false;
    };
    for i in 0..word.len() {
        if let Option::Some(bit) = word.try_get(i) {
            if bit == zero || bit == opposite(zero) {
                return true;
            }
        }
    }
    false
}

fn precedes(in a: Slice[u64], in b: Slice[u64]) -> bool {
    for i in 0..a.len() {
        let x = a.try_get(i).unwrap_or(0);
        let y = b.try_get(i).unwrap_or(0);
        if x != y {
            return x < y;
        }
    }
    false
}

fn reversed_less(inout g: Builder, in a: ChunkSeq[u64], in b: ChunkSeq[u64]) -> Option[u64] {
    let Option::Some(reversed) = unsigned_less(inout g, in b, in a) else {
        return Option::None;
    };
    let Option::Some(same) = equal(inout g, in a, in b) else {
        return Option::None;
    };
    let Option::Some(v) = conjunction(inout g, opposite(reversed), opposite(same)) else {
        return Option::None;
    };
    if check_unsigned_less(g.inputs, in g.left, in g.right, in a, in b, v) {
        Option::Some(v)
    } else {
        Option::None
    }
}
pub fn unit_clause(literal: u64) -> ChunkSeq[u64] {
    let mut clause = ChunkSeq::new[u64]();
    clause.push(literal);
    clause
}

fn raw_predicate(
    inout g: Builder,
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    less: bool,
) -> Option[u64] {
    match reflexive_predicate(
        g.inputs,
        in g.left,
        in g.right,
        in a,
        in b,
        less,
    ) {
        Option::Some(v) => return Option::Some(v),
        Option::None => {},
    }
    // Constant bits fold comparator gates away, so a word with one keeps its
    // direct comparator.
    if less
        && precedes(in b.as_slice(), in a.as_slice())
        && !has_constant(in g, in a.as_slice())
        && !has_constant(in g, in b.as_slice())
    {
        if let Option::Some(v) = reversed_less(inout g, in a, in b) {
            return Option::Some(v);
        }
    }
    let output = if less {
        unsigned_less(inout g, in a, in b)
    } else {
        equal(inout g, in a, in b)
    };
    let v = match output {
        Option::Some(v) => v,
        Option::None => return Option::None,
    };
    let ok = if less {
        check_unsigned_less(g.inputs, in g.left, in g.right, in a, in b, v)
    } else {
        check_equal(g.inputs, in g.left, in g.right, in a, in b, v)
    };
    if ok { Option::Some(v) } else { Option::None }
}

fn reduced_predicate(
    inout g: Builder,
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    less: bool,
) -> Option[u64] {
    if let Option::Some(wire) = literal_predicate(
        g.inputs,
        in g.left,
        in g.right,
        in a,
        in b,
        less,
    ) {
        return Option::Some(wire);
    }
    if less {
        match order_boundary(g.inputs, in g.left, in g.right, in a, in b) {
            Option::Some(test) => {
                let mut bound = ChunkSeq::new[u64]();
                bound.resize(a.len(), test.endpoint);
                let equal = if test.choose_left {
                    raw_predicate(inout g, in a, in bound, false)
                } else {
                    raw_predicate(inout g, in b, in bound, false)
                };
                return match equal {
                    Option::Some(v) => Option::Some(if test.inverted { opposite(v) } else { v }),
                    Option::None => Option::None,
                };
            },
            Option::None => {},
        }
    }
    raw_predicate(inout g, in a, in b, less)
}

pub fn predicate(
    inout g: Builder,
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    less: bool,
) -> Option[u64] {
    let Option::Some(wire) = reduced_predicate(inout g, in a, in b, less) else {
        return Option::None;
    };
    let result = unit_clause(wire);
    record(
        inout g,
        if less {
            RangeOp::UnsignedLess
        } else {
            RangeOp::WordEquality
        },
        in a,
        in b,
        in result,
    );
    Option::Some(wire)
}

pub fn combine(
    inout g: Builder,
    in a: ChunkSeq[u64],
    in b: ChunkSeq[u64],
    op: Operator,
) -> Option[ChunkSeq[u64]] {
    let Option::Some(bits) = build_word(inout g, in a, in b, op) else {
        return Option::None;
    };
    match op {
        Operator::WordAdd => record(
            inout g,
            RangeOp::Sum,
            in a,
            in b,
            in bits,
        ),
        Operator::WordSub => record(
            inout g,
            RangeOp::Difference,
            in a,
            in b,
            in bits,
        ),
        Operator::WordDiv => record_quotient(inout g, in a, in b, in bits),
        _ => {},
    }
    Option::Some(bits)
}

pub fn conjunction(inout g: Builder, a: u64, b: u64) -> Option[u64] {
    let xs = unit_clause(a);
    let ys = unit_clause(b);
    match combine(inout g, in xs, in ys, Operator::WordAnd) {
        Option::Some(v) => v.try_get(0),
        Option::None => Option::None,
    }
}

pub fn input_bit(index: u64) -> u64 {
    (index +% 1) *% LITERAL_RADIX
}
fn limb(in bits: Slice[u64], start: u64, count: u64) -> ChunkSeq[u64] {
    let mut wires = ChunkSeq::new[u64]();
    for i in 0..count {
        wires.push(bits.try_get(start +% i).unwrap_or(0));
    }
    wires
}

fn low_limb(in bits: Slice[u64]) -> ChunkSeq[u64] {
    limb(in bits, 0, LIMB_BITS)
}

fn high_limb(in bits: Slice[u64]) -> ChunkSeq[u64] {
    limb(in bits, LIMB_BITS, bits.len() -% LIMB_BITS)
}

pub fn words_equal(inout g: Builder, in a: ChunkSeq[u64], in b: ChunkSeq[u64]) -> Option[u64] {
    if a.len() <= LIMB_BITS {
        return predicate(inout g, in a, in b, false);
    }
    let low_a = low_limb(in a.as_slice());
    let low_b = low_limb(in b.as_slice());
    let high_a = high_limb(in a.as_slice());
    let high_b = high_limb(in b.as_slice());
    let low = predicate(inout g, in low_a, in low_b, false)?;
    let high = predicate(inout g, in high_a, in high_b, false)?;
    conjunction(inout g, low, high)
}

fn both(inout ctx.{g}: Context, a: u64, b: u64) -> Option[u64] {
    conjunction(inout ctx.g, a, b)
}

pub fn from_literal(in ctx: Context, wire: u64, defined: u64) -> Term {
    let mut bits = ChunkSeq::new[u64]();
    bits.push(wire);
    make(KIND_BOOL, sink bits, defined)
}

pub fn holds(inout ctx.{g}: Context, in t: Term) -> Option[u64] {
    if t.kind != KIND_BOOL {
        return Option::None;
    }
    let value = t.bits.try_get(0)?;
    both(inout ctx, t.defined, value)
}

pub fn context(inputs: u64) -> Option[Context] {
    if inputs == 0 {
        return Option::None;
    }
    let mut g = new(inputs)?;
    let first = input_bit(0);
    let falsity = conjunction(inout g, first, opposite(first))?;
    Option::Some(Context { g, next: 0, falsity, assumed: opposite(falsity), products: false })
}

// Exact original exit_check row traversal, with an observation-only
// check boundary. The callback performs the actual encode_pred and
// holds and logs the actual goal; it does not invoke or fake a solver.
copy struct Post {name:u32,slot:u64,pred:Pred}
struct Frame {locals:ChunkSeq[Local],reach:u64}
copy struct PostObservation {slot_name:u32,descriptor:Val,reach:u64,goal:u64}
fn refined_option(in a:Ast,ty:u32)->bool {false}
fn check_option(in a:Ast,inout p:Prover,reach:u64,value:Val,ty:u32,in old:ChunkSeq[Local],start:u32,end:u32)->bool {
    p.declined=true;
    false
}
fn check(in a:Ast,inout p:Prover,reach:u64,in pred:Pred,value:Val,in old:ChunkSeq[Local],start:u32,end:u32)->bool {
    let goal=match encode_pred(in a,inout p,in pred,value,in old){Option::Some(t)=>t,Option::None=>{p.declined=true;return false;}};
    let wire=match holds(inout p.ctx,in goal){Option::Some(w)=>w,Option::None=>{p.declined=true;return false;}};
    p.observations.push(PostObservation{slot_name:pred.binder,descriptor:value,reach,goal:wire});
    true
}
fn exit_check(
    in a: Ast,
    inout p: Prover,
    in fr: Frame,
    in entry: ChunkSeq[Local],
    result: Val,
    start: u32,
    end: u32,
) -> bool {
    if refined_option(in a, p.result_ty)
        && !check_option(in a, inout p, fr.reach, result, p.result_ty, in entry, start, end)
    {
        return false;
    }
    for i in 0..p.posts.len() {
        let post = match p.posts.try_get(i) {
            Option::Some(v) => v,
            Option::None => return false,
        };
        let current = match fr.locals.try_get(post.slot) {
            Option::Some(l) => l.val,
            Option::None => {
                p.declined = true;
                return false;
            },
        };
        if !check(in a, inout p, fr.reach, in post.pred, current, in entry, start, end) {
            return false;
        }
    }
    if p.result_pred.state == PRED_OK {
        let pred = p.result_pred;
        let fitted = fit(inout p, result, pred.shape);
        return check(in a, inout p, fr.reach, in pred, fitted, in entry, start, end);
    }
    true
}

// Independent complete graph-value controls. Input truth is supplied by
// the fixture, not inferred from symbolic descriptor or wire indices.
const EQ_NAME:u32=0;
const BINDER_NAME:u32=10;
const OLD_NAME:u32=11;
const UNRELATED_NAME:u32=12;
const BINDER_ID:u32=0;
const OLD_ID:u32=1;
const EQ_ID:u32=2;
const FIXTURE_NAME_EQ:u32=36;
const FIXTURE_NAME_NE:u32=37;
const PRED_OK:u64=1;
const PRED_NONE:u64=0;
const MAX_PATTERN:u64=8;
const EQ_MODES:u64=6;

fn fixture_expr(kind:u8,a:u32,b:u32,c:u32)->ExprNode {
    ExprNode{kind,start:0,end:1,a,b,c,d:none(),e:none()}
}
fn fixture_ast(mode:u64,wrong_op:bool)->Ast {
    let mut a=Ast{exprs:ChunkSeq::new[ExprNode](),lits:ChunkSeq::new[Lit](),constants:ChunkSeq::new[ConstantDecl](),
        suffixes:ChunkSeq::new[u32](),names:ChunkSeq::new[u32](),type_names:ChunkSeq::new[u32](),
        shapes:ChunkSeq::new[Shape](),places:ChunkSeq::new[Val]()};
    a.names.push(if wrong_op {FIXTURE_NAME_NE}else{FIXTURE_NAME_EQ});
    a.exprs.push(fixture_expr(EX_NAME,BINDER_NAME,none(),none()));
    a.exprs.push(fixture_expr(EX_NAME,if mode==3{BINDER_NAME}else{OLD_NAME},none(),none()));
    a.exprs.push(fixture_expr(EX_BINARY,EQ_NAME,BINDER_ID,OLD_ID));
    a
}
fn fixture_prover(width:u64,mode:u64)->Option[Prover] {
    let ctx=context(width*%2)?;
    let mut p=Prover{ctx,wires:ChunkSeq::new[u64](),wide_lits:ChunkSeq::new[WideLit](),
        kids:ChunkSeq::new[Val](),labels:ChunkSeq::new[u32](),pending_kids:ChunkSeq::new[Val](),
        pending_labels:ChunkSeq::new[u32](),loan_path:ChunkSeq::new[u64](),marker:723,
        owned:ChunkSeq::new[OwnedLocal](),unpacking:ChunkSeq::new[u32](),
        posts:ChunkSeq::new[Post](),result_ty:none(),result_pred:Pred{state:PRED_NONE,binder:none(),expr:none(),shape:unknown_shape(),ty:none()},declined:false,observations:ChunkSeq::new[PostObservation]()};
    for i in 0..width {
        let wire=if mode==2 || mode==5 {if i%2==0{p.ctx.falsity}else{truth(in p.ctx)}} else {input_bit(i)};
        p.wires.push(wire);
    }
    for i in 0..width {
        let wire=if mode==5 {if i%2==0{truth(in p.ctx)}else{p.ctx.falsity}} else if mode==2 {if i%2==0{p.ctx.falsity}else{truth(in p.ctx)}} else {input_bit(width+%i)};
        p.wires.push(wire);
    }
    Option::Some(p)
}
fn wire_truth(in entries:ChunkSeq[bool],wire:u64)->Option[bool] {
    if wire<LITERAL_RADIX {return Option::None;}
    let value=entries.try_get((wire/LITERAL_RADIX)-%1)?;
    Option::Some(if wire%LITERAL_RADIX==0{value}else{!value})
}
fn graph_truth(in g:Builder,in input:ChunkSeq[bool],wire:u64)->Option[bool] {
    if g.inputs!=input.len() || g.left.len()!=g.right.len(){return Option::None;}
    let mut values=ChunkSeq::new[bool]();
    values.extend(in input.as_slice());
    for i in 0..g.left.len(){
        let x=wire_truth(in values,g.left.try_get(i)?)?;
        let y=wire_truth(in values,g.right.try_get(i)?)?;
        values.push(x&&y);
    }
    wire_truth(in values,wire)
}
fn input_value(index:u64,width:u64,pattern:u64)->bool {
    if width==0{return false;}
    let j=index%width;
    if pattern==0 {return false;}
    if pattern==1 {return true;}
    if pattern==2 {return j%2==0;}
    if pattern==3 {return j%2==1;}
    if pattern==4 {return index<width;}
    if pattern==5 {return index>=width;}
    if pattern==6 {return index==width-%1;}
    index==width
}
fn expected_eq(width:u64,mode:u64,pattern:u64)->bool {
    if mode==1 || mode==2 || mode==3 {return true;}
    if mode==5{return false;}
    for i in 0..width {
        if input_value(i,width,pattern)!=input_value(width+%i,width,pattern){return false;}
    }
    true
}
fn check_control(width:u64,mode:u64,pattern:u64,kind:u64)->bool {
    let a=fixture_ast(mode,false);
    let mut p=match fixture_prover(width,mode){Option::Some(p)=>p,Option::None=>return false};
    let current=Val{kind,width,at:0};
    let previous=Val{kind,width,at:if mode==1{0}else{width}};
    let mut old=ChunkSeq::new[Local]();
    // A conflicting binder-named old entry must not override current;
    // a repeated old name must select the last matching old row.
    old.push(Local{name:BINDER_NAME,val:Val{kind,width,at:width}});
    old.push(Local{name:OLD_NAME,val:Val{kind,width,at:0}});
    old.push(Local{name:UNRELATED_NAME,val:Val{kind,width,at:0}});
    old.push(Local{name:OLD_NAME,val:previous});
    let pred=Pred{state:PRED_OK,binder:BINDER_NAME,expr:EQ_ID,shape:shape_of(current),ty:none()};
    let goal=match encode_pred(in a,inout p,in pred,current,in old){Option::Some(t)=>t,Option::None=>return false};
    if goal.kind!=KIND_BOOL || goal.bits.len()!=1 || p.ctx.g.refused!=0 || p.wires.len()!=width*%2{return false;}
    let bit=goal.bits.try_get(0).unwrap_or(0);
    let held=match holds(inout p.ctx,in goal){Option::Some(w)=>w,Option::None=>return false};
    let mut input=ChunkSeq::new[bool]();
    for i in 0..width*%2 {input.push(input_value(i,width,pattern));}
    let expected=expected_eq(width,mode,pattern);
    let records=p.ctx.g.records.len()==(if width<=LIMB_BITS{1}else{2});
    records && graph_truth(in p.ctx.g,in input,goal.defined)==Option::Some(true)
        && graph_truth(in p.ctx.g,in input,bit)==Option::Some(expected)
        && graph_truth(in p.ctx.g,in input,held)==Option::Some(expected)
        && p.ctx.g.refused==0
}
fn refusal_control(case:u64)->bool {
    let width=8;
    let a=fixture_ast(0,false);
    let mut p=match fixture_prover(width,0){Option::Some(p)=>p,Option::None=>return false};
    let current=Val{kind:KIND_UNSIGNED,width,at:0};
    let mut old=ChunkSeq::new[Local]();
    if case!=0 {
        old.push(Local{name:OLD_NAME,val:Val{
            kind:if case==1{KIND_SIGNED}else{KIND_UNSIGNED},
            width:if case==2{width-%1}else{width},
            at:if case==3{width*%2}else{width}}});
    }
    let pred=Pred{state:PRED_OK,binder:BINDER_NAME,expr:EQ_ID,shape:shape_of(current),ty:none()};
    match encode_pred(in a,inout p,in pred,current,in old){Option::Some(t)=>false,Option::None=>true}
}
fn false_defined_control()->bool {
    let mut ctx=match context(2){Option::Some(c)=>c,Option::None=>return false};
    let t=from_literal(in ctx,truth(in ctx),ctx.falsity);
    let held=match holds(inout ctx,in t){Option::Some(w)=>w,Option::None=>return false};
    let mut input=ChunkSeq::new[bool]();
    input.push(true);input.push(false);
    graph_truth(in ctx.g,in input,held)==Option::Some(false)
}
fn constant_precedence_control()->bool {
    let width=8;
    let mut a=fixture_ast(1,false);
    a.lits.push(Lit{kind:LIT_INT,neg:false,bits:1,hi:0});
    a.shapes.push(shape(KIND_UNSIGNED,width));
    a.constants.push(ConstantDecl{name:BINDER_NAME,ty:0,initializer:none(),literal:0,
        untyped:false,public:false,exported:false,start:0,end:1});
    let mut p=match fixture_prover(width,1){Option::Some(p)=>p,Option::None=>return false};
    let current=Val{kind:KIND_UNSIGNED,width,at:0};
    let mut old=ChunkSeq::new[Local]();
    old.push(Local{name:OLD_NAME,val:current});
    let pred=Pred{state:PRED_OK,binder:BINDER_NAME,expr:EQ_ID,shape:shape_of(current),ty:none()};
    let goal=match encode_pred(in a,inout p,in pred,current,in old){Option::Some(t)=>t,Option::None=>return false};
    let bit=goal.bits.try_get(0).unwrap_or(0);
    let mut input=ChunkSeq::new[bool]();
    input.resize(width*%2,false);
    graph_truth(in p.ctx.g,in input,bit)==Option::Some(false)
        && p.ctx.g.refused==0
}
fn malformed_cert_control()->bool {
    let mut ctx=match context(2){Option::Some(c)=>c,Option::None=>return false};
    let a=unit_clause(input_bit(0));
    let b=unit_clause(input_bit(1));
    let wire=match predicate(inout ctx.g,in a,in b,false){Option::Some(w)=>w,Option::None=>return false};
    check_equal(ctx.g.inputs,in ctx.g.left,in ctx.g.right,in a,in b,wire)
        && !check_equal(ctx.g.inputs,in ctx.g.left,in ctx.g.right,in a,in b,opposite(wire))
        && !check_equal(ctx.g.inputs,in ctx.g.left,in ctx.g.right,in a,in b,0)
}
fn post_slot_control(wrong:bool)->bool {
    let width=8;
    let mut a=fixture_ast(0,false);
    // Second condition: a different binder against old A, not
    // the rewritten live B slot. Both predicates use source EX_NAME.
    a.exprs.push(fixture_expr(EX_NAME,UNRELATED_NAME,none(),none()));
    a.exprs.push(fixture_expr(EX_NAME,BINDER_NAME,none(),none()));
    a.exprs.push(fixture_expr(EX_BINARY,EQ_NAME,3,4));
    let mut p=match fixture_prover(width,0){Option::Some(p)=>p,Option::None=>return false};
    let old_a=Val{kind:KIND_UNSIGNED,width,at:0};
    let old_b=Val{kind:KIND_UNSIGNED,width,at:width};
    let mut entry=ChunkSeq::new[Local]();
    entry.push(Local{name:BINDER_NAME,val:old_a});
    entry.push(Local{name:OLD_NAME,val:old_b});
    let mut fr=Frame{locals:ChunkSeq::new[Local](),reach:truth(in p.ctx)};
    fr.locals.push(Local{name:BINDER_NAME,val:old_b});
    fr.locals.push(Local{name:OLD_NAME,val:if wrong{old_b}else{old_a}});
    p.posts.push(Post{name:BINDER_NAME,slot:0,pred:Pred{state:PRED_OK,binder:BINDER_NAME,expr:EQ_ID,shape:shape_of(old_b),ty:none()}});
    p.posts.push(Post{name:OLD_NAME,slot:1,pred:Pred{state:PRED_OK,binder:UNRELATED_NAME,expr:5,shape:shape_of(old_a),ty:none()}});
    let unit=Val{kind:4,width:0,at:0};
    if !exit_check(in a,inout p,in fr,in entry,unit,0,1) || p.declined || p.observations.len()!=2 {return false;}
    let first=match p.observations.try_get(0){Option::Some(o)=>o,Option::None=>return false};
    let second=match p.observations.try_get(1){Option::Some(o)=>o,Option::None=>return false};
    if first.descriptor.at!=width || second.descriptor.at!=(if wrong{width}else{0})
        || first.reach!=fr.reach || second.reach!=fr.reach{return false;}
    let mut input=ChunkSeq::new[bool]();
    for i in 0..width*%2 {input.push(i<width);}
    graph_truth(in p.ctx.g,in input,first.goal)==Option::Some(true)
        && graph_truth(in p.ctx.g,in input,second.goal)==Option::Some(!wrong)
}

fn opaque() -> Val {
    Val { kind: V_OPAQUE, width: 0, at: 0 }
}

pub fn fresh(inout ctx: Context, kind: u64, width: u64) -> Option[Term] {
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

fn either(inout ctx.{g}: Context, a: u64, b: u64) -> Option[u64] {
    Option::Some(opposite(conjunction(inout ctx.g, opposite(a), opposite(b))?))
}

pub fn lit_implies(inout ctx.{g}: Context, a: u64, b: u64) -> Option[u64] {
    either(inout ctx, opposite(a), b)
}

pub fn assume_literal(inout ctx.{assumed, g}: Context, wire: u64) -> bool {
    match both(inout ctx, ctx.assumed, wire) {
        Option::Some(joined) => {
            ctx.assumed = joined;
            true
        },
        Option::None => false,
    }
}

pub fn assume_under(inout ctx.{assumed, g}: Context, reach: u64, wire: u64) -> bool {
    match lit_implies(inout ctx, reach, wire) {
        Option::Some(guarded) => assume_literal(inout ctx, guarded),
        Option::None => false,
    }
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

const SWAP_LEFT:u32=100;
const SWAP_RIGHT:u32=101;
const SWAP_BINDER_A:u32=102;
const SWAP_BINDER_B:u32=103;
const SWAP_GROUPS:u64=4;

fn swap_eq_ast(self_b:bool)->Ast {
    let mut a=fixture_ast(0,false);
    a.exprs.truncate(0);
    a.exprs.push(fixture_expr(EX_NAME,SWAP_BINDER_A,none(),none()));
    a.exprs.push(fixture_expr(EX_NAME,SWAP_RIGHT,none(),none()));
    a.exprs.push(fixture_expr(EX_BINARY,EQ_NAME,0,1));
    a.exprs.push(fixture_expr(EX_NAME,SWAP_BINDER_B,none(),none()));
    a.exprs.push(fixture_expr(EX_NAME,if self_b{SWAP_RIGHT}else{SWAP_LEFT},none(),none()));
    a.exprs.push(fixture_expr(EX_BINARY,EQ_NAME,3,4));
    a
}

fn swap_empty(width:u64,budget:u64)->Option[Prover] {
    let mut p=fixture_prover(width,0)?;
    let ctx=context(budget)?;
    p.ctx=ctx;
    p.wires.truncate(0);
    Option::Some(p)
}

fn group_bits(in p:Prover,v:Val,kind:u64,width:u64,group:u64)->bool {
    if v.kind!=kind || v.width!=width || v.at!=group*%width{return false;}
    for i in 0..width {
        if p.wires.try_get(v.at+%i)!=Option::Some(input_bit(group*%width+%i)){return false;}
    }
    true
}

fn old_equal(width:u64,pattern:u64)->bool {
    for i in 0..width {
        if input_value(i,width,pattern)!=input_value(width+%i,width,pattern){return false;}
    }
    true
}

fn exact_fresh_assume_control(width:u64,kind:u64,pattern:u64,wrong:bool,reached:bool,self_b:bool)->bool {
    let a=swap_eq_ast(self_b);
    let mut p=match swap_empty(width,width*%SWAP_GROUPS){Option::Some(v)=>v,Option::None=>return false};
    let s=shape(kind,width);
    let x=fresh_val(inout p,s);
    let y=fresh_val(inout p,s);
    let renewed_a=fresh_val(inout p,s);
    let renewed_b=fresh_val(inout p,s);
    if !group_bits(in p,x,kind,width,0) || !group_bits(in p,y,kind,width,1)
        || !group_bits(in p,renewed_a,kind,width,2) || !group_bits(in p,renewed_b,kind,width,3)
        || p.ctx.next!=width*%SWAP_GROUPS || p.wires.len()!=width*%SWAP_GROUPS{return false;}
    let mut old=ChunkSeq::new[Local]();
    old.push(Local{name:SWAP_LEFT,val:x});
    old.push(Local{name:SWAP_RIGHT,val:y});
    let pa=Pred{state:PRED_OK,binder:SWAP_BINDER_A,expr:2,shape:s,ty:none()};
    let pb=Pred{state:PRED_OK,binder:SWAP_BINDER_B,expr:5,shape:s,ty:none()};
    let reach=if reached{truth(in p.ctx)}else{p.ctx.falsity};
    if !assume_pred(in a,inout p,reach,in pa,renewed_a,in old)
        || !assume_pred(in a,inout p,reach,in pb,renewed_b,in old) || p.declined{return false;}
    if !group_bits(in p,x,kind,width,0) || !group_bits(in p,y,kind,width,1)
        || !group_bits(in p,renewed_a,kind,width,2) || !group_bits(in p,renewed_b,kind,width,3)
        || p.wires.len()!=width*%SWAP_GROUPS{return false;}
    let mut input=ChunkSeq::new[bool]();
    for i in 0..width*%2 {input.push(input_value(i,width,pattern));}
    for i in 0..width {
        input.push(if wrong && i==0{!input_value(width+%i,width,pattern)}else{input_value(width+%i,width,pattern)});
    }
    for i in 0..width {input.push(input_value(i,width,pattern));}
    let expected=!reached||(!wrong&&(!self_b||old_equal(width,pattern)));
    graph_truth(in p.ctx.g,in input,p.ctx.assumed)==Option::Some(expected) && p.ctx.g.refused==0
}

fn fresh_exhaustion_control()->bool {
    let width=8;
    let mut p=match swap_empty(width,width*%3){Option::Some(v)=>v,Option::None=>return false};
    let s=shape(KIND_UNSIGNED,width);
    let x=fresh_val(inout p,s);let y=fresh_val(inout p,s);let z=fresh_val(inout p,s);
    let failed=fresh_val(inout p,s);
    failed.kind==V_UNKNOWN && group_bits(in p,x,KIND_UNSIGNED,width,0)
        && group_bits(in p,y,KIND_UNSIGNED,width,1) && group_bits(in p,z,KIND_UNSIGNED,width,2)
        && p.ctx.next==width*%3 && p.wires.len()==width*%3 && !p.declined
}

fn main()->i32 {
    for width in 1..129 {
        if width!=1 && width!=8 && width!=64 && width!=65 && width!=128 {continue;}
        for kind in 1..3 {
            for pattern in 0..MAX_PATTERN {
                if !exact_fresh_assume_control(width,kind,pattern,false,true,false){return 111;}
                if !exact_fresh_assume_control(width,kind,pattern,true,true,false){return 112;}
                if !exact_fresh_assume_control(width,kind,pattern,true,false,false){return 113;}
                if !exact_fresh_assume_control(width,kind,pattern,false,true,true){return 114;}
            }
        }
    }
    if !fresh_exhaustion_control(){return 115;}
    42
}
```

## Mutation controls

Each replacement is an independent line-numbered edit of the exact
unmodified fixture. Check and build the mutated fixture; expected
native result is refusal 111 or 112 for the six exercised
mutations. The exit observer mutation is not exercised by this
fixture and is not a rejection control. This is mutation data,
not committed automation.

```json
[
  {
    "name": "fresh_advances_next",
    "line": 2019,
    "replacement": "    ctx.next = ctx.next;",
    "original": "    ctx.next = ctx.next +% wires;",
    "expected": "native rejection (111 or 112)"
  },
  {
    "name": "fresh_wrong_input",
    "line": 2017,
    "replacement": "        bits.push(input_bit(i));",
    "original": "        bits.push(input_bit(ctx.next +% i));",
    "expected": "native rejection (111 or 112)"
  },
  {
    "name": "caller_assume_loses_prefix",
    "line": 2047,
    "replacement": "            ctx.assumed = wire;",
    "original": "            ctx.assumed = joined;",
    "expected": "native rejection (111 or 112)"
  },
  {
    "name": "caller_guard_wrong",
    "line": 2041,
    "replacement": "    either(inout ctx, a, b)",
    "original": "    either(inout ctx, opposite(a), b)",
    "expected": "native rejection (111 or 112)"
  },
  {
    "name": "caller_assume_bypass",
    "line": 2087,
    "replacement": "    if false { ",
    "original": "    if !assume_under(inout p.ctx, reach, fact) {",
    "expected": "native rejection (111 or 112)"
  },
  {
    "name": "wrong_eq_rhs",
    "line": 979,
    "replacement": "        let y = encode(in a, inout p, in pred, value, in old, e.b, next, inout nodes)?;",
    "original": "        let y = encode(in a, inout p, in pred, value, in old, e.c, next, inout nodes)?;",
    "expected": "native rejection (111 or 112)"
  },
  {
    "name": "exit_uses_live_as_old",
    "line": 1799,
    "replacement": "        if !check(in a, inout p, fr.reach, in post.pred, current, in fr.locals, start, end) {",
    "original": "        if !check(in a, inout p, fr.reach, in post.pred, current, in entry, start, end) {",
    "expected": "not exercised; do not count"
  }
]
```
