//! Diverse Rust verifier for `VRWC\x01` Stage 4 rewrite-certificate chains.
//!
//! This module checks serialized certificate bytes independently of the Vesper
//! implementation in `packages/vesper-rewrite-cert/src/lib.ves` and links no
//! compiler crate.

use crate::BootstrapVerifyError;
use std::collections::BTreeMap;

/// Maximum accepted certificate bundle size in bytes (1 MiB).
pub const MAX_CERT_BYTES: usize = 1_048_576;
/// Maximum accepted step count per certificate chain.
pub const MAX_STEPS: u16 = 4096;
/// Maximum accepted AST nesting depth (root starts at depth 0).
pub const MAX_TERM_DEPTH: usize = 64;
/// Maximum child hole count created by a single constructor fill.
pub const MAX_CTOR_HOLE_CHILDREN: u16 = 256;

const MAGIC: &[u8; 4] = b"VRWC";
const WIRE_VERSION: u8 = 1;
const HEADER_BYTES: usize = 7;
const COUNT_OFFSET: usize = 5;
const U16_BYTES: usize = 2;
const U32_BYTES: usize = 4;
const U64_BYTES: usize = 8;
const U64_BITS: u32 = 64;

const U8_MAX: i128 = 255;
const U32_MAX: i128 = 4_294_967_295;
const U64_MAX: i128 = 18_446_744_073_709_551_615;
const I64_MIN: i128 = -9_223_372_036_854_775_808;
const I64_MAX: i128 = 9_223_372_036_854_775_807;
const U8_MASK: u64 = 0xFF;
const U32_MASK: u64 = 0xFFFF_FFFF;

const STEP_INT: u8 = 1;
const STEP_FIP_HOLE: u8 = 2;
const STEP_HANDLER: u8 = 3;

const WIDTH_U8: u8 = 0;
const WIDTH_U32: u8 = 1;
const WIDTH_U64: u8 = 2;
const WIDTH_I64: u8 = 3;

const OP_ADD: u8 = 0;
const OP_SUB: u8 = 1;
const OP_MUL: u8 = 2;

const RULE_ADD_ZERO: u8 = 1;
const RULE_ZERO_ADD: u8 = 2;
const RULE_SUB_ZERO: u8 = 3;
const RULE_MUL_ONE: u8 = 4;
const RULE_ONE_MUL: u8 = 5;
const RULE_MUL_ZERO_TOTAL: u8 = 6;
const RULE_ZERO_MUL_TOTAL: u8 = 7;
const RULE_SELF_SUB_TOTAL: u8 = 8;
const RULE_W_ADD_ZERO: u8 = 9;
const RULE_W_SUB_ZERO: u8 = 10;
const RULE_W_MUL_ONE: u8 = 11;
const RULE_W_ADD_COMM: u8 = 12;
const RULE_W_MUL_COMM: u8 = 13;
const RULE_W_ADD_ASSOC: u8 = 14;
const RULE_W_MUL_ASSOC: u8 = 15;
const RULE_W_ADD_CANCEL_TOTAL: u8 = 16;
const RULE_W_MUL_ZERO_TOTAL: u8 = 17;
const RULE_W_SELF_SUB_TOTAL: u8 = 18;
const RULE_CHECKED_CONST_FOLD: u8 = 19;
const RULE_WRAPPING_CONST_FOLD: u8 = 20;

const TERM_CONST: u8 = 1;
const TERM_VAR: u8 = 2;
const TERM_CHECKED: u8 = 3;
const TERM_WRAPPING: u8 = 4;

const SORT_INLINE_FIELD: u8 = 0;
const SORT_BOXED_CELL: u8 = 1;

const FIP_OPEN_BLOCK: u8 = 1;
const FIP_FILL_CTOR: u8 = 2;
const FIP_FILL_LEAF: u8 = 3;
const FIP_CLOSE_BLOCK: u8 = 4;
const FIP_GIVE_UP: u8 = 5;
const FIP_FAIL_BLOCK: u8 = 6;

const HANDLER_TAIL_LINEAR_FUSE: u8 = 1;
const HANDLER_ABORTIVE_HOPPER: u8 = 2;
const FLAG_SET: u8 = 1;

const ERR_TOO_LARGE: &str = "certificate bundle exceeds 1 MiB size ceiling";
const ERR_HEADER: &str = "missing or malformed VRWCv1 certificate header";
const ERR_COUNT_RANGE: &str = "certificate step count must be in 1..=4096";
const ERR_STEP_TAG: &str = "truncated certificate step tag";
const ERR_UNKNOWN_DOMAIN: &str = "unknown certificate domain tag";
const ERR_TRAILING: &str = "trailing unverified bytes after certificate chain";
const ERR_WIDTH: &str = "invalid integer width tag";
const ERR_RULE: &str = "unknown integer rewrite catalog rule";
const ERR_LHS_TERM: &str = "malformed or overly deep lhs integer term";
const ERR_RHS_TERM: &str = "malformed or overly deep rhs integer term";
const ERR_CONST_RANGE: &str = "integer constant outside width bounds";
const ERR_NON_TOTAL_MUL_ZERO: &str = "non-total subexpression in checked mul-by-zero";
const ERR_NON_TOTAL_ZERO_MUL: &str = "non-total subexpression in checked zero-mul";
const ERR_NON_TOTAL_SELF_SUB: &str = "non-total subexpression in checked self-subtraction";
const ERR_NON_TOTAL_CANCEL: &str = "non-total cancelled operand in wrapping add-sub";
const ERR_NON_TOTAL_W_MUL_ZERO: &str = "non-total operand in wrapping mul-by-zero";
const ERR_NON_TOTAL_W_SELF_SUB: &str = "non-total operand in wrapping self-sub";
const ERR_RULE_MISMATCH: &str = "rewrite step does not match catalog theorem";
const ERR_TRUNCATED_TRACE: &str = "truncated @fip hole certificate";
const ERR_EMPTY_TRACE: &str = "empty @fip destination hole trace";
const ERR_TRUNCATED_OP: &str = "truncated @fip hole operation";
const ERR_TRUNCATED_ROOT_ID: &str = "truncated root hole id";
const ERR_TRUNCATED_ROOT_SORT: &str = "truncated root hole sort";
const ERR_UNKNOWN_ROOT_SORT: &str = "unknown destination hole sort";
const ERR_DUPLICATE_HOLE: &str = "duplicate destination hole permission";
const ERR_TRUNCATED_CTOR_ID: &str = "truncated constructor hole id";
const ERR_TRUNCATED_CTOR_SORT: &str = "truncated constructor hole sort";
const ERR_UNKNOWN_CTOR_SORT: &str = "unknown constructor hole sort";
const ERR_TRUNCATED_FIRST_CHILD: &str = "truncated first child hole id";
const ERR_TRUNCATED_CHILD_COUNT: &str = "truncated child hole count";
const ERR_TRUNCATED_CHILD_SORT: &str = "truncated child hole sort";
const ERR_UNKNOWN_CHILD_SORT: &str = "unknown child hole sort";
const ERR_ARITY: &str = "constructor hole arity exceeds limit";
const ERR_UNKNOWN_CTOR_HOLE: &str = "constructor fill references unknown hole";
const ERR_DOUBLE_CTOR_FILL: &str = "double fill of write-once constructor hole";
const ERR_SORT_MISMATCH: &str = "destination hole sort mismatch";
const ERR_CHILD_ID_OVERFLOW: &str = "child hole id overflow";
const ERR_CHILD_ALIAS: &str = "child destination hole aliases existing slot";
const ERR_TRUNCATED_LEAF_ID: &str = "truncated leaf hole id";
const ERR_TRUNCATED_LEAF_SORT: &str = "truncated leaf hole sort";
const ERR_UNKNOWN_LEAF_SORT: &str = "unknown leaf hole sort";
const ERR_TRUNCATED_LEAF_AGE: &str = "truncated leaf value age";
const ERR_UNKNOWN_LEAF_HOLE: &str = "leaf fill references unknown hole";
const ERR_DOUBLE_LEAF_FILL: &str = "double fill of write-once leaf hole";
const ERR_AGE_ESCAPE: &str = "inner destination age escapes into outer hole";
const ERR_UNFILLED_CLOSE: &str = "cannot end a hole block with a hole of its age open";
const ERR_TRUNCATED_GIVE_UP_ID: &str = "truncated id of a hole given up";
const ERR_UNKNOWN_GIVE_UP_HOLE: &str = "giving up an unknown hole";
const ERR_USED_HOLE_GIVE_UP: &str = "giving up a hole that was filled or given up";
const ERR_FILL_AFTER_GIVE_UP: &str = "filling a hole that was given up";
const ERR_GAVE_UP_CLOSE: &str = "a block that gave up a hole cannot return a value";
const ERR_UNKNOWN_OP: &str = "unknown @fip destination hole opcode";
const ERR_NO_OPEN_BLOCK: &str = "no destination hole block is open";
const ERR_MISSING_CLOSE: &str = "destination hole trace ends inside a block";
const ERR_TRUNCATED_HANDLER_OP: &str = "truncated handler refinement opcode";
const ERR_TRUNCATED_LINEAR_FLAG: &str = "truncated handler linearity flag";
const ERR_TRUNCATED_STATE_WORDS: &str = "truncated handler state word count";
const ERR_FUSION_NOT_LINEAR: &str = "tail-resumptive state fusion requires a linear continuation";
const ERR_TRUNCATED_LIVE_COUNT: &str = "truncated abortive live-linear count";
const ERR_ABANDONED_RESOURCE: &str = "abortive handler discard abandons live linear frame resource";
const ERR_UNKNOWN_HANDLER_OP: &str = "unknown handler refinement opcode";

#[derive(Clone, Copy, PartialEq, Eq)]
enum IntWidth {
    U8,
    U32,
    U64,
    I64,
}

impl IntWidth {
    fn decode(byte: u8) -> Option<Self> {
        match byte {
            WIDTH_U8 => Some(Self::U8),
            WIDTH_U32 => Some(Self::U32),
            WIDTH_U64 => Some(Self::U64),
            WIDTH_I64 => Some(Self::I64),
            _ => None,
        }
    }

    fn fits(self, value: i128) -> bool {
        match self {
            Self::U8 => (0..=U8_MAX).contains(&value),
            Self::U32 => (0..=U32_MAX).contains(&value),
            Self::U64 => (0..=U64_MAX).contains(&value),
            Self::I64 => (I64_MIN..=I64_MAX).contains(&value),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArithOp {
    Add,
    Sub,
    Mul,
}

impl ArithOp {
    fn decode(byte: u8) -> Option<Self> {
        match byte {
            OP_ADD => Some(Self::Add),
            OP_SUB => Some(Self::Sub),
            OP_MUL => Some(Self::Mul),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IntRule {
    AddZero,
    ZeroAdd,
    SubZero,
    MulOne,
    OneMul,
    MulZeroTotal,
    ZeroMulTotal,
    SelfSubTotal,
    WAddZero,
    WSubZero,
    WMulOne,
    WAddComm,
    WMulComm,
    WAddAssoc,
    WMulAssoc,
    WAddCancelTotal,
    WMulZeroTotal,
    WSelfSubTotal,
    CheckedConstFold,
    WrappingConstFold,
}

impl IntRule {
    fn decode(byte: u8) -> Option<Self> {
        match byte {
            RULE_ADD_ZERO => Some(Self::AddZero),
            RULE_ZERO_ADD => Some(Self::ZeroAdd),
            RULE_SUB_ZERO => Some(Self::SubZero),
            RULE_MUL_ONE => Some(Self::MulOne),
            RULE_ONE_MUL => Some(Self::OneMul),
            RULE_MUL_ZERO_TOTAL => Some(Self::MulZeroTotal),
            RULE_ZERO_MUL_TOTAL => Some(Self::ZeroMulTotal),
            RULE_SELF_SUB_TOTAL => Some(Self::SelfSubTotal),
            RULE_W_ADD_ZERO => Some(Self::WAddZero),
            RULE_W_SUB_ZERO => Some(Self::WSubZero),
            RULE_W_MUL_ONE => Some(Self::WMulOne),
            RULE_W_ADD_COMM => Some(Self::WAddComm),
            RULE_W_MUL_COMM => Some(Self::WMulComm),
            RULE_W_ADD_ASSOC => Some(Self::WAddAssoc),
            RULE_W_MUL_ASSOC => Some(Self::WMulAssoc),
            RULE_W_ADD_CANCEL_TOTAL => Some(Self::WAddCancelTotal),
            RULE_W_MUL_ZERO_TOTAL => Some(Self::WMulZeroTotal),
            RULE_W_SELF_SUB_TOTAL => Some(Self::WSelfSubTotal),
            RULE_CHECKED_CONST_FOLD => Some(Self::CheckedConstFold),
            RULE_WRAPPING_CONST_FOLD => Some(Self::WrappingConstFold),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HoleSort {
    InlineField,
    BoxedCell,
}

impl HoleSort {
    fn decode(byte: u8) -> Option<Self> {
        match byte {
            SORT_INLINE_FIELD => Some(Self::InlineField),
            SORT_BOXED_CELL => Some(Self::BoxedCell),
            _ => None,
        }
    }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8], pos: usize) -> Self {
        Self { bytes, pos }
    }

    fn read_u8(&mut self) -> Option<u8> {
        let value = *self.bytes.get(self.pos)?;
        self.pos = self.pos.checked_add(1)?;
        Some(value)
    }

    fn read_u16_le(&mut self) -> Option<u16> {
        let end = self.pos.checked_add(U16_BYTES)?;
        let slice = self.bytes.get(self.pos..end)?;
        let arr: [u8; U16_BYTES] = slice.try_into().ok()?;
        self.pos = end;
        Some(u16::from_le_bytes(arr))
    }

    fn read_u32_le(&mut self) -> Option<u32> {
        let end = self.pos.checked_add(U32_BYTES)?;
        let slice = self.bytes.get(self.pos..end)?;
        let arr: [u8; U32_BYTES] = slice.try_into().ok()?;
        self.pos = end;
        Some(u32::from_le_bytes(arr))
    }

    fn read_u64_le(&mut self) -> Option<u64> {
        let end = self.pos.checked_add(U64_BYTES)?;
        let slice = self.bytes.get(self.pos..end)?;
        let arr: [u8; U64_BYTES] = slice.try_into().ok()?;
        self.pos = end;
        Some(u64::from_le_bytes(arr))
    }
}

#[derive(Clone, Copy)]
struct Term {
    tag: u8,
    op: ArithOp,
    value: i128,
    var: u32,
    lhs: usize,
    rhs: usize,
}

fn read_term(cursor: &mut Cursor<'_>, arena: &mut Vec<Term>, depth: usize) -> Option<usize> {
    if depth > MAX_TERM_DEPTH {
        return None;
    }
    let tag = cursor.read_u8()?;
    let node = match tag {
        TERM_CONST => {
            let low = cursor.read_u64_le()?;
            let high = cursor.read_u64_le()?;
            let bits = u128::from(low) | (u128::from(high) << U64_BITS);
            Term {
                tag: TERM_CONST,
                op: ArithOp::Add,
                value: bits as i128,
                var: 0,
                lhs: 0,
                rhs: 0,
            }
        }
        TERM_VAR => {
            let var = cursor.read_u32_le()?;
            Term {
                tag: TERM_VAR,
                op: ArithOp::Add,
                value: 0,
                var,
                lhs: 0,
                rhs: 0,
            }
        }
        TERM_CHECKED | TERM_WRAPPING => {
            let op = ArithOp::decode(cursor.read_u8()?)?;
            let next_depth = depth.checked_add(1)?;
            let lhs = read_term(cursor, arena, next_depth)?;
            let rhs = read_term(cursor, arena, next_depth)?;
            Term {
                tag,
                op,
                value: 0,
                var: 0,
                lhs,
                rhs,
            }
        }
        _ => return None,
    };
    let id = arena.len();
    arena.push(node);
    Some(id)
}

fn term_at(arena: &[Term], id: usize) -> Option<Term> {
    arena.get(id).copied()
}

fn terms_equal(arena: &[Term], a: usize, b: usize) -> bool {
    let (Some(x), Some(y)) = (term_at(arena, a), term_at(arena, b)) else {
        return false;
    };
    if x.tag != y.tag {
        return false;
    }
    match x.tag {
        TERM_CONST => x.value == y.value,
        TERM_VAR => x.var == y.var,
        TERM_CHECKED | TERM_WRAPPING => {
            x.op == y.op && terms_equal(arena, x.lhs, y.lhs) && terms_equal(arena, x.rhs, y.rhs)
        }
        _ => false,
    }
}

fn is_const(arena: &[Term], id: usize, value: i128) -> bool {
    matches!(term_at(arena, id), Some(t) if t.tag == TERM_CONST && t.value == value)
}

fn is_binary(term: Term, tag: u8, op: ArithOp) -> bool {
    term.tag == tag && term.op == op
}

fn constants_fit(arena: &[Term], id: usize, width: IntWidth) -> bool {
    let Some(t) = term_at(arena, id) else {
        return false;
    };
    match t.tag {
        TERM_CONST => width.fits(t.value),
        TERM_VAR => true,
        TERM_CHECKED | TERM_WRAPPING => {
            constants_fit(arena, t.lhs, width) && constants_fit(arena, t.rhs, width)
        }
        _ => false,
    }
}

fn is_total(arena: &[Term], id: usize, width: IntWidth) -> bool {
    let Some(t) = term_at(arena, id) else {
        return false;
    };
    match t.tag {
        TERM_CONST => width.fits(t.value),
        TERM_VAR => true,
        TERM_WRAPPING => is_total(arena, t.lhs, width) && is_total(arena, t.rhs, width),
        _ => false,
    }
}

fn eval_checked(width: IntWidth, op: ArithOp, a: i128, b: i128) -> Option<i128> {
    if !width.fits(a) || !width.fits(b) {
        return None;
    }
    let exact = match op {
        ArithOp::Add => a.checked_add(b),
        ArithOp::Sub => a.checked_sub(b),
        ArithOp::Mul => a.checked_mul(b),
    }?;
    width.fits(exact).then_some(exact)
}

fn eval_wrapping(width: IntWidth, op: ArithOp, a: i128, b: i128) -> Option<i128> {
    if !width.fits(a) || !width.fits(b) {
        return None;
    }
    let x = a as u64;
    let y = b as u64;
    let low = match op {
        ArithOp::Add => x.wrapping_add(y),
        ArithOp::Sub => x.wrapping_sub(y),
        ArithOp::Mul => x.wrapping_mul(y),
    };
    let result = match width {
        IntWidth::U8 => i128::from(low & U8_MASK),
        IntWidth::U32 => i128::from(low & U32_MASK),
        IntWidth::U64 => i128::from(low),
        IntWidth::I64 => i128::from(low as i64),
    };
    Some(result)
}

fn folds_to(arena: &[Term], l: Term, rhs: usize, width: IntWidth, tag: u8) -> bool {
    if l.tag != tag {
        return false;
    }
    let (Some(a), Some(b), Some(r)) = (
        term_at(arena, l.lhs),
        term_at(arena, l.rhs),
        term_at(arena, rhs),
    ) else {
        return false;
    };
    if a.tag != TERM_CONST || b.tag != TERM_CONST || r.tag != TERM_CONST {
        return false;
    }
    let folded = if tag == TERM_CHECKED {
        eval_checked(width, l.op, a.value, b.value)
    } else {
        eval_wrapping(width, l.op, a.value, b.value)
    };
    folded == Some(r.value)
}

fn drops_unit(arena: &[Term], l: Term, rhs: usize, unit: i128, unit_first: bool) -> bool {
    let (kept, dropped) = if unit_first {
        (l.rhs, l.lhs)
    } else {
        (l.lhs, l.rhs)
    };
    is_const(arena, dropped, unit) && terms_equal(arena, kept, rhs)
}

fn commutes(arena: &[Term], l: Term, r: Term, op: ArithOp) -> bool {
    is_binary(l, TERM_WRAPPING, op)
        && is_binary(r, TERM_WRAPPING, op)
        && terms_equal(arena, l.lhs, r.rhs)
        && terms_equal(arena, l.rhs, r.lhs)
}

fn reassociates(arena: &[Term], l: Term, r: Term, op: ArithOp) -> bool {
    if !is_binary(l, TERM_WRAPPING, op) || !is_binary(r, TERM_WRAPPING, op) {
        return false;
    }
    let (Some(ab), Some(bc)) = (term_at(arena, l.lhs), term_at(arena, r.rhs)) else {
        return false;
    };
    is_binary(ab, TERM_WRAPPING, op)
        && is_binary(bc, TERM_WRAPPING, op)
        && terms_equal(arena, ab.lhs, r.lhs)
        && terms_equal(arena, ab.rhs, bc.lhs)
        && terms_equal(arena, l.rhs, bc.rhs)
}

fn holds(matched: bool) -> Option<&'static str> {
    (!matched).then_some(ERR_RULE_MISMATCH)
}

fn discards(
    arena: &[Term],
    matched: bool,
    discarded: usize,
    width: IntWidth,
    reason: &'static str,
) -> Option<&'static str> {
    if !matched {
        return Some(ERR_RULE_MISMATCH);
    }
    (!is_total(arena, discarded, width)).then_some(reason)
}

fn equation_fault(
    arena: &[Term],
    width: IntWidth,
    rule: IntRule,
    lhs: usize,
    rhs: usize,
) -> Option<&'static str> {
    if !constants_fit(arena, lhs, width) || !constants_fit(arena, rhs, width) {
        return Some(ERR_CONST_RANGE);
    }
    let (Some(l), Some(r)) = (term_at(arena, lhs), term_at(arena, rhs)) else {
        return Some(ERR_RULE_MISMATCH);
    };
    let zero_result = is_const(arena, rhs, 0);
    match rule {
        IntRule::AddZero => {
            holds(is_binary(l, TERM_CHECKED, ArithOp::Add) && drops_unit(arena, l, rhs, 0, false))
        }
        IntRule::ZeroAdd => {
            holds(is_binary(l, TERM_CHECKED, ArithOp::Add) && drops_unit(arena, l, rhs, 0, true))
        }
        IntRule::SubZero => {
            holds(is_binary(l, TERM_CHECKED, ArithOp::Sub) && drops_unit(arena, l, rhs, 0, false))
        }
        IntRule::MulOne => {
            holds(is_binary(l, TERM_CHECKED, ArithOp::Mul) && drops_unit(arena, l, rhs, 1, false))
        }
        IntRule::OneMul => {
            holds(is_binary(l, TERM_CHECKED, ArithOp::Mul) && drops_unit(arena, l, rhs, 1, true))
        }
        IntRule::MulZeroTotal => discards(
            arena,
            is_binary(l, TERM_CHECKED, ArithOp::Mul) && is_const(arena, l.rhs, 0) && zero_result,
            l.lhs,
            width,
            ERR_NON_TOTAL_MUL_ZERO,
        ),
        IntRule::ZeroMulTotal => discards(
            arena,
            is_binary(l, TERM_CHECKED, ArithOp::Mul) && is_const(arena, l.lhs, 0) && zero_result,
            l.rhs,
            width,
            ERR_NON_TOTAL_ZERO_MUL,
        ),
        IntRule::SelfSubTotal => discards(
            arena,
            is_binary(l, TERM_CHECKED, ArithOp::Sub)
                && terms_equal(arena, l.lhs, l.rhs)
                && zero_result,
            l.lhs,
            width,
            ERR_NON_TOTAL_SELF_SUB,
        ),
        IntRule::WAddZero => {
            holds(is_binary(l, TERM_WRAPPING, ArithOp::Add) && drops_unit(arena, l, rhs, 0, false))
        }
        IntRule::WSubZero => {
            holds(is_binary(l, TERM_WRAPPING, ArithOp::Sub) && drops_unit(arena, l, rhs, 0, false))
        }
        IntRule::WMulOne => {
            holds(is_binary(l, TERM_WRAPPING, ArithOp::Mul) && drops_unit(arena, l, rhs, 1, false))
        }
        IntRule::WAddComm => holds(commutes(arena, l, r, ArithOp::Add)),
        IntRule::WMulComm => holds(commutes(arena, l, r, ArithOp::Mul)),
        IntRule::WAddAssoc => holds(reassociates(arena, l, r, ArithOp::Add)),
        IntRule::WMulAssoc => holds(reassociates(arena, l, r, ArithOp::Mul)),
        IntRule::WAddCancelTotal => {
            if !is_binary(l, TERM_WRAPPING, ArithOp::Sub) {
                return Some(ERR_RULE_MISMATCH);
            }
            let Some(sum) = term_at(arena, l.lhs) else {
                return Some(ERR_RULE_MISMATCH);
            };
            discards(
                arena,
                is_binary(sum, TERM_WRAPPING, ArithOp::Add)
                    && terms_equal(arena, sum.rhs, l.rhs)
                    && terms_equal(arena, sum.lhs, rhs),
                sum.rhs,
                width,
                ERR_NON_TOTAL_CANCEL,
            )
        }
        IntRule::WMulZeroTotal => discards(
            arena,
            is_binary(l, TERM_WRAPPING, ArithOp::Mul) && is_const(arena, l.rhs, 0) && zero_result,
            l.lhs,
            width,
            ERR_NON_TOTAL_W_MUL_ZERO,
        ),
        IntRule::WSelfSubTotal => discards(
            arena,
            is_binary(l, TERM_WRAPPING, ArithOp::Sub)
                && terms_equal(arena, l.lhs, l.rhs)
                && zero_result,
            l.lhs,
            width,
            ERR_NON_TOTAL_W_SELF_SUB,
        ),
        IntRule::CheckedConstFold => holds(folds_to(arena, l, rhs, width, TERM_CHECKED)),
        IntRule::WrappingConstFold => holds(folds_to(arena, l, rhs, width, TERM_WRAPPING)),
    }
}

fn integer_fault(cursor: &mut Cursor<'_>) -> Option<&'static str> {
    let Some(width) = cursor.read_u8().and_then(IntWidth::decode) else {
        return Some(ERR_WIDTH);
    };
    let Some(rule) = cursor.read_u8().and_then(IntRule::decode) else {
        return Some(ERR_RULE);
    };
    let mut arena = Vec::new();
    let Some(lhs) = read_term(cursor, &mut arena, 0) else {
        return Some(ERR_LHS_TERM);
    };
    let Some(rhs) = read_term(cursor, &mut arena, 0) else {
        return Some(ERR_RHS_TERM);
    };
    equation_fault(&arena, width, rule, lhs, rhs)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HoleState {
    Open,
    Filled,
    GivenUp,
}

#[derive(Clone, Copy)]
struct Hole {
    age: u32,
    sort: HoleSort,
    state: HoleState,
}

#[derive(Clone, Copy)]
struct Block {
    open: usize,
    gave_up: usize,
}

struct Holes {
    table: BTreeMap<u32, Hole>,
    blocks: Vec<Block>,
}

impl Holes {
    fn new() -> Self {
        Self {
            table: BTreeMap::new(),
            blocks: Vec::new(),
        }
    }

    fn adjust_counts(&mut self, age: u32, open_delta: isize, gave_up_delta: isize) {
        let Some(index) = usize::try_from(age).ok().and_then(|v| v.checked_sub(1)) else {
            return;
        };
        let Some(block) = self.blocks.get_mut(index) else {
            return;
        };
        block.open = block.open.saturating_add_signed(open_delta);
        block.gave_up = block.gave_up.saturating_add_signed(gave_up_delta);
    }

    fn open_hole(&mut self, id: u32, age: u32, sort: HoleSort) {
        self.table.insert(
            id,
            Hole {
                age,
                sort,
                state: HoleState::Open,
            },
        );
        self.adjust_counts(age, 1, 0);
    }

    fn close_hole(&mut self, id: u32, hole: Hole) {
        self.table.insert(
            id,
            Hole {
                age: hole.age,
                sort: hole.sort,
                state: HoleState::Filled,
            },
        );
        self.adjust_counts(hole.age, -1, 0);
    }
}

fn open_block_fault(cursor: &mut Cursor<'_>, holes: &mut Holes) -> Option<&'static str> {
    let Some(id) = cursor.read_u32_le() else {
        return Some(ERR_TRUNCATED_ROOT_ID);
    };
    let Some(sort_byte) = cursor.read_u8() else {
        return Some(ERR_TRUNCATED_ROOT_SORT);
    };
    let Some(sort) = HoleSort::decode(sort_byte) else {
        return Some(ERR_UNKNOWN_ROOT_SORT);
    };
    if holes.table.contains_key(&id) {
        return Some(ERR_DUPLICATE_HOLE);
    }
    holes.blocks.push(Block {
        open: 0,
        gave_up: 0,
    });
    let age = u32::try_from(holes.blocks.len()).unwrap_or(u32::MAX);
    holes.open_hole(id, age, sort);
    None
}

fn fill_ctor_fault(cursor: &mut Cursor<'_>, holes: &mut Holes) -> Option<&'static str> {
    let Some(parent_id) = cursor.read_u32_le() else {
        return Some(ERR_TRUNCATED_CTOR_ID);
    };
    let Some(expected_byte) = cursor.read_u8() else {
        return Some(ERR_TRUNCATED_CTOR_SORT);
    };
    let Some(expected) = HoleSort::decode(expected_byte) else {
        return Some(ERR_UNKNOWN_CTOR_SORT);
    };
    let Some(first_child) = cursor.read_u32_le() else {
        return Some(ERR_TRUNCATED_FIRST_CHILD);
    };
    let Some(count) = cursor.read_u16_le() else {
        return Some(ERR_TRUNCATED_CHILD_COUNT);
    };
    let Some(child_sort_byte) = cursor.read_u8() else {
        return Some(ERR_TRUNCATED_CHILD_SORT);
    };
    let Some(child_sort) = HoleSort::decode(child_sort_byte) else {
        return Some(ERR_UNKNOWN_CHILD_SORT);
    };
    if count > MAX_CTOR_HOLE_CHILDREN {
        return Some(ERR_ARITY);
    }
    let Some(&parent) = holes.table.get(&parent_id) else {
        return Some(ERR_UNKNOWN_CTOR_HOLE);
    };
    match parent.state {
        HoleState::Filled => return Some(ERR_DOUBLE_CTOR_FILL),
        HoleState::GivenUp => return Some(ERR_FILL_AFTER_GIVE_UP),
        HoleState::Open => {}
    }
    if parent.sort != expected {
        return Some(ERR_SORT_MISMATCH);
    }
    holes.close_hole(parent_id, parent);
    for offset in 0..u32::from(count) {
        let Some(child) = first_child.checked_add(offset) else {
            return Some(ERR_CHILD_ID_OVERFLOW);
        };
        if holes.table.contains_key(&child) {
            return Some(ERR_CHILD_ALIAS);
        }
        holes.open_hole(child, parent.age, child_sort);
    }
    None
}

fn fill_leaf_fault(cursor: &mut Cursor<'_>, holes: &mut Holes) -> Option<&'static str> {
    let Some(id) = cursor.read_u32_le() else {
        return Some(ERR_TRUNCATED_LEAF_ID);
    };
    let Some(expected_byte) = cursor.read_u8() else {
        return Some(ERR_TRUNCATED_LEAF_SORT);
    };
    let Some(expected) = HoleSort::decode(expected_byte) else {
        return Some(ERR_UNKNOWN_LEAF_SORT);
    };
    let Some(value_age) = cursor.read_u32_le() else {
        return Some(ERR_TRUNCATED_LEAF_AGE);
    };
    let Some(&target) = holes.table.get(&id) else {
        return Some(ERR_UNKNOWN_LEAF_HOLE);
    };
    match target.state {
        HoleState::Filled => return Some(ERR_DOUBLE_LEAF_FILL),
        HoleState::GivenUp => return Some(ERR_FILL_AFTER_GIVE_UP),
        HoleState::Open => {}
    }
    if target.sort != expected {
        return Some(ERR_SORT_MISMATCH);
    }
    if value_age > target.age {
        return Some(ERR_AGE_ESCAPE);
    }
    holes.close_hole(id, target);
    None
}

fn give_up_fault(cursor: &mut Cursor<'_>, holes: &mut Holes) -> Option<&'static str> {
    let Some(id) = cursor.read_u32_le() else {
        return Some(ERR_TRUNCATED_GIVE_UP_ID);
    };
    let Some(&target) = holes.table.get(&id) else {
        return Some(ERR_UNKNOWN_GIVE_UP_HOLE);
    };
    if target.state != HoleState::Open {
        return Some(ERR_USED_HOLE_GIVE_UP);
    }
    holes.table.insert(
        id,
        Hole {
            age: target.age,
            sort: target.sort,
            state: HoleState::GivenUp,
        },
    );
    holes.adjust_counts(target.age, -1, 1);
    None
}

fn end_block_fault(blocks: &mut Vec<Block>, failing: bool) -> Option<&'static str> {
    let Some(block) = blocks.pop() else {
        return Some(ERR_NO_OPEN_BLOCK);
    };
    if block.open != 0 {
        return Some(ERR_UNFILLED_CLOSE);
    }
    if !failing && block.gave_up != 0 {
        return Some(ERR_GAVE_UP_CLOSE);
    }
    None
}

fn destination_fault(cursor: &mut Cursor<'_>) -> Option<&'static str> {
    let Some(count) = cursor.read_u16_le() else {
        return Some(ERR_TRUNCATED_TRACE);
    };
    if count == 0 {
        return Some(ERR_EMPTY_TRACE);
    }
    let mut holes = Holes::new();
    for _ in 0..count {
        let Some(tag) = cursor.read_u8() else {
            return Some(ERR_TRUNCATED_OP);
        };
        let fault = match tag {
            FIP_OPEN_BLOCK => open_block_fault(cursor, &mut holes),
            FIP_FILL_CTOR => fill_ctor_fault(cursor, &mut holes),
            FIP_FILL_LEAF => fill_leaf_fault(cursor, &mut holes),
            FIP_CLOSE_BLOCK => end_block_fault(&mut holes.blocks, false),
            FIP_GIVE_UP => give_up_fault(cursor, &mut holes),
            FIP_FAIL_BLOCK => end_block_fault(&mut holes.blocks, true),
            _ => Some(ERR_UNKNOWN_OP),
        };
        if let Some(reason) = fault {
            return Some(reason);
        }
    }
    if !holes.blocks.is_empty() {
        return Some(ERR_MISSING_CLOSE);
    }
    None
}

fn handler_fault(cursor: &mut Cursor<'_>) -> Option<&'static str> {
    let Some(tag) = cursor.read_u8() else {
        return Some(ERR_TRUNCATED_HANDLER_OP);
    };
    match tag {
        HANDLER_TAIL_LINEAR_FUSE => {
            let Some(linear) = cursor.read_u8() else {
                return Some(ERR_TRUNCATED_LINEAR_FLAG);
            };
            if cursor.read_u16_le().is_none() {
                return Some(ERR_TRUNCATED_STATE_WORDS);
            }
            (linear != FLAG_SET).then_some(ERR_FUSION_NOT_LINEAR)
        }
        HANDLER_ABORTIVE_HOPPER => {
            let Some(live) = cursor.read_u32_le() else {
                return Some(ERR_TRUNCATED_LIVE_COUNT);
            };
            (live != 0).then_some(ERR_ABANDONED_RESOURCE)
        }
        _ => Some(ERR_UNKNOWN_HANDLER_OP),
    }
}

fn has_header(cert: &[u8]) -> bool {
    cert.len() >= HEADER_BYTES
        && cert.get(..MAGIC.len()) == Some(MAGIC.as_slice())
        && cert.get(MAGIC.len()).copied() == Some(WIRE_VERSION)
}

fn refuse(step: usize, reason: &'static str) -> Result<(), BootstrapVerifyError> {
    Err(BootstrapVerifyError::InvalidRewriteCertificate {
        step,
        reason: reason.to_owned(),
    })
}

/// Replay one serialized `VRWC\x01` rewrite-certificate chain.
///
/// The chain is accepted only if every step holds and no byte follows the
/// last step.
pub fn verify_certificates(cert: &[u8]) -> Result<(), BootstrapVerifyError> {
    if cert.len() > MAX_CERT_BYTES {
        return refuse(0, ERR_TOO_LARGE);
    }
    if !has_header(cert) {
        return refuse(0, ERR_HEADER);
    }
    let Some(count_bytes) = cert.get(COUNT_OFFSET..HEADER_BYTES) else {
        return refuse(0, ERR_HEADER);
    };
    let Ok(count_arr) = <[u8; U16_BYTES]>::try_from(count_bytes) else {
        return refuse(0, ERR_HEADER);
    };
    let count = u16::from_le_bytes(count_arr);
    if count == 0 || count > MAX_STEPS {
        return refuse(0, ERR_COUNT_RANGE);
    }
    let mut cursor = Cursor::new(cert, HEADER_BYTES);
    let steps = usize::from(count);
    for step in 0..steps {
        let Some(tag) = cursor.read_u8() else {
            return refuse(step, ERR_STEP_TAG);
        };
        let fault = match tag {
            STEP_INT => integer_fault(&mut cursor),
            STEP_FIP_HOLE => destination_fault(&mut cursor),
            STEP_HANDLER => handler_fault(&mut cursor),
            _ => Some(ERR_UNKNOWN_DOMAIN),
        };
        if let Some(reason) = fault {
            return refuse(step, reason);
        }
    }
    if cursor.pos != cert.len() {
        return refuse(steps, ERR_TRAILING);
    }
    Ok(())
}
