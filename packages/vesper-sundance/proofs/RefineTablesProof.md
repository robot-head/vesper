# Sundance refinement term-table and fresh-wire correspondence

This is a Chapter 1 item 6 (#7802) source-linked proof of the packed term storage and declaration boundary, and the finite fresh-wire allocator. It does not establish a solver verdict, congruence closure, logical refinement soundness, or enforcement of the full proof budget.

## Source boundary

The fixture below combines the exact production definitions with observation helpers and concrete controls. Flattening the package-qualified `@vesper/cert::word_range::Operation` type reference to its local definition does not change production function bodies. Source snapshot:

- `packages/vesper-sundance/src/refine.ves` (`de92306f314063fea8d3fd0ddb50a49c459ea939`)
- `packages/vesper-sundance/src/terms.ves` (`8eb32f8458b5b8628ffb0c13115de59a33daa8d8`)
- `packages/vesper-sundance/src/bitvec.ves` (`842a70e2903d9f88bc9e3c81e88f2cdae2370911`)
- `packages/vesper-sundance/src/word_proof.ves` (`a894623f805d4beca76055c38df4d481fc4fe7f6`)
- `packages/vesper-sundance/src/dpll.ves` (`996728abdc85d9a4c71f23c0725ada9986a7477a`)
- `packages/vesper-cert/src/word_range.ves` (`c3f324d5b177e5b5238da165f0edb3d6410470ec`)
- `packages/vesper-disasm/src/text.ves` (`f0b99060703d6af857a18e1a6c24c29f282fe9bc`)

`RefineTablesProof.lean` proves source-linked arbitrary-state equations for the exact packing/writeback, optional metadata lookup, declaration refusal/final publication and finite copy, wire comparison, and fresh-wire loop steps. Finite traversal certificates compose the exact emitted steps to whole copy/equal-wire/fresh-wire traversal results, with explicit index/order/default and fuel premises; these are not unbounded termination models. `RefineTablesDirectProof.lean` compares the entire observed finite state to independently specified expected arrays. This includes all packed parallel tables, declaration option and stored tables (including preserved application state), fresh option and observed Context/Builder state, and default limit/verdict controls.

Normal packed offset interpretation assumes coherent metadata tables, nonwrapping offsets/lengths and sufficient wire ranges; normal sorts assume legal caller tags. Raw control cases intentionally violate these conditions. `list_get` refuses a missing metadata row but defaults missing wire reads to zero. `declare` checks arity and kind/width sort constraints but does not read definedness or wire payload, and does not reject an otherwise valid-width unknown nonzero kind. Failed arity and result guards preserve all registry fields; malformed missing argument width takes the actual zero-width default. `same_wires` has asymmetric raw defaults (left zero, right one), and a zero length is vacuously equal. Raw wrapping offsets are not valid packed offsets. `fresh` refuses invalid width, Boolean width mismatch, insufficient input wires or wrapped end; the input-bit indexing uses the supplied Context next/input state and existing falsity polarity. No claim is made about arbitrary caller-provided Context construction, global solver gate counts, or abstract interpretation of malformed raw values. `admits` checks only the supplied verdict code and does not independently certify proof validity.

## Replay

Save the complete Vesper fixture below as `Main.ves` in a scratch directory. Use the official bootstrap-vesper-4 CLI pinned to source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. The fixture expects `vesper check Main.ves --json` to have no diagnostics and `vesper run Main.ves`, `vesper jit Main.ves` and `vesper build Main.ves -o main.bin` followed by execution to return 42. Other return values identify the failed observation.

For kernel replay, copy the definitions before the first `// case 0:` comment and only the complete `case_0` function, then append `fn main()->u64 { if case_0(){42}else{100} }` to a scratch `Compact.ves`. This changes only fixture entry/case selection; production and observation function definitions in normal Lean emission must be identical to the corresponding definitions in the full output. Use:

```
vesper emit Compact.ves --emit lean -o RefineTablesExtract.lean
lean -o RefineTablesExtract.olean RefineTablesExtract.lean
lean RefineTablesProof.lean
lean RefineTablesDirectProof.lean
```

Set the Lean module search path to the scratch directory. The theorem files must elaborate and kernel-check; an axiom audit may contain only the standard Lean logical axioms. Finite observation fuel is a named replay bound, not a theorem about the full solver budget.

For mutation controls, replace the stated production hunk (once) in a scratch copy of the full fixture, keep the indicated `case_i`, and select that case from main (success 42, failure 100). A mutated state should differ from the original case's entire expected state. For a kernel control emit the mutated compact fixture normally and compare the corresponding `observe_*$fuel` to the actual changed array under the same replay fuel. Then prove the negation of the original equality, rewriting by the changed-state equality first. This avoids attempting to print huge false reduction terms. Mutations are independent, never applied together.

- `pack_kind_wrong`, case 2:
  - Before: `list.kinds.push(t.kind);`
  - After: `list.kinds.push(0);`
- `pack_width_wrong`, case 1:
  - Before: `list.widths.push(t.bits.len());`
  - After: `list.widths.push(t.bits.len()+%1);`
- `pack_defined_wrong`, case 2:
  - Before: `list.defined.push(t.defined);`
  - After: `list.defined.push(0);`
- `pack_start_wrong`, case 2:
  - Before: `list.starts.push(list.wires.len());`
  - After: `list.starts.push(0);`
- `pack_bits_wrong`, case 2:
  - Before: `list.wires.extend(in t.bits.as_slice());`
  - After: `list.wires.push(0);`
- `copy_start_wrong`, case 2:
  - Before: `xs.try_get(start +% i).unwrap_or(0)`
  - After: `xs.try_get(i).unwrap_or(0)`
- `copy_default_wrong`, case 15:
  - Before: `xs.try_get(start +% i).unwrap_or(0)`
  - After: `xs.try_get(start +% i).unwrap_or(1)`
- `list_get_missing_kind_default`, case 16:
  - Before: `let kind = list.kinds.try_get(index)?;`
  - After: `let kind = list.kinds.try_get(index).unwrap_or(0);`
- `list_get_missing_width_default`, case 12:
  - Before: `let width = list.widths.try_get(index)?;`
  - After: `let width = list.widths.try_get(index).unwrap_or(0);`
- `list_get_missing_defined_default`, case 13:
  - Before: `let defined = list.defined.try_get(index)?;`
  - After: `let defined = list.defined.try_get(index).unwrap_or(0);`
- `list_get_missing_start_default`, case 14:
  - Before: `let start = list.starts.try_get(index)?;`
  - After: `let start = list.starts.try_get(index).unwrap_or(0);`
- `list_get_wrong_defined`, case 2:
  - Before: `Option::Some(term(kind, sink bits, defined))`
  - After: `Option::Some(term(kind, sink bits, 0))`
- `list_len_wrong`, case 16:
  - Before: `pub fn list_len(in list: TermList) -> u64 {     list.kinds.len()`
  - After: `pub fn list_len(in list: TermList) -> u64 {     list.widths.len()`
- `sort_zero_accepted`, case 5:
  - Before: `if width == 0 || width > MAX_TERM_WIDTH {`
  - After: `if width > MAX_TERM_WIDTH {`
- `sort_max_rejected`, case 23:
  - Before: `if width == 0 || width > MAX_TERM_WIDTH {`
  - After: `if width == 0 || width >= MAX_TERM_WIDTH {`
- `sort_bool_width_ignored`, case 6:
  - Before: `kind != KIND_BOOL || width == 1`
  - After: `true`
- `declare_arity_max_wrong`, case 9:
  - Before: `if arity > MAX_ARITY || !sort_ok(result_kind, result_width)`
  - After: `if arity >= MAX_ARITY || !sort_ok(result_kind, result_width)`
- `declare_result_validation_ignored`, case 5:
  - Before: `if arity > MAX_ARITY || !sort_ok(result_kind, result_width)`
  - After: `if arity > MAX_ARITY`
- `declare_arg_validation_ignored`, case 7:
  - Before: `if !sort_ok(kind, width) {`
  - After: `if false {`
- `declare_index_wrong`, case 1:
  - Before: `let index = fs.arity.len();`
  - After: `let index = fs.arity.len()+%1;`
- `declare_arg_start_wrong`, case 22:
  - Before: `fs.first_arg.push(fs.arg_kind.len());`
  - After: `fs.first_arg.push(0);`
- `declare_arg_kind_wrong`, case 2:
  - Before: `fs.arg_kind.push(args.kinds.try_get(i).unwrap_or(0));`
  - After: `fs.arg_kind.push(0);`
- `declare_arg_width_wrong`, case 2:
  - Before: `fs.arg_width.push(args.widths.try_get(i).unwrap_or(0));`
  - After: `fs.arg_width.push(0);`
- `declare_result_kind_wrong`, case 1:
  - Before: `fs.result_kind.push(result_kind);`
  - After: `fs.result_kind.push(KIND_BOOL);`
- `declare_result_width_wrong`, case 1:
  - Before: `fs.result_width.push(result_width);`
  - After: `fs.result_width.push(0);`
- `wire_equality_offset_a_wrong`, case 19:
  - Before: `a.try_get(a_start +% i).unwrap_or(0)`
  - After: `a.try_get(i).unwrap_or(0)`
- `wire_equality_offset_b_wrong`, case 19:
  - Before: `b.try_get(b_start +% i).unwrap_or(1)`
  - After: `b.try_get(i).unwrap_or(1)`
- `wire_equality_left_default_wrong`, case 20:
  - Before: `a.try_get(a_start +% i).unwrap_or(0)`
  - After: `a.try_get(a_start +% i).unwrap_or(1)`
- `wire_equality_right_default_wrong`, case 20:
  - Before: `b.try_get(b_start +% i).unwrap_or(1)`
  - After: `b.try_get(b_start +% i).unwrap_or(0)`
- `wire_compare_wrong`, case 19:
  - Before: `a.try_get(a_start +% i).unwrap_or(0) != b.try_get(b_start +% i).unwrap_or(1)`
  - After: `a.try_get(a_start +% i).unwrap_or(0) == b.try_get(b_start +% i).unwrap_or(1)`
- `builder_max_wrong`, case 37:
  - Before: `if inputs > MAX_INPUTS {`
  - After: `if inputs >= MAX_INPUTS {`
- `fresh_zero_accepted`, case 31:
  - Before: `if wires == 0         || wires > MAX_TERM_WIDTH`
  - After: `if wires > MAX_TERM_WIDTH`
- `fresh_width_max_wrong`, case 33:
  - Before: `|| wires > MAX_TERM_WIDTH`
  - After: `|| wires >= MAX_TERM_WIDTH`
- `fresh_bool_width_wrong`, case 32:
  - Before: `|| (kind == KIND_BOOL && width != 1)`
  - After: ``
- `fresh_budget_wrong`, case 29:
  - Before: `|| (ctx.next +% wires) > ctx.g.inputs`
  - After: `|| (ctx.next +% wires) >= ctx.g.inputs`
- `fresh_wrap_guard_ignored`, case 34:
  - Before: `|| (ctx.next +% wires) < ctx.next`
  - After: ``
- `fresh_input_index_wrong`, case 28:
  - Before: `bits.push(input_bit(ctx.next +% i));`
  - After: `bits.push(input_bit(i));`
- `fresh_next_wrong`, case 28:
  - Before: `ctx.next = ctx.next +% wires;`
  - After: `ctx.next = ctx.next +% 1;`
- `fresh_truth_wrong`, case 40:
  - Before: `Option::Some(make(kind, sink bits, truth(in ctx)))`
  - After: `Option::Some(make(kind, sink bits, ctx.falsity))`
- `input_wire_radix_wrong`, case 27:
  - Before: `(index +% 1) *% LITERAL_RADIX`
  - After: `index *% LITERAL_RADIX`
- `truth_wrong`, case 40:
  - Before: `opposite(ctx.falsity)`
  - After: `ctx.falsity`
- `admits_broadens`, case 42:
  - Before: `o.verdict == VALID`
  - After: `o.verdict != INVALID`
- `application_count_wrong`, case 4:
  - Before: `fs.app_func.len()`
  - After: `fs.app_result_start.len()+%1`

## Complete Vesper fixture

```vesper
pub const MAX_ARITY: u64 = 8;
pub const DEFAULT_PROOF_BUDGET: u64 = 1048576;
pub const DEFAULT_MAX_APPLICATIONS: u64 = 32;
pub const DEFAULT_MAX_QUALIFIERS: u64 = 64;
pub const DEFAULT_MAX_ROUNDS: u64 = 65;
pub const VALID: u64 = 0;
pub const INVALID: u64 = 1;
pub const UNKNOWN: u64 = 2;
pub const KIND_BOOL: u64 = 0;
pub const KIND_UNSIGNED: u64 = 1;
pub const KIND_SIGNED: u64 = 2;
pub const MAX_TERM_WIDTH: u64 = 128;
pub const MAX_QUERY_GATES: u64 = 65536;
const MAX_INPUTS: u64 = 1048576;
pub const LITERAL_RADIX: u64 = 2;
pub copy enum RangeOp {
    Difference,
    Quotient,
    Sum,
    UnsignedLess,
    WordEquality,
}
pub struct Operation {
    pub kind: RangeOp,
    pub a: ChunkSeq[u64],
    pub b: ChunkSeq[u64],
    pub result: ChunkSeq[u64],
}
pub struct Builder {
    pub operations: ChunkSeq[Operation],
    pub inputs: u64,
    pub left: ChunkSeq[u64],
    pub right: ChunkSeq[u64],
}
pub fn new(inputs: u64) -> Option[Builder] {
    if inputs > MAX_INPUTS {
        return Option::None;
    }
    Option::Some(Builder {
        operations: ChunkSeq::new[Operation](),
        inputs,
        left: ChunkSeq::new[u64](),
        right: ChunkSeq::new[u64](),
    })
}
pub struct Context {
    pub g: Builder,
    pub next: u64,
    pub falsity: u64,
    pub assumed: u64,
    // Whether a term multiplies two words that are not constants, whose bounds
    // take a longer search.
    pub products: bool,
}

pub struct Term {
    pub kind: u64,
    // Least significant bit first; a Boolean has exactly one wire.
    pub bits: ChunkSeq[u64],
    // True exactly when every checked operation inside the term is defined.
    pub defined: u64,
}
pub fn input_bit(index: u64) -> u64 {
    (index +% 1) *% LITERAL_RADIX
}

pub fn opposite(lit: u64) -> u64 {
    lit ^ 1
}
pub fn truth(in ctx: Context) -> u64 {
    opposite(ctx.falsity)
}

fn make(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    Term { kind, bits, defined }
}

pub fn term(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    make(kind, sink bits, defined)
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
pub struct Limits {
    pub max_gates: u64,
    pub proof_budget: u64,
    pub max_applications: u64,
    pub max_qualifiers: u64,
    pub max_rounds: u64,
}

pub copy enum UnknownReason {
    // A term the logic does not cover: a wrong sort, width, arity or function.
    UnsupportedTerm,
    // The query grew past `Limits::max_gates` or the builder refused a gate.
    QueryTooLarge,
    // The search spent `Limits::proof_budget` without a verdict.
    ProofBudgetSpent,
    // More applications of uninterpreted functions than `Limits::max_applications`.
    ApplicationLimit,
    // More candidate invariants than `Limits::max_qualifiers`.
    QualifierLimit,
    // Inference still changed after `Limits::max_rounds` rounds.
    RoundLimit,
}
pub struct Outcome {
    pub verdict: u64,
    // Set when the verdict is `UNKNOWN`.
    pub why: Option[UnknownReason],
}

pub struct TermList {
    kinds: ChunkSeq[u64],
    widths: ChunkSeq[u64],
    defined: ChunkSeq[u64],
    starts: ChunkSeq[u64],
    wires: ChunkSeq[u64],
}

pub struct Functions {
    arity: ChunkSeq[u64],
    first_arg: ChunkSeq[u64],
    arg_kind: ChunkSeq[u64],
    arg_width: ChunkSeq[u64],
    result_kind: ChunkSeq[u64],
    result_width: ChunkSeq[u64],
    app_func: ChunkSeq[u64],
    app_arg_start: ChunkSeq[u64],
    app_arg_len: ChunkSeq[u64],
    app_result_start: ChunkSeq[u64],
    arg_wires: ChunkSeq[u64],
    result_wires: ChunkSeq[u64],
    // Set when an application was refused for `max_applications`, so that a
    // later query rejects instead of reasoning about a dropped application.
    overflowed: bool,
}
pub fn default_limits() -> Limits {
    Limits {
        max_gates: MAX_QUERY_GATES,
        proof_budget: DEFAULT_PROOF_BUDGET,
        max_applications: DEFAULT_MAX_APPLICATIONS,
        max_qualifiers: DEFAULT_MAX_QUALIFIERS,
        max_rounds: DEFAULT_MAX_ROUNDS,
    }
}

fn outcome(verdict: u64, why: Option[UnknownReason]) -> Outcome {
    Outcome { verdict, why }
}

pub fn admits(in o: Outcome) -> bool {
    o.verdict == VALID
}

pub fn term_list() -> TermList {
    TermList {
        kinds: ChunkSeq::new[u64](),
        widths: ChunkSeq::new[u64](),
        defined: ChunkSeq::new[u64](),
        starts: ChunkSeq::new[u64](),
        wires: ChunkSeq::new[u64](),
    }
}

pub fn list_len(in list: TermList) -> u64 {
    list.kinds.len()
}

pub fn list_push(inout list: TermList, in t: Term) {
    list.kinds.push(t.kind);
    list.widths.push(t.bits.len());
    list.defined.push(t.defined);
    list.starts.push(list.wires.len());
    list.wires.extend(in t.bits.as_slice());
}

fn copy_range(in xs: Slice[u64], start: u64, len: u64) -> ChunkSeq[u64] {
    let mut copied = ChunkSeq::new[u64]();
    for i in 0..len {
        copied.push(xs.try_get(start +% i).unwrap_or(0));
    }
    copied
}

pub fn list_get(in list: TermList, index: u64) -> Option[Term] {
    let kind = list.kinds.try_get(index)?;
    let width = list.widths.try_get(index)?;
    let defined = list.defined.try_get(index)?;
    let start = list.starts.try_get(index)?;
    let bits = copy_range(in list.wires.as_slice(), start, width);
    Option::Some(term(kind, sink bits, defined))
}

pub fn functions() -> Functions {
    Functions {
        arity: ChunkSeq::new[u64](),
        first_arg: ChunkSeq::new[u64](),
        arg_kind: ChunkSeq::new[u64](),
        arg_width: ChunkSeq::new[u64](),
        result_kind: ChunkSeq::new[u64](),
        result_width: ChunkSeq::new[u64](),
        app_func: ChunkSeq::new[u64](),
        app_arg_start: ChunkSeq::new[u64](),
        app_arg_len: ChunkSeq::new[u64](),
        app_result_start: ChunkSeq::new[u64](),
        arg_wires: ChunkSeq::new[u64](),
        result_wires: ChunkSeq::new[u64](),
        overflowed: false,
    }
}

pub fn application_count(in fs: Functions) -> u64 {
    fs.app_func.len()
}

fn sort_ok(kind: u64, width: u64) -> bool {
    if width == 0 || width > MAX_TERM_WIDTH {
        return false;
    }
    kind != KIND_BOOL || width == 1
}

pub fn declare(
    inout fs.{arg_kind, arg_width, arity, first_arg, result_kind, result_width}: Functions,
    in args: TermList,
    result_kind: u64,
    result_width: u64,
) -> Option[u64] {
    let arity = list_len(in args);
    if arity > MAX_ARITY || !sort_ok(result_kind, result_width) {
        return Option::None;
    }
    for i in 0..arity {
        let kind = args.kinds.try_get(i).unwrap_or(0);
        let width = args.widths.try_get(i).unwrap_or(0);
        if !sort_ok(kind, width) {
            return Option::None;
        }
    }
    let index = fs.arity.len();
    fs.arity.push(arity);
    fs.first_arg.push(fs.arg_kind.len());
    for i in 0..arity {
        fs.arg_kind.push(args.kinds.try_get(i).unwrap_or(0));
        fs.arg_width.push(args.widths.try_get(i).unwrap_or(0));
    }
    fs.result_kind.push(result_kind);
    fs.result_width.push(result_width);
    Option::Some(index)
}

fn same_wires(in a: Slice[u64], a_start: u64, in b: Slice[u64], b_start: u64, len: u64) -> bool {
    for i in 0..len {
        if a.try_get(a_start +% i).unwrap_or(0) != b.try_get(b_start +% i).unwrap_or(1) {
            return false;
        }
    }
    true
}

const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}


fn word(in a:Slice[u64],i:u64)->u64 {a.try_get(i).unwrap_or(0)}
fn bit(x:bool)->u64 {if x {1}else{0}}
fn put_words(inout obs:ChunkSeq[u64],in a:ChunkSeq[u64]) {
    obs.push(a.len());obs.extend(in a.as_slice());
}
fn put_optional_term(inout obs:ChunkSeq[u64],sink t:Option[Term]) {
    match t {
        Option::Some(t)=>{obs.push(1);obs.push(t.kind);obs.push(t.defined);put_words(inout obs,in t.bits);},
        Option::None=>{obs.push(0);},
    };
}
fn put_list(inout obs:ChunkSeq[u64],in list:TermList) {
    obs.push(list_len(in list));
    put_words(inout obs,in list.kinds);put_words(inout obs,in list.widths);put_words(inout obs,in list.defined);
    put_words(inout obs,in list.starts);put_words(inout obs,in list.wires);
}
fn put_functions(inout obs:ChunkSeq[u64],in fs:Functions) {
    put_words(inout obs,in fs.arity);put_words(inout obs,in fs.first_arg);
    put_words(inout obs,in fs.arg_kind);put_words(inout obs,in fs.arg_width);
    put_words(inout obs,in fs.result_kind);put_words(inout obs,in fs.result_width);
    obs.push(application_count(in fs));
    put_words(inout obs,in fs.app_func);put_words(inout obs,in fs.app_arg_start);
    put_words(inout obs,in fs.app_arg_len);put_words(inout obs,in fs.app_result_start);
    put_words(inout obs,in fs.arg_wires);put_words(inout obs,in fs.result_wires);
    obs.push(bit(fs.overflowed));
}
fn fixture_list(in raw:Slice[u64],damage:u64)->TermList {
    let mut list=term_list();
    let mut at:u64=0;
    while at < raw.len() {
        let kind=word(in raw,at);
        let defined=word(in raw,at+%1);
        let width=word(in raw,at+%2);
        let mut bits=ChunkSeq::new[u64]();
        for i in 0..width {bits.push(word(in raw,at+%3+%i));}
        let t=term(kind,sink bits,defined);
        list_push(inout list,in t);
        at=at+%3+%width;
    }
    if damage==1 {let _=list.widths.pop();}
    if damage==2 {let _=list.defined.pop();}
    if damage==3 {let _=list.starts.pop();}
    if damage==4 {let _=list.wires.pop();}
    if damage==5 {let _=list.kinds.pop();}
    if damage==6 {let _=list.starts.try_set(0,18446744073709551615);}
    list
}
fn observe_tables(in raw:Slice[u64],damage:u64,in queries:Slice[u64],in results:Slice[u64],in other:Slice[u64],in comparisons:Slice[u64],seeded:bool)->ChunkSeq[u64] {
    let list=fixture_list(in raw,damage);
    let mut obs=ChunkSeq::new[u64]();
    put_list(inout obs,in list);
    for i in 0..queries.len() {let got=list_get(in list,word(in queries,i));put_optional_term(inout obs,sink got);}
    let mut fs=functions();
    if seeded {
        fs.app_func.push(7);fs.app_arg_start.push(0);fs.app_arg_len.push(1);fs.app_result_start.push(0);
        fs.arg_wires.push(33);fs.result_wires.push(44);fs.overflowed=true;
        let empty=term_list();
        let _=declare(inout fs,in empty,KIND_UNSIGNED,1);
    }
    put_functions(inout obs,in fs);
    for i in 0..results.len()/2 {
        let at:u64=i*%2;
        match declare(inout fs,in list,word(in results,at),word(in results,at+%1)) {
            Option::Some(index)=>{obs.push(1);obs.push(index);},
            Option::None=>{obs.push(0);obs.push(0);},
        };
        put_functions(inout obs,in fs);
    }
    for i in 0..comparisons.len()/3 {
        let at:u64=i*%3;
        obs.push(bit(same_wires(in list.wires.as_slice(),word(in comparisons,at),in other,word(in comparisons,at+%1),word(in comparisons,at+%2))));
    }
    obs
}
fn put_context(inout obs:ChunkSeq[u64],in ctx:Context) {
    obs.push(ctx.next);obs.push(ctx.falsity);obs.push(ctx.assumed);obs.push(bit(ctx.products));obs.push(ctx.g.inputs);
    put_words(inout obs,in ctx.g.left);put_words(inout obs,in ctx.g.right);
    obs.push(ctx.g.operations.len());
}
fn observe_fresh(inputs:u64,next:u64,falsity:u64,assumed:u64,products:bool,in req:Slice[u64])->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    let Option::Some(g)=new(inputs) else {obs.push(0);return obs;};
    obs.push(1);
    let mut ctx=Context {g,next,falsity,assumed,products};
    if inputs>0 {ctx.g.left.push(2);ctx.g.right.push(3);}
    put_context(inout obs,in ctx);
    for i in 0..req.len()/2 {
        let at:u64=i*%2;
        let got=fresh(inout ctx,word(in req,at),word(in req,at+%1));
        put_optional_term(inout obs,sink got);
        put_context(inout obs,in ctx);
    }
    obs
}
fn observe_admits(in verdicts:Slice[u64])->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    let l=default_limits();
    obs.push(l.max_gates);obs.push(l.proof_budget);obs.push(l.max_applications);obs.push(l.max_qualifiers);obs.push(l.max_rounds);
    for i in 0..verdicts.len(){
        let v=word(in verdicts,i);
        let o=outcome(v,Option::None);
        obs.push(bit(admits(in o)));
        let o=outcome(v,Option::Some(UnknownReason::ApplicationLimit));
        obs.push(bit(admits(in o)));
    }
    obs
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i).unwrap_or(0)!=b.try_get(i).unwrap_or(0){return false;}}
    true
}

// case 0: empty list and empty function registry
fn case_0()->bool {
    let raw=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: one boolean placeholder roundtrip
fn case_1()->bool {
    let raw=words_from_hex(in "0000000000000000030000000000000001000000000000000200000000000000");
    let queries=words_from_hex(in "00000000000000000100000000000000");
    let results=words_from_hex(in "0000000000000000010000000000000001000000000000000800000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000030000000000000001000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000002000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: multiple terms preserve definedness and ordered wires
fn case_2()->bool {
    let raw=words_from_hex(in "01000000000000001200000000000000020000000000000002000000000000000400000000000000020000000000000011000000000000000300000000000000060000000000000008000000000000000a000000000000000000000000000000130000000000000001000000000000000c00000000000000");
    let queries=words_from_hex(in "0200000000000000000000000000000001000000000000006300000000000000");
    let results=words_from_hex(in "0200000000000000040000000000000000000000000000000100000000000000");
    let other=words_from_hex(in "02000000000000000400000000000000060000000000000008000000000000000a000000000000000c00000000000000");
    let comparisons=words_from_hex(in "000000000000000000000000000000000600000000000000020000000000000002000000000000000300000000000000030000000000000003000000000000000300000000000000");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "03000000000000000300000000000000010000000000000002000000000000000000000000000000030000000000000002000000000000000300000000000000010000000000000003000000000000001200000000000000110000000000000013000000000000000300000000000000000000000000000002000000000000000500000000000000060000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c0000000000000001000000000000000000000000000000130000000000000001000000000000000c000000000000000100000000000000010000000000000012000000000000000200000000000000020000000000000004000000000000000100000000000000020000000000000011000000000000000300000000000000060000000000000008000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000003000000000000000100000000000000000000000000000003000000000000000100000000000000020000000000000000000000000000000300000000000000020000000000000003000000000000000100000000000000010000000000000002000000000000000100000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000030000000000000003000000000000000200000000000000000000000000000003000000000000000600000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000000000000000000060000000000000002000000000000000300000000000000010000000000000002000000000000000300000000000000010000000000000002000000000000000200000000000000000000000000000002000000000000000400000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 3: empty zero-width term raw roundtrip but declaration rejects
fn case_3()->bool {
    let raw=words_from_hex(in "010000000000000007000000000000000000000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "01000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000007000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: empty arguments admit zero arity
fn case_4()->bool {
    let raw=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "010000000000000001000000000000000000000000000000010000000000000002000000000000008000000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c00000000000000010000000000000001000000000000000100000000000000020000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000200000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000010000000000000002000000000000000300000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000001000000000000000100000000000000000000000000000003000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000100000000000000030000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000010000000000000000000000000000000200000000000000040000000000000001000000000000000100000000000000010000000000000080000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 5: invalid result width zero and too large preserve registry
fn case_5()->bool {
    let raw=words_from_hex(in "0100000000000000030000000000000001000000000000000200000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "010000000000000000000000000000000100000000000000810000000000000001000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "0100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000300000000000000010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000001000000000000000200000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 6: invalid result Boolean width rejects
fn case_6()->bool {
    let raw=words_from_hex(in "0100000000000000030000000000000001000000000000000200000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "0000000000000000020000000000000000000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000030000000000000001000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: invalid argument Boolean width rejects
fn case_7()->bool {
    let raw=words_from_hex(in "00000000000000000300000000000000020000000000000002000000000000000400000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "01000000000000000100000000000000000000000000000001000000000000000200000000000000010000000000000003000000000000000100000000000000000000000000000002000000000000000200000000000000040000000000000001000000000000000000000000000000030000000000000002000000000000000200000000000000040000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 8: argument width beyond 128 rejects
fn case_8()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000810000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe0000000000000000010000000000000201000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000010000000000000081000000000000000100000000000000030000000000000001000000000000000000000000000000810000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe0000000000000000010000000000000201000000000000010000000000000001000000000000000300000000000000810000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe0000000000000000010000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: arity exactly eight accepted
fn case_9()->bool {
    let raw=words_from_hex(in "00000000000000000300000000000000010000000000000002000000000000000100000000000000040000000000000001000000000000000400000000000000020000000000000005000000000000000100000000000000060000000000000000000000000000000600000000000000010000000000000008000000000000000100000000000000070000000000000001000000000000000a000000000000000200000000000000080000000000000001000000000000000c000000000000000000000000000000090000000000000001000000000000000e0000000000000001000000000000000a0000000000000001000000000000001000000000000000");
    let queries=words_from_hex(in "00000000000000000700000000000000");
    let results=words_from_hex(in "01000000000000000800000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "0800000000000000080000000000000000000000000000000100000000000000020000000000000000000000000000000100000000000000020000000000000000000000000000000100000000000000080000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000080000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a00000000000000080000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000001000000000000000000000000000000030000000000000001000000000000000200000000000000010000000000000001000000000000000a000000000000000100000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000080000000000000001000000000000000000000000000000080000000000000000000000000000000100000000000000020000000000000000000000000000000100000000000000020000000000000000000000000000000100000000000000080000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: arity nine refuses transactionally
fn case_10()->bool {
    let raw=words_from_hex(in "00000000000000000300000000000000010000000000000002000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000005000000000000000100000000000000060000000000000000000000000000000600000000000000010000000000000008000000000000000000000000000000070000000000000001000000000000000a000000000000000000000000000000080000000000000001000000000000000c000000000000000000000000000000090000000000000001000000000000000e0000000000000000000000000000000a000000000000000100000000000000100000000000000000000000000000000b0000000000000001000000000000001200000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "01000000000000000800000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "090000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000090000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a000000000000000b000000000000000900000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000800000000000000090000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e000000000000001000000000000000120000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 11: unknown non-Boolean sort tags raw admit; not logic validity
fn case_11()->bool {
    let raw=words_from_hex(in "4d00000000000000630000000000000001000000000000000200000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "63000000000000000300000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "010000000000000001000000000000004d000000000000000100000000000000010000000000000001000000000000006300000000000000010000000000000000000000000000000100000000000000020000000000000001000000000000004d0000000000000063000000000000000100000000000000020000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000004d00000000000000010000000000000001000000000000000200000000000000010000000000000063000000000000000200000000000000010000000000000003000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 12: missing final width is absent and declares default zero refusal
fn case_12()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000010000000000000002000000000000000200000000000000050000000000000001000000000000000400000000000000");
    let queries=words_from_hex(in "00000000000000000100000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),1,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "02000000000000000200000000000000010000000000000002000000000000000100000000000000010000000000000002000000000000000300000000000000050000000000000002000000000000000000000000000000010000000000000002000000000000000200000000000000040000000000000001000000000000000100000000000000030000000000000001000000000000000200000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 13: missing definedness prevents read but not sort-only declaration
fn case_13()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000010000000000000002000000000000000200000000000000050000000000000001000000000000000400000000000000");
    let queries=words_from_hex(in "00000000000000000100000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),2,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "02000000000000000200000000000000010000000000000002000000000000000200000000000000010000000000000001000000000000000100000000000000030000000000000002000000000000000000000000000000010000000000000002000000000000000200000000000000040000000000000001000000000000000100000000000000030000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000020000000000000001000000000000000200000000000000020000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: missing start prevents read but not sort-only declaration
fn case_14()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000010000000000000002000000000000000200000000000000050000000000000001000000000000000400000000000000");
    let queries=words_from_hex(in "00000000000000000100000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),3,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "02000000000000000200000000000000010000000000000002000000000000000200000000000000010000000000000001000000000000000200000000000000030000000000000005000000000000000100000000000000000000000000000002000000000000000200000000000000040000000000000001000000000000000100000000000000030000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000020000000000000001000000000000000200000000000000020000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: short wire array defaults missing bits to zero
fn case_15()->bool {
    let raw=words_from_hex(in "010000000000000003000000000000000300000000000000020000000000000004000000000000000600000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "020000000000000004000000000000000000000000000000");
    let comparisons=words_from_hex(in "000000000000000000000000000000000300000000000000");
    let actual=observe_tables(in raw.as_slice(),4,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "01000000000000000100000000000000010000000000000001000000000000000300000000000000010000000000000003000000000000000100000000000000000000000000000002000000000000000200000000000000040000000000000001000000000000000100000000000000030000000000000003000000000000000200000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000003000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 16: missing kind hides term from length and index, trailing fields retained
fn case_16()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000010000000000000002000000000000000200000000000000050000000000000001000000000000000400000000000000");
    let queries=words_from_hex(in "00000000000000000100000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),5,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000020000000000000001000000000000000100000000000000020000000000000003000000000000000500000000000000020000000000000000000000000000000100000000000000020000000000000002000000000000000400000000000000010000000000000001000000000000000300000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: raw start wraps on copy range; not valid packed offset
fn case_17()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000020000000000000002000000000000000400000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "01000000000000000100000000000000");
    let other=words_from_hex(in "0200000000000000");
    let comparisons=words_from_hex(in "ffffffffffffffff00000000000000000200000000000000");
    let actual=observe_tables(in raw.as_slice(),6,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "01000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000100000000000000ffffffffffffffff0200000000000000020000000000000004000000000000000100000000000000010000000000000003000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: wire equality zero length vacuous even extreme starts
fn case_18()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000020000000000000002000000000000000400000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "");
    let other=words_from_hex(in "08000000000000000900000000000000");
    let comparisons=words_from_hex(in "ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "0100000000000000010000000000000001000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000000000000000000000200000000000000020000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 19: wire equality offsets distinguish equal and unequal slices
fn case_19()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000030000000000000002000000000000000400000000000000060000000000000002000000000000000500000000000000020000000000000004000000000000000600000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "");
    let other=words_from_hex(in "0800000000000000040000000000000006000000000000000400000000000000");
    let comparisons=words_from_hex(in "010000000000000001000000000000000200000000000000030000000000000001000000000000000200000000000000000000000000000000000000000000000200000000000000020000000000000002000000000000000200000000000000");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "0200000000000000020000000000000001000000000000000200000000000000020000000000000003000000000000000200000000000000020000000000000003000000000000000500000000000000020000000000000000000000000000000300000000000000050000000000000002000000000000000400000000000000060000000000000004000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 20: both missing wire defaults differ
fn case_20()->bool {
    let raw=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "000000000000000000000000000000000100000000000000ffffffffffffffffffffffffffffffff0100000000000000");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: missing left zero can equal present zero; right missing one can equal present one
fn case_21()->bool {
    let raw=words_from_hex(in "01000000000000000300000000000000020000000000000001000000000000000000000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "");
    let other=words_from_hex(in "00000000000000000100000000000000");
    let comparisons=words_from_hex(in "020000000000000000000000000000000100000000000000000000000000000002000000000000000100000000000000020000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: declaration result order and cumulative argument offsets
fn case_22()->bool {
    let raw=words_from_hex(in "01000000000000001f000000000000000200000000000000020000000000000004000000000000000000000000000000210000000000000001000000000000000600000000000000");
    let queries=words_from_hex(in "");
    let results=words_from_hex(in "0100000000000000100000000000000000000000000000000100000000000000020000000000000020000000000000000100000000000000000000000000000001000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "020000000000000002000000000000000100000000000000000000000000000002000000000000000200000000000000010000000000000002000000000000001f000000000000002100000000000000020000000000000000000000000000000200000000000000030000000000000002000000000000000400000000000000060000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000010000000000000001000000000000000200000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000010000000000000000000000000000000200000000000000020000000000000001000000000000000200000000000000010000000000000001000000000000000200000000000000010000000000000010000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c00000000000000010000000000000001000000000000000200000000000000030000000000000000000000000000000200000000000000020000000000000003000000000000000000000000000000000000000000000002000000000000000400000000000000010000000000000000000000000000000100000000000000000000000000000004000000000000000200000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000100000000000000000000000000000003000000000000000100000000000000100000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000100000000000000030000000000000004000000000000000000000000000000020000000000000002000000000000000200000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000600000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000060000000000000002000000000000000100000000000000020000000000000001000000000000000200000000000000010000000000000004000000000000000100000000000000010000000000000000000000000000000200000000000000040000000000000001000000000000001000000000000000010000000000000020000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000000020000000000000002000000000000000200000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000600000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000060000000000000002000000000000000100000000000000020000000000000001000000000000000200000000000000010000000000000004000000000000000100000000000000010000000000000000000000000000000200000000000000040000000000000001000000000000001000000000000000010000000000000020000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000010000000000000004000000000000000500000000000000000000000000000002000000000000000200000000000000020000000000000002000000000000000500000000000000000000000000000000000000000000000200000000000000040000000000000006000000000000000800000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000800000000000000020000000000000001000000000000000200000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000500000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000500000000000000010000000000000010000000000000000100000000000000200000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 23: 128-bit argument exact boundary
fn case_23()->bool {
    let raw=words_from_hex(in "02000000000000000300000000000000800000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe000000000000000001000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "0100000000000000800000000000000000000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "010000000000000001000000000000000200000000000000010000000000000080000000000000000100000000000000030000000000000001000000000000000000000000000000800000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe000000000000000001000000000000010000000000000002000000000000000300000000000000800000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe00000000000000000100000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000200000000000000010000000000000080000000000000000200000000000000010000000000000001000000000000000200000000000000010000000000000080000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c0000000000000001000000000000000100000000000000020000000000000003000000000000000000000000000000010000000000000001000000000000000300000000000000000000000000000000000000000000000100000000000000020000000000000002000000000000000200000000000000020000000000000080000000000000008000000000000000030000000000000001000000000000000100000000000000000000000000000003000000000000000100000000000000800000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 24: large symbol identity and definedness raw preserved
fn case_24()->bool {
    let raw=words_from_hex(in "ffffffffffffffffffffffffffffffff0200000000000000ffffffffffffffff0000000000000000");
    let queries=words_from_hex(in "0000000000000000");
    let results=words_from_hex(in "ffffffffffffffff0100000000000000");
    let other=words_from_hex(in "ffffffffffffffff0000000000000000");
    let comparisons=words_from_hex(in "000000000000000000000000000000000200000000000000");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),false);
    let expected=words_from_hex(in "01000000000000000100000000000000ffffffffffffffff010000000000000002000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000ffffffffffffffff00000000000000000100000000000000ffffffffffffffffffffffffffffffff0200000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000ffffffffffffffff010000000000000002000000000000000100000000000000ffffffffffffffff01000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 25: function declaration ignores packed wire payload and definedness by design
fn case_25()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000010000000000000000000000000000000100000000000000ffffffffffffffff0200000000000000ffffffffffffffffffffffffffffffff");
    let queries=words_from_hex(in "00000000000000000100000000000000");
    let results=words_from_hex(in "00000000000000000100000000000000");
    let other=words_from_hex(in "");
    let comparisons=words_from_hex(in "");
    let actual=observe_tables(in raw.as_slice(),0,in queries.as_slice(),in results.as_slice(),in other.as_slice(),in comparisons.as_slice(),true);
    let expected=words_from_hex(in "020000000000000002000000000000000000000000000000010000000000000002000000000000000100000000000000020000000000000002000000000000000000000000000000ffffffffffffffff02000000000000000000000000000000010000000000000003000000000000000000000000000000ffffffffffffffffffffffffffffffff0100000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000ffffffffffffffff0200000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000010000000000000001000000000000000200000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000200000000000000010000000000000002000000000000000200000000000000010000000000000000000000000000000200000000000000010000000000000001000000000000000100000000000000010000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000210000000000000001000000000000002c000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 26: empty request leaves exact context
fn case_26()->bool {
    let req=words_from_hex(in "");
    let actual=observe_fresh(8,0,18,99,false,in req.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 27: one bool and one unsigned fresh result
fn case_27()->bool {
    let req=words_from_hex(in "0000000000000000010000000000000001000000000000000300000000000000");
    let actual=observe_fresh(8,0,18,99,false,in req.as_slice());
    let expected=words_from_hex(in "0100000000000000000000000000000012000000000000006300000000000000000000000000000008000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000001000000000000000000000000000000130000000000000001000000000000000200000000000000010000000000000012000000000000006300000000000000000000000000000008000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000001000000000000000100000000000000130000000000000003000000000000000400000000000000060000000000000008000000000000000400000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 28: signed fresh result consumes width
fn case_28()->bool {
    let req=words_from_hex(in "02000000000000000300000000000000");
    let actual=observe_fresh(8,2,18,99,false,in req.as_slice());
    let expected=words_from_hex(in "010000000000000002000000000000001200000000000000630000000000000000000000000000000800000000000000010000000000000002000000000000000100000000000000030000000000000000000000000000000100000000000000020000000000000013000000000000000300000000000000060000000000000008000000000000000a000000000000000500000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 29: exact input budget then refusal
fn case_29()->bool {
    let req=words_from_hex(in "0100000000000000040000000000000000000000000000000100000000000000");
    let actual=observe_fresh(4,0,10,99,true,in req.as_slice());
    let expected=words_from_hex(in "010000000000000000000000000000000a0000000000000063000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000001000000000000000b000000000000000400000000000000020000000000000004000000000000000600000000000000080000000000000004000000000000000a0000000000000063000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000000000000000000004000000000000000a0000000000000063000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 30: insufficient wires refuses without next change
fn case_30()->bool {
    let req=words_from_hex(in "0100000000000000020000000000000000000000000000000100000000000000");
    let actual=observe_fresh(4,3,10,99,true,in req.as_slice());
    let expected=words_from_hex(in "010000000000000003000000000000000a0000000000000063000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000000000000000000003000000000000000a0000000000000063000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000000000000000000000b000000000000000100000000000000080000000000000004000000000000000a0000000000000063000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 31: zero width non-Boolean refusal
fn case_31()->bool {
    let req=words_from_hex(in "0100000000000000000000000000000001000000000000000100000000000000");
    let actual=observe_fresh(8,1,18,99,false,in req.as_slice());
    let expected=words_from_hex(in "0100000000000000010000000000000012000000000000006300000000000000000000000000000008000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000000000000000000000100000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000001000000000000001300000000000000010000000000000004000000000000000200000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 32: invalid Boolean width refusal
fn case_32()->bool {
    let req=words_from_hex(in "000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000");
    let actual=observe_fresh(8,0,18,99,false,in req.as_slice());
    let expected=words_from_hex(in "010000000000000000000000000000001200000000000000630000000000000000000000000000000800000000000000010000000000000002000000000000000100000000000000030000000000000000000000000000000000000000000000000000000000000012000000000000006300000000000000000000000000000008000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000000000000000000000000000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000000000000000000001300000000000000010000000000000002000000000000000100000000000000120000000000000063000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 33: 128 width accepted, 129 refused
fn case_33()->bool {
    let req=words_from_hex(in "010000000000000081000000000000000200000000000000800000000000000001000000000000000100000000000000");
    let actual=observe_fresh(200,0,402,99,true,in req.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000920100000000000063000000000000000100000000000000c8000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000000000000000000000000000000000000920100000000000063000000000000000100000000000000c80000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000002000000000000009301000000000000800000000000000002000000000000000400000000000000060000000000000008000000000000000a000000000000000c000000000000000e00000000000000100000000000000012000000000000001400000000000000160000000000000018000000000000001a000000000000001c000000000000001e00000000000000200000000000000022000000000000002400000000000000260000000000000028000000000000002a000000000000002c000000000000002e00000000000000300000000000000032000000000000003400000000000000360000000000000038000000000000003a000000000000003c000000000000003e00000000000000400000000000000042000000000000004400000000000000460000000000000048000000000000004a000000000000004c000000000000004e00000000000000500000000000000052000000000000005400000000000000560000000000000058000000000000005a000000000000005c000000000000005e00000000000000600000000000000062000000000000006400000000000000660000000000000068000000000000006a000000000000006c000000000000006e00000000000000700000000000000072000000000000007400000000000000760000000000000078000000000000007a000000000000007c000000000000007e00000000000000800000000000000082000000000000008400000000000000860000000000000088000000000000008a000000000000008c000000000000008e00000000000000900000000000000092000000000000009400000000000000960000000000000098000000000000009a000000000000009c000000000000009e00000000000000a000000000000000a200000000000000a400000000000000a600000000000000a800000000000000aa00000000000000ac00000000000000ae00000000000000b000000000000000b200000000000000b400000000000000b600000000000000b800000000000000ba00000000000000bc00000000000000be00000000000000c000000000000000c200000000000000c400000000000000c600000000000000c800000000000000ca00000000000000cc00000000000000ce00000000000000d000000000000000d200000000000000d400000000000000d600000000000000d800000000000000da00000000000000dc00000000000000de00000000000000e000000000000000e200000000000000e400000000000000e600000000000000e800000000000000ea00000000000000ec00000000000000ee00000000000000f000000000000000f200000000000000f400000000000000f600000000000000f800000000000000fa00000000000000fc00000000000000fe0000000000000000010000000000008000000000000000920100000000000063000000000000000100000000000000c80000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000001000000000000009301000000000000010000000000000002010000000000008100000000000000920100000000000063000000000000000100000000000000c80000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 34: overflowed next raw refusal
fn case_34()->bool {
    let req=words_from_hex(in "0100000000000000020000000000000000000000000000000100000000000000");
    let actual=observe_fresh(16,18446744073709551615,34,99,false,in req.as_slice());
    let expected=words_from_hex(in "0100000000000000ffffffffffffffff2200000000000000630000000000000000000000000000001000000000000000010000000000000002000000000000000100000000000000030000000000000000000000000000000000000000000000ffffffffffffffff2200000000000000630000000000000000000000000000001000000000000000010000000000000002000000000000000100000000000000030000000000000000000000000000000000000000000000ffffffffffffffff220000000000000063000000000000000000000000000000100000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 35: next exact beyond input refusal
fn case_35()->bool {
    let req=words_from_hex(in "0100000000000000010000000000000000000000000000000100000000000000");
    let actual=observe_fresh(4,5,10,99,false,in req.as_slice());
    let expected=words_from_hex(in "010000000000000005000000000000000a0000000000000063000000000000000000000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000000000000000000005000000000000000a0000000000000063000000000000000000000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000000000000000000005000000000000000a0000000000000063000000000000000000000000000000040000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 36: zero builder inputs raw; usable context constructor premise
fn case_36()->bool {
    let req=words_from_hex(in "0000000000000000010000000000000001000000000000000100000000000000");
    let actual=observe_fresh(0,0,0,99,false,in req.as_slice());
    let expected=words_from_hex(in "010000000000000000000000000000000000000000000000630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 37: maximum input count builder admitted
fn case_37()->bool {
    let req=words_from_hex(in "0000000000000000010000000000000000000000000000000100000000000000");
    let actual=observe_fresh(1048576,1048575,2097154,99,false,in req.as_slice());
    let expected=words_from_hex(in "0100000000000000ffff0f000000000002002000000000006300000000000000000000000000000000001000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000001000000000000000000000000000000030020000000000001000000000000000000200000000000000010000000000002002000000000006300000000000000000000000000000000001000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000000000000000000000000100000000000020020000000000063000000000000000000000000000000000010000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 38: maximum input count plus one refused
fn case_38()->bool {
    let req=words_from_hex(in "00000000000000000100000000000000");
    let actual=observe_fresh(1048577,0,2097156,99,false,in req.as_slice());
    let expected=words_from_hex(in "0000000000000000");
    same_words(in actual,in expected)
}

// case 39: raw unknown kind accepts valid width; kind validation caller premise
fn case_39()->bool {
    let req=words_from_hex(in "63000000000000000200000000000000ffffffffffffffff0100000000000000");
    let actual=observe_fresh(8,0,18,77,false,in req.as_slice());
    let expected=words_from_hex(in "0100000000000000000000000000000012000000000000004d000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000063000000000000001300000000000000020000000000000002000000000000000400000000000000020000000000000012000000000000004d0000000000000000000000000000000800000000000000010000000000000002000000000000000100000000000000030000000000000000000000000000000100000000000000ffffffffffffffff130000000000000001000000000000000600000000000000030000000000000012000000000000004d000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 40: falsity polarity and assumed state preserved
fn case_40()->bool {
    let req=words_from_hex(in "0000000000000000010000000000000001000000000000000200000000000000");
    let actual=observe_fresh(12,1,27,55,true,in req.as_slice());
    let expected=words_from_hex(in "010000000000000001000000000000001b00000000000000370000000000000001000000000000000c0000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000000000000000000001a000000000000000100000000000000040000000000000002000000000000001b00000000000000370000000000000001000000000000000c0000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000010000000000000001000000000000001a0000000000000002000000000000000600000000000000080000000000000004000000000000001b00000000000000370000000000000001000000000000000c0000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 41: fresh starts at next rather than existing graph gates
fn case_41()->bool {
    let req=words_from_hex(in "0100000000000000010000000000000002000000000000000200000000000000");
    let actual=observe_fresh(8,4,18,19,false,in req.as_slice());
    let expected=words_from_hex(in "0100000000000000040000000000000012000000000000001300000000000000000000000000000008000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000001000000000000000100000000000000130000000000000001000000000000000a00000000000000050000000000000012000000000000001300000000000000000000000000000008000000000000000100000000000000020000000000000001000000000000000300000000000000000000000000000001000000000000000200000000000000130000000000000002000000000000000c000000000000000e000000000000000700000000000000120000000000000013000000000000000000000000000000080000000000000001000000000000000200000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 42: only valid is accepted; why does not grant authority
fn case_42()->bool {
    let verdicts=words_from_hex(in "0000000000000000010000000000000002000000000000000300000000000000ffffffffffffffff");
    let actual=observe_admits(in verdicts.as_slice());
    let expected=words_from_hex(in "000001000000000000001000000000002000000000000000400000000000000041000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 43: empty verdict stream exposes default limits
fn case_43()->bool {
    let verdicts=words_from_hex(in "");
    let actual=observe_admits(in verdicts.as_slice());
    let expected=words_from_hex(in "00000100000000000000100000000000200000000000000040000000000000004100000000000000");
    same_words(in actual,in expected)
}
fn main()->u64 {
    if !case_0(){return 100;}
    if !case_1(){return 101;}
    if !case_2(){return 102;}
    if !case_3(){return 103;}
    if !case_4(){return 104;}
    if !case_5(){return 105;}
    if !case_6(){return 106;}
    if !case_7(){return 107;}
    if !case_8(){return 108;}
    if !case_9(){return 109;}
    if !case_10(){return 110;}
    if !case_11(){return 111;}
    if !case_12(){return 112;}
    if !case_13(){return 113;}
    if !case_14(){return 114;}
    if !case_15(){return 115;}
    if !case_16(){return 116;}
    if !case_17(){return 117;}
    if !case_18(){return 118;}
    if !case_19(){return 119;}
    if !case_20(){return 120;}
    if !case_21(){return 121;}
    if !case_22(){return 122;}
    if !case_23(){return 123;}
    if !case_24(){return 124;}
    if !case_25(){return 125;}
    if !case_26(){return 126;}
    if !case_27(){return 127;}
    if !case_28(){return 128;}
    if !case_29(){return 129;}
    if !case_30(){return 130;}
    if !case_31(){return 131;}
    if !case_32(){return 132;}
    if !case_33(){return 133;}
    if !case_34(){return 134;}
    if !case_35(){return 135;}
    if !case_36(){return 136;}
    if !case_37(){return 137;}
    if !case_38(){return 138;}
    if !case_39(){return 139;}
    if !case_40(){return 140;}
    if !case_41(){return 141;}
    if !case_42(){return 142;}
    if !case_43(){return 143;}
    42
}

```
