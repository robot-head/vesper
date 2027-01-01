# Source-linked Wasm Trace capability admission (Chapter 1 item 22)

## Source projection

The actual six `trace_capability`, `trace_records`, `trace_record`,
`trace_field`, `trace_variant` and `trace_op` bodies come unchanged
from `packages/vesper-wasm-backend/src/plan.ves`. The declaration,
signature, parameter and operation record types and accessors come
from that package's `ir.ves`. The Types and World record types
and read accessors come from `packages/vesper-check-data/src/types.ves`
and `world.ves`; numeric helpers come from `util.ves`. The actual
Names record, start/end and spelling comparison come from
`names.ves`. The test-only hex helpers come from
`packages/vesper-disasm/src/text.ves`.

The fixture retains only the read fields used by these functions
of Cx, Facts, Types, World, Known and Syms; unrelated fields do
not take part in the observed predicates. It constructs complete
packed finite spelling and declaration/type/field/operation tables
directly. It does not claim to reproduce the parser, symbol
interner, type interner, source checker or authenticated production
facts constructor. Type and symbol indices, lengths and offsets
are supplied and representable. Names text/start ranges are
ordered and in bounds. The declared Trace and record layouts
correspond to `packages/vesper-preludes/preludes/trace.ves`;
the fixture uses explicit resolved symbol and type IDs.

## Semantics and scope

With trace_active absent, the real predicate checks the record
layout: copy SpanContext and linear ActiveSpan, each a named
four-field non-generic struct, and a copy four-variant non-generic
TelemetryAttr enum. It checks each exact ordered name, type and
arity, inherited field modality, payload presence and payload
type. Field temperature does not participate in this predicate.
A trusted trace_active Some(true) skips derivation from records;
Some(false) refuses even correctly shaped records. This is a
premise about the supplied checked fact, not a proof it is
always established correctly.

Capability admission requires a present declaration reference and
unlabelled, non-generic effect instance, a linear non-generic
effect declaration with six operations, and exact ordered
current_ctx/start_span/start_child/emit_ok/emit_err/emit_attr
signatures. Generic parameters, nonzero signature effect count,
wrong arity, wrong resolved result name (except canonical unit),
wrong ordered input type/arity and wrong passing mode refuse.
The first input consumes ActiveSpan only when the expected
resolved ID is ActiveSpan; other operands use In. The actual
trace_op predicate does not inspect the signature tail; a
positive control preserves that distinction. These are the
actual acceptance checks, not stronger language guarantees.
The caller's capability classification, actual host import
binding, authenticated authority, trace nesting and host-side
enforcement are outside this proof.

## Kernel scope

The actual Names.spells final slice-equality operation must be
projected explicitly for the normal extraction. In the alternate
fixture replace only

```vesper
start <= end && end <= self.text.len() && self.text[start..end].eq(in bytes)
```

with

```vesper
if start > end || end > self.text.len() { return false; }
for i in 0..bytes.len() {
    if self.text.try_get(start +% i).unwrap_or(0) != bytes.try_get(i).unwrap_or(0) { return false; }
}
true
```

The preceding length check and actual start/end lookups are
unchanged. The finite spelling adapter compares exactly equal
length in-bounds bytes at supplied nonwrapping packed ranges.
The native original and adapter fixtures are separate controls,
not a claim that the original slice-equality function was
extracted or an arbitrary Names interner proof.

`TraceCapabilityProof.lean` states six actual emitted equations:
missing declaration, supplied false active fact, supplied true
active fact continuation, absent fact with actual record verdict
false or true, and completed parameter scan. The actual emission
of the Trace predicates is unchanged by the spelling adapter.

`TraceCapabilityDirectProof.lean` builds the same finite packed
input rows directly as emitted record constructors instead of
kernel-replaying the hex-decoding fixture. The theorem calls
the real emitted trace_records, trace_capability and each six
trace_op functions, enumerating eight verdicts per case; it does
not assert equivalence of the hex-construction function or give
an arbitrary-source theorem. The finite replay bound is named.
Axioms must be limited to the standard propext, Classical.choice
and Quot.sound.

| Case | Expected distinction |
| --- | --- |
| 0 | complete canonical ABI, computed records |
| 1 | explicit active ABI bypasses record validation |
| 2 | explicit inactive despite valid records |
| 3 | missing context ADT |
| 4 | context mode affine |
| 5 | context generic |
| 6 | context is enum |
| 7 | context variant count wrong |
| 8 | context unnamed fields |
| 9 | context field count wrong |
| 10 | context first field wrong spelling |
| 11 | context first field wrong type |
| 12 | context first field modality override |
| 13 | context first field generic type |
| 14 | active span mode copy |
| 15 | active span schema wrong type |
| 16 | attribute struct not enum |
| 17 | attribute mode affine |
| 18 | attribute generic |
| 19 | attribute variant count wrong |
| 20 | NoAttr wrong spelling |
| 21 | NoAttr incorrectly carries payload |
| 22 | Count named variant |
| 23 | Count payload absent |
| 24 | Bytes wrong payload modality |
| 25 | Bytes wrong payload type |
| 26 | Bytes generic payload |
| 27 | effect missing declaration |
| 28 | effect labelled |
| 29 | effect args present |
| 30 | effect non-linear |
| 31 | effect generic declaration |
| 32 | effect missing operation |
| 33 | effect shifted operation start |
| 34 | current_ctx wrong spelling |
| 35 | start_span generic signature |
| 36 | start_child effectful signature |
| 37 | emit_ok wrong arity |
| 38 | emit_err wrong result |
| 39 | emit_attr wrong first mode |
| 40 | emit_err wrong second parameter |
| 41 | start_span wrong first mode |
| 42 | emit_ok wrong type argument arity |
| 43 | start_child wrong third parameter |
| 44 | emit_attr wrong second parameter |
| 45 | canonical named unit result |
| 46 | signature tail not checked by trace_op |
| 47 | field temperature is outside predicate |
| 48 | explicit active cannot bypass wrong signature |
| 49 | explicit active cannot bypass wrong effect declaration |
| 50 | unknown effect name |
| 51 | missing op signature index |
| 52 | unbound type index |
| 53 | parameter out mode |
| 54 | effect active record false but canonical operations |
| 55 | attribute unknown world index |
| 56 | empty string cannot impersonate expected spelling |

## Replay

Save the exact original fixture as Main.ves. The pinned Vesper
compiler should check it, and Linux native execution should
return 42. Any individual case can be made the main using
`if case_i() {42} else {100}` and should return 42 in the
evaluator and JIT given sufficient evaluation fuel. The entire
fixture needs a larger execution budget than the default.
For the Lean replay, save a copy with the single spelling
adapter above as Adapter.ves. It should also check and run
natively (42). Use `vesper emit Adapter.ves --emit lean -o
TraceCapabilityExtract.lean` (one command), compile the
normal emitted module with `lean -o TraceCapabilityExtract.olean
TraceCapabilityExtract.lean`, then check both proof files with
the emitted module on LEAN_PATH.

Mutations each replace a unique original production expression,
leaving the fixture and target case intact. The original fixture
target should refuse (exit 100) after such a mutation, with changed
eight-word observations. In the adapter extraction of each
mutant, the corresponding emitted predicate observation should
match the changed original-native observation and its baseline
expected predicate theorem should be rejected.

The public source controls are the checked-in
`tests/fixtures/trace_effects/accept/with_parent.ves` and
`tests/fixtures/trace_effects/reject/handler_drops_context.ves`.
The first and the two explicit canonical Trace programs below
should check and build as wasm32-wasip2 components. Detached
handler and unconsumed span controls should refuse with E0754
and E0302 respectively. Component build is not component
execution or host-side behavior proof.

## Exact original fixture

```vesper
const NONE32: u32 = 4294967295;
const NO_ADT: u32 = 4294967295;
pub fn n32(value: u64) -> u32 {
    wrapping_u32(value)
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}
pub enum TyKind: _ {
    Lit = 0,
    Named = 1,
    Tuple = 2,
    Fn = 3,
    Row = 4,
    Infer = 5,
}

pub enum TyMode: _ {
    Copy = 0,
    Affine = 1,
    Linear = 2,
}

pub enum TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
}
pub copy struct TypeNode {
    kind: u8,
    mode: u8,
    // Named: the name. Function: unused.
    name: u32,
    // Named/Tuple: arguments; Function: parameters (items[a..a+n]).
    a: u32,
    n: u32,
    // Function: result type; Function/Row: `r2` is the row id.
    r: u32,
    r2: u32,
    lit: i64,
}
pub copy struct Adt {
    name: u32,
    mode: u8,
    ga: u32,
    gn: u32,
    va: u32,
    vn: u32,
    is_enum: bool,
    // tile width + 1, or 0
    tile: u32,
    span_zero: bool,
}

pub copy struct Variant {
    name: u32,
    fa: u32,
    fc: u32,
    named: bool,
}

pub copy struct Field {
    name: u32,
    ty: u32,
    // mode + 1, or 0 when the field inherits its component kind
    modality: u8,
    // `FIELD_HOT` or `FIELD_COLD` in a `tiled(N) struct`, else 0
    temperature: u8,
}
pub copy struct EffInst {
    label: u32,
    name: u32,
    arg_start: u64,
    arg_count: u64,
}

pub copy struct Sig {
    gen_start: u64,
    gen_count: u64,
    p0: u64,
    pn: u64,
    result: u32,
    eff_start: u64,
    eff_count: u64,
    // the row's tail symbol, or NONE32
    tail: u32,
}

pub copy struct EffDecl {
    name: u32,
    linear: bool,
    // generic names: gen_syms[gen_start..gen_start+gen_count]
    gen_start: u64,
    gen_count: u64,
    // operations: ops[op_start..op_start+op_count]
    op_start: u64,
    op_count: u64,
}

pub copy struct OpDecl {
    name: u32,
    sig: u64,
}

pub copy struct ParamRow {
    name: u32,
    pass: u8,
    ty: u32,
}
pub struct Names {
    text: ChunkSeq[u8],
    starts: ChunkSeq[u64],
    hashes: ChunkSeq[u64],
    slots: ChunkSeq[u32],
    mask: u64,
}
impl Names {
pub fn start(in self, sym: u32) -> u64 {
        if let Option::Some(v) = self.starts.try_get(widen_u64(sym)) {
            return v;
        }
        0
    }

pub fn end(in self, sym: u32) -> u64 {
        if let Option::Some(v) = self.starts.try_get(widen_u64(sym) +% 1) {
            return v;
        }
        0
    }

pub fn spells(in self, sym: u32, in bytes: Slice[u8]) -> bool {
        let start = self.start(sym);
        let end = self.end(sym);
        if end -% start != bytes.len() {
            return false;
        }
        start <= end && end <= self.text.len() && self.text[start..end].eq(in bytes)
    }
}
pub struct Types { nodes: ChunkSeq[TypeNode], unit: u32 }
impl Types {
pub fn node(in self, ty: u32) -> TypeNode {
        match self.nodes.try_get(widen_u64(ty)) {
            Option::Some(node) => node,
            Option::None =>
                TypeNode { kind: TyKind::Infer, mode: 0, name: 0, a: 0, n: 0, r: 0, r2: 0, lit: 0 },
        }
    }

pub fn name(in self, ty: u32) -> u32 {
        let node = self.node(ty);
        if node.kind == TyKind::Named {
            node.name
        } else {
            0
        }
    }

pub fn arity(in self, ty: u32) -> u64 {
        let node = self.node(ty);
        if node.kind == TyKind::Named || node.kind == TyKind::Tuple || node.kind == TyKind::Fn {
            w(node.n)
        } else {
            0
        }
    }
}
pub struct World { adts: ChunkSeq[Adt], variants: ChunkSeq[Variant], fields: ChunkSeq[Field], by_name: ChunkSeq[u32] }
impl World {
pub fn adt(in self, i: u32) -> Adt {
        match self.adts.try_get(w(i)) {
            Option::Some(adt) => adt,
            Option::None => Adt {
                name: 0,
                mode: 0,
                ga: 0,
                gn: 0,
                va: 0,
                vn: 0,
                is_enum: false,
                tile: 0,
                span_zero: false,
            },
        }
    }

pub fn variant(in self, i: u64) -> Variant {
        match self.variants.try_get(i) {
            Option::Some(variant) => variant,
            Option::None => Variant { name: 0, fa: 0, fc: 0, named: false },
        }
    }

pub fn field(in self, i: u64) -> Field {
        match self.fields.try_get(i) {
            Option::Some(field) => field,
            Option::None => Field { name: 0, ty: 0, modality: 0, temperature: 0 },
        }
    }

pub fn lookup(in self, name: u32) -> u32 {
        let entry = u32_at(in self.by_name, w(name));
        if entry == 0 { NO_ADT } else { entry -% 1 }
    }
}
pub struct Facts { trace_active: Option[bool], sigs: ChunkSeq[Sig], params: ChunkSeq[ParamRow], decls: ChunkSeq[EffDecl], ops: ChunkSeq[OpDecl], eff_by_sym: ChunkSeq[u32] }
impl Facts {
pub fn sig(in self, i: u64) -> Sig {
        match self.sigs.try_get(i) {
            Option::Some(s) => s,
            Option::None => Sig {
                gen_start: 0,
                gen_count: 0,
                p0: 0,
                pn: 0,
                result: 0,
                eff_start: 0,
                eff_count: 0,
                tail: NONE32,
            },
        }
    }

pub fn param(in self, i: u64) -> ParamRow {
        match self.params.try_get(i) {
            Option::Some(p) => p,
            Option::None => ParamRow { name: 0, pass: 0, ty: 0 },
        }
    }

pub fn decl_of(in self, name: u32) -> u64 {
        w(u32_at(in self.eff_by_sym, w(name)))
    }

pub fn decl(in self, i: u64) -> EffDecl {
        match self.decls.try_get(i) {
            Option::Some(d) => d,
            Option::None => EffDecl {
                name: 0,
                linear: false,
                gen_start: 0,
                gen_count: 0,
                op_start: 0,
                op_count: 0,
            },
        }
    }

pub fn op(in self, i: u64) -> OpDecl {
        match self.ops.try_get(i) {
            Option::Some(o) => o,
            Option::None => OpDecl { name: 0, sig: 0 },
        }
    }
}
pub copy struct Known { u32_: u32, u64_: u32, string: u32, unit: u32 }
pub copy struct Syms { active_span: u32, span_context: u32, telemetry_attr: u32, u8_: u32 }
pub struct Cx { names: Names, types: Types, world: World, known: Known, facts: Facts, syms: Syms }
fn trace_capability(in ctx: Cx, effect: EffInst) -> bool {
    let reference = ctx.facts.decl_of(effect.name);
    if reference == 0 || effect.arg_count != 0 || effect.label != NONE32 {
        return false;
    }
    let trace_active = match ctx.facts.trace_active {
        Option::Some(active) => active,
        Option::None => trace_records(in ctx),
    };
    if !trace_active {
        return false;
    }
    let decl = ctx.facts.decl(reference -% 1);
    if !decl.linear || decl.gen_count != 0 || decl.op_count != 6 {
        return false;
    }
    let span = ctx.syms.active_span;
    let context = ctx.syms.span_context;
    let u32_ = ctx.known.u32_;
    let string = ctx.known.string;
    let unit = ctx.known.unit;
    trace_op(in ctx, decl.op_start, in "current_ctx", 0, context, (0, 0, 0))
        && trace_op(in ctx, add(decl.op_start, 1), in "start_span", 2, span, (u32_, string, 0))
        && trace_op(
            in ctx,
            add(decl.op_start, 2),
            in "start_child",
            3,
            span,
            (context, u32_, string),
        )
        && trace_op(in ctx, add(decl.op_start, 3), in "emit_ok", 2, unit, (span, ctx.known.u64_, 0))
        && trace_op(in ctx, add(decl.op_start, 4), in "emit_err", 3, unit, (span, u32_, string))
        && trace_op(
            in ctx,
            add(decl.op_start, 5),
            in "emit_attr",
            2,
            unit,
            (span, ctx.syms.telemetry_attr, 0),
        )
}

fn trace_records(in ctx: Cx) -> bool {
    let context = ctx.world.adt(ctx.world.lookup(ctx.syms.span_context));
    let span = ctx.world.adt(ctx.world.lookup(ctx.syms.active_span));
    let attr = ctx.world.adt(ctx.world.lookup(ctx.syms.telemetry_attr));
    if !trace_record(in ctx, context, TyMode::Copy)
        || !trace_record(in ctx, span, TyMode::Linear)
        || !attr.is_enum
        || attr.mode != TyMode::Copy
        || attr.gn != 0
        || attr.vn != 4
    {
        return false;
    }
    let u64_ = ctx.known.u64_;
    let context_fields = w(ctx.world.variant(w(context.va)).fa);
    let span_fields = w(ctx.world.variant(w(span.va)).fa);
    trace_field(in ctx, context_fields, in "trace_id_hi", u64_)
        && trace_field(in ctx, add(context_fields, 1), in "trace_id_lo", u64_)
        && trace_field(in ctx, add(context_fields, 2), in "span_id", u64_)
        && trace_field(in ctx, add(context_fields, 3), in "flags", ctx.syms.u8_)
        && trace_field(in ctx, span_fields, in "ctx", ctx.syms.span_context)
        && trace_field(in ctx, add(span_fields, 1), in "parent_span_id", u64_)
        && trace_field(in ctx, add(span_fields, 2), in "start_mono_ns", u64_)
        && trace_field(in ctx, add(span_fields, 3), in "schema_id", ctx.known.u32_)
        && trace_variant(in ctx, w(attr.va), in "NoAttr", false)
        && trace_variant(in ctx, add(w(attr.va), 1), in "Count", true)
        && trace_variant(in ctx, add(w(attr.va), 2), in "Bytes", true)
        && trace_variant(in ctx, add(w(attr.va), 3), in "Redacted", false)
}

fn trace_record(in ctx: Cx, adt: Adt, mode: u8) -> bool {
    if adt.is_enum || adt.mode != mode || adt.gn != 0 || adt.vn != 1 {
        return false;
    }
    let variant = ctx.world.variant(w(adt.va));
    variant.named && variant.fc == 4
}

fn trace_field(in ctx: Cx, index: u64, in name: Str, ty: u32) -> bool {
    let field = ctx.world.field(index);
    field.modality == 0
        && ctx.names.spells(field.name, in name.as_bytes())
        && ctx.types.name(field.ty) == ty
        && ctx.types.arity(field.ty) == 0
}

fn trace_variant(in ctx: Cx, index: u64, in name: Str, payload: bool) -> bool {
    let variant = ctx.world.variant(index);
    if variant.named || !ctx.names.spells(variant.name, in name.as_bytes()) {
        return false;
    }
    if !payload {
        return variant.fc == 0;
    }
    if variant.fc != 1 {
        return false;
    }
    let field = ctx.world.field(w(variant.fa));
    field.modality == 0
        && ctx.types.name(field.ty) == ctx.known.u64_
        && ctx.types.arity(field.ty) == 0
}

fn trace_op(
    in ctx: Cx,
    index: u64,
    in name: Str,
    count: u64,
    output: u32,
    inputs: (u32, u32, u32),
) -> bool {
    let op = ctx.facts.op(index);
    let sig = ctx.facts.sig(op.sig);
    let result = sig.result;
    if !ctx.names.spells(op.name, in name.as_bytes())
        || sig.gen_count != 0
        || sig.eff_count != 0
        || sig.pn != count
    {
        return false;
    }
    if ctx.types.name(result) != output && !(output == ctx.known.unit && result == ctx.types.unit) {
        return false;
    }
    let (first, second, third) = inputs;
    for i in 0..count {
        let param = ctx.facts.param(add(sig.p0, i));
        let expected = if i == 0 {
            first
        } else if i == 1 {
            second
        } else {
            third
        };
        let pass = if i == 0 && expected == ctx.syms.active_span {
            TyPass::Sink
        } else {
            TyPass::In
        };
        if param.pass != pass
            || ctx.types.name(param.ty) != expected
            || ctx.types.arity(param.ty) != 0
        {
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

fn cfg(in words: Slice[u64], at: u64)->u64 { words.try_get(at).unwrap_or(0) }
fn cfg32(in words: Slice[u64], at:u64)->u32 {n32(cfg(in words,at))}
fn cfg8(in words: Slice[u64],at:u64)->u8 {wrapping_u8(cfg(in words,at))}
fn cfg_bool(in words:Slice[u64], at:u64)->bool {cfg(in words,at)!=0}
fn count_bit(b:bool)->u64 {if b {1} else {0}}
fn base_words()->ChunkSeq[u64] {
    words_from_hex(in "0000000000000000ffffffff000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000006000000000000000100000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000300000000000000020000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000020000000000000004000000000000000100000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000200000000000000000000000000000004000000000000000100000000000000030000000000000004000000000000000400000000000000010000000000000012000000000000000800000000000000000000000000000000000000000000001300000000000000080000000000000001000000000000000000000000000000140000000000000009000000000000000100000000000000000000000000000015000000000000000a00000000000000000000000000000000000000000000000a000000000000000500000000000000000000000000000000000000000000000b000000000000000500000000000000000000000000000000000000000000000c000000000000000500000000000000000000000000000000000000000000000d000000000000000800000000000000000000000000000000000000000000000e000000000000000100000000000000000000000000000000000000000000000f000000000000000500000000000000000000000000000000000000000000001000000000000000050000000000000000000000000000000000000000000000110000000000000004000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000160000000000000000000000000000001700000000000000010000000000000018000000000000000200000000000000190000000000000003000000000000001a0000000000000004000000000000001b0000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000200000000000000020000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000002000000000000000300000000000000020000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000005000000000000000200000000000000070000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000007000000000000000300000000000000070000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000a000000000000000200000000000000070000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000500000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000300000000000000")
}
fn fixture_ctx(in raw:Slice[u64])->Cx {
    let names=Names {
        text:bytes_from_hex(in "54726163655370616e436f6e746578744163746976655370616e54656c656d6574727941747472753332753634537472696e67556e6974753874726163655f69645f686974726163655f69645f6c6f7370616e5f6964666c616773637478706172656e745f7370616e5f696473746172745f6d6f6e6f5f6e73736368656d615f69644e6f41747472436f756e744279746573526564616374656463757272656e745f63747873746172745f7370616e73746172745f6368696c64656d69745f6f6b656d69745f657272656d69745f6174747277726f6e676f74686572"),
        starts:words_from_hex(in "00000000000000000000000000000000050000000000000010000000000000001a0000000000000027000000000000002a000000000000002d0000000000000033000000000000003700000000000000390000000000000044000000000000004f0000000000000056000000000000005b000000000000005e000000000000006c000000000000007900000000000000820000000000000088000000000000008d0000000000000092000000000000009a00000000000000a500000000000000af00000000000000ba00000000000000c100000000000000c900000000000000d200000000000000d700000000000000dc00000000000000"),
        hashes:ChunkSeq::new[u64](), slots:ChunkSeq::new[u32](), mask:0,
    };
    let mut nodes=ChunkSeq::new[TypeNode]();
    for i in 0..13 {
        let at: u64=12+%i*%8;
        nodes.push(TypeNode {kind:cfg8(in raw,at), mode:cfg8(in raw,at+%1),name:cfg32(in raw,at+%2),a:cfg32(in raw,at+%3),n:cfg32(in raw,at+%4),r:cfg32(in raw,at+%5),r2:cfg32(in raw,at+%6),lit:0});
    }
    let types=Types {nodes,unit:7};
    let mut adts=ChunkSeq::new[Adt]();
    for i in 0..3 {
        let at: u64=116+%i*%9;
        adts.push(Adt {name:cfg32(in raw,at),mode:cfg8(in raw,at+%1),ga:cfg32(in raw,at+%2),gn:cfg32(in raw,at+%3),va:cfg32(in raw,at+%4),vn:cfg32(in raw,at+%5),is_enum:cfg_bool(in raw,at+%6),tile:cfg32(in raw,at+%7),span_zero:cfg_bool(in raw,at+%8)});
    }
    let mut variants=ChunkSeq::new[Variant]();
    for i in 0..6 {
        let at: u64=146+%i*%4;
        variants.push(Variant {name:cfg32(in raw,at),fa:cfg32(in raw,at+%1),fc:cfg32(in raw,at+%2),named:cfg_bool(in raw,at+%3)});
    }
    let mut fields=ChunkSeq::new[Field]();
    for i in 0..10 {
        let at: u64=170+%i*%4;
        fields.push(Field {name:cfg32(in raw,at),ty:cfg32(in raw,at+%1),modality:cfg8(in raw,at+%2),temperature:cfg8(in raw,at+%3)});
    }
    let mut by_name=ChunkSeq::new[u32]();
    by_name.push(0); by_name.push(0);
    by_name.push(cfg32(in raw,143)); by_name.push(cfg32(in raw,144)); by_name.push(cfg32(in raw,145));
    let world=World {adts,variants,fields,by_name};
    let active=cfg(in raw,0);
    let trace_active:Option[bool]=if active==0 {Option::None} else {Option::Some(active==2)};
    let mut decls=ChunkSeq::new[EffDecl]();
    let at:u64=5;
    decls.push(EffDecl {name:cfg32(in raw,at),linear:cfg_bool(in raw,at+%1),gen_start:cfg(in raw,at+%2),gen_count:cfg(in raw,at+%3),op_start:cfg(in raw,at+%4),op_count:cfg(in raw,at+%5)});
    let mut eff_by_sym=ChunkSeq::new[u32]();
    eff_by_sym.push(0); eff_by_sym.push(cfg32(in raw,11));
    let mut ops=ChunkSeq::new[OpDecl]();
    for i in 0..6 {
        let at: u64=210+%i*%2;
        ops.push(OpDecl {name:cfg32(in raw,at),sig:cfg(in raw,at+%1)});
    }
    let mut sigs=ChunkSeq::new[Sig]();
    for i in 0..6 {
        let at: u64=222+%i*%8;
        sigs.push(Sig {gen_start:cfg(in raw,at),gen_count:cfg(in raw,at+%1),p0:cfg(in raw,at+%2),pn:cfg(in raw,at+%3),result:cfg32(in raw,at+%4),eff_start:cfg(in raw,at+%5),eff_count:cfg(in raw,at+%6),tail:cfg32(in raw,at+%7)});
    }
    let mut params=ChunkSeq::new[ParamRow]();
    for i in 0..12 {
        let at: u64=270+%i*%3;
        params.push(ParamRow {name:cfg32(in raw,at),pass:cfg8(in raw,at+%1),ty:cfg32(in raw,at+%2)});
    }
    let facts=Facts {trace_active,sigs,params,decls,ops,eff_by_sym};
    let known=Known {u32_:5,u64_:6,string:7,unit:8};
    let syms=Syms {active_span:3,span_context:2,telemetry_attr:4,u8_:9};
    Cx {names,types,world,known,facts,syms}
}
fn observe_trace(in edits:Slice[u64])->(u64,u64,u64,u64,u64,u64,u64,u64) {
    let mut raw=base_words();
    for j in 0..edits.len()/2 {
        let at=cfg(in edits,j*%2);
        let val=cfg(in edits,j*%2+%1);
        let ok=raw.try_set(at,val);
    }
    let ctx=fixture_ctx(in raw.as_slice());
    let at:u64=1;
    let effect=EffInst {label:cfg32(in raw.as_slice(),at),name:cfg32(in raw.as_slice(),at+%1),arg_start:cfg(in raw.as_slice(),at+%2),arg_count:cfg(in raw.as_slice(),at+%3)};
    (count_bit(trace_records(in ctx)),count_bit(trace_capability(in ctx,effect)),
    count_bit(trace_op(in ctx,0,in "current_ctx",0,2,(0,0,0))),
    count_bit(trace_op(in ctx,1,in "start_span",2,3,(5,7,0))),
    count_bit(trace_op(in ctx,2,in "start_child",3,3,(2,5,7))),
    count_bit(trace_op(in ctx,3,in "emit_ok",2,8,(3,6,0))),
    count_bit(trace_op(in ctx,4,in "emit_err",3,8,(3,5,7))),
    count_bit(trace_op(in ctx,5,in "emit_attr",2,8,(3,4,0))))
}

fn same_observation(actual:(u64,u64,u64,u64,u64,u64,u64,u64), expected:(u64,u64,u64,u64,u64,u64,u64,u64))->bool {
    let (a,b,c,d,e,f,g,h)=actual;
    let (i,j,k,l,m,n,o,p)=expected;
    a==i && b==j && c==k && d==l && e==m && f==n && g==o && h==p
}

// complete canonical ABI, computed records
fn case_0()->bool {
    let edits=words_from_hex(in "");
    same_observation(observe_trace(in edits.as_slice()),(1,1,1,1,1,1,1,1))
}

// explicit active ABI bypasses record validation
fn case_1()->bool {
    let edits=words_from_hex(in "000000000000000002000000000000008f000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,1,1,1,1,1,1,1))
}

// explicit inactive despite valid records
fn case_2()->bool {
    let edits=words_from_hex(in "00000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// missing context ADT
fn case_3()->bool {
    let edits=words_from_hex(in "8f000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context mode affine
fn case_4()->bool {
    let edits=words_from_hex(in "75000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context generic
fn case_5()->bool {
    let edits=words_from_hex(in "77000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context is enum
fn case_6()->bool {
    let edits=words_from_hex(in "7a000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context variant count wrong
fn case_7()->bool {
    let edits=words_from_hex(in "79000000000000000200000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context unnamed fields
fn case_8()->bool {
    let edits=words_from_hex(in "95000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context field count wrong
fn case_9()->bool {
    let edits=words_from_hex(in "94000000000000000300000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context first field wrong spelling
fn case_10()->bool {
    let edits=words_from_hex(in "aa000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context first field wrong type
fn case_11()->bool {
    let edits=words_from_hex(in "ab000000000000000400000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context first field modality override
fn case_12()->bool {
    let edits=words_from_hex(in "ac000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// context first field generic type
fn case_13()->bool {
    let edits=words_from_hex(in "ab000000000000000a00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// active span mode copy
fn case_14()->bool {
    let edits=words_from_hex(in "7e000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// active span schema wrong type
fn case_15()->bool {
    let edits=words_from_hex(in "c7000000000000000500000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// attribute struct not enum
fn case_16()->bool {
    let edits=words_from_hex(in "8c000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// attribute mode affine
fn case_17()->bool {
    let edits=words_from_hex(in "87000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// attribute generic
fn case_18()->bool {
    let edits=words_from_hex(in "89000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// attribute variant count wrong
fn case_19()->bool {
    let edits=words_from_hex(in "8b000000000000000300000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// NoAttr wrong spelling
fn case_20()->bool {
    let edits=words_from_hex(in "9a000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// NoAttr incorrectly carries payload
fn case_21()->bool {
    let edits=words_from_hex(in "9c000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// Count named variant
fn case_22()->bool {
    let edits=words_from_hex(in "a1000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// Count payload absent
fn case_23()->bool {
    let edits=words_from_hex(in "a0000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// Bytes wrong payload modality
fn case_24()->bool {
    let edits=words_from_hex(in "d0000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// Bytes wrong payload type
fn case_25()->bool {
    let edits=words_from_hex(in "cf000000000000000400000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// Bytes generic payload
fn case_26()->bool {
    let edits=words_from_hex(in "cf000000000000000a00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// effect missing declaration
fn case_27()->bool {
    let edits=words_from_hex(in "0b000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// effect labelled
fn case_28()->bool {
    let edits=words_from_hex(in "01000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// effect args present
fn case_29()->bool {
    let edits=words_from_hex(in "04000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// effect non-linear
fn case_30()->bool {
    let edits=words_from_hex(in "06000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// effect generic declaration
fn case_31()->bool {
    let edits=words_from_hex(in "08000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// effect missing operation
fn case_32()->bool {
    let edits=words_from_hex(in "0a000000000000000500000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// effect shifted operation start
fn case_33()->bool {
    let edits=words_from_hex(in "09000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// current_ctx wrong spelling
fn case_34()->bool {
    let edits=words_from_hex(in "d2000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,0,1,1,1,1,1))
}

// start_span generic signature
fn case_35()->bool {
    let edits=words_from_hex(in "e7000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,0,1,1,1,1))
}

// start_child effectful signature
fn case_36()->bool {
    let edits=words_from_hex(in "f4000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,0,1,1,1))
}

// emit_ok wrong arity
fn case_37()->bool {
    let edits=words_from_hex(in "f9000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,0,1,1))
}

// emit_err wrong result
fn case_38()->bool {
    let edits=words_from_hex(in "02010000000000000500000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,0,1))
}

// emit_attr wrong first mode
fn case_39()->bool {
    let edits=words_from_hex(in "2d010000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,0))
}

// emit_err wrong second parameter
fn case_40()->bool {
    let edits=words_from_hex(in "28010000000000000500000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,0,1))
}

// start_span wrong first mode
fn case_41()->bool {
    let edits=words_from_hex(in "0f010000000000000200000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,0,1,1,1,1))
}

// emit_ok wrong type argument arity
fn case_42()->bool {
    let edits=words_from_hex(in "1f010000000000000b00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,0,1,1))
}

// start_child wrong third parameter
fn case_43()->bool {
    let edits=words_from_hex(in "1c010000000000000400000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,0,1,1,1))
}

// emit_attr wrong second parameter
fn case_44()->bool {
    let edits=words_from_hex(in "31010000000000000600000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,0))
}

// canonical named unit result
fn case_45()->bool {
    let edits=words_from_hex(in "fa000000000000000900000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,1,1,1,1,1,1,1))
}

// signature tail not checked by trace_op
fn case_46()->bool {
    let edits=words_from_hex(in "e5000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,1,1,1,1,1,1,1))
}

// field temperature is outside predicate
fn case_47()->bool {
    let edits=words_from_hex(in "ad000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,1,1,1,1,1,1,1))
}

// explicit active cannot bypass wrong signature
fn case_48()->bool {
    let edits=words_from_hex(in "00000000000000000200000000000000d2000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,0,1,1,1,1,1))
}

// explicit active cannot bypass wrong effect declaration
fn case_49()->bool {
    let edits=words_from_hex(in "0000000000000000020000000000000006000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// unknown effect name
fn case_50()->bool {
    let edits=words_from_hex(in "02000000000000001c00000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,1,1,1,1,1))
}

// missing op signature index
fn case_51()->bool {
    let edits=words_from_hex(in "d5000000000000006300000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,0,1,1,1,1))
}

// unbound type index
fn case_52()->bool {
    let edits=words_from_hex(in "af000000000000006300000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// parameter out mode
fn case_53()->bool {
    let edits=words_from_hex(in "12010000000000000300000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,1,0,1,1,1,1))
}

// effect active record false but canonical operations
fn case_54()->bool {
    let edits=words_from_hex(in "0000000000000000010000000000000075000000000000000100000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// attribute unknown world index
fn case_55()->bool {
    let edits=words_from_hex(in "91000000000000006300000000000000");
    same_observation(observe_trace(in edits.as_slice()),(0,0,1,1,1,1,1,1))
}

// empty string cannot impersonate expected spelling
fn case_56()->bool {
    let edits=words_from_hex(in "d2000000000000000000000000000000");
    same_observation(observe_trace(in edits.as_slice()),(1,0,0,1,1,1,1,1))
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
    if !case_44(){return 144;}
    if !case_45(){return 145;}
    if !case_46(){return 146;}
    if !case_47(){return 147;}
    if !case_48(){return 148;}
    if !case_49(){return 149;}
    if !case_50(){return 150;}
    if !case_51(){return 151;}
    if !case_52(){return 152;}
    if !case_53(){return 153;}
    if !case_54(){return 154;}
    if !case_55(){return 155;}
    if !case_56(){return 156;}
    42
}
```

## Additional public source controls

### canonical Trace entry

```vesper
fn main() -> u64 eff [Trace] { let s = Trace::start_span(1, "trace"); Trace::emit_ok(sink s, 42); 42 }
```

### canonical Trace attribute entry

```vesper
fn main() -> u64 eff [Trace] { let p = Trace::current_ctx(); let s = Trace::start_child(p, 1, "child"); Trace::emit_attr(sink s, TelemetryAttr::Count(42)); 42 }
```

### unconsumed Trace span

```vesper
fn main() -> u64 eff [Trace] { let s = Trace::start_span(1, "trace"); 42 }
```

## Exact original production mutation replacements

### label_ignored (case 28)

Old:

```vesper
reference == 0 || effect.arg_count != 0 || effect.label != NONE32
```

New:

```vesper
reference == 0 || effect.arg_count != 0
```

### effect_arg_ignored (case 29)

Old:

```vesper
reference == 0 || effect.arg_count != 0 || effect.label != NONE32
```

New:

```vesper
reference == 0 || effect.label != NONE32
```

### inactive_overridden (case 2)

Old:

```vesper
Option::Some(active) => active,
```

New:

```vesper
Option::Some(active) => true,
```

### active_fact_ignored (case 1)

Old:

```vesper
Option::Some(active) => active,
```

New:

```vesper
Option::Some(active) => trace_records(in ctx),
```

### linear_ignored (case 30)

Old:

```vesper
!decl.linear || decl.gen_count != 0 || decl.op_count != 6
```

New:

```vesper
decl.gen_count != 0 || decl.op_count != 6
```

### decl_generic_ignored (case 31)

Old:

```vesper
!decl.linear || decl.gen_count != 0 || decl.op_count != 6
```

New:

```vesper
!decl.linear || decl.op_count != 6
```

### decl_count_ignored (case 32)

Old:

```vesper
!decl.linear || decl.gen_count != 0 || decl.op_count != 6
```

New:

```vesper
!decl.linear || decl.gen_count != 0
```

### context_mode_ignored (case 4)

Old:

```vesper
adt.is_enum || adt.mode != mode || adt.gn != 0 || adt.vn != 1
```

New:

```vesper
adt.is_enum || adt.gn != 0 || adt.vn != 1
```

### record_generic_ignored (case 5)

Old:

```vesper
adt.is_enum || adt.mode != mode || adt.gn != 0 || adt.vn != 1
```

New:

```vesper
adt.is_enum || adt.mode != mode || adt.vn != 1
```

### record_enum_ignored (case 6)

Old:

```vesper
adt.is_enum || adt.mode != mode || adt.gn != 0 || adt.vn != 1
```

New:

```vesper
adt.mode != mode || adt.gn != 0 || adt.vn != 1
```

### record_variants_ignored (case 7)

Old:

```vesper
adt.is_enum || adt.mode != mode || adt.gn != 0 || adt.vn != 1
```

New:

```vesper
adt.is_enum || adt.mode != mode || adt.gn != 0
```

### record_named_ignored (case 8)

Old:

```vesper
variant.named && variant.fc == 4
```

New:

```vesper
variant.fc == 4
```

### record_count_ignored (case 9)

Old:

```vesper
variant.named && variant.fc == 4
```

New:

```vesper
variant.named
```

### field_spelling_ignored (case 10)

Old:

```vesper
&& ctx.names.spells(field.name, in name.as_bytes())
```

New:

```vesper

```

### field_type_ignored (case 11)

Old:

```vesper
&& ctx.types.name(field.ty) == ty
```

New:

```vesper

```

### field_modality_ignored (case 12)

Old:

```vesper
field.modality == 0
        && ctx.names.spells(field.name
```

New:

```vesper
true
        && ctx.names.spells(field.name
```

### field_arity_ignored (case 13)

Old:

```vesper
&& ctx.types.name(field.ty) == ty
        && ctx.types.arity(field.ty) == 0
```

New:

```vesper
&& ctx.types.name(field.ty) == ty
```

### span_mode_wrong (case 0)

Old:

```vesper
trace_record(in ctx, span, TyMode::Linear)
```

New:

```vesper
trace_record(in ctx, span, TyMode::Copy)
```

### attr_enum_ignored (case 16)

Old:

```vesper
|| !attr.is_enum
```

New:

```vesper

```

### attr_mode_ignored (case 17)

Old:

```vesper
|| attr.mode != TyMode::Copy
```

New:

```vesper

```

### attr_generics_ignored (case 18)

Old:

```vesper
|| attr.gn != 0
```

New:

```vesper

```

### attr_count_ignored (case 19)

Old:

```vesper
|| attr.vn != 4
```

New:

```vesper

```

### variant_name_ignored (case 20)

Old:

```vesper
variant.named || !ctx.names.spells(variant.name, in name.as_bytes())
```

New:

```vesper
variant.named
```

### variant_named_ignored (case 22)

Old:

```vesper
variant.named || !ctx.names.spells(variant.name, in name.as_bytes())
```

New:

```vesper
!ctx.names.spells(variant.name, in name.as_bytes())
```

### payload_empty_ignored (case 21)

Old:

```vesper
return variant.fc == 0;
```

New:

```vesper
return true;
```

### payload_one_ignored (case 23)

Old:

```vesper
if variant.fc != 1 {
```

New:

```vesper
if false {
```

### payload_modality_ignored (case 24)

Old:

```vesper
field.modality == 0
        && ctx.types.name(field.ty) == ctx.known.u64_
```

New:

```vesper
true
        && ctx.types.name(field.ty) == ctx.known.u64_
```

### payload_type_ignored (case 25)

Old:

```vesper
&& ctx.types.name(field.ty) == ctx.known.u64_
```

New:

```vesper

```

### payload_arity_ignored (case 26)

Old:

```vesper
&& ctx.types.name(field.ty) == ctx.known.u64_
        && ctx.types.arity(field.ty) == 0
```

New:

```vesper
&& ctx.types.name(field.ty) == ctx.known.u64_
```

### op_name_ignored (case 34)

Old:

```vesper
if !ctx.names.spells(op.name, in name.as_bytes())
        || sig.gen_count != 0
```

New:

```vesper
if sig.gen_count != 0
```

### sig_generic_ignored (case 35)

Old:

```vesper
|| sig.gen_count != 0
```

New:

```vesper

```

### sig_effect_ignored (case 36)

Old:

```vesper
|| sig.eff_count != 0
```

New:

```vesper

```

### sig_count_ignored (case 37)

Old:

```vesper
|| sig.pn != count
```

New:

```vesper

```

### result_ignored (case 38)

Old:

```vesper
if ctx.types.name(result) != output && !(output == ctx.known.unit && result == ctx.types.unit)
```

New:

```vesper
if false
```

### mode_ignored (case 39)

Old:

```vesper
if param.pass != pass
            || ctx.types.name(param.ty) != expected
```

New:

```vesper
if ctx.types.name(param.ty) != expected
```

### param_type_ignored (case 40)

Old:

```vesper
|| ctx.types.name(param.ty) != expected
```

New:

```vesper

```

### param_arity_ignored (case 42)

Old:

```vesper
|| ctx.types.arity(param.ty) != 0
```

New:

```vesper

```

### consume_mode_wrong (case 0)

Old:

```vesper
TyPass::Sink
        } else
```

New:

```vesper
TyPass::In
        } else
```

### unit_special_case_ignored (case 0)

Old:

```vesper
&& !(output == ctx.known.unit && result == ctx.types.unit)
```

New:

```vesper

```

### second_param_wrong (case 0)

Old:

```vesper
} else if i == 1 {
            second
```

New:

```vesper
} else if i == 1 {
            first
```
