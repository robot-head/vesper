# Source-linked Wasm scalar import ABI fragments (Chapter 1 items 22 and 23)

## Actual source and scope

The pure fixture retains the unchanged `core_type`, `argument`
and `result_word` from
`packages/vesper-wasm-backend/src/wasm_imports.ves`, the actual Code
record, constructor, op append, constant instruction and SLEB encoder
from `enc.ves`, and required constants from `element_code.ves`.
The hex utility comes from `packages/vesper-disasm/src/text.ves`.
The pure fixture is normally extracted without a production adapter.
Its expected outputs distinguish the complete instruction byte prefix,
exact instruction count, and preserved address mode, not only the
returned type.

The separate declaration fixture additionally retains the unchanged
`record_wasm_import` and `has_host` from `plan.ves`,
`declare_wasm_imports` and ImportCall from `wasm_imports.ves`,
Builder, import, type interning, text packing and declaration functions
from `module.ves`, Facts.import_at and WasmImport from `ir.ves`,
WErr and its constructors from `err.ves`, and `inc` from check-data
`util.ves`. It retains only the read fields of Cx and Facts used by
the actual functions; the complete Builder and Code remain unchanged.
The declaration fixture supplies the actual resolved input rows/bytes
rather than proving type resolution, .vsys parsing or provenance.

## Scalar semantics

For normalized scalar words, the core value kinds are i64 for signed
and unsigned 64-bit integers, f32/f64 for their respective float bits,
and i32 for the remaining numeric/Boolean kinds. No result is
represented separately: result_word appends an i64.const zero
instruction rather than consuming a core value. The raw kind-zero
argument default is tested at the encoding boundary but is not an
admitted void parameter. Raw unknown kinds follow the i32 fallbacks;
testing them does not claim such WIT declarations are valid.

Integral 32-bit core arguments wrap the source word to its lower 32
bits. For a signed result the core i32 is sign-extended; for
unsigned/Boolean results it is zero-extended. Values of narrower
signed or unsigned types must already have the proper canonical width
normalization at the core boundary; these instructions are not a
range validator. The 64-bit path preserves the word (no conversion
instructions). Floats are bit reinterpretations, not numeric casts:
the f32 path first wraps to the low 32 bits and extends the result's
bits without sign extension; f64 passes all 64 bits. The source Code
count is one per appended instruction, not one per byte. Count
arithmetic is modular; its natural interpretation assumes no overflow.

`WasmImportProof.lean` gives 20 actual emitted source equations,
including all UInt8 kind classes and the arbitrary existing Code
state/byte prefix/position/count writeback. The source op state
equation is independent of the kind. The result cases use a named
finite fuel which covers these exact constant-size branches including
void's SLEB zero immediate. The general fallback theorems exclude each
special kind explicitly. `WasmImportDirectProof.lean` verifies 28
complete emitted state observations. A finite native sweep separately
checks every possible UInt8 kind using independently specified expected
packed rows. The direct fixtures also check nonempty prefixes,
arbitrary seeds and modulo count wrap, wide/narrow address mode and
repeated mixed conversion chains.

To exercise the actual instruction fragments independently, read the
argument/result bytes from the exact source observer with an empty byte
prefix and count zero. Construct a minimal core Wasm module exporting
a function `run : i64 -> i64`, with an imported identity function of
the indicated core parameter/result type. The wrapper uses
local.get 0; actual argument bytes; call 0; actual result bytes.
For the void result control use a no-argument/no-result import,
call 0 and actual result bytes (no argument conversion).
The identity function can itself be a separate minimal Wasm module
exporting local.get 0 (or no instructions for void); no real host
service is needed and float bits never cross a JavaScript float
representation. Independent expected word comparisons use the width
normalization and bit arithmetic described above, including zeros,
minimum/maximum signed patterns, upper bits, infinities and NaN
payloads. This is actual finite snippet execution, not an ISA proof,
a complete compiler-generated module proof, or proof of the real
host implementation/import binding.

## Import declaration semantics and native-only boundary

The actual recorder scans all matching operation rows, append-deduplicates
the code 64 + index, and raises the precise unsupported error when a
matching index is at least 192. Existing other host capability codes
are preserved. The declaration path visits codes in their supplied
order, skips codes below the base, creates the parameter types from
all but the last kind and the optional result from the last kind,
deduplicates identical core signatures via the actual Builder, packs
the module/field text and publishes the actual function index. All
imports must precede defined/declared functions. Treating these
arrays as valid imported contracts assumes a valid recorded code
and fact row, complete kinds sequence with result sentinel,
valid text slices/offset bounds/nonwrap, correctly resolved type
kinds, no overflow of represented indices, and valid Builder prefix.
The declaration routine itself does not validate arbitrary codes or
names: malformed finite tests include repeated manually supplied
codes, missing kinds defaulting to none, empty kinds, and missing
row fallback. No permission or validity guarantee is inferred from
these controls. A caught Fail observation checks its precise error
payload, not rollback of a partially updated table.

The full source fixture observes the actual code list, ImportRow
records, complete TypeDef/ValTy tables, packed text, ImportCall rows,
function count and next function index, or exact WErr payload.
The effectful declaration closure is a separate executable evidence
boundary, not claimed by the pure Lean module. A complete
`wasm_import_call` caller, argument view resolution, whole module
assembly, host authority and arbitrary ABI conformance remain open.

| Conversion case | Expected distinction |
| --- | --- |
| 0 | kind 0, wide=false, count 0 |
| 1 | kind 127, wide=false, count 0 |
| 2 | kind 126, wide=false, count 0 |
| 3 | kind 125, wide=false, count 0 |
| 4 | kind 124, wide=false, count 0 |
| 5 | kind 123, wide=false, count 0 |
| 6 | kind 122, wide=false, count 0 |
| 7 | kind 121, wide=false, count 0 |
| 8 | kind 120, wide=false, count 0 |
| 9 | kind 119, wide=false, count 0 |
| 10 | kind 118, wide=false, count 0 |
| 11 | kind 117, wide=false, count 0 |
| 12 | kind 1, wide=false, count 0 |
| 13 | kind 255, wide=false, count 0 |
| 14 | kind 118, wide=true, count 19 |
| 15 | kind 117, wide=true, count 21 |
| 16 | kind 119, wide=true, count 42 |
| 17 | kind 0, wide=true, count 7 |
| 18 | kind 122, wide=false, count 18446744073709551615 |
| 19 | kind 118, wide=false, count 18446744073709551615 |
| 20 | kind 117, wide=true, count 18446744073709551615 |
| 21 | kind 119, wide=false, count 18446744073709551615 |
| 22 | chain [0,127,126,125,124,123,122,121,120,119,118,117], wide=false, count 1 |
| 23 | chain [121,118,117,119,120,126], wide=true, count 12 |
| 24 | chain [], wide=true, count 18446744073709551615 |
| 25 | chain [0,0,118,118], wide=false, count 18446744073709551615 |
| 26 | chain [117,118,117,118], wide=true, count 5 |
| 27 | chain [1,255,120,119,0], wide=false, count 0 |

| Declaration case | Expected distinction |
| --- | --- |
| 0 | empty plan and caller |
| 1 | one scalar import, actual record |
| 2 | two same core signatures deduplicate type |
| 3 | same arity different results and params |
| 4 | ignore unrelated callee, preserve seeded host codes |
| 5 | callee selection preserves discovery order |
| 6 | explicit duplicate imported codes remain duplicates |
| 7 | codes below import base skipped |
| 8 | largest reachable import index |
| 9 | matching index 192 raises precise unsupported |
| 10 | unmatched beyond bound does not refuse |
| 11 | predeclared function refuses attempted import |
| 12 | predeclared function and no imports succeeds |
| 13 | void result absent versus zero kind parameter |
| 14 | empty kinds is same core empty signature |
| 15 | malformed non-recorded code selects blank fallback |
| 16 | missing last kind defaults WIT_NONE |
| 17 | all scalar core types ordered |
| 18 | same signature but different names and order |
| 19 | seeded matching code deduplicated by recorder |
| 20 | two signatures differ only order |
| 21 | different result count vs parameter count |
| 22 | empty module and field names |
| 23 | early matching code then overbound fatal |

## Replay

Save the pure fixture as `Pure.ves` and separate declaration fixture
as `Full.ves`. Both should check and return 42 in evaluator, JIT
and Linux native execution. Emit the pure fixture normally with
`vesper emit Pure.ves --emit lean -o WasmImportPureExtract.lean`
and compile that module using
`lean -o WasmImportPureExtract.olean WasmImportPureExtract.lean`.
Check WasmImportProof.lean and WasmImportDirectProof.lean with
the emitted module on LEAN_PATH. The audit should use only
propext, Classical.choice, Quot.sound (or no axioms). The
separate effectful full closure is not required to emit a supported
Lean module.

For each listed source mutant keep the exact fixture closure and
single named case, replacing only its old production expression by
the new one and making that case the executable main. The target
main returns 42 on unchanged source and 100 when the expected
observation fails. The changed exact tuple observer records all
state words before comparison. Pure mutant extraction should reject
the original expected equality and accept its changed observation;
the declaration mutants are direct executable evidence, not claimed
kernel pairs.

## Exact pure source fixture

```vesper
const OP_I64_EXTEND_I32_S: u8 = 172;
const OP_I64_EXTEND_I32_U: u8 = 173;
const OP_I32_REINTERPRET_F32: u8 = 188;
const OP_I64_REINTERPRET_F64: u8 = 189;
const OP_F32_REINTERPRET_I32: u8 = 190;
const OP_F64_REINTERPRET_I64: u8 = 191;
const WIT_NONE: u8 = 0;
const WIT_S8: u8 = 126;
const WIT_S16: u8 = 124;
const WIT_S32: u8 = 122;
const WIT_S64: u8 = 120;
const WIT_U64: u8 = 119;
const WIT_F32: u8 = 118;
const WIT_F64: u8 = 117;
pub const VT_I32: u8 = 127;
pub const VT_F32: u8 = 125;
pub const VT_F64: u8 = 124;
const SLEB_SINGLE_MIN: i64 = -64;
const SLEB_SINGLE_MAX: i64 = 64;
pub const VT_I64: u8 = 126;
pub const OP_I32_WRAP_I64: u8 = 167;
pub const OP_I64_CONST: u8 = 66;
pub const VIEW_LEN_SHIFT: i64 = 32;
pub const WIDE_VIEW_LEN_SHIFT: i64 = 34;
pub struct Code {
    bytes: ChunkSeq[u8],
    count: u64,
    address_bits: i64,
}
pub fn code_new() -> Code { code_for(false) }

pub fn code_for(wide: bool) -> Code {
    Code {
        bytes: ChunkSeq::new[u8](),
        count: 0,
        address_bits: if wide {
            WIDE_VIEW_LEN_SHIFT
        } else {
            VIEW_LEN_SHIFT
        },
    }
}

pub fn sleb(inout r#out: ChunkSeq[u8], value: i64) {
    if value >= SLEB_SINGLE_MIN && value < SLEB_SINGLE_MAX {
        r#out.push(wrapping_u8(wrapping_u64(value) & 127));
        return;
    }
    let mut rest = value;
    loop {
        let byte = wrapping_u8(wrapping_u64(rest) & 127);
        rest = rest >> 7;
        let sign = (byte & 64) != 0;
        if (rest == 0 && !sign) || (rest == -1 && sign) {
            r#out.push(byte);
            break;
        }
        r#out.push(byte | 128);
    }
}
impl Code {
pub fn op(inout self.{bytes, count}, op: u8) {
        self.bytes.push(op);
        self.count = self.count +% 1;
    }

pub fn i64_const(inout self.{bytes, count}, value: i64) {
        self.bytes.push(OP_I64_CONST);
        sleb(inout self.bytes, value);
        self.count = self.count +% 1;
    }
}
fn core_type(kind: u8) -> u8 {
    if kind == WIT_S64 || kind == WIT_U64 {
        VT_I64
    } else if kind == WIT_F64 {
        VT_F64
    } else if kind == WIT_F32 {
        VT_F32
    } else {
        VT_I32
    }
}

fn argument(inout code.{bytes, count}: Code, kind: u8) {
    if kind == WIT_S64 || kind == WIT_U64 {
        return;
    }
    if kind == WIT_F64 {
        code.op(OP_F64_REINTERPRET_I64);
        return;
    }
    code.op(OP_I32_WRAP_I64);
    if kind == WIT_F32 {
        code.op(OP_F32_REINTERPRET_I32);
    }
}

fn result_word(inout code.{bytes, count}: Code, kind: u8) {
    if kind == WIT_NONE {
        code.i64_const(0);
    } else if kind == WIT_S32 || kind == WIT_S16 || kind == WIT_S8 {
        code.op(OP_I64_EXTEND_I32_S);
    } else if kind == WIT_F64 {
        code.op(OP_I64_REINTERPRET_F64);
    } else if kind == WIT_F32 {
        code.op(OP_I32_REINTERPRET_F32);
        code.op(OP_I64_EXTEND_I32_U);
    } else if kind != WIT_S64 && kind != WIT_U64 {
        code.op(OP_I64_EXTEND_I32_U);
    }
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

fn observe_conversion(kind:u8,wide:bool,seed:u64,in prefix:Slice[u8])->ChunkSeq[u64] {
    let mut arg=code_for(wide);
    arg.bytes.extend(in prefix);
    arg.count=seed;
    argument(inout arg,kind);
    let mut res=code_for(wide);
    res.bytes.extend(in prefix);
    res.count=seed;
    result_word(inout res,kind);
    let mut obs=ChunkSeq::new[u64]();
    obs.push(widen_u64(core_type(kind)));
    obs.push(wrapping_u64(arg.address_bits));
    obs.push(arg.count); obs.push(arg.bytes.len());
    for i in 0..arg.bytes.len() {obs.push(widen_u64(arg.bytes.try_get(i).unwrap_or(0)));}
    obs.push(res.count); obs.push(res.bytes.len());
    for i in 0..res.bytes.len() {obs.push(widen_u64(res.bytes.try_get(i).unwrap_or(0)));}
    obs
}
fn observe_chain(wide:bool,seed:u64,in prefix:Slice[u8],in kinds:Slice[u8])->ChunkSeq[u64] {
    let mut code=code_for(wide);
    code.bytes.extend(in prefix);
    code.count=seed;
    for i in 0..kinds.len() {
        let kind=kinds.try_get(i).unwrap_or(0);
        argument(inout code,kind);
        result_word(inout code,kind);
    }
    let mut obs=ChunkSeq::new[u64]();
    obs.push(wrapping_u64(code.address_bits));obs.push(code.count);obs.push(code.bytes.len());
    for i in 0..code.bytes.len(){obs.push(widen_u64(code.bytes.try_get(i).unwrap_or(0)));}
    obs
}
fn same_words(in actual:ChunkSeq[u64],in expected:ChunkSeq[u64])->bool {
    if actual.len()!=expected.len(){return false;}
    for i in 0..actual.len(){
        if actual.try_get(i).unwrap_or(0)!=expected.try_get(i).unwrap_or(0){return false;}
    }
    true
}

// conversion 0
fn case_0()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(0,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a7000000000000000100000000000000020000000000000042000000000000000000000000000000");
    same_words(in actual,in expected)
}

// conversion 1
fn case_1()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(127,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 2
fn case_2()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(126,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ac00000000000000");
    same_words(in actual,in expected)
}

// conversion 3
fn case_3()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(125,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 4
fn case_4()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(124,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ac00000000000000");
    same_words(in actual,in expected)
}

// conversion 5
fn case_5()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(123,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 6
fn case_6()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(122,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ac00000000000000");
    same_words(in actual,in expected)
}

// conversion 7
fn case_7()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(121,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 8
fn case_8()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(120,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7e0000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// conversion 9
fn case_9()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(119,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7e0000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// conversion 10
fn case_10()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(118,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7d00000000000000200000000000000002000000000000000200000000000000a700000000000000be0000000000000002000000000000000200000000000000bc00000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 11
fn case_11()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(117,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7c00000000000000200000000000000001000000000000000100000000000000bf0000000000000001000000000000000100000000000000bd00000000000000");
    same_words(in actual,in expected)
}

// conversion 12
fn case_12()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(1,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 13
fn case_13()->bool {
    let prefix=bytes_from_hex(in "");
    let actual=observe_conversion(255,false,0,in prefix.as_slice());
    let expected=words_from_hex(in "7f00000000000000200000000000000001000000000000000100000000000000a70000000000000001000000000000000100000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 14
fn case_14()->bool {
    let prefix=bytes_from_hex(in "0102ff");
    let actual=observe_conversion(118,true,19,in prefix.as_slice());
    let expected=words_from_hex(in "7d0000000000000022000000000000001500000000000000050000000000000001000000000000000200000000000000ff00000000000000a700000000000000be000000000000001500000000000000050000000000000001000000000000000200000000000000ff00000000000000bc00000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 15
fn case_15()->bool {
    let prefix=bytes_from_hex(in "4200");
    let actual=observe_conversion(117,true,21,in prefix.as_slice());
    let expected=words_from_hex(in "7c0000000000000022000000000000001600000000000000030000000000000042000000000000000000000000000000bf000000000000001600000000000000030000000000000042000000000000000000000000000000bd00000000000000");
    same_words(in actual,in expected)
}

// conversion 16
fn case_16()->bool {
    let prefix=bytes_from_hex(in "05");
    let actual=observe_conversion(119,true,42,in prefix.as_slice());
    let expected=words_from_hex(in "7e0000000000000022000000000000002a00000000000000010000000000000005000000000000002a0000000000000001000000000000000500000000000000");
    same_words(in actual,in expected)
}

// conversion 17
fn case_17()->bool {
    let prefix=bytes_from_hex(in "11ff");
    let actual=observe_conversion(0,true,7,in prefix.as_slice());
    let expected=words_from_hex(in "7f000000000000002200000000000000080000000000000003000000000000001100000000000000ff00000000000000a700000000000000080000000000000004000000000000001100000000000000ff0000000000000042000000000000000000000000000000");
    same_words(in actual,in expected)
}

// conversion 18
fn case_18()->bool {
    let prefix=bytes_from_hex(in "08");
    let actual=observe_conversion(122,false,18446744073709551615,in prefix.as_slice());
    let expected=words_from_hex(in "7f000000000000002000000000000000000000000000000002000000000000000800000000000000a700000000000000000000000000000002000000000000000800000000000000ac00000000000000");
    same_words(in actual,in expected)
}

// conversion 19
fn case_19()->bool {
    let prefix=bytes_from_hex(in "1100");
    let actual=observe_conversion(118,false,18446744073709551615,in prefix.as_slice());
    let expected=words_from_hex(in "7d0000000000000020000000000000000100000000000000040000000000000011000000000000000000000000000000a700000000000000be000000000000000100000000000000040000000000000011000000000000000000000000000000bc00000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 20
fn case_20()->bool {
    let prefix=bytes_from_hex(in "7f");
    let actual=observe_conversion(117,true,18446744073709551615,in prefix.as_slice());
    let expected=words_from_hex(in "7c000000000000002200000000000000000000000000000002000000000000007f00000000000000bf00000000000000000000000000000002000000000000007f00000000000000bd00000000000000");
    same_words(in actual,in expected)
}

// conversion 21
fn case_21()->bool {
    let prefix=bytes_from_hex(in "0c");
    let actual=observe_conversion(119,false,18446744073709551615,in prefix.as_slice());
    let expected=words_from_hex(in "7e000000000000002000000000000000ffffffffffffffff01000000000000000c00000000000000ffffffffffffffff01000000000000000c00000000000000");
    same_words(in actual,in expected)
}

// conversion 22
fn case_22()->bool {
    let prefix=bytes_from_hex(in "4100");
    let kinds=bytes_from_hex(in "007f7e7d7c7b7a7978777675");
    let actual=observe_chain(false,1,in prefix.as_slice(),in kinds.as_slice());
    let expected=words_from_hex(in "20000000000000001700000000000000190000000000000041000000000000000000000000000000a70000000000000042000000000000000000000000000000a700000000000000ad00000000000000a700000000000000ac00000000000000a700000000000000ad00000000000000a700000000000000ac00000000000000a700000000000000ad00000000000000a700000000000000ac00000000000000a700000000000000ad00000000000000a700000000000000be00000000000000bc00000000000000ad00000000000000bf00000000000000bd00000000000000");
    same_words(in actual,in expected)
}

// conversion 23
fn case_23()->bool {
    let prefix=bytes_from_hex(in "00ff");
    let kinds=bytes_from_hex(in "79767577787e");
    let actual=observe_chain(true,12,in prefix.as_slice(),in kinds.as_slice());
    let expected=words_from_hex(in "220000000000000016000000000000000c000000000000000000000000000000ff00000000000000a700000000000000ad00000000000000a700000000000000be00000000000000bc00000000000000ad00000000000000bf00000000000000bd00000000000000a700000000000000ac00000000000000");
    same_words(in actual,in expected)
}

// conversion 24
fn case_24()->bool {
    let prefix=bytes_from_hex(in "2200");
    let kinds=bytes_from_hex(in "");
    let actual=observe_chain(true,18446744073709551615,in prefix.as_slice(),in kinds.as_slice());
    let expected=words_from_hex(in "2200000000000000ffffffffffffffff020000000000000022000000000000000000000000000000");
    same_words(in actual,in expected)
}

// conversion 25
fn case_25()->bool {
    let prefix=bytes_from_hex(in "01");
    let kinds=bytes_from_hex(in "00007676");
    let actual=observe_chain(false,18446744073709551615,in prefix.as_slice(),in kinds.as_slice());
    let expected=words_from_hex(in "20000000000000000b000000000000000f000000000000000100000000000000a70000000000000042000000000000000000000000000000a70000000000000042000000000000000000000000000000a700000000000000be00000000000000bc00000000000000ad00000000000000a700000000000000be00000000000000bc00000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 26
fn case_26()->bool {
    let prefix=bytes_from_hex(in "63");
    let kinds=bytes_from_hex(in "75767576");
    let actual=observe_chain(true,5,in prefix.as_slice(),in kinds.as_slice());
    let expected=words_from_hex(in "220000000000000011000000000000000d000000000000006300000000000000bf00000000000000bd00000000000000a700000000000000be00000000000000bc00000000000000ad00000000000000bf00000000000000bd00000000000000a700000000000000be00000000000000bc00000000000000ad00000000000000");
    same_words(in actual,in expected)
}

// conversion 27
fn case_27()->bool {
    let prefix=bytes_from_hex(in "");
    let kinds=bytes_from_hex(in "01ff787700");
    let actual=observe_chain(false,0,in prefix.as_slice(),in kinds.as_slice());
    let expected=words_from_hex(in "200000000000000006000000000000000700000000000000a700000000000000ad00000000000000a700000000000000ad00000000000000a70000000000000042000000000000000000000000000000");
    same_words(in actual,in expected)
}
fn case_all_kinds()->bool {
    let expected=bytes_from_hex(in "097f200101a701024200087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087c200101bf0101bd0a7d200202a7be0202bcad067e2000000000067e2000000000087f200101a70101ad087f200101a70101ac087f200101a70101ad087f200101a70101ac087f200101a70101ad087f200101a70101ac087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad087f200101a70101ad");
    let empty=ChunkSeq::new[u8]();
    let mut at:u64=0;
    for i in 0..256 {
        let actual=observe_conversion(wrapping_u8(i),false,0,in empty.as_slice());
        let count=widen_u64(expected.try_get(at).unwrap_or(0));
        at=at+%1;
        if actual.len()!=count {return false;}
        for j in 0..count {
            if actual.try_get(j).unwrap_or(0)!=widen_u64(expected.try_get(at).unwrap_or(0)){return false;}
            at=at+%1;
        }
    }
    at==expected.len()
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
    if !case_all_kinds(){return 200;}
    42
}
```

## Exact declaration source fixture

```vesper
const OP_I64_EXTEND_I32_S: u8 = 172;
const OP_I64_EXTEND_I32_U: u8 = 173;
const OP_I32_REINTERPRET_F32: u8 = 188;
const OP_I64_REINTERPRET_F64: u8 = 189;
const OP_F32_REINTERPRET_I32: u8 = 190;
const OP_F64_REINTERPRET_I64: u8 = 191;
const WIT_NONE: u8 = 0;
const WIT_S8: u8 = 126;
const WIT_S16: u8 = 124;
const WIT_S32: u8 = 122;
const WIT_S64: u8 = 120;
const WIT_U64: u8 = 119;
const WIT_F32: u8 = 118;
const WIT_F64: u8 = 117;
pub const VT_I32: u8 = 127;
pub const VT_F32: u8 = 125;
pub const VT_F64: u8 = 124;
const SLEB_SINGLE_MIN: i64 = -64;
const SLEB_SINGLE_MAX: i64 = 64;
pub const VT_I64: u8 = 126;
pub const OP_I32_WRAP_I64: u8 = 167;
pub const OP_I64_CONST: u8 = 66;
pub const VIEW_LEN_SHIFT: i64 = 32;
pub const WIDE_VIEW_LEN_SHIFT: i64 = 34;
pub struct Code {
    bytes: ChunkSeq[u8],
    count: u64,
    address_bits: i64,
}
pub fn code_new() -> Code { code_for(false) }

pub fn code_for(wide: bool) -> Code {
    Code {
        bytes: ChunkSeq::new[u8](),
        count: 0,
        address_bits: if wide {
            WIDE_VIEW_LEN_SHIFT
        } else {
            VIEW_LEN_SHIFT
        },
    }
}

pub fn sleb(inout r#out: ChunkSeq[u8], value: i64) {
    if value >= SLEB_SINGLE_MIN && value < SLEB_SINGLE_MAX {
        r#out.push(wrapping_u8(wrapping_u64(value) & 127));
        return;
    }
    let mut rest = value;
    loop {
        let byte = wrapping_u8(wrapping_u64(rest) & 127);
        rest = rest >> 7;
        let sign = (byte & 64) != 0;
        if (rest == 0 && !sign) || (rest == -1 && sign) {
            r#out.push(byte);
            break;
        }
        r#out.push(byte | 128);
    }
}
impl Code {
pub fn op(inout self.{bytes, count}, op: u8) {
        self.bytes.push(op);
        self.count = self.count +% 1;
    }

pub fn i64_const(inout self.{bytes, count}, value: i64) {
        self.bytes.push(OP_I64_CONST);
        sleb(inout self.bytes, value);
        self.count = self.count +% 1;
    }
}
fn core_type(kind: u8) -> u8 {
    if kind == WIT_S64 || kind == WIT_U64 {
        VT_I64
    } else if kind == WIT_F64 {
        VT_F64
    } else if kind == WIT_F32 {
        VT_F32
    } else {
        VT_I32
    }
}

fn argument(inout code.{bytes, count}: Code, kind: u8) {
    if kind == WIT_S64 || kind == WIT_U64 {
        return;
    }
    if kind == WIT_F64 {
        code.op(OP_F64_REINTERPRET_I64);
        return;
    }
    code.op(OP_I32_WRAP_I64);
    if kind == WIT_F32 {
        code.op(OP_F32_REINTERPRET_I32);
    }
}

fn result_word(inout code.{bytes, count}: Code, kind: u8) {
    if kind == WIT_NONE {
        code.i64_const(0);
    } else if kind == WIT_S32 || kind == WIT_S16 || kind == WIT_S8 {
        code.op(OP_I64_EXTEND_I32_S);
    } else if kind == WIT_F64 {
        code.op(OP_I64_REINTERPRET_F64);
    } else if kind == WIT_F32 {
        code.op(OP_I32_REINTERPRET_F32);
        code.op(OP_I64_EXTEND_I32_U);
    } else if kind != WIT_S64 && kind != WIT_U64 {
        code.op(OP_I64_EXTEND_I32_U);
    }
}

pub const DATA_START: u64 = 16;
const TD_FUNC: u8 = 0;
const NONE32: u32 = 4294967295;
pub const HOST_WASM_IMPORT_BASE: u8 = 64;
pub const MAX_WASM_IMPORTS: u64 = 192;
pub const K_INVALID: u8 = 3;
pub const K_UNSUPPORTED: u8 = 0;
pub const U_WASM_IMPORT: u8 = 16;
pub copy struct ValTy {
    kind: u8,
    index: u32,
}
pub fn vt(kind: u8) -> ValTy {
    ValTy { kind, index: 0 }
}
pub copy struct TypeDef {
    kind: u8,
    p0: u64,
    pn: u64,
    result_count: u64,
    func: u32,
}

pub copy struct ImportRow {
    // module and name: text[m0..m0+mn], text[n0..n0+nn]
    module_start: u64,
    module_len: u64,
    name_start: u64,
    name_len: u64,
    ty: u32,
}

pub copy struct FuncRow {
    ty: u32,
    // body bytes: bodies[b0..b0+bn]; `defined` once given
    body_start: u64,
    body_len: u64,
    defined: bool,
}

pub copy struct ExportRow {
    name_start: u64,
    name_len: u64,
    kind: u8,
    index: u32,
}

copy struct Global {
    ty: u8,
    init: i64,
}

pub struct Builder {
    imports: ChunkSeq[ImportRow],
    data: ChunkSeq[u8],
    // `gap` bytes of zeros after the first `gap_at` data bytes that no data
    // segment writes (`reserve_gap`; 0 for none).
    gap_at: u64,
    gap: u64,
    heap_global: u32,
    // Where static data starts: `DATA_START`, or `THREADED_DATA_START` in a
    // threaded module, whose first page is the control page (threads.ves).
    data_start: u64,
    // Worker threads of a threaded module (0: single-threaded).
    workers: u64,
    types: ChunkSeq[TypeDef],
    vals: ChunkSeq[ValTy],
    funcs: ChunkSeq[FuncRow],
    bodies: ChunkSeq[u8],
    globals: ChunkSeq[Global],
    table: ChunkSeq[u32],
    continuation_type: u32,
    declared: ChunkSeq[u32],
    tags: ChunkSeq[u32],
    exports: ChunkSeq[ExportRow],
    text: ChunkSeq[u8],
}
pub fn builder_new() -> Builder {
    Builder {
        imports: ChunkSeq::new[ImportRow](),
        data: ChunkSeq::new[u8](),
        gap_at: 0,
        gap: 0,
        heap_global: NONE32,
        data_start: DATA_START,
        workers: 0,
        types: ChunkSeq::new[TypeDef](),
        vals: ChunkSeq::new[ValTy](),
        funcs: ChunkSeq::new[FuncRow](),
        bodies: ChunkSeq::new[u8](),
        globals: ChunkSeq::new[Global](),
        table: ChunkSeq::new[u32](),
        continuation_type: NONE32,
        declared: ChunkSeq::new[u32](),
        tags: ChunkSeq::new[u32](),
        exports: ChunkSeq::new[ExportRow](),
        text: ChunkSeq::new[u8](),
    }
}

fn val_at(in vals: Slice[ValTy], i: u64) -> ValTy {
    match vals.try_get(i) {
        Option::Some(val) => val,
        Option::None => vt(0),
    }
}

fn same_val(lhs: ValTy, rhs: ValTy) -> bool {
    lhs.kind == rhs.kind && lhs.index == rhs.index
}
impl Builder {
fn type_def(in self, i: u64) -> TypeDef {
        match self.types.try_get(i) {
            Option::Some(def) => def,
            Option::None => TypeDef { kind: TD_FUNC, p0: 0, pn: 0, result_count: 0, func: 0 },
        }
    }

pub fn func_type(inout self, in params: ChunkSeq[ValTy], in results: ChunkSeq[ValTy]) -> u32 {
        for i in 0..self.types.len() {
            let def = self.type_def(i);
            if def.kind == TD_FUNC && def.pn == params.len() && def.result_count == results.len() {
                let mut same = true;
                for j in 0..def.pn {
                    if !same_val(
                        val_at(in self.vals.as_slice(), def.p0 +% j),
                        val_at(in params.as_slice(), j),
                    ) {
                        same = false;
                        break;
                    }
                }
                if same {
                    for j in 0..def.result_count {
                        let val_index = (def.p0 +% def.pn) +% j;
                        if !same_val(
                            val_at(in self.vals.as_slice(), val_index),
                            val_at(in results.as_slice(), j),
                        ) {
                            same = false;
                            break;
                        }
                    }
                }
                if same {
                    return wrapping_u32(i);
                }
            }
        }
        let first_val = self.vals.len();
        for j in 0..params.len() {
            self.vals.push(val_at(in params.as_slice(), j));
        }
        for j in 0..results.len() {
            self.vals.push(val_at(in results.as_slice(), j));
        }
        let i = self.types.len();
        self.types.push(TypeDef {
            kind: TD_FUNC,
            p0: first_val,
            pn: params.len(),
            result_count: results.len(),
            func: 0,
        });
        wrapping_u32(i)
    }

fn put_text(inout self.{text}, in bytes: Slice[u8]) -> u64 {
        let start = self.text.len();
        self.text.extend(in bytes);
        start
    }

pub fn import(
        inout self,
        in module: Slice[u8],
        in name: Slice[u8],
        in params: ChunkSeq[ValTy],
        in results: ChunkSeq[ValTy],
    ) -> u32 eff [Fail[WErr]] {
        if !self.funcs.is_empty() {
            Fail::raise(werr(K_INVALID, 0, 1));
        }
        let ty = self.func_type(in params, in results);
        let module_at = self.put_text(in module);
        let name_at = self.put_text(in name);
        self.imports.push(ImportRow {
            module_start: module_at,
            module_len: module.len(),
            name_start: name_at,
            name_len: name.len(),
            ty,
        });
        wrapping_u32(self.imports.len() -% 1)
    }

pub fn declare_typed(inout self.{funcs, imports}, ty: u32) -> u32 {
        self.funcs.push(FuncRow { ty, body_start: 0, body_len: 0, defined: false });
        wrapping_u32((self.imports.len() +% self.funcs.len()) -% 1)
    }
}
pub copy struct WasmImport {
    operation: u32,
    effect_sym: u32,
    interface_start: u64,
    interface_len: u64,
    field_start: u64,
    field_len: u64,
    signature_start: u64,
    signature_len: u64,
    kinds_start: u64,
    kinds_len: u64,
}
pub struct Facts { imports: ChunkSeq[WasmImport], import_text: ChunkSeq[u8] }
impl Facts {
pub fn import_at(in self, index: u64) -> WasmImport {
        let blank = WasmImport {
            operation: 0,
            effect_sym: 0,
            interface_start: 0,
            interface_len: 0,
            field_start: 0,
            field_len: 0,
            signature_start: 0,
            signature_len: 0,
            kinds_start: 0,
            kinds_len: 0,
        };
        self.imports.try_get(index).unwrap_or(blank)
    }
}
pub struct Cx { facts: Facts }
pub copy struct WErr {
    kind: u8,
    construct: u8,
    // A small number naming the site, for debugging a port difference.
    site: u64,
    fn_sym: u32,
    detail_sym: u32,
    // The scalar kind (`SC_*` of src/lower.ves) a refusal names, for the
    // sites whose Rust text spells one (`E_UNARY_OPERATOR`).
    scalar: u8,
}
pub fn werr(kind: u8, construct: u8, site: u64) -> WErr {
    WErr { kind, construct, site, fn_sym: 0, detail_sym: 0, scalar: 0 }
}

pub fn werr_syms(kind: u8, construct: u8, site: u64, fn_sym: u32, detail_sym: u32) -> WErr {
    WErr { kind, construct, site, fn_sym, detail_sym, scalar: 0 }
}
pub fn inc(value: u64) -> u64 {
    value +% 1
}
fn has_host(in capabilities: Slice[u8], host: u8) -> bool {
    for i in 0..capabilities.len() {
        match capabilities.try_get(i) {
            Option::Some(code) => {
                if code == host {
                    return true;
                }
            },
            Option::None => {},
        }
    }
    false
}

fn record_wasm_import(in ctx: Cx, callee: u32, inout r#out: ChunkSeq[u8]) eff [Fail[WErr]] {
    for index in 0..ctx.facts.imports.len() {
        if ctx.facts.import_at(index).operation == callee {
            if index >= MAX_WASM_IMPORTS {
                Fail::raise(werr_syms(K_UNSUPPORTED, U_WASM_IMPORT, 4, 0, callee));
            }
            let code = HOST_WASM_IMPORT_BASE +% wrapping_u8(index);
            if !has_host(in r#out.as_slice(), code) {
                r#out.push(code);
            }
        }
    }
}
pub copy struct ImportCall {
    index: u64,
    function: u32,
}
pub fn declare_wasm_imports(
    inout builder: Builder,
    in facts: Facts,
    in codes: ChunkSeq[u8],
    inout calls: ChunkSeq[ImportCall],
) eff [Fail[WErr]] {
    for i in 0..codes.len() {
        let code = codes.try_get(i).unwrap_or(0);
        if code < HOST_WASM_IMPORT_BASE {
            continue;
        }
        let index = widen_u64(code -% HOST_WASM_IMPORT_BASE);
        let import = facts.import_at(index);
        let mut params = ChunkSeq::new[ValTy]();
        let mut results = ChunkSeq::new[ValTy]();
        // The kinds are each parameter's, then the result's.
        for k in 0..import.kinds_len {
            let kind = facts.import_text.try_get(import.kinds_start +% k).unwrap_or(WIT_NONE);
            if inc(k) < import.kinds_len {
                params.push(vt(core_type(kind)));
            } else if kind != WIT_NONE {
                results.push(vt(core_type(kind)));
            }
        }
        let interface_end = import.interface_start +% import.interface_len;
        let field_end = import.field_start +% import.field_len;
        let function = builder.import(
            in facts.import_text.as_slice()[import.interface_start..interface_end],
            in facts.import_text.as_slice()[import.field_start..field_end],
            in params,
            in results,
        );
        calls.push(ImportCall { index, function });
    }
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


fn raw_at(in raw:Slice[u64],i:u64)->u64 {raw.try_get(i).unwrap_or(0)}
fn blank_import()->WasmImport {
    WasmImport {operation:0,effect_sym:0,interface_start:0,interface_len:0,field_start:0,field_len:0,signature_start:0,signature_len:0,kinds_start:0,kinds_len:0}
}
fn fixture_facts(count:u64,in rows:Slice[u64],in text:Slice[u8])->Facts {
    let mut imports=ChunkSeq::new[WasmImport]();
    for i in 0..count {imports.push(blank_import());}
    for j in 0..rows.len()/9 {
        let at:u64=j*%9;
        let index=raw_at(in rows,at);
        let row=WasmImport {operation:wrapping_u32(raw_at(in rows,at+%1)),effect_sym:wrapping_u32(raw_at(in rows,at+%2)),
            interface_start:raw_at(in rows,at+%3),interface_len:raw_at(in rows,at+%4),
            field_start:raw_at(in rows,at+%5),field_len:raw_at(in rows,at+%6),
            signature_start:0,signature_len:0,kinds_start:raw_at(in rows,at+%7),kinds_len:raw_at(in rows,at+%8)};
        let ok=imports.try_set(index,row);
    }
    let mut import_text=ChunkSeq::new[u8]();
    import_text.extend(in text);
    Facts {imports,import_text}
}

fn observe_imports(count:u64,in rows:Slice[u64],in text:Slice[u8],in initial_codes:Slice[u8],
                   in callees:Slice[u64],predeclare:bool)->ChunkSeq[u64] {
    handle Fail[WErr] in {
        let ctx=Cx {facts:fixture_facts(count,in rows,in text)};
        let mut codes=ChunkSeq::new[u8]();
        codes.extend(in initial_codes);
        for i in 0..callees.len() {
            record_wasm_import(in ctx,wrapping_u32(raw_at(in callees,i)),inout codes);
        }
        let mut builder=builder_new();
        if predeclare {
            let id=builder.declare_typed(0);
        }
        let mut calls=ChunkSeq::new[ImportCall]();
        declare_wasm_imports(inout builder,in ctx.facts,in codes,inout calls);
        let mut obs=ChunkSeq::new[u64]();
        obs.push(0);
        obs.push(codes.len());
        for i in 0..codes.len(){obs.push(widen_u64(codes.try_get(i).unwrap_or(0)));}
        obs.push(builder.imports.len());
        for i in 0..builder.imports.len(){
            if let Option::Some(row)=builder.imports.try_get(i) {
                obs.push(row.module_start);obs.push(row.module_len);obs.push(row.name_start);obs.push(row.name_len);obs.push(widen_u64(row.ty));
            }
        }
        obs.push(builder.types.len());
        for i in 0..builder.types.len(){
            if let Option::Some(row)=builder.types.try_get(i) {
                obs.push(widen_u64(row.kind));obs.push(row.p0);obs.push(row.pn);obs.push(row.result_count);obs.push(widen_u64(row.func));
            }
        }
        obs.push(builder.vals.len());
        for i in 0..builder.vals.len(){
            if let Option::Some(row)=builder.vals.try_get(i) {obs.push(widen_u64(row.kind));obs.push(widen_u64(row.index));}
        }
        obs.push(builder.text.len());
        for i in 0..builder.text.len(){obs.push(widen_u64(builder.text.try_get(i).unwrap_or(0)));}
        obs.push(calls.len());
        for i in 0..calls.len(){
            if let Option::Some(row)=calls.try_get(i) {obs.push(row.index);obs.push(widen_u64(row.function));}
        }
        obs.push(builder.funcs.len());
        let next=builder.declare_typed(0);
        obs.push(widen_u64(next));
        obs
    } with {
        return value => value,
        raise(e,resume) => {
            let mut obs=ChunkSeq::new[u64]();
            obs.push(1);obs.push(widen_u64(e.kind));obs.push(widen_u64(e.construct));obs.push(e.site);
            obs.push(widen_u64(e.fn_sym));obs.push(widen_u64(e.detail_sym));obs.push(widen_u64(e.scalar));
            obs
        },
    }
}

fn same_words(in actual:ChunkSeq[u64],in expected:ChunkSeq[u64])->bool {
    if actual.len()!=expected.len(){return false;}
    for i in 0..actual.len(){
        if actual.try_get(i).unwrap_or(0)!=expected.try_get(i).unwrap_or(0){return false;}
    }
    true
}
// declaration 0: empty plan and caller
fn case_0()->bool {
    let rows=words_from_hex(in "");
    let text=bytes_from_hex(in "");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "");
    let actual=observe_imports(0,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// declaration 1: one scalar import, actual record
fn case_1()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000200000000000000");
    let text=bytes_from_hex(in "61627a79");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000100000000000000400000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000002000000000000007f0000000000000000000000000000007f00000000000000000000000000000002000000000000006100000000000000620000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 2: two same core signatures deduplicate type
fn case_2()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000004000000000000000400000000000000030000000000000007000000000000000200000000000000010000000000000007000000000000000100000000000000090000000000000004000000000000000d00000000000000030000000000000010000000000000000200000000000000");
    let text=bytes_from_hex(in "6d6174686f6e657e776d61746874776f7978");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "07000000000000000700000000000000");
    let actual=observe_imports(2,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000020000000000000040000000000000004100000000000000020000000000000000000000000000000400000000000000040000000000000003000000000000000000000000000000070000000000000004000000000000000b000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000002000000000000007f0000000000000000000000000000007e0000000000000000000000000000000e000000000000006d000000000000006100000000000000740000000000000068000000000000006f000000000000006e0000000000000065000000000000006d00000000000000610000000000000074000000000000006800000000000000740000000000000077000000000000006f000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// declaration 3: same arity different results and params
fn case_3()->bool {
    let rows=words_from_hex(in "00000000000000000700000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000001000000000000000700000000000000010000000000000004000000000000000100000000000000050000000000000001000000000000000600000000000000020000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a000000000000000200000000000000");
    let text=bytes_from_hex(in "616276757879757670717600");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(3,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "000000000000000003000000000000004000000000000000410000000000000042000000000000000300000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000200000000000000010000000000000003000000000000000100000000000000010000000000000004000000000000000100000000000000050000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000002000000000000000100000000000000010000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000000000000000000005000000000000007d0000000000000000000000000000007c0000000000000000000000000000007c0000000000000000000000000000007d0000000000000000000000000000007d0000000000000000000000000000000600000000000000610000000000000062000000000000007800000000000000790000000000000070000000000000007100000000000000030000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000020000000000000000000000000000000300000000000000");
    same_words(in actual,in expected)
}

// declaration 4: ignore unrelated callee, preserve seeded host codes
fn case_4()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000008000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000200000000000000");
    let text=bytes_from_hex(in "61620061627700");
    let codes=bytes_from_hex(in "01023f");
    let callees=words_from_hex(in "09000000000000000700000000000000");
    let actual=observe_imports(2,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000400000000000000010000000000000002000000000000003f000000000000004000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000006100000000000000620000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 5: callee selection preserves discovery order
fn case_5()->bool {
    let rows=words_from_hex(in "00000000000000000700000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000001000000000000000800000000000000010000000000000004000000000000000100000000000000050000000000000001000000000000000600000000000000020000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a000000000000000100000000000000");
    let text=bytes_from_hex(in "6162777761627979616200");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "080000000000000007000000000000000800000000000000");
    let actual=observe_imports(3,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "000000000000000003000000000000004100000000000000400000000000000042000000000000000300000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000200000000000000010000000000000003000000000000000100000000000000010000000000000004000000000000000100000000000000050000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000002000000000000000100000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000007f0000000000000000000000000000007f0000000000000000000000000000007e0000000000000000000000000000007e0000000000000000000000000000000600000000000000610000000000000062000000000000006100000000000000620000000000000061000000000000006200000000000000030000000000000001000000000000000000000000000000000000000000000001000000000000000200000000000000020000000000000000000000000000000300000000000000");
    same_words(in actual,in expected)
}

// declaration 6: explicit duplicate imported codes remain duplicates
fn case_6()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000");
    let text=bytes_from_hex(in "6d6600");
    let codes=bytes_from_hex(in "4040");
    let callees=words_from_hex(in "");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "000000000000000002000000000000004000000000000000400000000000000002000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000002000000000000000100000000000000030000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000006d0000000000000066000000000000006d0000000000000066000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// declaration 7: codes below import base skipped
fn case_7()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000200000000000000");
    let text=bytes_from_hex(in "61627700");
    let codes=bytes_from_hex(in "003f40");
    let callees=words_from_hex(in "");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000030000000000000000000000000000003f00000000000000400000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000007e00000000000000000000000000000002000000000000006100000000000000620000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 8: largest reachable import index
fn case_8()->bool {
    let rows=words_from_hex(in "bf0000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000030000000000000004000000000000000200000000000000");
    let text=bytes_from_hex(in "7a6d61787777");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(192,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000100000000000000ff0000000000000001000000000000000000000000000000010000000000000001000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000002000000000000007e0000000000000000000000000000007e00000000000000000000000000000004000000000000007a000000000000006d00000000000000610000000000000078000000000000000100000000000000bf00000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 9: matching index 192 raises precise unsupported
fn case_9()->bool {
    let rows=words_from_hex(in "c00000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000");
    let text=bytes_from_hex(in "616200");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(193,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0100000000000000000000000000000010000000000000000400000000000000000000000000000007000000000000000000000000000000");
    same_words(in actual,in expected)
}

// declaration 10: unmatched beyond bound does not refuse
fn case_10()->bool {
    let rows=words_from_hex(in "c00000000000000008000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000000000000000000007000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000100000000000000");
    let text=bytes_from_hex(in "616200616200");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(193,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "000000000000000001000000000000004000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000006100000000000000620000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 11: predeclared function refuses attempted import
fn case_11()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000");
    let text=bytes_from_hex(in "616200");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),true);
    let expected=words_from_hex(in "0100000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// declaration 12: predeclared function and no imports succeeds
fn case_12()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000");
    let text=bytes_from_hex(in "616200");
    let codes=bytes_from_hex(in "01");
    let callees=words_from_hex(in "0900000000000000");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),true);
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 13: void result absent versus zero kind parameter
fn case_13()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000007000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000200000000000000");
    let text=bytes_from_hex(in "61620061620000");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(2,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000020000000000000040000000000000004100000000000000020000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000300000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000007f000000000000000000000000000000040000000000000061000000000000006200000000000000610000000000000062000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// declaration 14: empty kinds is same core empty signature
fn case_14()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000007000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000004000000000000000100000000000000");
    let text=bytes_from_hex(in "6162616200");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(2,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000020000000000000040000000000000004100000000000000020000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000300000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000061000000000000006200000000000000610000000000000062000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// declaration 15: malformed non-recorded code selects blank fallback
fn case_15()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000200000000000000");
    let text=bytes_from_hex(in "61627777");
    let codes=bytes_from_hex(in "ff");
    let callees=words_from_hex(in "");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000100000000000000ff00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000bf00000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 16: missing last kind defaults WIT_NONE
fn case_16()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000200000000000000");
    let text=bytes_from_hex(in "616276");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000100000000000000400000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000007d00000000000000000000000000000002000000000000006100000000000000620000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 17: all scalar core types ordered
fn case_17()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000006000000000000000600000000000000030000000000000009000000000000000c00000000000000");
    let text=bytes_from_hex(in "61626364656678797a7f7e7d7c7b7a797877767576");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000010000000000000040000000000000000100000000000000000000000000000006000000000000000600000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000b00000000000000010000000000000000000000000000000c000000000000007f0000000000000000000000000000007f0000000000000000000000000000007f0000000000000000000000000000007f0000000000000000000000000000007f0000000000000000000000000000007f0000000000000000000000000000007f0000000000000000000000000000007e0000000000000000000000000000007e0000000000000000000000000000007d0000000000000000000000000000007c0000000000000000000000000000007d0000000000000000000000000000000900000000000000610000000000000062000000000000006300000000000000640000000000000065000000000000006600000000000000780000000000000079000000000000007a0000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 18: same signature but different names and order
fn case_18()->bool {
    let rows=words_from_hex(in "00000000000000000700000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000001000000000000000800000000000000010000000000000004000000000000000100000000000000050000000000000001000000000000000600000000000000020000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a000000000000000200000000000000");
    let text=bytes_from_hex(in "4158767942597679435a7679");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "08000000000000000700000000000000");
    let actual=observe_imports(3,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "00000000000000000300000000000000410000000000000040000000000000004200000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000300000000000000010000000000000000000000000000000400000000000000010000000000000005000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000002000000000000007d0000000000000000000000000000007f0000000000000000000000000000000600000000000000420000000000000059000000000000004100000000000000580000000000000043000000000000005a00000000000000030000000000000001000000000000000000000000000000000000000000000001000000000000000200000000000000020000000000000000000000000000000300000000000000");
    same_words(in actual,in expected)
}

// declaration 19: seeded matching code deduplicated by recorder
fn case_19()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000007000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000200000000000000");
    let text=bytes_from_hex(in "61620061627700");
    let codes=bytes_from_hex(in "40");
    let callees=words_from_hex(in "07000000000000000700000000000000");
    let actual=observe_imports(2,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000020000000000000040000000000000004100000000000000020000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000300000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000007e000000000000000000000000000000040000000000000061000000000000006200000000000000610000000000000062000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// declaration 20: two signatures differ only order
fn case_20()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000010000000000000007000000000000000100000000000000050000000000000001000000000000000600000000000000010000000000000007000000000000000300000000000000");
    let text=bytes_from_hex(in "61627677786162777678");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(2,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000020000000000000040000000000000004100000000000000020000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000300000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000000200000000000000010000000000000000000000000000000000000000000000030000000000000002000000000000000100000000000000000000000000000006000000000000007d0000000000000000000000000000007e0000000000000000000000000000007e0000000000000000000000000000007e0000000000000000000000000000007d0000000000000000000000000000007e000000000000000000000000000000040000000000000061000000000000006200000000000000610000000000000062000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// declaration 21: different result count vs parameter count
fn case_21()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000200000000000000010000000000000007000000000000000100000000000000040000000000000001000000000000000500000000000000010000000000000006000000000000000100000000000000020000000000000007000000000000000100000000000000070000000000000001000000000000000800000000000000010000000000000009000000000000000200000000000000");
    let text=bytes_from_hex(in "6162770061627761627777");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(3,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "000000000000000003000000000000004000000000000000410000000000000042000000000000000300000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000200000000000000010000000000000003000000000000000100000000000000010000000000000004000000000000000100000000000000050000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000020000000000000001000000000000000100000000000000000000000000000004000000000000007e0000000000000000000000000000007e0000000000000000000000000000007e0000000000000000000000000000007e0000000000000000000000000000000600000000000000610000000000000062000000000000006100000000000000620000000000000061000000000000006200000000000000030000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000020000000000000000000000000000000300000000000000");
    same_words(in actual,in expected)
}

// declaration 22: empty module and field names
fn case_22()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let text=bytes_from_hex(in "00");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(1,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0000000000000000010000000000000040000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// declaration 23: early matching code then overbound fatal
fn case_23()->bool {
    let rows=words_from_hex(in "000000000000000007000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000c00000000000000007000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000100000000000000");
    let text=bytes_from_hex(in "616200616200");
    let codes=bytes_from_hex(in "");
    let callees=words_from_hex(in "0700000000000000");
    let actual=observe_imports(193,in rows.as_slice(),in text.as_slice(),in codes.as_slice(),in callees.as_slice(),false);
    let expected=words_from_hex(in "0100000000000000000000000000000010000000000000000400000000000000000000000000000007000000000000000000000000000000");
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
    42
}
```

## Exact source mutation replacements

### Pure conversion

#### core_signed_64_wrong (case 8)

Old:

```vesper
if kind == WIT_S64 || kind == WIT_U64 {
        VT_I64
```

New:

```vesper
if kind == WIT_U64 {
        VT_I64
```

#### core_unsigned_64_wrong (case 9)

Old:

```vesper
if kind == WIT_S64 || kind == WIT_U64 {
        VT_I64
```

New:

```vesper
if kind == WIT_S64 {
        VT_I64
```

#### core_f64_wrong (case 11)

Old:

```vesper
VT_F64
    } else if kind == WIT_F32
```

New:

```vesper
VT_F32
    } else if kind == WIT_F32
```

#### core_f32_wrong (case 10)

Old:

```vesper
VT_F32
    } else {
        VT_I32
```

New:

```vesper
VT_I64
    } else {
        VT_I32
```

#### core_default_wrong (case 13)

Old:

```vesper
} else {
        VT_I32
    }
```

New:

```vesper
} else {
        VT_I64
    }
```

#### arg_64_wrong (case 9)

Old:

```vesper
if kind == WIT_S64 || kind == WIT_U64 {
        return;
```

New:

```vesper
if kind == WIT_S64 {
        return;
```

#### arg_f64_wrong (case 11)

Old:

```vesper
code.op(OP_F64_REINTERPRET_I64);
```

New:

```vesper
code.op(OP_I64_REINTERPRET_F64);
```

#### arg_f64_no_return (case 11)

Old:

```vesper
code.op(OP_F64_REINTERPRET_I64);
        return;
```

New:

```vesper
code.op(OP_F64_REINTERPRET_I64);
```

#### arg_wrap_wrong (case 1)

Old:

```vesper
code.op(OP_I32_WRAP_I64);
```

New:

```vesper
code.op(OP_I64_EXTEND_I32_U);
```

#### arg_f32_wrong (case 10)

Old:

```vesper
code.op(OP_F32_REINTERPRET_I32);
```

New:

```vesper
code.op(OP_I32_REINTERPRET_F32);
```

#### arg_f32_skipped (case 10)

Old:

```vesper
if kind == WIT_F32 {
        code.op(OP_F32_REINTERPRET_I32);
```

New:

```vesper
if false {
        code.op(OP_F32_REINTERPRET_I32);
```

#### result_void_wrong (case 0)

Old:

```vesper
code.i64_const(0);
```

New:

```vesper
code.i64_const(1);
```

#### result_s8_wrong (case 2)

Old:

```vesper
kind == WIT_S32 || kind == WIT_S16 || kind == WIT_S8
```

New:

```vesper
kind == WIT_S32 || kind == WIT_S16
```

#### result_s16_wrong (case 4)

Old:

```vesper
kind == WIT_S32 || kind == WIT_S16 || kind == WIT_S8
```

New:

```vesper
kind == WIT_S32 || kind == WIT_S8
```

#### result_s32_wrong (case 6)

Old:

```vesper
kind == WIT_S32 || kind == WIT_S16 || kind == WIT_S8
```

New:

```vesper
kind == WIT_S16 || kind == WIT_S8
```

#### result_sign_wrong (case 6)

Old:

```vesper
code.op(OP_I64_EXTEND_I32_S);
```

New:

```vesper
code.op(OP_I64_EXTEND_I32_U);
```

#### result_f64_wrong (case 11)

Old:

```vesper
code.op(OP_I64_REINTERPRET_F64);
```

New:

```vesper
code.op(OP_F64_REINTERPRET_I64);
```

#### result_f32_wrong (case 10)

Old:

```vesper
code.op(OP_I32_REINTERPRET_F32);
        code.op(OP_I64_EXTEND_I32_U);
```

New:

```vesper
code.op(OP_F32_REINTERPRET_I32);
        code.op(OP_I64_EXTEND_I32_U);
```

#### result_f32_sign_wrong (case 10)

Old:

```vesper
code.op(OP_I32_REINTERPRET_F32);
        code.op(OP_I64_EXTEND_I32_U);
```

New:

```vesper
code.op(OP_I32_REINTERPRET_F32);
        code.op(OP_I64_EXTEND_I32_S);
```

#### result_default_sign_wrong (case 1)

Old:

```vesper
} else if kind != WIT_S64 && kind != WIT_U64 {
        code.op(OP_I64_EXTEND_I32_U);
```

New:

```vesper
} else if kind != WIT_S64 && kind != WIT_U64 {
        code.op(OP_I64_EXTEND_I32_S);
```

#### result_64_extends (case 9)

Old:

```vesper
kind != WIT_S64 && kind != WIT_U64
```

New:

```vesper
kind != WIT_S64
```

#### instruction_count_wrong (case 19)

Old:

```vesper
self.bytes.push(op);
        self.count = self.count +% 1;
```

New:

```vesper
self.bytes.push(op);
        self.count = self.count +% 2;
```

#### constant_count_wrong (case 17)

Old:

```vesper
sleb(inout self.bytes, value);
        self.count = self.count +% 1;
```

New:

```vesper
sleb(inout self.bytes, value);
        self.count = self.count +% 2;
```

#### void_const_opcode_wrong (case 0)

Old:

```vesper
self.bytes.push(OP_I64_CONST);
```

New:

```vesper
self.bytes.push(OP_I32_WRAP_I64);
```

#### wide_mode_wrong (case 14)

Old:

```vesper
WIDE_VIEW_LEN_SHIFT
        } else
```

New:

```vesper
VIEW_LEN_SHIFT
        } else
```

### Full declaration

#### record_wrong_callee (case 1)

Old:

```vesper
ctx.facts.import_at(index).operation == callee
```

New:

```vesper
ctx.facts.import_at(index).operation != callee
```

#### record_wrong_max (case 9)

Old:

```vesper
if index >= MAX_WASM_IMPORTS {
```

New:

```vesper
if index > MAX_WASM_IMPORTS {
```

#### record_refusal_detail_wrong (case 9)

Old:

```vesper
U_WASM_IMPORT, 4, 0, callee
```

New:

```vesper
U_WASM_IMPORT, 4, 0, 0
```

#### record_code_offset_wrong (case 1)

Old:

```vesper
HOST_WASM_IMPORT_BASE +% wrapping_u8(index)
```

New:

```vesper
HOST_WASM_IMPORT_BASE +% wrapping_u8(index) +% 1
```

#### record_dedup_skipped (case 19)

Old:

```vesper
if !has_host(in r#out.as_slice(), code)
```

New:

```vesper
if true
```

#### has_host_wrong_match (case 19)

Old:

```vesper
if code == host {
```

New:

```vesper
if code != host {
```

#### declare_base_wrong (case 1)

Old:

```vesper
if code < HOST_WASM_IMPORT_BASE {
```

New:

```vesper
if code <= HOST_WASM_IMPORT_BASE {
```

#### declare_index_wrong (case 1)

Old:

```vesper
widen_u64(code -% HOST_WASM_IMPORT_BASE)
```

New:

```vesper
widen_u64(code -% HOST_WASM_IMPORT_BASE) +% 1
```

#### declare_arg_last_wrong (case 1)

Old:

```vesper
if inc(k) < import.kinds_len {
```

New:

```vesper
if k < import.kinds_len {
```

#### declare_void_wrong (case 13)

Old:

```vesper
} else if kind != WIT_NONE {
```

New:

```vesper
} else {
```

#### kind_missing_default_wrong (case 16)

Old:

```vesper
unwrap_or(WIT_NONE);
```

New:

```vesper
unwrap_or(WIT_S64);
```

#### declare_iface_end_wrong (case 2)

Old:

```vesper
import.interface_start +% import.interface_len
```

New:

```vesper
import.interface_start
```

#### declare_field_end_wrong (case 2)

Old:

```vesper
import.field_start +% import.field_len
```

New:

```vesper
import.field_start
```

#### declare_calls_index_wrong (case 8)

Old:

```vesper
calls.push(ImportCall { index, function });
```

New:

```vesper
calls.push(ImportCall { index:0, function });
```

#### declare_calls_fn_wrong (case 2)

Old:

```vesper
calls.push(ImportCall { index, function });
```

New:

```vesper
calls.push(ImportCall { index, function:0 });
```

#### import_refusal_skipped (case 11)

Old:

```vesper
if !self.funcs.is_empty() {
```

New:

```vesper
if false {
```

#### types_param_count_ignored (case 13)

Old:

```vesper
def.kind == TD_FUNC && def.pn == params.len() && def.result_count == results.len()
```

New:

```vesper
def.kind == TD_FUNC && def.result_count == results.len()
```

#### types_result_count_ignored (case 21)

Old:

```vesper
def.kind == TD_FUNC && def.pn == params.len() && def.result_count == results.len()
```

New:

```vesper
def.kind == TD_FUNC && def.pn == params.len()
```

#### types_same_val_wrong (case 20)

Old:

```vesper
lhs.kind == rhs.kind && lhs.index == rhs.index
```

New:

```vesper
lhs.index == rhs.index
```

#### types_no_dedup (case 2)

Old:

```vesper
if same {
                    return wrapping_u32(i);
```

New:

```vesper
if false {
                    return wrapping_u32(i);
```

#### type_result_index_wrong (case 18)

Old:

```vesper
let val_index = (def.p0 +% def.pn) +% j;
```

New:

```vesper
let val_index = def.p0 +% j;
```

#### import_id_wrong (case 1)

Old:

```vesper
wrapping_u32(self.imports.len() -% 1)
```

New:

```vesper
wrapping_u32(self.imports.len())
```

#### declare_id_wrong (case 1)

Old:

```vesper
wrapping_u32((self.imports.len() +% self.funcs.len()) -% 1)
```

New:

```vesper
wrapping_u32(self.funcs.len() -% 1)
```

#### put_text_start_wrong (case 2)

Old:

```vesper
let start = self.text.len();
```

New:

```vesper
let start = 0;
```
