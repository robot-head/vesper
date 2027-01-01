# Nexus canonical type and binder matching

Chapter 1 items 22/23 (#7802). This source-linked proof concerns the actual Nexus binary linker raw reference-index decoding and recursive binder matching. A finite native replay covers the actual group search and provider map, and a public binary linker consumer exercises linking and execution. This is not a proof of the entire group-map loop, full canonical type soundness, arbitrary WebAssembly validation or all host ABI semantics.

## Exact sources and premises

- `packages/vesper-nexus/src/module.ves` (Git blob `cf3ea129709cae3eaaf8a5b11d82c5231e2cfb58`)
- `packages/vesper-nexus/src/binary.ves` (Git blob `5c014e8a14ceb50d43fdaa1a3bc9fcf436320265`)

The import decoder calls the actual `type_map` on provider and receiving module signature/value tables. The pure proof boundary is `indexed_kind`, `non_null`, `mapped_type`, `translated`, `matching_kind`, `matching_index`, `value_position` and `comparable`, with source tag/ref-kind/subtype controls.

The symbolic `matching_index_decision` is the actual raw-word decision for arbitrary rows: matching nullability, then internal-vs-external partition, relative binder offset only when both references are internal, otherwise the explicit provider mapping when the mapping is nonempty, or raw index equality for an empty mapping. Missing cells and present `None` both refuse external identity matches. It does not establish that an actual arbitrary reference denotes an admissible type. Normal interpretation assumes complete validated signature/group tables with increasing group boundaries, legal reference encodings, canonical identity membership, valid parameter/result offsets, and nonwrapping range arithmetic; the pure source compares binder position without independently checking reference family, so raw cross-family matches are not generalized to valid Wasm types. Nullability mismatch distinguishes structural matching from ordinary widening. The group control includes raw malformed examples (missing cells, raw cross-family aliases, wrapped offsets, noncanonical alias payload); these observe actual behavior, not admission claims.

The actual `matching_group/find_group/type_map` effectful source is exercised natively for first canonical match, canonical alias reuse, internal/external parent mapping, arity/shape/sealed flags, field storage, values and errors. Its iterative `Fail` CFG is outside the pinned normal extraction boundary. No reconstructed pure model is substituted.

## Replay

Use the official bootstrap-vesper-4 CLI pinned to source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Save each complete fixture below independently in scratch as `Main.ves`. Expected on each: `vesper check Main.ves --json` no diagnostics; `vesper run Main.ves`, `vesper jit Main.ves`, and `vesper build Main.ves -o main.bin` followed by execution return 42. Other return values identify failed observations.

For the precise unadapted pure kernel projection, delete the original full `function_ref` definition from the pure fixture (guarded enum pattern is unsupported by the pinned normal emitter). Remove only `obs.push(widen_u64(function_ref(sig)));` from the observer; in each signature observation case 69–76 remove the first expected 64-bit little-endian word (16 hex digits). This leaves all other production definitions and all other observation fields unchanged. Save as `Proof.ves`. That fixture expects native result 42. To reduce only case selection for kernel compilation, retain all definitions before `// case 0:`, the complete `case_0` function, and append `fn main()->u64 {if case_0(){42}else{100}}` in scratch `ProofCompact.ves`. All noncase/nonmain emitted definitions must match the corresponding normal full projected emission. Use:

```
vesper emit ProofCompact.ves --emit lean -o NexusExtract.lean
lean -o NexusExtract.olean NexusExtract.lean
lean NexusTypeProof.lean
lean NexusTypeDirectProof.lean
```

Set the Lean module search path to scratch. The files must kernel-check with standard logical axioms only. `NexusTypeDirectProof.lean` has the 71 full retained pure observations and 8 projected signature observations (no `function_ref` field). The named replay fuel is for the finite observer's mapping construction, not a theorem of WebAssembly termination.

Each mutation below applies once to its corresponding complete original source fixture, leaving all other source untouched. Select the associated case in main (42 success, 100 failure). Its entire observed state should differ from expected. The two guarded `function_ref` mutations and all 24 full group mutants are native/evaluator controls only. For the other 32 pure mutants, use the same precise projection as above, emit each mutated actual source fixture normally and prove the changed observation equality and the negation of the original equality after rewriting by the changed equality. No full effectful group kernel claim.

### Pure mutation controls

- `pair_missing_index_equal`, case 1:
  - Before: `Option::None => a == b,         Option::Some(x) =>`
  - After: `Option::None => true,         Option::Some(x) =>`
- `pair_right_missing_equal`, case 16:
  - Before: `Option::None => a == b,             Option::Some(y)`
  - After: `Option::None => true,             Option::Some(y)`
- `matching_nullability_ignored`, case 14:
  - Before: `if (non_null(a) == a) != (non_null(b) == b) {`
  - After: `if false {`
- `matching_relative_one_side_accepted`, case 77:
  - Before: `return x >= left.pos && y >= right.pos && x -% left.pos == y -% right.pos;`
  - After: `return x -% left.pos == y -% right.pos;`
- `matching_relative_absolute`, case 4:
  - Before: `x -% left.pos == y -% right.pos`
  - After: `x == y`
- `matching_relative_wrong_right_base`, case 4:
  - Before: `x -% left.pos == y -% right.pos`
  - After: `x -% left.pos == y -% left.pos`
- `matching_external_map_ignored`, case 9:
  - Before: `return mapped_type(in mapped, x) == Option::Some(y);`
  - After: `return x == y;`
- `matching_external_index_wrong`, case 9:
  - Before: `mapped_type(in mapped, x) == Option::Some(y)`
  - After: `mapped_type(in mapped, y) == Option::Some(x)`
- `matching_no_map_accept_all`, case 8:
  - Before: `}     x == y }  fn value_position`
  - After: `}     true }  fn value_position`
- `typed_index_mask_wrong`, case 57:
  - Before: `Option::Some(widen_u64(kind & TYPE_INDEX_MASK))`
  - After: `Option::Some(widen_u64(kind & 0x1f))`
- `struct_index_mask_wrong`, case 61:
  - Before: `Option::Some(widen_u64(kind & STRUCT_INDEX_MASK))`
  - After: `Option::Some(widen_u64(kind & 7))`
- `array_index_mask_wrong`, case 65:
  - Before: `Option::Some(widen_u64(kind & ARRAY_INDEX_MASK))`
  - After: `Option::Some(widen_u64(kind & 3))`
- `struct_family_wrong`, case 60:
  - Before: `(kind & STRUCT_KIND_MASK) == STRUCT_REF`
  - After: `(kind & STRUCT_KIND_MASK) == ARRAY_REF`
- `array_family_wrong`, case 64:
  - Before: `(kind & ARRAY_KIND_MASK) == ARRAY_REF`
  - After: `(kind & ARRAY_KIND_MASK) == STRUCT_REF`
- `typed_nonnull_wrong`, case 56:
  - Before: `NON_NULL_TYPED | kind`
  - After: `TYPED_FUNC | kind`
- `abstract_nonnull_wrong`, case 43:
  - Before: `kind & TYPE_INDEX_MASK     } else if kind >= TYPED_FUNC`
  - After: `kind     } else if kind >= TYPED_FUNC`
- `bottom_not_ref`, case 55:
  - Before: `|| kind == BOTTOM_REF`
  - After: `|| false`
- `ref_kind_typed_missing`, case 56:
  - Before: `|| kind >= TYPED_FUNC`
  - After: `|| false`
- `ref_kind_nullable_missing`, case 78:
  - Before: `reference(kind | ABSTRACT_NULLABLE)`
  - After: `reference(kind)`
- `subtype_checks_nullability_late`, case 19:
  - Before: `if non_null(expected) == expected && non_null(t) != t {`
  - After: `if false {`
- `subtype_function_top_removed`, case 16:
  - Before: `|| (a >= TYPED_FUNC && b == FUNCREF)`
  - After: `|| false`
- `subtype_nullfunc_removed`, case 18:
  - Before: `|| (a == NULLFUNCREF && (b == FUNCREF || b >= TYPED_FUNC))`
  - After: `|| false`
- `subtype_array_top_removed`, case 27:
  - Before: `|| (array_ref(a) && b == ARRAYREF)`
  - After: `|| false`
- `subtype_struct_top_removed`, case 26:
  - Before: `|| (struct_ref(a) && b == STRUCTREF)`
  - After: `|| false`
- `subtype_eq_parent_removed`, case 30:
  - Before: `|| (a == EQREF && b == ANYREF)`
  - After: `|| false`
- `subtype_bottom_removed`, case 35:
  - Before: `if t == BOTTOM_REF {`
  - After: `if false {`
- `subtype_cont_widening_removed`, case 37:
  - Before: `|| (t == CONT_REF && expected == NULLABLE_CONT)`
  - After: `|| false`
- `subtype_nullref_removed`, case 31:
  - Before: `|| (a == NULLREF             &&`
  - After: `|| (false             &&`
- `function_ref_index_limit_wrong`, case 70:
  - Before: `canonical <= widen_u64(TYPE_INDEX_MASK)`
  - After: `canonical < widen_u64(TYPE_INDEX_MASK)`
- `function_ref_loses_nonnull`, case 69:
  - Before: `NON_NULL_TYPED | wrapping_u8(canonical)`
  - After: `TYPED_FUNC | wrapping_u8(canonical)`
- `value_position_base_ignored`, case 69:
  - Before: `sig.params -% sig.base +% i`
  - After: `sig.params +% i`
- `value_position_result_index_wrong`, case 71:
  - Before: `sig.returns.pos -% sig.base +% (i -% sig.arity)`
  - After: `sig.returns.pos -% sig.base +% i`
- `comparable_cont_admitted`, case 73:
  - Before: `sig.result != CONT_TYPE && sig.result != YIELD_RESULTS`
  - After: `sig.result != YIELD_RESULTS`
- `comparable_yield_admitted`, case 74:
  - Before: `sig.result != CONT_TYPE && sig.result != YIELD_RESULTS`
  - After: `sig.result != CONT_TYPE`

### Full group mutation controls

- `group_size_guard_removed`, case 30:
  - Before: `if a.end -% a.pos != b.end -% b.pos {`
  - After: `if false {`
- `group_comparable_ignored`, case 21:
  - Before: `if !comparable(x)             || !comparable(y)`
  - After: `if false             || false`
- `group_sealed_ignored`, case 12:
  - Before: `|| x.sealed != y.sealed`
  - After: `|| false`
- `group_parent_presence_ignored`, case 15:
  - Before: `|| x.parent.is_none() != y.parent.is_none()`
  - After: `|| false`
- `group_struct_form_ignored`, case 36:
  - Before: `|| (x.result == STRUCT_TYPE) != (y.result == STRUCT_TYPE)`
  - After: `|| false`
- `group_array_form_ignored`, case 37:
  - Before: `|| (x.result == ARRAY_TYPE) != (y.result == ARRAY_TYPE)`
  - After: `|| false`
- `group_arity_ignored`, case 25:
  - Before: `|| x.arity != y.arity`
  - After: `|| false`
- `group_result_count_ignored`, case 26:
  - Before: `|| results != y.returns.end -% y.returns.pos`
  - After: `|| false`
- `group_parent_internal_external_accept`, case 14:
  - Before: `if (first >= a.pos) != (second >= b.pos) {                     return false;`
  - After: `if (first >= a.pos) != (second >= b.pos) {                     return true;`
- `group_parent_relative_wrong`, case 13:
  - Before: `Option::Some(b.pos +% (first -% a.pos))`
  - After: `Option::Some(first)`
- `group_parent_external_map_ignored`, case 33:
  - Before: `Option::Some(entry) => entry,                         Option::None => Option::Some(first),`
  - After: `Option::Some(entry) => Option::Some(first),                         Option::None => Option::Some(first),`
- `group_parent_missing_rejected`, case 35:
  - Before: `Option::None => Option::Some(first),`
  - After: `Option::None => Option::None,`
- `group_parent_missing_promoted`, case 34:
  - Before: `Option::Some(entry) => entry,                         Option::None => Option::Some(first),`
  - After: `Option::Some(entry) => Option::Some(second),                         Option::None => Option::Some(first),`
- `group_parent_agreement_ignored`, case 34:
  - Before: `if expected != Option::Some(second) {`
  - After: `if false {`
- `group_values_unchecked`, case 24:
  - Before: `if !matching_kind(t, u, a, b, in mapped) {`
  - After: `if false {`
- `group_last_member_skipped`, case 10:
  - Before: `for i in 0..a.end -% a.pos {`
  - After: `for i in 0..(a.end -% a.pos -% 1) {`
- `group_result_position_wrong`, case 27:
  - Before: `sig.returns.pos -% sig.base +% (i -% sig.arity)`
  - After: `sig.returns.pos +% (i -% sig.arity)`
- `group_lookup_canonical_guard_removed`, case 8:
  - Before: `if prior.canonical == Option::Some(i)             && matching_group(`
  - After: `if matching_group(`
- `group_lookup_index_wrong`, case 5:
  - Before: `return Option::Some(i);         }         i = prior.group.end;`
  - After: `return Option::Some(i +% 1);         }         i = prior.group.end;`
- `group_alias_ignored`, case 38:
  - Before: `let base = if canonical < group.pos {`
  - After: `let base = if false {`
- `group_alias_wrong_index`, case 6:
  - Before: `mapped_type(in mapped.as_slice(), canonical)`
  - After: `mapped_type(in mapped.as_slice(), group.pos)`
- `group_map_member_offset_wrong`, case 9:
  - Before: `Option::Some(at) => Option::Some(at +% (i -% group.pos)),`
  - After: `Option::Some(at) => Option::Some(at),`
- `group_map_missing_promoted`, case 3:
  - Before: `Option::None => Option::None,             });`
  - After: `Option::None => Option::Some(0),             });`
- `group_known_missing_defaults`, case 19:
  - Before: `Option::None => Fail::raise(INVALID),     } }  fn matching_group`
  - After: `Option::None => 0,     } }  fn matching_group`

## Public binary linker control

A scratch package depending on the same `@vesper/nexus` package and its locked dependencies builds the consumer below. The nine raw WebAssembly provider/consumer pairs validate independently through the public API; accepted links execute the exported `run` and produce status 0/result 42, incompatible groups fail with link error 2. This tests selected emitted binary paths and actual runtime calls, not an arbitrary host ABI or full parser theorem.

```vesper
use @vesper/nexus::{wasm_validate_core,wasm_link_core,wasm_invoke};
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

const TEST_MEMORY_BYTES:u64=65536;
const TEST_BUDGET:u64=10000;
fn link_probe(in provider:Slice[u8],in consumer:Slice[u8])->u64 {
    if wasm_validate_core(in provider)!=0 || wasm_validate_core(in consumer)!=0 {return 100;}
    let mut mem=ChunkSeq::new[u8]();
    mem.resize(TEST_MEMORY_BYTES,0);
    let args=ChunkSeq::new[u64]();
    let mut result=ChunkSeq::new[u64]();
    result.resize(1,0);
    let size=mem.len();
    handle Fail[u64] in {
        let mut instance=wasm_link_core(in consumer,in "p",in provider,inout mem[0..size],TEST_BUDGET);
        let run=wasm_invoke(inout instance,in "run",in args.as_slice(),inout mem[0..size],TEST_BUDGET,inout result[0..1]);
        if run.status==0 && result.try_get(0).unwrap_or(0)==42 {0}else{200+%run.status}
    } with {
        return code=>code,
        raise(code,_)=>code,
    }
}
fn case_0()->bool {
    let p=bytes_from_hex(in "0061736d01000000010b014e025f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d01000000010f024e025f0060016300017f6000017f020701017001660001030201020707010372756e00010a08010600d00010000b");
    link_probe(in p.as_slice(),in c.as_slice())==0
}
fn case_1()->bool {
    let p=bytes_from_hex(in "0061736d01000000010b014e025f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000113036000017e4e025f0060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==0
}
fn case_2()->bool {
    let p=bytes_from_hex(in "0061736d01000000010e014e025f0163000060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000116036000017e4e025f0163010060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==0
}
fn case_3()->bool {
    let p=bytes_from_hex(in "0061736d010000000109025f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000111046000017e5f0060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==0
}
fn case_4()->bool {
    let p=bytes_from_hex(in "0061736d01000000010b014e025f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000115036000017e4e025f017f0060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==2
}
fn case_5()->bool {
    let p=bytes_from_hex(in "0061736d01000000010d014e025f017f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000114036000017e4e025e7f0060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==2
}
fn case_6()->bool {
    let p=bytes_from_hex(in "0061736d01000000010b014e025f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000113036000017e4e025f0060016401017f6000017f020701017001660002030201030707010372756e00010a05010300000b");
    link_probe(in p.as_slice(),in c.as_slice())==2
}
fn case_7()->bool {
    let p=bytes_from_hex(in "0061736d01000000010b014e025f0060016300017f03020101070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000111046000017e5f0060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==2
}
fn case_8()->bool {
    let p=bytes_from_hex(in "0061736d01000000010f035f0060016300017f60016300017f03020102070501016600000a06010400412a0b");
    let c=bytes_from_hex(in "0061736d010000000111046000017e5f0060016301017f6000017f020701017001660002030201030707010372756e00010a08010600d00110000b");
    link_probe(in p.as_slice(),in c.as_slice())==0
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
    42
}

```

## Pure source fixture

```vesper
pub const CONT_REF: u8 = 1;

pub const NULLABLE_CONT: u8 = 2;

pub const YIELD_RESULTS: u8 = 4;

pub const CONT_TYPE: u8 = 5;

pub const MULTI_RESULT: u8 = 6;

pub const ARRAY_TYPE: u8 = 7;

pub const STRUCT_TYPE: u8 = 8;

pub const BOTTOM_REF: u8 = 10;

pub const TYPED_FUNC: u8 = 0x80;

pub const NON_NULL_TYPED: u8 = 0xc0;

pub const TYPE_INDEX_MASK: u8 = 0x3f;

const ABSTRACT_NULLABLE: u8 = 0x40;

const STRUCT_REF: u8 = 0x10;

const STRUCT_INDEX_MASK: u8 = 0x0f;

const STRUCT_KIND_MASK: u8 = 0xb0;

const ARRAY_REF: u8 = 0x20;

const ARRAY_INDEX_MASK: u8 = 0x07;

const ARRAY_KIND_MASK: u8 = 0xb8;

pub const MAX_TYPES: u64 = 128;

pub const INVALID: u64 = 1;

pub const LINK_ERROR: u64 = 2;

pub const FUNCREF: u8 = 0x70;

pub const EXTERNREF: u8 = 0x6f;

pub const ARRAYREF: u8 = 0x6a;

pub const ANYREF: u8 = 0x6e;

pub const EQREF: u8 = 0x6d;

pub const STRUCTREF: u8 = 0x6b;

pub const I31REF: u8 = 0x6c;

pub const EXNREF: u8 = 0x69;

pub const NULLREF: u8 = 0x71;

pub const NULLFUNCREF: u8 = 0x73;

pub const NULLEXTERNREF: u8 = 0x72;

pub const NULLEXNREF: u8 = 0x74;

pub const EMPTY: u8 = 64;

pub copy struct Cursor {
    pos: u64,
    end: u64,
}

pub copy struct Signature {
    canonical: Option[u64],
    parent: Option[u64],
    sealed: bool,
    group: Cursor,
    base: u64,
    params: u64,
    result: u8,
    arity: u64,
    returns: Cursor,
}

pub fn reference(t: u8) -> bool {
    t == FUNCREF
        || t == EXTERNREF
        || t == ARRAYREF
        || t == ANYREF
        || t == EQREF
        || t == STRUCTREF
        || t == I31REF
        || t == EXNREF
        || t == NULLREF
        || t == NULLFUNCREF
        || t == NULLEXTERNREF
        || t == NULLEXNREF
}

pub fn subtype(t: u8, expected: u8) -> bool {
    if t == expected || (t == CONT_REF && expected == NULLABLE_CONT) {
        return true;
    }
    if !ref_kind(t) || !ref_kind(expected) {
        return false;
    }
    if t == BOTTOM_REF {
        return true;
    }
    if non_null(expected) == expected && non_null(t) != t {
        return false;
    }
    let a = heap_type(t);
    let b = heap_type(expected);
    a == b
        || (a >= TYPED_FUNC && b == FUNCREF)
        || (a == NULLFUNCREF && (b == FUNCREF || b >= TYPED_FUNC))
        || (a == NULLEXTERNREF && b == EXTERNREF)
        || (a == NULLEXNREF && b == EXNREF)
        || (a == NULLREF
            && (b == ARRAYREF
                || b == STRUCTREF
                || b == ANYREF
                || b == EQREF
                || b == I31REF
                || struct_ref(b)
                || array_ref(b)))
        || (array_ref(a) && b == ARRAYREF)
        || (struct_ref(a) && b == STRUCTREF)
        || ((a == ARRAYREF || a == STRUCTREF || a == I31REF || struct_ref(a) || array_ref(a))
            && (b == ANYREF || b == EQREF))
        || (a == EQREF && b == ANYREF)
}

fn struct_ref(kind: u8) -> bool {
    (kind & STRUCT_KIND_MASK) == STRUCT_REF
}

fn array_ref(kind: u8) -> bool {
    (kind & ARRAY_KIND_MASK) == ARRAY_REF
}

pub fn ref_kind(kind: u8) -> bool {
    reference(kind | ABSTRACT_NULLABLE)
        || kind == BOTTOM_REF
        || kind >= TYPED_FUNC
        || struct_ref(kind)
        || array_ref(kind)
}

fn heap_type(kind: u8) -> u8 {
    if kind >= TYPED_FUNC {
        TYPED_FUNC | (kind & TYPE_INDEX_MASK)
    } else {
        kind | ABSTRACT_NULLABLE
    }
}

pub fn non_null(kind: u8) -> u8 {
    if reference(kind) || struct_ref(kind) || array_ref(kind) {
        kind & TYPE_INDEX_MASK
    } else if kind >= TYPED_FUNC {
        NON_NULL_TYPED | kind
    } else {
        kind
    }
}

pub fn function_ref(sig: Signature) -> u8 {
    match sig.canonical {
        Option::Some(canonical) if canonical <= widen_u64(TYPE_INDEX_MASK) => {
            NON_NULL_TYPED | wrapping_u8(canonical)
        }
        _ => non_null(FUNCREF),
    }
}

pub fn indexed_kind(kind: u8) -> Option[u64] {
    if kind >= TYPED_FUNC {
        Option::Some(widen_u64(kind & TYPE_INDEX_MASK))
    } else if struct_ref(kind) {
        Option::Some(widen_u64(kind & STRUCT_INDEX_MASK))
    } else if array_ref(kind) {
        Option::Some(widen_u64(kind & ARRAY_INDEX_MASK))
    } else {
        Option::None
    }
}

pub fn mapped_type(in mapped: Slice[Option[u64]], i: u64) -> Option[u64] {
    match mapped.try_get(i) {
        Option::Some(entry) => entry,
        Option::None => Option::None,
    }
}

pub fn translated(in mapped: Slice[Option[u64]], x: Option[u64]) -> Option[u64] {
    match x {
        Option::Some(at) => mapped_type(in mapped, at),
        Option::None => Option::None,
    }
}

fn matching_kind(a: u8, b: u8, left: Cursor, right: Cursor, in mapped: Slice[Option[u64]]) -> bool {
    match indexed_kind(a) {
        Option::None => a == b,
        Option::Some(x) => match indexed_kind(b) {
            Option::None => a == b,
            Option::Some(y) => matching_index(a, b, x, y, left, right, in mapped),
        },
    }
}

fn matching_index(
    a: u8,
    b: u8,
    x: u64,
    y: u64,
    left: Cursor,
    right: Cursor,
    in mapped: Slice[Option[u64]],
) -> bool {
    if (non_null(a) == a) != (non_null(b) == b) {
        return false;
    }
    if x >= left.pos || y >= right.pos {
        return x >= left.pos && y >= right.pos && x -% left.pos == y -% right.pos;
    }
    if mapped.len() > 0 {
        return mapped_type(in mapped, x) == Option::Some(y);
    }
    x == y
}

fn value_position(sig: Signature, i: u64) -> u64 {
    if i < sig.arity {
        sig.params -% sig.base +% i
    } else {
        sig.returns.pos -% sig.base +% (i -% sig.arity)
    }
}

fn comparable(sig: Signature) -> bool {
    sig.result != CONT_TYPE && sig.result != YIELD_RESULTS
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

const NO_ID: u64 = 18446744073709551615;
fn maybe_id(v:u64)->Option[u64] { if v==NO_ID {Option::None}else{Option::Some(v)} }
fn bool_word(b:bool)->u64 { if b {1}else{0} }
fn optional_words(inout obs:ChunkSeq[u64],v:Option[u64]) {
    match v { Option::Some(x)=>{obs.push(1);obs.push(x);}, Option::None=>{obs.push(0);obs.push(0);}, }
}
fn maps(in raw:Slice[u64])->ChunkSeq[Option[u64]] {
    let mut r=ChunkSeq::new[Option[u64]]();
    for x in raw {r.push(maybe_id(x));}
    r
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i).unwrap_or(0)!=b.try_get(i).unwrap_or(0){return false;}}
    true
}

fn observe_pair(a:u8,b:u8,lpos:u64,rpos:u64,in raw:Slice[u64])->ChunkSeq[u64] {
    let mapped=maps(in raw);
    let left=Cursor {pos:lpos,end:lpos+%8};
    let right=Cursor {pos:rpos,end:rpos+%8};
    let mut obs=ChunkSeq::new[u64]();
    obs.push(bool_word(matching_kind(a,b,left,right,in mapped.as_slice())));
    obs.push(bool_word(subtype(a,b)));
    obs
}
fn observe_kind(k:u8)->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    obs.push(bool_word(ref_kind(k)));
    obs.push(widen_u64(non_null(k)));
    optional_words(inout obs,indexed_kind(k));
    obs
}
fn observe_sig(canonical:u64,result:u8,base:u64,params:u64,arity:u64,rstart:u64,rend:u64,i:u64)->ChunkSeq[u64] {
    let sig=Signature {canonical:maybe_id(canonical),parent:Option::None,sealed:true,
        group:Cursor {pos:0,end:1},base,params,result,arity,returns:Cursor {pos:rstart,end:rend}};
    let mut obs=ChunkSeq::new[u64]();
    obs.push(widen_u64(function_ref(sig)));
    obs.push(value_position(sig,i));
    obs.push(bool_word(comparable(sig)));
    obs
}

// case 0: equal scalar
fn case_0()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(127,127,0,0,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 1: unequal scalar
fn case_1()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(127,126,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: scalar versus typed
fn case_2()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(127,128,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: typed same local index
fn case_3()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,129,0,0,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 4: relative recursive binder shifts
fn case_4()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,133,0,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: different binder distance
fn case_5()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,134,0,4,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: one external one internal
fn case_6()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(128,132,1,4,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: same external index without map
fn case_7()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,129,2,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 8: unequal external without map
fn case_8()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,130,2,4,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: external canonical map translates
fn case_9()->bool {
    let raw=words_from_hex(in "00000000000000000400000000000000");
    let actual=observe_pair(129,132,2,5,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: external map disagree
fn case_10()->bool {
    let raw=words_from_hex(in "00000000000000000400000000000000");
    let actual=observe_pair(129,133,2,6,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: external explicit missing map
fn case_11()->bool {
    let raw=words_from_hex(in "0000000000000000ffffffffffffffff");
    let actual=observe_pair(129,132,2,5,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: external truncated map
fn case_12()->bool {
    let raw=words_from_hex(in "0000000000000000");
    let actual=observe_pair(129,132,2,5,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: relative binder ignores supplied map
fn case_13()->bool {
    let raw=words_from_hex(in "09000000000000000900000000000000");
    let actual=observe_pair(129,133,0,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: same reference nullability required
fn case_14()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,193,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: nonnull to nullable subtype but no structural match
fn case_15()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(193,129,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 16: nullable function supertype
fn case_16()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,112,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 17: nonnull typed function to abstract nullable function
fn case_17()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(193,112,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 18: null function to typed nullable
fn case_18()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(115,129,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 19: null function to typed nonnull
fn case_19()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(115,193,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 20: struct shifted binder
fn case_20()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(81,85,0,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: nonnull struct shifted binder
fn case_21()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(17,21,0,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: array shifted binder
fn case_22()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(97,101,0,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: nonnull array shifted binder
fn case_23()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(33,37,0,4,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 24: struct vs array raw binder same index
fn case_24()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(81,97,0,0,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 25: typed vs struct raw binder same index
fn case_25()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(129,81,0,0,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 26: struct vs nullable abstract struct
fn case_26()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(81,107,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 27: array vs abstract array
fn case_27()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(97,106,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 28: struct vs eqref
fn case_28()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(81,109,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 29: array vs anyref
fn case_29()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(97,110,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 30: eqref vs anyref
fn case_30()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(109,110,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 31: nullref vs struct nullable
fn case_31()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(113,81,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 32: nullref vs nonnull struct
fn case_32()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(113,17,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 33: extern null subtype
fn case_33()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(114,111,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 34: exception null subtype
fn case_34()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(116,105,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 35: bottom ref subtype typed nonnull
fn case_35()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(10,193,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 36: bottom ref cannot be scalar
fn case_36()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(10,127,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 37: continuation widening
fn case_37()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(1,2,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 38: continuation reverse
fn case_38()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(2,1,0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 39: external mapped to zero
fn case_39()->bool {
    let raw=words_from_hex(in "ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000");
    let actual=observe_pair(131,128,4,1,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 40: raw same unknown scalar tags
fn case_40()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(7,7,0,0,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 41: raw reference tag 127
fn case_41()->bool {
    
    let actual=observe_kind(127);
    let expected=words_from_hex(in "00000000000000007f0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 42: raw reference tag 64
fn case_42()->bool {
    
    let actual=observe_kind(64);
    let expected=words_from_hex(in "0000000000000000400000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 43: raw reference tag 112
fn case_43()->bool {
    
    let actual=observe_kind(112);
    let expected=words_from_hex(in "0100000000000000300000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 44: raw reference tag 111
fn case_44()->bool {
    
    let actual=observe_kind(111);
    let expected=words_from_hex(in "01000000000000002f0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 45: raw reference tag 106
fn case_45()->bool {
    
    let actual=observe_kind(106);
    let expected=words_from_hex(in "01000000000000002a0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 46: raw reference tag 109
fn case_46()->bool {
    
    let actual=observe_kind(109);
    let expected=words_from_hex(in "01000000000000002d0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 47: raw reference tag 107
fn case_47()->bool {
    
    let actual=observe_kind(107);
    let expected=words_from_hex(in "01000000000000002b0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 48: raw reference tag 108
fn case_48()->bool {
    
    let actual=observe_kind(108);
    let expected=words_from_hex(in "01000000000000002c0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 49: raw reference tag 110
fn case_49()->bool {
    
    let actual=observe_kind(110);
    let expected=words_from_hex(in "01000000000000002e0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 50: raw reference tag 105
fn case_50()->bool {
    
    let actual=observe_kind(105);
    let expected=words_from_hex(in "0100000000000000290000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 51: raw reference tag 113
fn case_51()->bool {
    
    let actual=observe_kind(113);
    let expected=words_from_hex(in "0100000000000000310000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 52: raw reference tag 114
fn case_52()->bool {
    
    let actual=observe_kind(114);
    let expected=words_from_hex(in "0100000000000000320000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 53: raw reference tag 115
fn case_53()->bool {
    
    let actual=observe_kind(115);
    let expected=words_from_hex(in "0100000000000000330000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 54: raw reference tag 116
fn case_54()->bool {
    
    let actual=observe_kind(116);
    let expected=words_from_hex(in "0100000000000000340000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 55: raw reference tag 10
fn case_55()->bool {
    
    let actual=observe_kind(10);
    let expected=words_from_hex(in "01000000000000000a0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 56: raw reference tag 128
fn case_56()->bool {
    
    let actual=observe_kind(128);
    let expected=words_from_hex(in "0100000000000000c00000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 57: raw reference tag 191
fn case_57()->bool {
    
    let actual=observe_kind(191);
    let expected=words_from_hex(in "0100000000000000ff0000000000000001000000000000003f00000000000000");
    same_words(in actual,in expected)
}

// case 58: raw reference tag 192
fn case_58()->bool {
    
    let actual=observe_kind(192);
    let expected=words_from_hex(in "0100000000000000c00000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 59: raw reference tag 255
fn case_59()->bool {
    
    let actual=observe_kind(255);
    let expected=words_from_hex(in "0100000000000000ff0000000000000001000000000000003f00000000000000");
    same_words(in actual,in expected)
}

// case 60: raw reference tag 80
fn case_60()->bool {
    
    let actual=observe_kind(80);
    let expected=words_from_hex(in "0100000000000000100000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 61: raw reference tag 95
fn case_61()->bool {
    
    let actual=observe_kind(95);
    let expected=words_from_hex(in "01000000000000001f0000000000000001000000000000000f00000000000000");
    same_words(in actual,in expected)
}

// case 62: raw reference tag 16
fn case_62()->bool {
    
    let actual=observe_kind(16);
    let expected=words_from_hex(in "0100000000000000100000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 63: raw reference tag 31
fn case_63()->bool {
    
    let actual=observe_kind(31);
    let expected=words_from_hex(in "01000000000000001f0000000000000001000000000000000f00000000000000");
    same_words(in actual,in expected)
}

// case 64: raw reference tag 96
fn case_64()->bool {
    
    let actual=observe_kind(96);
    let expected=words_from_hex(in "0100000000000000200000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 65: raw reference tag 103
fn case_65()->bool {
    
    let actual=observe_kind(103);
    let expected=words_from_hex(in "0100000000000000270000000000000001000000000000000700000000000000");
    same_words(in actual,in expected)
}

// case 66: raw reference tag 32
fn case_66()->bool {
    
    let actual=observe_kind(32);
    let expected=words_from_hex(in "0100000000000000200000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 67: raw reference tag 39
fn case_67()->bool {
    
    let actual=observe_kind(39);
    let expected=words_from_hex(in "0100000000000000270000000000000001000000000000000700000000000000");
    same_words(in actual,in expected)
}

// case 68: raw reference tag 104
fn case_68()->bool {
    
    let actual=observe_kind(104);
    let expected=words_from_hex(in "0000000000000000680000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 69: function canonical index zero
fn case_69()->bool {
    
    let actual=observe_sig(0,127,10,12,2,15,17,0);
    let expected=words_from_hex(in "c00000000000000002000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 70: function canonical last encodable
fn case_70()->bool {
    
    let actual=observe_sig(63,127,10,12,2,15,17,1);
    let expected=words_from_hex(in "ff0000000000000003000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 71: canonical beyond reference mask falls back
fn case_71()->bool {
    
    let actual=observe_sig(64,127,10,12,2,15,17,2);
    let expected=words_from_hex(in "300000000000000005000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 72: missing canonical falls back
fn case_72()->bool {
    
    let actual=observe_sig(18446744073709551615,64,10,12,2,15,17,3);
    let expected=words_from_hex(in "300000000000000006000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 73: continuation excluded
fn case_73()->bool {
    
    let actual=observe_sig(0,5,0,3,1,5,6,1);
    let expected=words_from_hex(in "c00000000000000005000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 74: yield result excluded
fn case_74()->bool {
    
    let actual=observe_sig(3,4,0,2,0,7,9,1);
    let expected=words_from_hex(in "c30000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 75: aggregate comparable
fn case_75()->bool {
    
    let actual=observe_sig(4,8,5,9,4,20,20,3);
    let expected=words_from_hex(in "c40000000000000007000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 76: raw wrapped value position
fn case_76()->bool {
    
    let actual=observe_sig(2,7,20,6,1,5,7,0);
    let expected=words_from_hex(in "c200000000000000f2ffffffffffffff0100000000000000");
    same_words(in actual,in expected)
}
// case 77: raw wrapped offset must not compare external to internal binder
fn case_77()->bool {
    let raw=words_from_hex(in "");
    let actual=observe_pair(128,129,18446744073709551615,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 78: raw nonnull abstract function reference
fn case_78()->bool {
    let actual=observe_kind(48);
    let expected=words_from_hex(in "0100000000000000300000000000000000000000000000000000000000000000");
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
    if !case_57(){return 157;}
    if !case_58(){return 158;}
    if !case_59(){return 159;}
    if !case_60(){return 160;}
    if !case_61(){return 161;}
    if !case_62(){return 162;}
    if !case_63(){return 163;}
    if !case_64(){return 164;}
    if !case_65(){return 165;}
    if !case_66(){return 166;}
    if !case_67(){return 167;}
    if !case_68(){return 168;}
    if !case_69(){return 169;}
    if !case_70(){return 170;}
    if !case_71(){return 171;}
    if !case_72(){return 172;}
    if !case_73(){return 173;}
    if !case_74(){return 174;}
    if !case_75(){return 175;}
    if !case_76(){return 176;}
    if !case_77(){return 177;}
    if !case_78(){return 178;}
    42
}

```

## Full effectful group source fixture

```vesper
pub const CONT_REF: u8 = 1;

pub const NULLABLE_CONT: u8 = 2;

pub const YIELD_RESULTS: u8 = 4;

pub const CONT_TYPE: u8 = 5;

pub const MULTI_RESULT: u8 = 6;

pub const ARRAY_TYPE: u8 = 7;

pub const STRUCT_TYPE: u8 = 8;

pub const BOTTOM_REF: u8 = 10;

pub const TYPED_FUNC: u8 = 0x80;

pub const NON_NULL_TYPED: u8 = 0xc0;

pub const TYPE_INDEX_MASK: u8 = 0x3f;

const ABSTRACT_NULLABLE: u8 = 0x40;

const STRUCT_REF: u8 = 0x10;

const STRUCT_INDEX_MASK: u8 = 0x0f;

const STRUCT_KIND_MASK: u8 = 0xb0;

const ARRAY_REF: u8 = 0x20;

const ARRAY_INDEX_MASK: u8 = 0x07;

const ARRAY_KIND_MASK: u8 = 0xb8;

pub const MAX_TYPES: u64 = 128;

pub const INVALID: u64 = 1;

pub const LINK_ERROR: u64 = 2;

pub const FUNCREF: u8 = 0x70;

pub const EXTERNREF: u8 = 0x6f;

pub const ARRAYREF: u8 = 0x6a;

pub const ANYREF: u8 = 0x6e;

pub const EQREF: u8 = 0x6d;

pub const STRUCTREF: u8 = 0x6b;

pub const I31REF: u8 = 0x6c;

pub const EXNREF: u8 = 0x69;

pub const NULLREF: u8 = 0x71;

pub const NULLFUNCREF: u8 = 0x73;

pub const NULLEXTERNREF: u8 = 0x72;

pub const NULLEXNREF: u8 = 0x74;

pub const EMPTY: u8 = 64;

pub copy struct Cursor {
    pos: u64,
    end: u64,
}

pub copy struct Signature {
    canonical: Option[u64],
    parent: Option[u64],
    sealed: bool,
    group: Cursor,
    base: u64,
    params: u64,
    result: u8,
    arity: u64,
    returns: Cursor,
}

pub fn reference(t: u8) -> bool {
    t == FUNCREF
        || t == EXTERNREF
        || t == ARRAYREF
        || t == ANYREF
        || t == EQREF
        || t == STRUCTREF
        || t == I31REF
        || t == EXNREF
        || t == NULLREF
        || t == NULLFUNCREF
        || t == NULLEXTERNREF
        || t == NULLEXNREF
}

pub fn subtype(t: u8, expected: u8) -> bool {
    if t == expected || (t == CONT_REF && expected == NULLABLE_CONT) {
        return true;
    }
    if !ref_kind(t) || !ref_kind(expected) {
        return false;
    }
    if t == BOTTOM_REF {
        return true;
    }
    if non_null(expected) == expected && non_null(t) != t {
        return false;
    }
    let a = heap_type(t);
    let b = heap_type(expected);
    a == b
        || (a >= TYPED_FUNC && b == FUNCREF)
        || (a == NULLFUNCREF && (b == FUNCREF || b >= TYPED_FUNC))
        || (a == NULLEXTERNREF && b == EXTERNREF)
        || (a == NULLEXNREF && b == EXNREF)
        || (a == NULLREF
            && (b == ARRAYREF
                || b == STRUCTREF
                || b == ANYREF
                || b == EQREF
                || b == I31REF
                || struct_ref(b)
                || array_ref(b)))
        || (array_ref(a) && b == ARRAYREF)
        || (struct_ref(a) && b == STRUCTREF)
        || ((a == ARRAYREF || a == STRUCTREF || a == I31REF || struct_ref(a) || array_ref(a))
            && (b == ANYREF || b == EQREF))
        || (a == EQREF && b == ANYREF)
}

fn struct_ref(kind: u8) -> bool {
    (kind & STRUCT_KIND_MASK) == STRUCT_REF
}

fn array_ref(kind: u8) -> bool {
    (kind & ARRAY_KIND_MASK) == ARRAY_REF
}

pub fn ref_kind(kind: u8) -> bool {
    reference(kind | ABSTRACT_NULLABLE)
        || kind == BOTTOM_REF
        || kind >= TYPED_FUNC
        || struct_ref(kind)
        || array_ref(kind)
}

fn heap_type(kind: u8) -> u8 {
    if kind >= TYPED_FUNC {
        TYPED_FUNC | (kind & TYPE_INDEX_MASK)
    } else {
        kind | ABSTRACT_NULLABLE
    }
}

pub fn non_null(kind: u8) -> u8 {
    if reference(kind) || struct_ref(kind) || array_ref(kind) {
        kind & TYPE_INDEX_MASK
    } else if kind >= TYPED_FUNC {
        NON_NULL_TYPED | kind
    } else {
        kind
    }
}

pub fn function_ref(sig: Signature) -> u8 {
    match sig.canonical {
        Option::Some(canonical) if canonical <= widen_u64(TYPE_INDEX_MASK) => {
            NON_NULL_TYPED | wrapping_u8(canonical)
        }
        _ => non_null(FUNCREF),
    }
}

pub fn indexed_kind(kind: u8) -> Option[u64] {
    if kind >= TYPED_FUNC {
        Option::Some(widen_u64(kind & TYPE_INDEX_MASK))
    } else if struct_ref(kind) {
        Option::Some(widen_u64(kind & STRUCT_INDEX_MASK))
    } else if array_ref(kind) {
        Option::Some(widen_u64(kind & ARRAY_INDEX_MASK))
    } else {
        Option::None
    }
}

pub fn mapped_type(in mapped: Slice[Option[u64]], i: u64) -> Option[u64] {
    match mapped.try_get(i) {
        Option::Some(entry) => entry,
        Option::None => Option::None,
    }
}

pub fn translated(in mapped: Slice[Option[u64]], x: Option[u64]) -> Option[u64] {
    match x {
        Option::Some(at) => mapped_type(in mapped, at),
        Option::None => Option::None,
    }
}

fn matching_kind(a: u8, b: u8, left: Cursor, right: Cursor, in mapped: Slice[Option[u64]]) -> bool {
    match indexed_kind(a) {
        Option::None => a == b,
        Option::Some(x) => match indexed_kind(b) {
            Option::None => a == b,
            Option::Some(y) => matching_index(a, b, x, y, left, right, in mapped),
        },
    }
}

fn matching_index(
    a: u8,
    b: u8,
    x: u64,
    y: u64,
    left: Cursor,
    right: Cursor,
    in mapped: Slice[Option[u64]],
) -> bool {
    if (non_null(a) == a) != (non_null(b) == b) {
        return false;
    }
    if x >= left.pos || y >= right.pos {
        return x >= left.pos && y >= right.pos && x -% left.pos == y -% right.pos;
    }
    if mapped.len() > 0 {
        return mapped_type(in mapped, x) == Option::Some(y);
    }
    x == y
}

fn value_position(sig: Signature, i: u64) -> u64 {
    if i < sig.arity {
        sig.params -% sig.base +% i
    } else {
        sig.returns.pos -% sig.base +% (i -% sig.arity)
    }
}

fn comparable(sig: Signature) -> bool {
    sig.result != CONT_TYPE && sig.result != YIELD_RESULTS
}
pub fn type_at(in types: Slice[Signature], n: u64) -> Signature eff [Fail[u64]] {
    match types.try_get(n) {
        Option::Some(t) => t,
        Option::None => Fail::raise(INVALID),
    }
}

pub fn known(x: Option[u64]) -> u64 eff [Fail[u64]] {
    match x {
        Option::Some(value) => value,
        Option::None => Fail::raise(INVALID),
    }
}

fn matching_group(
    in source: Slice[Signature],
    in left: Slice[u8],
    a: Cursor,
    in target: Slice[Signature],
    in right: Slice[u8],
    b: Cursor,
    in mapped: Slice[Option[u64]],
) -> bool eff [Fail[u64]] {
    if a.end -% a.pos != b.end -% b.pos {
        return false;
    }
    for i in 0..a.end -% a.pos {
        let x = type_at(in source, a.pos +% i);
        let y = type_at(in target, b.pos +% i);
        let results = x.returns.end -% x.returns.pos;
        if !comparable(x)
            || !comparable(y)
            || x.sealed != y.sealed
            || x.parent.is_none() != y.parent.is_none()
            || (x.result == STRUCT_TYPE) != (y.result == STRUCT_TYPE)
            || (x.result == ARRAY_TYPE) != (y.result == ARRAY_TYPE)
            || x.arity != y.arity
            || results != y.returns.end -% y.returns.pos
        {
            return false;
        }
        if let Option::Some(first) = x.parent {
            if let Option::Some(second) = y.parent {
                // A recursive supertype is bound by this group. Its index
                // can coincide numerically with an earlier, external type.
                if (first >= a.pos) != (second >= b.pos) {
                    return false;
                }
                let expected = if first >= a.pos {
                    Option::Some(b.pos +% (first -% a.pos))
                } else {
                    match mapped.try_get(first) {
                        Option::Some(entry) => entry,
                        Option::None => Option::Some(first),
                    }
                };
                if expected != Option::Some(second) {
                    return false;
                }
            }
        }
        for p in 0..x.arity +% results {
            let t = left.try_get(value_position(x, p)).unwrap_or(EMPTY);
            let u = right.try_get(value_position(y, p)).unwrap_or(EMPTY);
            if !matching_kind(t, u, a, b, in mapped) {
                return false;
            }
        }
    }
    true
}

fn find_group(
    in source: Slice[Signature],
    in left: Slice[u8],
    group: Cursor,
    in target: Slice[Signature],
    in right: Slice[u8],
    limit: u64,
    in mapped: Slice[Option[u64]],
) -> Option[u64] eff [Fail[u64]] {
    let mut i: u64 = 0;
    while i < limit {
        let prior = type_at(in target, i);
        if prior.canonical == Option::Some(i)
            && matching_group(
                in source,
                in left,
                group,
                in target,
                in right,
                prior.group,
                in mapped,
            )
        {
            return Option::Some(i);
        }
        i = prior.group.end;
    }
    Option::None
}

pub fn type_map(
    in source: Slice[Signature],
    in left: Slice[u8],
    in target: Slice[Signature],
    in right: Slice[u8],
) -> ChunkSeq[Option[u64]] eff [Fail[u64]] {
    let mut mapped = ChunkSeq::new[Option[u64]]();
    while mapped.len() < source.len() {
        let first = type_at(in source, mapped.len());
        let group = first.group;
        let canonical = known(first.canonical);
        let base = if canonical < group.pos {
            mapped_type(in mapped.as_slice(), canonical)
        } else {
            find_group(
                in source,
                in left,
                group,
                in target,
                in right,
                target.len(),
                in mapped.as_slice(),
            )
        };
        for i in group.pos..group.end {
            mapped.push(match base {
                Option::Some(at) => Option::Some(at +% (i -% group.pos)),
                Option::None => Option::None,
            });
        }
    }
    mapped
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

const NO_ID: u64 = 18446744073709551615;
fn maybe_id(v:u64)->Option[u64] { if v==NO_ID {Option::None}else{Option::Some(v)} }
fn bool_word(b:bool)->u64 { if b {1}else{0} }
fn optional_words(inout obs:ChunkSeq[u64],v:Option[u64]) {
    match v { Option::Some(x)=>{obs.push(1);obs.push(x);}, Option::None=>{obs.push(0);obs.push(0);}, }
}
fn maps(in raw:Slice[u64])->ChunkSeq[Option[u64]] {
    let mut r=ChunkSeq::new[Option[u64]]();
    for x in raw {r.push(maybe_id(x));}
    r
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i).unwrap_or(0)!=b.try_get(i).unwrap_or(0){return false;}}
    true
}

const SIGNATURE_WORDS:u64=11;
fn signature_rows(in rows:Slice[u64])->ChunkSeq[Signature] {
    let mut r=ChunkSeq::new[Signature]();
    for i in 0..(rows.len()/SIGNATURE_WORDS) {
        let at=i*%SIGNATURE_WORDS;
        r.push(Signature {
            canonical:maybe_id(rows.try_get(at).unwrap_or(NO_ID)),
            parent:maybe_id(rows.try_get(at+%1).unwrap_or(NO_ID)),
            sealed:rows.try_get(at+%2).unwrap_or(0)!=0,
            group:Cursor {pos:rows.try_get(at+%3).unwrap_or(0),end:rows.try_get(at+%4).unwrap_or(0)},
            base:rows.try_get(at+%5).unwrap_or(0),
            params:rows.try_get(at+%6).unwrap_or(0),
            result:wrapping_u8(rows.try_get(at+%7).unwrap_or(0)),
            arity:rows.try_get(at+%8).unwrap_or(0),
            returns:Cursor {pos:rows.try_get(at+%9).unwrap_or(0),end:rows.try_get(at+%10).unwrap_or(0)},
        });
    }
    r
}
fn observe_map(in raw_a:Slice[u64],in left:Slice[u8],in raw_b:Slice[u64],in right:Slice[u8])->ChunkSeq[u64] {
    let source=signature_rows(in raw_a);
    let target=signature_rows(in raw_b);
    handle Fail[u64] in {
        let mapped=type_map(in source.as_slice(),in left,in target.as_slice(),in right);
        let mut obs=ChunkSeq::new[u64]();
        obs.push(0);
        obs.push(mapped.len());
        for x in mapped {optional_words(inout obs,x);}
        obs
    } with {
        return obs => obs,
        raise(code,_) => {
            let mut obs=ChunkSeq::new[u64]();
            obs.push(code);
            obs.push(0);
            obs
        },
    }
}
fn observe_group(in raw_a:Slice[u64],in left:Slice[u8],a0:u64,a1:u64,in raw_b:Slice[u64],in right:Slice[u8],b0:u64,b1:u64,in raw:Slice[u64])->ChunkSeq[u64] {
    let source=signature_rows(in raw_a);
    let target=signature_rows(in raw_b);
    let mapped=maps(in raw);
    handle Fail[u64] in {
        let ok=matching_group(in source.as_slice(),in left,Cursor {pos:a0,end:a1},in target.as_slice(),in right,Cursor {pos:b0,end:b1},in mapped.as_slice());
        let mut obs=ChunkSeq::new[u64]();
        obs.push(0);
        obs.push(bool_word(ok));
        obs
    } with {
        return obs => obs,
        raise(code,_) => {
            let mut obs=ChunkSeq::new[u64]();
            obs.push(code);
            obs.push(0);
            obs
        },
    }
}

// case 0: empty source
fn case_0()->bool {
    let raw_a=words_from_hex(in "");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: empty target
fn case_1()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "");
    let right=bytes_from_hex(in "");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: one identical function result
fn case_2()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: mismatching result
fn case_3()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7e");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: find later matching group
fn case_4()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f00000000000000000000000000000001000000000000000200000000000000");
    let right=bytes_from_hex(in "7e7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 5: first canonical match selected
fn case_5()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f00000000000000000000000000000001000000000000000200000000000000");
    let right=bytes_from_hex(in "7f7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: source canonical alias reuses earlier match
fn case_6()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000000000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f00000000000000000000000000000001000000000000000200000000000000");
    let left=bytes_from_hex(in "7f7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f00000000000000000000000000000001000000000000000200000000000000");
    let right=bytes_from_hex(in "7e7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000010000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 7: source alias retains missing map
fn case_7()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000000000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f00000000000000000000000000000001000000000000000200000000000000");
    let left=bytes_from_hex(in "7f7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7e");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: target alias skipped rather than selected
fn case_8()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000000000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f000000000000000000000000000000010000000000000002000000000000000200000000000000ffffffffffffffff010000000000000002000000000000000300000000000000000000000000000000000000000000007f00000000000000000000000000000002000000000000000300000000000000");
    let right=bytes_from_hex(in "7e7f7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 9: relative recursive two-member group shifts
fn case_9()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff0100000000000000010000000000000003000000000000000000000000000000010000000000000040000000000000000100000000000000000000000000000000000000000000000200000000000000ffffffffffffffff010000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e8281");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000010000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 10: group differs at second binder
fn case_10()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff0100000000000000010000000000000003000000000000000000000000000000010000000000000040000000000000000100000000000000000000000000000000000000000000000200000000000000ffffffffffffffff010000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e8282");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: group nullability mismatch
fn case_11()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff0100000000000000010000000000000003000000000000000000000000000000010000000000000040000000000000000100000000000000000000000000000000000000000000000200000000000000ffffffffffffffff010000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7ec281");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: group second member sealed mismatch
fn case_12()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff0100000000000000010000000000000003000000000000000000000000000000010000000000000040000000000000000100000000000000000000000000000000000000000000000200000000000000ffffffffffffffff000000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e8281");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: recursive parent shifts by binder
fn case_13()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff01000000000000000000000000000000020000000000000000000000000000000000000000000000400000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff01000000000000000100000000000000030000000000000000000000000000000100000000000000400000000000000001000000000000000000000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e8281");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000010000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 14: recursive parent vs external refused
fn case_14()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff01000000000000000000000000000000020000000000000000000000000000000000000000000000400000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff01000000000000000100000000000000030000000000000000000000000000000100000000000000400000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e8281");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: parent missing on one side refused
fn case_15()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff01000000000000000000000000000000020000000000000000000000000000000000000000000000400000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff0100000000000000010000000000000003000000000000000000000000000000010000000000000040000000000000000100000000000000000000000000000000000000000000000200000000000000ffffffffffffffff010000000000000001000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e8281");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 16: external reference translated using earlier source match
fn case_16()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f80");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f000000000000000000000000000000010000000000000002000000000000000200000000000000ffffffffffffffff010000000000000002000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e7f81");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000010000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 17: external prior missing prevents later match
fn case_17()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f80");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e80");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: wrong external mapped reference
fn case_18()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f80");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f000000000000000000000000000000010000000000000002000000000000000200000000000000ffffffffffffffff010000000000000002000000000000000300000000000000000000000000000002000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e7f80");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 19: missing source canonical fails closed
fn case_19()->bool {
    let raw_a=words_from_hex(in "ffffffffffffffffffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 20: invalid target row demanded by matching group
fn case_20()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "81");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: continuation result not comparable
fn case_21()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: yield result not comparable
fn case_22()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: struct versus array form mismatch
fn case_23()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000800000000000000020000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f00");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000700000000000000020000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7f00");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 24: struct field mutability mismatch
fn case_24()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000800000000000000020000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f00");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000800000000000000020000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7f01");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 25: different arity
fn case_25()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000004000000000000000020000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 26: different result count
fn case_26()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 27: value positions obey each base
fn case_27()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000001000000000000000a000000000000000c000000000000007f0000000000000001000000000000000e000000000000000f00000000000000");
    let left=bytes_from_hex(in "00007e007f0000000000000000007e");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000140000000000000015000000000000007f00000000000000010000000000000017000000000000001800000000000000");
    let right=bytes_from_hex(in "007e007f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 28: raw missing parameter defaults to EMPTY on both sides
fn case_28()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000004000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000004000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 29: empty group equality vacuous
fn case_29()->bool {
    let raw_a=words_from_hex(in "");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "");
    let right=bytes_from_hex(in "");
    let raw=words_from_hex(in "");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),0,0,in raw_b.as_slice(),in right.as_slice(),0,0,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 30: mismatched group size
fn case_30()->bool {
    let raw_a=words_from_hex(in "");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7f");
    let raw=words_from_hex(in "");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),0,0,in raw_b.as_slice(),in right.as_slice(),0,1,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 31: missing source row fails
fn case_31()->bool {
    let raw_a=words_from_hex(in "");
    let left=bytes_from_hex(in "");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7f");
    let raw=words_from_hex(in "");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),0,1,in raw_b.as_slice(),in right.as_slice(),0,1,in raw.as_slice());
    let expected=words_from_hex(in "01000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 32: raw matching reference families by relative binder
fn case_32()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "8180");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000000000000000000002000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000100000000000000ffffffffffffffff010000000000000000000000000000000200000000000000000000000000000001000000000000004000000000000000010000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "5150");
    let raw=words_from_hex(in "");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),0,2,in raw_b.as_slice(),in right.as_slice(),0,2,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 33: external parent mapping explicit
fn case_33()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f0000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f0000000000000000000000000000000100000000000000020000000000000002000000000000000100000000000000010000000000000002000000000000000300000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e7f");
    let raw=words_from_hex(in "0100000000000000");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),1,2,in raw_b.as_slice(),in right.as_slice(),2,3,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 34: external parent explicit missing fails
fn case_34()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f0000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000001000000000000000100000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007f0000000000000000000000000000000100000000000000020000000000000002000000000000000100000000000000010000000000000002000000000000000300000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e7f");
    let raw=words_from_hex(in "ffffffffffffffff");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),1,2,in raw_b.as_slice(),in right.as_slice(),2,3,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 35: raw external parent missing map row falls back same index
fn case_35()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f0000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7e");
    let raw=words_from_hex(in "");
    let actual=observe_group(in raw_a.as_slice(),in left.as_slice(),1,2,in raw_b.as_slice(),in right.as_slice(),1,2,in raw.as_slice());
    let expected=words_from_hex(in "00000000000000000100000000000000");
    same_words(in actual,in expected)
}
// case 36: raw struct versus function shape with otherwise equal rows
fn case_36()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000800000000000000020000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f00");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000004000000000000000020000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7f00");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 37: raw array versus function shape with otherwise equal rows
fn case_37()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000000700000000000000020000000000000000000000000000000000000000000000");
    let left=bytes_from_hex(in "7f00");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000004000000000000000020000000000000000000000000000000000000000000000");
    let right=bytes_from_hex(in "7f00");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 38: raw canonical alias payload differs but reuses prior map
fn case_38()->bool {
    let raw_a=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000001000000000000000000000000000000ffffffffffffffff010000000000000001000000000000000200000000000000000000000000000000000000000000007e00000000000000000000000000000001000000000000000200000000000000");
    let left=bytes_from_hex(in "7f7e");
    let raw_b=words_from_hex(in "0000000000000000ffffffffffffffff010000000000000000000000000000000100000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000100000000000000");
    let right=bytes_from_hex(in "7f");
    let actual=observe_map(in raw_a.as_slice(),in left.as_slice(),in raw_b.as_slice(),in right.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000000000000000000001000000000000000000000000000000");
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
    42
}

```
