# Chapter 1 item 21 — suffix spelling, boundary and width from actual source bytes

Refs #7802 (item 21 only). This fills the suffix-recognition subchain between the source byte buffer and the width/sign inputs used by the already-checked range theorem. It does not close item 21: lexer dispatch for arbitrary token streams, wide digit-folding loop, contextual grammar, recovery, export and execution remain separate.

Complete unchanged source definitions from `packages/vesper-front/src/util.ves` (main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`, source blob `f07dd46819000e9623d793d37c35292d86efe3a1`; exact file matched main at publication). The earlier #12048 changes wide accumulation; this proof does not extract the stale wide loop and is disjoint from that PR's suffix-independent source changes. Existing #11943/LiteralTokens covers plain integer spans, word decode and the width-range theorem; this new proof lives separately and makes no owner-gate changes.

## End-to-end suffix subchain

Actual normal emitted finite functions are specialized to Option (outer some is successful finite computation). At each suffix probe position pos assume pos.toNat+9 < 2^64, so the examined byte indices do not wrap. For the search window assume start≤last and last.toNat+9<2^64. The fast byte read requires eight available bytes; the slow branch uses the actual default-zero byte read beyond the array. When the caller supplies valid token bounds (last≤source length), any recognized ending spelling uses actual in-bounds bytes, since every spelling byte is nonzero. These are explicit premises, not a claim about every parser input.

* `slow_loop`, `slow_entry`, `word_entry`: actual slow word pack and branch selection agree with exact finite model; no replacement of the fast read.
* `byte_widen`, `byte_read`, `pack2_exact`, `pack3_exact`, `pack4_exact`, `mask2`, `mask3`, `mask4`, `fast_byte`, `fast_pack`, `word2`, `word3`, `word4`: arbitrary 2/3/4-byte suffix words agree on the actual little-endian masked fast path and padded slow path. The mask proofs use kernel-checked bit extensionality and finite constant checks, not native BV axioms.
* `packed2_eq`, `packed3_eq`, `packed4_eq`, `suffix_end_packed`, `suffix_end_exact`: the actual recognizer picks exactly a byte spelling with prefix i/u and one of 8,16,32,64,128,size, otherwise leaves pos unchanged. The result is an end position, not an assertion of a following token delimiter. Sufficient fuel ≥64.
* `suffix_start_loop`, `suffix_start_entry`, `first_suffix_minimum`, `suffix_window_bound`: actual parser's backward-window search checks in ascending order at most five positions and returns the earliest ending match or last if no candidate matches. The exact finite budget is `extra+70+5*(last.toNat-(suffixWindow start last).toNat)`.
* `kind_bits_exact`, `suffix_kind`, `suffix_width_choices`, `suffix_chain`: selected ending spelling determines exact width 8/16/32/64/128 (size→64 in the actual source) and prefix i or u. The actual parser tests signedness by `byte(src,at)==105`. The composed theorem connects the emitted start search to the exact width and prefix of a nonempty selected suffix.
* `float_suffix_exact`: emitted competing float suffix recognizer recognizes exactly f32 or f64 from the same actual byte-read chain.

The existing `Vesper.DecisionCorrespondence.suffixed_literal_matches_checker` and `suffixed_literal_fits_iff_in_range` in [LiteralTokens.lean](LiteralTokens.lean) take a supplied width and high/low magnitude. The new `suffix_chain` and `suffix_width_choices` supply the width and signed/unsigned distinction from actual source suffix bytes under the stated bounds: instantiate the existing IntWidth corresponding to that width and `byte==105`. This is the precise interface between the proof slices; the existing range theorem still requires faithful high/low magnitude, negation and source-site selection. This PR does **not** claim a jointly imported/kernel-checked theorem combining both extraction modules, nor proof of the source parser's complete `suffixed_int_fits` path.

Thirty audited symbolic/source-model statements and fifteen concrete controls passed Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`); all 45 axiom reports standard only (propext, Classical.choice, Quot.sound, or subset); no sorryAx or native-check axioms. Optimized normal extraction only, no no-opt equivalence claim.

## Additional actual CLI controls

On the same pinned CLI, 11 focused single-file expression cases inspired by closed [#8721](https://github.com/robot-head/vesper/issues/8721) ran with `vesper check FILE --json`. Each input was `fn main() -> TYPE { LITERAL }` followed by newline. Two accepted with [] and exit 0; nine rejected with exactly E0002 `integer literal outside the range of TYPE`, exit 1 and one syntax error:

| Type | Literal | Expected and observed |
|---|---|---|
| u8 | 255u8 | accepted |
| u8 | 256u8 | E0002 |
| u8 | -1u8 | E0002 |
| i8 | -128i8 | accepted |
| i8 | 128i8 | E0002 |
| i8 | -129i8 | E0002 |
| u8 | 0x100u8 | E0002 |
| i16 | 32768i16 | E0002 |
| i32 | 2147483648i32 | E0002 |
| i64 | 9223372036854775808i64 | E0002 |
| i128 | 170141183460469231731687303715884105728i128 | E0002 |

These are observed source boundary tests, not all 19 historical replay rows and not arbitrary AST pattern/site correspondence. No rebuilt compiler/backend claim. The kernel's fifteen byte controls include the hex suffix, long and invalid suffix, available-eight-byte fast path, float competitor and integer rejection of a float suffix.

## Replay

Official Linux bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`, archive SHA-256 `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`. Copy source below including its final blank line into IntegerSuffix.ves in scratch with IntegerSuffixProof.lean.

```sh
vesper check IntegerSuffix.ves
vesper emit IntegerSuffix.ves --emit lean -o IntegerSuffixExtract.lean
lean -o IntegerSuffixExtract.olean IntegerSuffixExtract.lean
LEAN_PATH=. lean IntegerSuffixProof.lean
```

Exact SHA-256:
* IntegerSuffix.ves `0014db1c861ebf7effbb8f6b2e0815ec3b611182eca8d1a8cbbf2a421713f12c`
* IntegerSuffixExtract.lean `039482e5e653ef3613f95ace0a1c166ab78a7b9875f3595d09a0583e08ed5fd5`
* IntegerSuffixProof.lean `e660b750c8f39f95b56a959a7dfd3e658b6fbc4f2d05a2ec4647c5e87a34c840`

```vesper
const BYTE_SPELLING_BYTES: u64 = 2;
const NARROW_SPELLING_BYTES: u64 = 3;
const WIDE_SPELLING_BYTES: u64 = 4;
const BYTE_KIND_BITS: u64 = 8;
const HALF_KIND_BITS: u64 = 16;
const WORD_KIND_BITS: u64 = 32;
const LONG_KIND_BITS: u64 = 64;
const WIDE_KIND_BITS: u64 = 128;
const SPELLS_ONE: u8 = 49;
const SPELLS_THREE: u8 = 51;

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn inc(x: u64) -> u64 {
    x +% 1
}

pub fn byte(in s: Slice[u8], i: u64) -> u8 {
    match s.try_get(i) {
        Option::Some(b) => b,
        Option::None => 0,
    }
}

pub fn narrow(x: u64) -> u32 {
    wrapping_u32(x)
}

pub fn shl(x: u64, s: u32) -> u64 {
    x <<% s
}

fn word_slow(in b: Slice[u8], at: u64, len: u64) -> u64 {
    let mut w: u64 = 0;
    for i in 0..len {
        w = w | shl(widen_u64(byte(in b, add(at, i))), narrow(shl(i, 3)));
    }
    w
}

pub fn word_at(in b: Slice[u8], at: u64, len: u64) -> u64 {
    if len >= 8 {
        return match b.try_read_u64_le(at) {
            Option::Some(w) => w,
            Option::None => word_slow(in b, at, 8),
        };
    }
    match b.try_read_u64_le(at) {
        Option::Some(w) => w & (shl(1, narrow(shl(len, 3))) -% 1),
        Option::None => word_slow(in b, at, len),
    }
}

pub fn integer_suffix_end(in src: Slice[u8], at: u64) -> u64 {
    let prefix = byte(in src, at);
    let signed_prefix: u8 = 105;
    let unsigned_prefix: u8 = 117;
    if prefix != signed_prefix && prefix != unsigned_prefix {
        return at;
    }
    let next = inc(at);
    let eight: u8 = 56;
    if byte(in src, next) == eight {
        return add(at, 2);
    }
    let pair = word_at(in src, next, 2);
    let sixty_four: u64 = 0x3436;
    let thirty_two: u64 = 0x3233;
    let sixteen: u64 = 0x3631;
    if pair == sixty_four || pair == thirty_two || pair == sixteen {
        return add(at, 3);
    }
    let triple = word_at(in src, next, 3);
    let one_twenty_eight: u64 = 0x383231;
    if triple == one_twenty_eight {
        return add(at, 4);
    }
    let size = word_at(in src, next, 4);
    let machine_width: u64 = 0x657a6973;
    if size == machine_width {
        add(at, 5)
    } else {
        at
    }
}

pub fn integer_suffix_start(in src: Slice[u8], start: u64, end: u64) -> u64 {
    let max_width: u64 = 5;
    let last = if end < add(start, max_width) {
        start
    } else {
        end -% max_width
    };
    for at in last..end {
        if integer_suffix_end(in src, at) == end {
            return at;
        }
    }
    end
}

pub fn integer_kind_bits(in src: Slice[u8], at: u64, end: u64) -> u64 {
    let len = end -% at;
    if len == BYTE_SPELLING_BYTES {
        BYTE_KIND_BITS
    } else if len == NARROW_SPELLING_BYTES {
        let digit = byte(in src, inc(at));
        if digit == SPELLS_ONE {
            HALF_KIND_BITS
        } else if digit == SPELLS_THREE {
            WORD_KIND_BITS
        } else {
            LONG_KIND_BITS
        }
    } else if len == WIDE_SPELLING_BYTES {
        WIDE_KIND_BITS
    } else {
        LONG_KIND_BITS
    }
}

pub fn float_suffix_end(in src: Slice[u8], at: u64) -> u64 {
    let suffix = word_at(in src, at, 3);
    let binary32: u64 = 0x323366;
    let binary64: u64 = 0x343666;
    if suffix == binary32 || suffix == binary64 {
        add(at, 3)
    } else {
        at
    }
}

```

## Actual mutations

Each literal source mutant independently passed Vesper check/normal emit, then Lean compilation. Both negated unchanged concrete observation and changed expected observation passed by kernel reduction; all eight audit reports standard only. No full symbolic mutant replay. Save each modified source as MutNAME.ves, check/emit/compile, then import generated module and copy the obs definition of IntegerSuffixProof.lean into namespace Vesper with maxRecDepth 10000 and maxHeartbeats 2000000. Append these statements and audits, close namespace, run `LEAN_PATH=. lean MutNAMEControl.lean`.

### Prefix

Replace `prefix != signed_prefix && prefix != unsigned_prefix` with `prefix != signed_prefix` (preserve source indentation/newlines).

```sh
vesper check MutPrefix.ves
vesper emit MutPrefix.ves --emit lean -o MutPrefix.lean
lean -o MutPrefix.olean MutPrefix.lean
```

```lean
theorem original_false : ¬ (obs #[50,53,53,117,56] 0 5 = some (3,8,false)) := by decide
theorem changed_witness : obs #[50,53,53,117,56] 0 5 = some (5,64,false) := by decide
#print axioms original_false
#print axioms changed_witness
```

### Pair

Replace `pair == sixty_four || pair == thirty_two || pair == sixteen` with `pair == sixty_four || pair == sixteen` (preserve source indentation/newlines).

```sh
vesper check MutPair.ves
vesper emit MutPair.ves --emit lean -o MutPair.lean
lean -o MutPair.olean MutPair.lean
```

```lean
theorem original_false : ¬ (obs #[49,105,51,50] 0 4 = some (1,32,true)) := by decide
theorem changed_witness : obs #[49,105,51,50] 0 4 = some (4,64,false) := by decide
#print axioms original_false
#print axioms changed_witness
```

### Start

Replace `if integer_suffix_end(in src, at) == end` with `if integer_suffix_end(in src, at) != end` (preserve source indentation/newlines).

```sh
vesper check MutStart.ves
vesper emit MutStart.ves --emit lean -o MutStart.lean
lean -o MutStart.olean MutStart.lean
```

```lean
theorem original_false : ¬ (obs #[50,53,53,117,56] 0 5 = some (3,8,false)) := by decide
theorem changed_witness : obs #[50,53,53,117,56] 0 5 = some (0,64,false) := by decide
#print axioms original_false
#print axioms changed_witness
```

### Bits

Replace `if digit == SPELLS_ONE { HALF_KIND_BITS` with `if digit == SPELLS_ONE { LONG_KIND_BITS (only that returned value)` (preserve source indentation/newlines).

```sh
vesper check MutBits.ves
vesper emit MutBits.ves --emit lean -o MutBits.lean
lean -o MutBits.olean MutBits.lean
```

```lean
theorem original_false : ¬ (obs #[49,117,49,54] 0 4 = some (1,16,false)) := by decide
theorem changed_witness : obs #[49,117,49,54] 0 4 = some (1,64,false) := by decide
#print axioms original_false
#print axioms changed_witness
```

