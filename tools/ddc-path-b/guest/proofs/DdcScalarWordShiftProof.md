# Chapter 1 item 24: reference guest scalar shifts

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The standalone proof connects actual emitted scalar guest `word`
V_SHL/V_SHR to full arbitrary-count bit movement and count/fault policy
across admitted widths 1,2,4,8,16,32,64. It is independent of
wide shift proof evidence.

## Count and result semantics

Invalid widths return zero/runtime fault. For allowed width k,
W=2^k and H=2^(k-1), the actual source masks lhs to rank
a=lhs mod W and detects its signed sign bit at H. Unlike the
data operand, the checked count is the full unsigned 64-bit rhs:
V_CHECK rejects exactly rhs>=k with zero payload and overflow fault2.
All other modes (including V_SATURATE and unknown mode values)
accept every count. The actual normalized helper count n equals
rhs mod k because k is a power of two. It is always below k<=64.

The actual left result rank is (a*2^n)%W; no overflow fault follows
from shifted data loss alone. Signed decoded left result is the
canonical width-wrapped mathematical signed product by 2^n.
The unsigned right-shift rank is floor(a/2^n). For signed a with the
sign bit set, its rank is floor(a/2^n) + W − 2^(k−n).
The proof establishes exact original wrapping shift lowering,
sign-fill XOR mask rank and alignment, and absence of overlap
between the filled upper bits and shifted low bits; thus the
actual OR combines them as addition. Both zero count and width−1
count are included in the arbitrary-count result.

The decoded signed right result is the arithmetic floor division
of the signed value by 2^n (not truncation toward zero of negative
values). It is obtained by exact sign restoration and Euclidean
division by the positive power of two. Both directions return ranks
strictly below W. Every accepted shift preserves arbitrary incoming
fault regardless of mode, including saturating mode; it is a shift
with a wrapped count, not saturating integer multiplication.

These are actual emitted scalar source theorems. They do not claim
full typed extraction equivalence, C adapter/native ABI or
independent compiler fidelity. Primary typed comparisons cover
u/i8,16,32,64; internal widths 1,2,4 do not imply language types.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).

The scratch extraction input includes the exact original declarations
of V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR, WORD_BITS,
WORD_MASK and SIGN_BIT from `tools/ddc-path-b/guest/src/lib.ves`,
followed by the complete original `tools/ddc-path-b/guest/src/word.ves`
beginning at `const HASH_OFFSET`. Its import is omitted because
constants are defined directly. Expected source diagnostics are
empty, optimized and unoptimized output byte-identical. The module
`ScalarWordShiftExtract` is compiled for
`DdcScalarWordShiftProof.lean` in the same search path. The source
theorems and actual finite controls expect kernel acceptance and only
standard Lean axioms.

The actual primary probe `DdcScalarWordShiftControl.probe` is appended
verbatim to the scratch source. It exercises sixteen raw boundary
patterns per primary typed width, every normalized shift count and
five additional oversize counts, both directions/signednesses,
three modes, typed checked Fail[ArithOverflow] and payload/fault
comparison. Expected evaluator/native42 and exact count26880.
Actual emitted finite controls additionally cover admitted internal
widths, raw count 2^64−1, narrowed high bits, unknown mode and
full-width checked count before any narrowing.

Independent source substitutions change checked count boundary,
normalization mask, left mask/direction, sign fill condition/mask,
right OR, overflow fault code, or truncate the checked count.
Each altered source checks, emits and its generated module compiles
separately; the unchanged corresponding actual concrete witness
expects rejection.
