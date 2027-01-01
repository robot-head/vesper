# Chapter 1 item 24: reference guest full-width arithmetic right shift

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns actual signed arithmetic-right
`shift` in `tools/ddc-path-b/guest/src/wide.ves`.
It complements the logical-shift and rotation proof but does not
import it.

A Pair represents unsigned rank lo+2^64·hi. The signed value is
that rank minus 2^128 exactly when its high limb's sign bit is
set (equivalently rank≥2^127). For every helper count 0≤n<128,
actual signed right shift preserves that sign. For every natural
result bit i<128, the result is original bit i+n if i+n<128,
otherwise it is the original sign bit. Bits above the represented
width are false. The actual low/high limb paths below, at and
above count64 use the source's exact 64-bit wrapping shifts and
sign-fill word.

The rank is floor(rank/2^n) plus a high fill of 2^128−2^(128−n)
if negative, otherwise zero. The two quantities occupy disjoint
bit positions: fill is aligned at 2^(128−n), and the quotient is
strictly below that boundary. Decoding the actual result as
signed gives the mathematical floor division of the original
signed value by positive 2^n (Lean integer Euclidean division by
a positive divisor). This is an arbitrary input/count theorem,
not just a boundary or finite-width truth table.

The proof concerns the actual internal signed-right helper under
the explicit count premise, not the public checked-count wrapper,
general typed extraction, native ABI or independent build
fidelity.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input includes the exact original declarations
of V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR, WORD_BITS,
WORD_MASK and SIGN_BIT from `tools/ddc-path-b/guest/src/lib.ves`,
followed by the complete original `tools/ddc-path-b/guest/src/wide.ves`
beginning at `const WIDE_BITS`; omit its module import.
Expected diagnostics are empty and optimized/nonoptimized actual
Lean output byte-identical. Compile the extracted module
`WideSignedShiftExtract` in the same module path as
`DdcWideSignedShiftProof.lean`; proof and emitted concrete controls
expect kernel acceptance with only standard Lean axioms.

Separate actual primary probe `DdcWideSignedShiftControl.probe`
is appended verbatim to the scratch Vesper input. It compares
the actual signed-right pair rank with primary typed
`wrapping_shr_i128` for all 256 ordered combinations of sixteen
boundary limbs and every 0..127 count. Evaluator with fuel limit
100,000,000 and native expect 42 with 32768 comparisons.

Independent source substitutions remove sign fill, choose the
wrong source sign bit or incomplete fill, omit upper-limb fill at
64 or above, or change the small/large complementary fill count.
Each changed source expects check/emission/kernel compilation;
its unchanged corresponding concrete witness expects rejection.
