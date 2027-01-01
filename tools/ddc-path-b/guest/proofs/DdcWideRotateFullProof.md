# Chapter 1 item 24: reference guest full-width logical shifts and rotation

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual scalar-limb implementation
of `shift` and `rotate` in `tools/ddc-path-b/guest/src/wide.ves`.
It extends the zero/word-boundary and count-policy evidence with
arbitrary-bit movement for the internal helper and full rotate.

A Pair represents the rank lo+2^64·hi. For any shift count
0≤n<128, left shift (either sign flag) has rank
(rank·2^n) mod 2^128; each result bit i below 128 is the original
bit i−n if i≥n, otherwise false. Logical unsigned right shift
has rank floor(rank/2^n) and every result bit i is the original
bit i+n, which is false above the represented width.
The proof derives the actual low/high limb paths below, at and
above count64. It uses actual source wrapping 64-bit shift
definitions and natural-number testBit and limb-rank identities.

Rotation takes the raw amount modulo128. If its residue is zero,
the actual source returns the original pair. Otherwise effective
left count n is the residue for left rotation and its complement
128−residue for right rotation. The source combines the two actual
unsigned shifted pairs, yielding rank
(rank·2^n mod 2^128)+floor(rank/2^(128−n)).
The two parts are disjoint (the first aligned to 2^n, the second
below 2^n). Congruent raw amounts modulo128 give the same actual
rotation. No signed arithmetic right-shift theorem, public
checked-count wrapper, general typed extraction, native ABI or
independent build fidelity is claimed.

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
Lean emission byte-identical. Compile the extracted module
`WideRotateFullExtract` in the same module path as
`DdcWideRotateFullProof.lean`; proof and actual concrete controls
expect kernel acceptance with only standard Lean axioms.

Separate actual primary probe `DdcWideRotateFullControl.probe`
is appended verbatim to the scratch Vesper source. It compares
actual pair rank with primary typed u128 wrapping shifts across
all 0..127 counts, left with both sign flags and unsigned right,
and typed rotations at all counts 0..255 and four high raw amounts.
All 64 ordered pairs of eight independent boundary limbs are
included; evaluator with fuel limit 100,000,000 and native expect
42 with 57856 comparisons.

Independent source mutations change each low/high cross-limb
shift count, large-count source limb, rotation count mask,
direction, complementary count or wrapped-half combination.
Each changed source expects check/emission/kernel compilation;
the unchanged matching concrete actual witness expects rejection.
