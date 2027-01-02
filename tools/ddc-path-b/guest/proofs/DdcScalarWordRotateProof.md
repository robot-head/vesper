# Chapter 1 item 24: reference guest scalar rotation

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof connects actual emitted `rotate` in
`tools/ddc-path-b/guest/src/word.ves` to a width-limited rotation
of arbitrary raw input rank. It is independent of the wide and
scalar word dispatch proofs.

The helper operates under the width premise k ∈ {1,2,4,8,16,32,64};
it does not itself reject invalid widths. Write W=2^k, a=raw mod W,
m=amount mod k. For m=0, the actual result is a. Otherwise write
n=m for left rotation and n=k−m for right rotation. The result
rank is (a·2^n mod W) + floor(a/2^(k−n)).
The two shifted portions are nonoverlapping: the high portion is
aligned to 2^n and the low portion is strictly below 2^n. The
result is below W; narrowing the input twice changes nothing,
and congruent amounts modulo k give the same actual result.

This proof concerns the actual pure scalar rotation helper under
the valid-width premise. It does not establish validation or error
behavior for invalid widths, typed-source-to-guest translation,
wide rotation, native ABI or independent build fidelity.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input includes exactly the original declarations
of V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR, WORD_BITS,
WORD_MASK and SIGN_BIT from `tools/ddc-path-b/guest/src/lib.ves`,
followed by the complete original `tools/ddc-path-b/guest/src/word.ves`
beginning at `const HASH_OFFSET`; omit the module import.
Expected diagnostics are empty and optimized/nonoptimized
Lean output is byte-identical. Compile module
`ScalarWordRotateExtract` in the same module search path as
`DdcScalarWordRotateProof.lean`; the proof and emitted controls
expect kernel acceptance and only standard Lean axioms.

The actual primary probe `DdcScalarWordRotateControl.probe` is
appended verbatim to the scratch source. It compares primary typed
unsigned 8/16/32/64-bit rotate-left/right operations with the guest
helper, for sixteen boundary input ranks per width, every count
0..2k−1 and four high raw counts. The count narrowing to u32
preserves the residue modulo these widths. Evaluator and native
expect result 42 and count8192. Concrete emitted controls also cover
internal widths 1/2/4 and discarded high input/amount bits.

Independent source substitutions remove input/amount/final masks,
reverse direction, select the wrong second count, omit the wrapped
half, or bypass narrowing for zero amount. Each changed source
should check, emit and compile separately. The unchanged matching
concrete source witness expects rejection from Lean.
