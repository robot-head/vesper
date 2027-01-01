# Chapter 1 item 24: reference guest scalar bitwise operators

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof connects the actual scalar emitted guest
`word` V_AND, V_OR and V_XOR in
`tools/ddc-path-b/guest/src/word.ves` to their width-limited
bitwise semantics. It is independent of wide bitwise evidence.

## Arbitrary width-limited rank and bit semantics

The actual source admits the internal width k exactly in
1,2,4,8,16,32,64; all other widths return zero/runtime fault.
Write W=2^k. Both source operands are narrowed to unsigned
bit patterns lhs mod W and rhs mod W, regardless of signedness.

For either signedness, every mode word and every incoming fault,
each actual valid-width emitted operator returns the corresponding
bitwise AND, OR or XOR of the narrowed operands, preserving the
incoming fault exactly. The result rank is the corresponding
unbounded natural-number bitwise operation on the original raw
ranks, modulo W; therefore it is below W.

For every natural bit index i<k, the result bit is exactly the
Boolean AND, OR or exclusive-OR of the original operand bits.
For i>=k the result bit is false. These theorems are universally
quantified, rather than only fixed-width or concrete truth-table
tests. They also prove exact independence of mode and signedness
on the entire returned payload/fault pair, commutativity, AND/OR
idempotence, XOR self-to-zero, and actual two-call XOR round-trip
and AND-of-OR absorption under the original width narrowing and
fault threading.

These theorems concern actual emitted scalar operators, not
bitwise NOT, rotate, unrelated arithmetic operators, full typed
source extraction equivalence, native ABI or independent compiler
build fidelity. The primary typed probe uses 8,16,32,64-bit signed
and unsigned types; 1,2,4 are admitted internal guest widths
without a corresponding typed-primary claim.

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
beginning at `const HASH_OFFSET`; omit its module import because
the constants are defined directly.

Expected Vesper diagnostics are empty and optimized/nonoptimized
Lean extraction byte-identical. Compile module
`ScalarWordBitwiseExtract` for proof
`DdcScalarWordBitwiseProof.lean` in the same module search path.
The complete source theorem suite and concrete emitted controls
expect kernel acceptance and standard Lean axioms only.

Separate actual primary probe `DdcScalarWordBitwiseControl.probe`
is appended verbatim to the scratch source. It exercises sixteen
raw boundary patterns per primary typed width, all ordered pairs,
three operators, both signednesses and three mode words. Evaluator
and native expect 42 with count18432. It compares the source output
and exact preserved fault to primary typed bitwise expressions,
not a host model. Concrete emitted controls additionally cover
internal widths, invalid widths, unknown modes, arbitrary incoming
fault and raw upper bits discarded by both operand masks.

Independent genuine source substitutions remove either operand
mask, alter any of the three bitwise operators, wrongly overwrite
fault, add mode-dependent OR/sign-dependent XOR, or misroute AND.
Each altered source separately checks/emits/compiles; the unchanged
corresponding concrete actual witness expects rejection.
