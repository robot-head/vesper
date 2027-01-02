# Chapter 1 item 24: reference guest scalar leading/trailing zero counts

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns actual total Option-valued Lean
emission of `leading` and `trailing` from
`tools/ddc-path-b/guest/src/word.ves`.

The actual leading loop consumes three fuel units per right-shift
step and three to return; the public emitted entry consumes two.
A natural bit length s is zero exactly when the raw word is zero,
otherwise it satisfies 2^(s−1) ≤ word < 2^s. For an arbitrary
64-bit unsigned input such an s exists with s≤64. The actual
loop starts at count64, decrements on each right shift, and
returns 64−s whenever fuel is at least 3s+5. Thus 197 units suffice
for all input words.

The actual trailing loop likewise consumes three fuel units per
right-shift step and three to return; the nonzero entry consumes
four. Zero input returns 64 directly with three fuel units.
For nonzero inputs there exists s<64 such that the first s
quotients are positive and even, followed by an odd quotient.
This specification implies word=2^s·odd with odd%2=1. The
actual loop starts at count0 and increments for an even low bit,
returning s when fuel is at least 3s+7. Thus 196 units suffice for
all 64-bit inputs. The count does not wrap on these public paths.

The proof is about actual emitted total fuel-indexed definitions,
not about the kernel-opaque partial definitions, popcount, general
typed extraction equivalence, native ABI or independent build
fidelity. Both tight maximum fuel boundaries have concrete
success and one-below-exhaustion controls.

## Replay inputs and expected results

Use the official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input includes exactly the original
declarations of V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK,
V_ADD, V_SUB, V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR,
WORD_BITS, WORD_MASK and SIGN_BIT from
`tools/ddc-path-b/guest/src/lib.ves`, followed by the complete original
`tools/ddc-path-b/guest/src/word.ves` beginning with `const HASH_OFFSET`;
omit the module import. Expected diagnostics are empty, optimized
and nonoptimized extraction byte-identical. The emitted module
`ScalarWordCountExtract` is compiled in the same module path as
`DdcScalarWordCountProof.lean`. The proof expects kernel acceptance,
with only standard Lean axioms.

The actual primary probe `DdcScalarWordCountControl.probe` is
appended verbatim to the scratch Vesper source. Its two operations
compare the actual guest routines to typed primary intrinsics
`leading_zeros_u64` and `trailing_zeros_u64`, covering zero, all
single-bit positions, neighboring patterns, all-ones/alternating
inputs and a fixed xorshift sequence. Expected evaluator and
native result 42 with 2570 comparisons. The independent concrete
emitted controls include exact fuel boundaries.

Source substitutions alter the leading initial count, shift,
decrement and trailing zero special case, low-bit exit, shift
or increment. Each changed source expects checking, emission
and compilation; its corresponding unchanged concrete witness
expects rejection by Lean.
