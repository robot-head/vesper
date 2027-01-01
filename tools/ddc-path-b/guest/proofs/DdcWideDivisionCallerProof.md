# Chapter 1 item 24: reference guest total wide division caller

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The standalone proof connects the actual total emitted
`wide$fuel` dispatcher for V_DIV and V_REM to the actual
`divide$fuel` wide unsigned magnitude helper in
`tools/ddc-path-b/guest/src/wide.ves`.

## Actual generated route and sufficient fuel

The actual emitted entry and blocks on either division route consume
44 units through the nested division call, leaving fuel-44 for the
helper. The continuation consumes 16 calls after that call; it uses
the same remaining budget, not the helper's remaining spent fuel.
The unsigned helper's proof establishes correctness for any
nonzero divisor at fuel≥1158. Therefore caller fuel≥1202 suffices
on both normal routes, as well as the earlier fault branches.
This is a sufficient bound, not a claim that every smaller fuel fails.

The original two-word input rank is lo + 2^64*hi, below 2^128.
Unsigned decoding uses that rank. Signed decoding subtracts 2^128
when the high sign bit is set, ranging from -2^127 to 2^127-1.
The actual sign extraction and negation are source-linked.
The caller passes exact magnitudes to the unsigned helper and its
selector is true for V_DIV, false for V_REM.

The standalone helper proof derives initial empty-prefix invariant,
preservation of the processed prefix across the actual generated
128-step loop, no cursor or brought-remainder wrap, and Euclidean
div/mod uniqueness at the actual terminal selector. It does not
import other proof files.

## Arithmetic and faults

For an unsigned nonzero divisor, the result rank is exactly the
natural-number quotient or remainder.

For signed operands a and b with nonzero b, quotient uses the
absolute-magnitude quotient and negates exactly when signs differ
(truncation toward zero); remainder uses the absolute-magnitude
remainder and negates exactly when a is negative. The proof derives
the signed result fit bounds. Absolute magnitudes are at most 2^127,
and remainder is strictly below 2^127. A magnitude of 2^127 with
negative restoration is representable as -2^127. The positive
quotient magnitude 2^127 can occur only in the signed minimum/-1
overflow case and is excluded from normal quotient semantics.

The exact actual dispatcher returns a zero payload and runtime
fault 3 for either zero-divisor operation. It returns zero and
overflow fault 2 for signed minimum/-1 quotient only. Remainder in
that case is zero with incoming fault preserved. Normal output
preserves the arbitrary incoming fault. Mode is irrelevant for
both division/remainder routes, including explicit faults.

These are claims about the total Option extraction of the original
wide caller and helper. They do not cover equality with the partial
emitted functions, the C adapter or native ABI, independent
compiler build fidelity, other wide operations or release
acceptance.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).
The extraction input consists of the exact original declarations of
V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR,
WORD_BITS, WORD_MASK and SIGN_BIT from
`tools/ddc-path-b/guest/src/lib.ves` followed by all original
`tools/ddc-path-b/guest/src/wide.ves` beginning at `const WIDE_BITS`.
Omit its module import because these constants are present directly.

Expected Vesper diagnostics are empty and optimized/nonoptimized
Lean extraction is byte-equal. The generated module
`WideDivisionCallerExtract` compiles in the same search path as
`DdcWideDivisionCallerProof.lean`. The complete source-linked
theorem suite expects kernel acceptance and only standard Lean
axioms.

Concrete actual `wide$fuel` controls cover signed and unsigned
operands, both selectors, all sign combinations, zero/overflow
faults and preserved incoming faults, multiple modes, cross-word
operands and the signed endpoint. At unsigned max/1, 1202 fuel
suffices and 1201 is insufficient.

Separate source mutation controls omit zero guard, apply quotient
overflow guard to remainder, reverse either sign rule, swap helper
selection or fault code, initialize helper quotient to nonzero,
or add instead of subtract in the helper. Mutated Vesper source
should check and emit actual kernel-compilable modules; unchanged
concrete whole-caller witnesses should reject the altered result.
