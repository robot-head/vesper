# Chapter 1 item 24: reference guest scalar integer division

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The proof relates the actual emitted `word` reference guest function
in `tools/ddc-path-b/guest/src/word.ves` to integer quotient/remainder
semantics across its admitted source widths.

## Widths and mathematical values

The actual source width guard admits exactly 1, 2, 4, 8, 16, 32 and
64 bits. All other width inputs return zero and runtime fault 3
regardless of mode, operator, operands or incoming fault. The
admission theorem verifies the finite guard within 0..64; the
actual upper-bound branch excludes larger values.

For accepted width k, W=2^k and H=2^(k-1). The actual mask narrows
both raw input words modulo W, and the actual top bit is H.
Narrowed unsigned values are their natural-number bit patterns.
Signed values subtract W when the narrowed sign bit is set,
with mathematical range [-H,H-1]. Actual modular negation is
(W-a)%W for an already narrowed operand.

## Division/remainder correctness

For nonzero narrowed divisor, unsigned quotient and remainder have
their ordinary natural-number div/mod ranks and stay below W.
Signed operands use exact narrowed magnitudes. The mathematical
quotient is the magnitude quotient with sign reversed when signs
differ, i.e. truncation toward zero; remainder has the dividend's
sign. Remainder magnitude is below H. The negative endpoint -H
is representable, while positive +H occurs only at signed minimum
divided by -1 and faults on the quotient selector.

Actual zero divisor (including raw inputs that become zero when
narrowed) yields zero/runtime fault 3 on either selector. Signed
minimum/-1 quotient alone yields zero/overflow fault 2, independent
of mode. Its remainder is normal zero. All normal results preserve
the arbitrary incoming fault and both division/remainder selectors
ignore mode.

The proof does not claim correctness of unrelated scalar operations,
native ABI, independent compiler build fidelity, whole source
translator or release acceptance. The widths 1, 2 and 4 are admitted
internal guest widths; primary typed integer comparisons exercise
8, 16, 32 and 64, without claiming corresponding language types
for the smaller internal widths.

## Replay inputs and expected results

Use the official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch module copies the exact declarations of
V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR,
WORD_BITS, WORD_MASK and SIGN_BIT from
`tools/ddc-path-b/guest/src/lib.ves`, then the complete original
`tools/ddc-path-b/guest/src/word.ves` beginning at
`const HASH_OFFSET`; its import is omitted because the constants
are present directly.

Expected source diagnostics are empty; optimized and unoptimized
Lean outputs are byte-equal. The extracted module name is
`ScalarWordDivisionExtract`, whose compiled module is available to
`DdcScalarWordDivisionProof.lean`. The proof and concrete controls
expect kernel acceptance and standard Lean axioms only.

Controls exercise mask narrowing, all admitted widths, explicitly
invalid widths, sign combinations, zero divisor, min/-1 quotient
fault and valid remainder, unknown mode, arbitrary incoming fault,
and exact signed endpoints. The separate primary probe `DdcScalarWordDivisionControl.probe` is
appended verbatim to the scratch source module. It uses boundary
raw words, three mode values and both selectors/signedness, checking
typed Vesper operations and typed Fail handlers against the actual
guest word function, with both evaluator and native expected 42 and exact count 12288.

Each genuine source mutation alters one width guard, mask, zero fault code, quotient overflow guard,
sign rule, helper selection or overflow fault. A separate static
negative omits the nonzero-divisor guard; it expects E0401 for
both unhandled arithmetic Fail operations. The corresponding unchanged actual concrete witness
must reject the altered result; source checks and emitted module
kernel compilation are separately expected.
