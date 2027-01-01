# Chapter 1 item 24: reference guest scalar multiplication

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The standalone proof connects actual emitted `word` V_MUL from
`tools/ddc-path-b/guest/src/word.ves` to signed and unsigned
mathematical multiplication and its arithmetic policies.

## Arithmetic interpretation

The source admits bit width k exactly in 1,2,4,8,16,32,64; any
other width returns zero/runtime fault. Write W=2^k, H=2^(k-1).
The actual source mask narrows raw operands modulo W. For
signedness enabled, the sign-bit rule interprets the narrowed
value as two's complement in [-H,H-1]; otherwise it interprets
the ordinary unsigned magnitude 0..W-1.

The actual masked word product has rank (a*b)%W for narrowed
operand ranks a and b. If z is the mathematical signed or unsigned
product, its canonical wrapped rank is z mod W using nonnegative
Euclidean modulus. Signed decoding subtracts W when the wrapped
rank is at least H. This allows arbitrary mathematical product
magnitude, not merely one wrap.

The actual source range bound for the magnitude product is W−1
(unsigned), H (signed negative), or H−1 (signed nonnegative).
Its tested condition x>bound/y is used only with nonzero magnitude
y and nonwrapping mode. The proof connects that comparison exactly
to the mathematical product exceeding the appropriate bound,
including zero-multiplier and signed minimum endpoints. It derives
that the actual saturation direction is correct when overflowing.

## Mode and fault behavior

V_WRAP and unrecognized modes return the canonical wrapped result
and preserve incoming fault. V_CHECK returns the same wrapped
payload, setting overflow fault 2 exactly when the mathematical
product falls outside the representable range. V_SATURATE clamps
to the appropriate range endpoint on overflow, otherwise the
normal exact product, and preserves the arbitrary incoming fault.
Every returned rank is below W.

The checked source payload remains wrapped even when overflow
fault is emitted. The primary typed probe checks the typed
Fail[ArithOverflow] fault separately and uses the primary wrapping
operator to compare the guest payload on checked failure.

No theorem is claimed for unrelated scalar operators, typed source
translator equivalence, C adapter/native ABI, independent compiler
build fidelity or release acceptance. Primary typed widths 8,
16,32,64 differ from admitted internal widths 1,2,4.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input copies exact declarations of V_OVERFLOW,
V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB, V_MUL, V_DIV,
V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR, WORD_BITS, WORD_MASK and
SIGN_BIT from `tools/ddc-path-b/guest/src/lib.ves`, followed by
the complete original `tools/ddc-path-b/guest/src/word.ves`
beginning at `const HASH_OFFSET`. Omit the module import because
the constants are in the scratch input directly.

Expected Vesper diagnostics are empty and optimized/nonoptimized
emitted Lean byte-identical. The generated module is
`ScalarWordMulExtract`, compiled in the same Lean search path
as `DdcScalarWordMulProof.lean`. Complete mathematical theorems
and concrete actual controls expect kernel acceptance and only
standard Lean axioms.

The separate actual primary probe `DdcScalarWordMulControl.probe`
is appended verbatim to the scratch source module. It exercises
sixteen raw boundary patterns per typed width, all ordered pairs,
both signednesses, and three modes. It expects evaluator/native42
and exact count6144. Concrete emitted controls cover all admitted
widths, sign/magnitude endpoints, arbitrary incoming fault and
mode, narrowing, zero, and non-power or excessive widths.

Independent source mutation controls alter the product mask,
overflow comparison, sign rule, unsigned or signed magnitude
bound, omit unit-magnitude overflow checks, omit saturation
overflow testing, or change checked fault code. Each source
checks/emits and its emitted module compiles separately. Its
corresponding unchanged actual concrete witness expects rejection.
