# Chapter 1 item 24: reference guest wide division and remainder dispatch

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the checked fault and sign-routing policy of the
reference guest's wide division and remainder branches.

## Source and mathematical contract

`tools/ddc-path-b/core/src/ops.ves::arithmetic` emits wide runtime calls
through `v_wop`. Division and remainder select V_DIV and V_REM.
The adapter in `tools/ddc-path-b/core/src/abi.ves::integers` names
`wide::wide` in `tools/ddc-path-b/guest/src/wide.ves`.

Represent two UInt64 limbs by rank lo + 2^64*hi. Let W=2^128 and
H=2^127. The actual sign bit agrees with the mathematical rank
boundary H. Signed rank subtracts W when the sign bit is set.
The actual negation preserves the modular two's-complement rule;
the magnitude transformation equals the absolute signed rank for
signed operands and the original unsigned rank for unsigned
operands. A transformed divisor is zero exactly when its original
rank is zero.

For arbitrary operand limbs, sign selection, mode word and incoming
fault word, the actual caller branches obey these rules:

* Both division and remainder return the zero pair and assign
  V_RUNTIME for a zero divisor.
* Only signed quotient reports V_OVERFLOW and returns the zero
  pair when the mathematical operands are -H and -1. The actual
  minimum and negative-one word guards correspond exactly to those
  signed integers.
* Otherwise the caller passes the two exact magnitude pairs to the
  actual `divide` helper, selecting the quotient or remainder.
  Quotient restores a negative sign when exactly one signed operand
  is negative. Remainder restores the numerator's sign. The
  incoming fault word is preserved.
* The two actual dispatch equations are independent of the mode
  word. The primary language operations in the executable control
  use the checked policy.

The universal kernel theorem proves caller routing, fault rules,
sign/magnitude and sign restoration. The 128-step long division
helper's arbitrary-input quotient/remainder invariant is not
established by this theorem; its finite actual execution is covered
by the differential control. No complete division algorithm proof,
C adapter ABI layout, independent reference compiler build or
release acceptance is claimed.

## Replay inputs and expected results

Use the official Vesper `bootstrap-vesper-4` x86_64 Linux
executable (SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).

The scratch extraction input is the exact original declarations of
V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR,
WORD_BITS, WORD_MASK and SIGN_BIT from
`tools/ddc-path-b/guest/src/lib.ves`, followed by the complete source
of `tools/ddc-path-b/guest/src/wide.ves` beginning at
`const WIDE_BITS`. The original module import is omitted because
those constants are present directly.

The Vesper extraction is expected to have clean diagnostics and
byte-equal optimized and unoptimized Lean output. Its Lean module
name is `WideDivisionExtract`; the compiled module is an input
to `DdcWideDivisionProof.lean` in the same Lean module search location.
The theorem suite expects standard Lean axioms only.

The non-fueled caller theorem leaves the partial emitted long-division
helper opaque. Concrete numerical controls use the emitter's total
`wide$fuel` definition with the Option divergence model and
fuel value 4096. Each requires `some` with exact returned bits
and fault. No general fuel bound or correspondence of the partial
loop to the total definition is claimed.

The independent source mutation controls concern the zero-divisor
guard, the quotient-only signed overflow guard, and signed
quotient/remainder sign restoration. Each is a separate change
to the original extraction input:

* Replace `if zero(y)` with `if false && zero(y)`; the expected
  zero-divisor control is unsigned 7 / 0, zero payload and V_RUNTIME.
* Remove `op == V_DIV &&` from the signed minimum/negative-one guard;
  the expected MIN % -1 control returns zero and preserves the fault.
* Change the quotient sign selection from `na != nb` to `na == nb`;
  the expected signed -7 / 3 control returns -2 and preserves the fault.
* Change remainder sign selection from `na` to `nb`; the expected
  signed -7 % 3 control returns -1 and preserves the fault.

The changed Vesper sources are expected to check and emit, and the
generated Lean modules to compile. The original symbolic theorem
section and the corresponding individual fueled concrete decision are
expected to reject each change.

The primary differential fixture is the Vesper source body
`DdcWideDivisionControl.probe`. Its scratch consumer consists of
the root module import `use self::wide::wide;`, the exact original
constant declarations listed above, and the fixture body. The sibling
module is the complete original `wide.ves`. The scratch package uses
name `@proof/ddc-wide-division`, version 0.1.0, edition 2026 and
capability ceiling Fail and Alloc.

The fixture compares actual guest checked division and remainder
with primary Vesper u128 and i128 `/` and `%` under typed
`Fail[RuntimeError]` and `Fail[ArithOverflow]` handlers.
The eight-element limb boundary set gives 4,096 ordered operand pairs
and 16,384 calls across both operations and both signed/unsigned
interpretations. The controls check all returned bits, including zero
on failure, exact runtime/overflow fault codes and preservation of
the nonzero fault sentinel. The expected compiler diagnostics are
empty; evaluator and Linux native result is 42.
