# Chapter 1 item 24: bounded reference guest wide division loop

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the exact state recurrence and fuel sufficiency of
the total Lean extraction of the reference guest's wide long-division
helper in `tools/ddc-path-b/guest/src/wide.ves`.

## Actual emitted loop contract

The total extraction `divide$fuel` uses the Option divergence model:
a fuel-exhausted call yields none. Its entry consumes two units of
fuel, initializes both quotient and remainder pairs to zero, and
enters the loop with index zero and bound 128. The actual loop
continuation carries index, bound, quotient pair, remainder pair,
quotient/remainder selection, operand pair and divisor pair.

The terminal branch consumes four units and returns the selected
quotient or remainder pair. An active iteration consumes seven
units when it does not subtract and nine units when it subtracts.
The exact source transition is:

* Compute the bit position 127 minus the index, choose the high or
  low input word by the 64-bit boundary, and derive the word bit
  index from the low six bits of that position.
* Shift the remainder left by one using the actual shifted-pair
  helper and OR the selected input bit into its low word.
* If the resulting remainder is less than the divisor, retain the
  quotient and that remainder. Otherwise subtract the divisor using
  the actual add/negation helpers and OR the selected bit into the
  corresponding quotient word.
* Advance the index by one and resume the same loop continuation.

The entry, terminal, word selection, brought-bit and comparison
branch, and both return-chain theorems use the actual generated
Lean block definitions. The one-step recurrence ties these
equations together without replacing the source loop with a
separate recursive implementation.

For arbitrary quotient/remainder states and operand/divisor pairs,
the termination theorem assumes the actual UInt64 index and bound
have numerical values satisfying

```text
bound = index + remaining
bound <= 128
fuel >= 9 * remaining + 4
```

Under these premises the index increments without UInt64 wrap,
remaining iterations decrease by one, and the actual Option
continuation returns some pair. The full helper enters at index
zero with bound 128 and therefore requires sufficient fuel

```text
9 * 128 + 4 + 2 = 1158
```

This is a sufficient bound for the actual generated total helper,
not for the enclosing wide operation. The proof does not establish
the mathematical quotient/remainder invariant for arbitrary inputs
or states, or equivalence of partial and total extraction. The
numerical kernel controls are finite tests of actual fueled
execution. No independent compiler build, C adapter ABI, or release
acceptance is claimed.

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
`tools/ddc-path-b/guest/src/lib.ves`, followed by the complete
source of `tools/ddc-path-b/guest/src/wide.ves` beginning at
`const WIDE_BITS`. The original module import is omitted because
those constants are present directly.

The Vesper extraction expects clean diagnostics and equal optimized
and unoptimized Lean output. Its Lean module name is
`WideDivisionLoopExtract`; the compiled module is an input to
`DdcWideDivisionLoopProof.lean` in the same Lean module search
location. The symbolic theorem and closed kernel controls require
only standard Lean axioms.

The kernel numerical controls exercise the actual total helper at
sufficient fuel and at exact per-input boundaries: UINT128_MAX / 1
with the all-subtract path returns some at fuel 1158 and none at
1157; 0 / 1 with the no-subtract path returns some at 902 and none
at 901. Both use a nonzero divisor. The controls exercise zero
fuel and terminal selection of either supplied pair with fuel four
versus three, and quotient and remainder at representative
single-word and two-word inputs. These are
finite concrete controls, not a numerical invariant.

Independent source mutations are separate extraction inputs:

* Replace `for step in 0..WIDE_BITS` with `0..WORD_BITS`; the
  concrete control expects unsigned 1 / 1 to return one.
* Replace `let i = WIDE_BITS -% 1 -% step` with `let i = step`;
  the concrete control expects unsigned 7 / 3 to return two.
* Replace the remainder `shift(r, 1, true, false)` with a shift
  by two; the 7 / 3 control expects two.
* Replace `q.hi = q.hi | flag` with `q.lo = q.lo | flag`;
  the control expects unsigned 2^64 / 1 to have high word one
  and low word zero.
* Replace `if !less(r, y)` with `if less(r, y)`; the 7 / 3
  control expects two.

Each changed source is expected to check and emit and its generated
Lean module to compile, while the unchanged symbolic proof and the
corresponding concrete fueled control reject it.
