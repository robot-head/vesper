# Chapter 1 item 24: reference guest wide division arithmetic step invariant

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof connects the actual emitted wide long-division loop step in
`tools/ddc-path-b/guest/src/wide.ves` to a mathematical processed-prefix
invariant. It is standalone; the generated block recurrence and
arithmetic helper lemmas are part of the proof.

## State and invariant

Represent a two-word value by rank lo + 2^64*hi, with rank <2^128.
Write W=2^128 and H=2^127. The loop state contains the input value x,
nonzero divisor y, quotient accumulator q, remainder r, cursor,
bound, and quotient/remainder selection.

Let i be the selected bit position with 0 <= i <128. Before processing
that bit, the processed-prefix invariant is

```text
rank(q) mod 2^(i+1) = 0
rank(x) / 2^(i+1) = (rank(q) / 2^(i+1))*rank(y) + rank(r)
rank(r) < rank(y)
```

This excludes a zero divisor. The rank of the processed prefix is less
than H because i+1 >=1 and rank(x)<W; the balance equation implies
rank(r) is at most that prefix. Consequently rank(r)<H, so bringing
down a bit requires no 129-bit arithmetic or unproved no-overflow
assumption.

The actual generated transition selects the input word and position,
extracts the bit, shifts and inserts it into the remainder, compares
the result with the divisor, and conditionally subtracts the divisor
and sets the quotient bit. The proof connects the actual emitted
wrapping shift, bit mask, signed-free add/negation and comparison,
and quotient word update source to their exact rank expressions.

The extracted bit is rank(x)/2^i mod 2. Bringing it down gives
t=2*rank(r)+bit, which is below W by the prefix bound. The case
t<rank(y) leaves the quotient and remainder t unchanged; otherwise
the new remainder is t-rank(y) and quotient rank increases by
2^i. The initial quotient alignment ensures the bit is clear,
so the actual OR update is exactly addition. The updated remainder
is still below rank(y). The new quotient has its low i bits clear,
and the balance equation is

```text
rank(q') mod 2^i = 0
rank(x) / 2^i = (rank(q') / 2^i)*rank(y) + rank(r')
rank(r') < rank(y)
```

The proof connects those conditions to the actual generated active
loop continuation, including its exact seven- or nine-unit fuel
transition and index advancement. It proves one invariant-preserving
step under the stated prefix/alignment/cursor premises. It does not
establish a complete induction from initial state through all 128
iterations, arbitrary-input quotient/remainder correctness,
or equivalence of the partial and total emitted loops. No C adapter
ABI, independent compiler build, or release acceptance is claimed.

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

The expected Vesper diagnostics are empty and optimized and
unoptimized Lean extraction outputs are byte-equal. The Lean
module name is `WideDivisionInvariantExtract`. Its compiled module
is an input to `DdcWideDivisionInvariantProof.lean` in the same
Lean module search location. The theorem suite and finite controls
expect kernel acceptance and standard Lean axioms only.

Concrete controls exercise an actual generated one-iteration loop
with bound one greater than the cursor, in both subtraction
branches, both selection modes, the two sides of the word
boundary, and the largest possible processed prefix with one
bit remaining. The controls also check the stated alignment and
nonzero divisor premises, including logically false invariant premises for deliberately
misaligned and zero-divisor states. These premise controls do not
claim that the internal loop rejects such states at runtime. The numerical controls are
finite; they are not a proof of the full loop invariant.

Independent source mutation controls alter the actual wrapping shift
helper's left branch, input bit mask, divisor subtraction, quotient
word selection, source bit position or comparison branch. Each is a
separate extraction input. The expected unchanged symbolic proof
and corresponding concrete generated fueled control reject each,
while the changed source itself checks and emits and its generated
module kernel-compiles.
