# Chapter 1 item 24: reference guest wide division arithmetic correctness

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof establishes Euclidean quotient and remainder correctness
for the actual total Lean extraction of the DDC reference guest unsigned
128-bit long-division helper, `divide$fuel`, in
`tools/ddc-path-b/guest/src/wide.ves`.

## Definition and preconditions

A two-word Pair has rank lo + 2^64*hi, strictly below W=2^128.
Inputs x and y have arbitrary such ranks with rank(y)>0. The helper
selects the quotient when quotient=true and remainder otherwise.
Sufficient natural-number fuel is at least 1158
(2 entry + 128*9 active-step upper bound + 4 terminal).

For every pair of inputs satisfying the divisor precondition, every
sufficient fuel, and either selection, the actual emitted
`Option Pair` result is `some result`, with rank exactly
rank(x)/rank(y) or rank(x)%rank(y), respectively. Two sufficiently
fueled runs of the same selection yield the very same Pair, because
modulo and division by 2^64 uniquely determine its low and high limbs.

Independently sufficiently fueled runs of the two selections produce
q and r satisfying rank(x)=rank(q)*rank(y)+rank(r) and rank(r)<rank(y).
These are arithmetic theorems about the actual generated total helper,
not just concrete comparison or a model of the intended algorithm.

## Invariant and induction

At cursor s with 0<=s<=128, remaining=128-s. The processed-prefix
invariant is

```text
rank(q) mod 2^remaining = 0
rank(x) / 2^remaining = (rank(q) / 2^remaining)*rank(y) + rank(r)
rank(r) < rank(y)
```

The actual emitted entry initializes q and r to zero, satisfying the
invariant for remaining=128. Each active iteration selects position
i=127-s=remaining-1, with no cursor wrap, and the actual extracted
input bit has value rank(x)/2^i mod 2.

The prefix balance and rank(x)<2^128 derive rank(r)<2^127 when a
bit remains. Accordingly the actual shifted remainder plus bit,
t=2*rank(r)+bit, fits in two words. If t<rank(y), quotient rank is
unchanged and remainder rank=t. Otherwise the actual comparison,
modular subtraction and bit marking yield remainder t-rank(y)
and quotient rank increased by 2^i; the initial alignment proves that
bit is clear, so OR is exactly addition. Both branches preserve
the prefix balance, lower-bit alignment, and strict remainder bound
at remaining=i. The proof includes the source-linked bit, shift,
add/subtract, comparison and OR lemmas as well as exact generated
block recurrences, without importing other proof files.

Inducting over remaining connects the actual Option continuation
on each branch (cost 7 or 9) to the terminal generated block.
At remaining=0 the balance and bound give the Euclidean quotient
and remainder by natural-number div/mod uniqueness; the terminal
branch chooses exactly the requested accumulator.

This theorem does not claim that all smaller fuel values fail; some
inputs terminate with less. It excludes zero divisor, and does not
claim correctness of the signed/mode/fault caller, the enclosing wide
operator's fuel, equivalence with the partial emitted helper, C adapter
ABI, independent compiler build fidelity or release acceptance.

## Replay inputs and expected results

Use the official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).

The scratch extraction input is the exact original declarations of
V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB,
V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR,
WORD_BITS, WORD_MASK and SIGN_BIT from
`tools/ddc-path-b/guest/src/lib.ves`, followed by the complete
source of `tools/ddc-path-b/guest/src/wide.ves` beginning at
`const WIDE_BITS`. The source module import is omitted because
those constants are present directly.

Expected Vesper diagnostics are empty and optimized and unoptimized
Lean extraction outputs are byte-equal. The generated Lean module
name is `WideDivisionFullExtract`. Its compiled module is an input
to `DdcWideDivisionFullProof.lean` in the same Lean module search
location. The theorem suite expects kernel acceptance and only
standard Lean axioms.

Concrete controls exercise the actual full helper, both selections,
zero dividend, divisor one, dividend below divisor, two-word divisor
and quotient boundaries, distinct sufficient fuels, exact maximum
fuel example, and actual terminal/insufficient fuel behaviors.
They complement, rather than replace, arbitrary input theorems.

Independent source mutation controls change the q or r initializer
to a nonzero value, swap the final selector, shorten the loop bound,
reverse the source bit index, store the quotient high bit in the low
word, add instead of subtract, or invert the comparison branch.
Each is a separate extraction input. Expected unchanged symbolic
and concrete generated helper controls reject each; the mutated
source itself should check and emit and its generated module
kernel-compile.
