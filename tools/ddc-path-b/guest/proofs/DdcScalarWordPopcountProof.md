# Chapter 1 item 24: reference guest scalar population count

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual total Option-valued Lean
emission of `ones` from `tools/ddc-path-b/guest/src/word.ves`.

A mathematical count of the low k bits is defined recursively:
count(0,w)=0 and count(k+1,w)=(w mod 2)+count(k,w/2). The count
is bounded by k; under w<2^k, it vanishes exactly for w=0.

The source loop clears the least significant set bit using
w AND (w−1). For nonzero w<2^k this operation stays below 2^k,
has low bit zero, and decreases the mathematical count by exactly
one. The key parity decomposition shows that for odd w the
quotient by 2 is unchanged, while for positive even w it is the
same clearing operation on w/2. These identities derive from
actual natural-number AND, not an assumed population-count
primitive. The result transfers to the actual source's UInt64
word operation; decrementing nonzero w cannot wrap.

Actual emitted Option loop definitions consume three fuel units
per clear-and-increment step and three to return. The emitted
entry consumes two, starting the accumulator at zero. The exact
result is some(count(64,w)) whenever fuel is at least
3·count(64,w)+5; consequently 197 units suffice for every u64.
The public count cannot wrap. Exact success and one-below
exhaustion are also concrete controls, including all-ones.

The proof concerns actual total emitted fuel-indexed definitions,
not kernel-opaque partial definitions, typed extraction
equivalence, native ABI, wide population count or independent
compiler build fidelity.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input includes exactly the original
declarations of V_OVERFLOW, V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK,
V_ADD, V_SUB, V_MUL, V_DIV, V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR,
WORD_BITS, WORD_MASK and SIGN_BIT from
`tools/ddc-path-b/guest/src/lib.ves`, followed by the complete original
`tools/ddc-path-b/guest/src/word.ves` beginning with `const HASH_OFFSET`;
omit the module import. Expected diagnostics are empty; optimized
and nonoptimized extraction byte-identical. Compile module
`ScalarWordPopcountExtract` on the same module path as
`DdcScalarWordPopcountProof.lean`; the proof expects kernel
acceptance and only standard Lean axioms.

The actual primary probe `DdcScalarWordPopcountControl.probe`
is appended verbatim to the source. It compares actual guest
population count to the primary typed `count_ones_u64` intrinsic
on zero, all-ones, alternating inputs, every single-bit position,
neighbors and a fixed xorshift sequence. Evaluator and native
expect 42 with count1285. Separate emitted controls include
precise fuel success/exhaustion.

Independent changed sources alter the initial count, exit guard,
clearing AND, subtrahend, word update or increment. Each expects
checking, emission and compilation; the unchanged corresponding
actual concrete witness expects rejection by Lean.
