# Chapter 1: Wasm signed LEB128 encoding

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual `sleb` from
`packages/vesper-wasm-backend/src/enc.ves`, including its signed one-byte
fast path and finite Option-valued emitted loop.

The signed word's low seven-bit rank equals its Euclidean residue modulo
128; arithmetic right shift by seven equals floor division by 128. The
actual stop guard is equivalent to the signed single-group range [−64,64).
A nonterminal byte records the low payload with continuation bit 128.
A terminal byte's sign bit accounts for subtracting 128 when its payload
rank is at least 64.

The mathematical signed rank decoder reconstructs the original value from
the bounded digit model, and the actual emitted encoder preserves an
arbitrary input buffer and appends exactly that model. The digit count
is between one and ten. Defining span(k)=64·128^k, a representation with
length n lies in [−span(n−1),span(n−1)); if n>1 it does not lie in the
smaller signed range for n−1 groups. Thus the length is minimal and the
signed rank is exact. The actual continuation transition consumes nine
fuel units, and either terminal path is covered by nine. The slow
entry takes six additional units, so 96 suffice for any signed word.
Concrete exact boundaries distinguish the negative minimum (96 success,
95 exhaustion), positive maximum (94 success,93 exhaustion), and
fast paths at −64 and 63 (5 success,4 exhaustion).

Scope is actual total fuel-indexed encoding, not an external Wasm
decoder, complete binary format validity, native ABI, partial-to-total
extraction equivalence or independent compiler build fidelity.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction source contains exactly the original
SLEB_SINGLE_MIN, SLEB_SINGLE_MAX and sleb declarations; the emitted
WasmSlebExtract module is imported by the Lean proof, which expects
25 kernel-audited theorem targets with standard axioms and 107
concrete signed controls.

The appended WasmSlebControl.probe checks prefix preservation,
continuation bits, widened i128 signed numeric reconstruction, and
minimal signed width across all values −128..127, both sides of
each signed seven-bit boundary, minimum/maximum word, and 8192
deterministic full-width signed words. Evaluator and native expect
42 after 8540 comparisons.

The eight genuine source substitutions change the lower fast threshold
−64 to −65 and upper 64 to 65; loop payload mask 127 to 126; shift 7 to 6;
sign mask 64 to 32; negative stop rest==−1 to rest==0; positive stop
!sign to sign; and continuation bit 128 to 64.
Each changed source must check, emit, compile as a kernel module
and contradict the corresponding unchanged concrete witness. This
is not a full symbolic mutant replay.
