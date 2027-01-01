# Chapter 1: Wasm internal bounded unsigned LEB128 reader

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual `read_leb` helper in
`packages/vesper-wasm-backend/src/module.ves`. The continuation-section
reader uses it for internally emitted unsigned length and count words.

This is not a format validator. The helper reads at most ten groups,
using zero for a missing byte, and advances after every read (including
a missing byte), with a wrapping u64 cursor. It stops after the first
clear continuation bit or after ten groups. The low seven payload bits
contribute at rank 2^(7i) through a wrapping u64 shift; above-width bits
of the tenth group are truncated, so that contribution is exactly
(byte rank mod 2)·2^63. The arithmetic model explicitly
retains these properties for arbitrary array data and raw cursor.

The proof targets exact total Option-valued emitted loops and an
independent mathematical rank model. At loop index i, the accumulated
rank is below 2^(7i). The shifted payload has all lower bits clear,
hence bitwise OR agrees with addition modulo 2^64. The invariant and
finite loop establish the model's result and exact next cursor.
The emitted continuation path consumes five fuel units, bound exit two,
terminal read four and entry two. 54 fuel units suffice for arbitrary
input. Concrete exact boundaries are 54/53 for ten continuing groups,
51/50 for a tenth terminating group, and 6/5 for the missing-byte stop
at the maximum wrapping cursor. The
first-terminal theorem concerns the stated actual byte-read premises;
it does not claim that a malformed input is rejected.

No complete Wasm decoder, security admission, native ABI, opaque
partial-to-total extraction equivalence or independent build fidelity
is asserted.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input consists of exact original LEB_MORE,
LEB_PAYLOAD, LEB_PAYLOAD_BITS, LONGEST_LEB and read_leb declarations.
The emitted WasmReadLebExtract module is imported by the proof,
which expects 29 kernel-audited theorem targets with standard axioms
and 125 concrete boundary controls.

For the actual typed probe, include the original ULEB_SINGLE_MAX and
uleb declarations from packages/vesper-wasm-backend/src/enc.ves, then
the above reader declarations, then WasmReadLebControl.probe.
The probe checks arbitrary emitted words with a two-byte prefix and
suffix, exact read rank/cursor, plus independent widened u128 raw-array
arithmetic for malformed, overlong, missing and cursor-boundary inputs.
Evaluator and native expect42 after 16699 comparisons: 8494 actual
encoder-to-reader and 8205 independent raw-array checks.

Eight genuine source substitutions change continuation mask 128 to 64,
payload mask 127 to 126, shift count 7 to 6, group bound 10 to 9,
missing byte fallback 0 to 1, cursor advance 1 to 2, accumulator OR to
AND, or stop ==0 to !=0. Each changed source
must check, emit, compile as a kernel module and contradict the
corresponding original concrete witness. No full symbolic mutant
replay is asserted.
