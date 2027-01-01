# Chapter 1: Wasm unsigned LEB128 emission and section/body size

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual `uleb` and `uleb_size` from
`packages/vesper-wasm-backend/src/enc.ves`, including the one-byte
fast paths and finite Option-valued emitted loops.

Unsigned LEB128 digits contain the low seven bits, with continuation bit
128 when the remaining shifted word is nonzero. The actual shift by seven
is natural division by 128. A bounded digit model reconstructs the original
arbitrary u64 value by accumulating low payload ranks in base 128.
The digit count is within 1..10, the value is below 128^count, and when
count>1 the value is at least 128^(count−1). Thus the length is minimal.
The actual encoder preserves the original buffer prefix and appends exactly
the digit model. The independent size loop returns the appended byte count.
Each actual loop uses three fuel units per continuation step and three
for the terminal path; the multi-byte full entry adds four units. With
at most nine continuation steps, 34 fuel units suffice for either full
entry. For the all-ones word both entries succeed at 34 and exhaust at
33; the concrete one-byte fast paths succeed at 3 and exhaust at 2.

This is a source-linked total-emission proof and a finite typed
correspondence test. No complete Wasm validation, external decoder,
kernel-opaque partial-to-total equivalence, native ABI, or backend
build-fidelity theorem is asserted.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input contains the exact original ULEB_SINGLE_MAX,
uleb and uleb_size declarations. Source checking expects empty diagnostics.
The emitted module WasmUlebExtract is imported by WasmUlebProof, which
expects 28 kernel-audited theorems with standard axioms and 114
concrete controls.

Append WasmUlebControl.probe to the original declarations. Independent
widened u128 base-128 reconstruction, prefix preservation, continuation
and minimality checks cover every byte-sized value, both sides of every
seven-bit boundary, the maximum word, and 8192 deterministic full-width
words. The expected evaluator and native result is 42 after 8494
comparisons.

Eight independent source substitutions vary ULEB_SINGLE_MAX from 128
to 129, encoder mask 127 to 126, continuation 128 to 64, encoder shift
7 to 6, size-loop initialization 1 to 2, initial size shift 7 to 8,
size increment 1 to 2, and size fast return 1 to 2. A genuine changed
source must check and emit, compile as a kernel module and contradict the corresponding
unchanged concrete witness: input 129 for payload, input 0 for the
size fast return, input 128 for the other substitutions. No full symbolic mutant replay is claimed.
