# Chapter 1: actual Wasm ULEB encoder-to-reader symbolic roundtrip

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof composes the exact original `uleb` from
`packages/vesper-wasm-backend/src/enc.ves` and `read_leb` from
`packages/vesper-wasm-backend/src/module.ves` in one actual extracted
module. It imports no other source-proof modules.

For every u64 value and arbitrary byte-array prefix and suffix, assume
prefix.size+10<2^64 so the actual cursor and maximum encoded length
remain representable. The actual total emitted encoder at fuel at least
34 appends the canonical bounded digit array to the original prefix.
The actual total emitted reader at fuel at least 54, beginning at
prefix.size in that encoded buffer followed by the suffix, returns
exactly the original u64 and cursor prefix.size+digit count.

The composition is not a comparison of two mathematical models alone.
The encoder and reader are connected independently to their precise
generated loop recurrences. The new array bridge uses actual indexed
lookup at the end of the growing prefix to identify each next emitted
byte. The low payload is the remainder modulo128 and the next word
is division by128. Induction on the bounded digit array computes the
reader rank modulo2^64 and the exact cursor; the continuation step
reassociates the consumed byte into the prefix while leaving the same
suffix. The radix decomposition reconstructs every original u64.

The internal reader remains permissive on malformed data. This theorem
only composes the actual encoder's output with its reader, not a general
Wasm format validator, external decoder, section parser, native ABI,
kernel-opaque partial-to-total equivalence, or independent compiler
build theorem.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source uses the original ULEB_SINGLE_MAX and uleb
declarations, then the original LEB_MORE, LEB_PAYLOAD,
LEB_PAYLOAD_BITS, LONGEST_LEB and read_leb declarations. The emitted
WasmLebRoundtripExtract module is imported by the proof. Source
checking expects empty diagnostics and 42 kernel-audited theorems
(31 standalone correspondence dependencies and 11 new bridge targets)
with standard axioms only, plus 106 concrete composed controls.

Append WasmLebRoundtripControl.probe to the same source. It encodes
two words sequentially into varying-size prefixed arrays, then
decodes both, checking exact cursor at each boundary, original prefix
and untouched suffix. The probe expects42 after 8494 pairs (16988
actual encoder/reader correspondences). It covers byte-sized values,
every seven-bit boundary, extrema and deterministic full-width pairs.

Ten genuine combined-source mutation controls change encoder fast
threshold 128 to 129, payload mask 127 to 126, continuation 128 to 64,
encoder shift 7 to 6; reader continuation mask 128 to 64, payload mask
127 to 126, shift 7 to 6, cursor advance 1 to 2, group bound 10 to 9,
or stop ==0 to !=0. Each changed source must check and emit, compile as
a kernel module, and contradict the corresponding unchanged composed
concrete witness. No full symbolic mutant replay is asserted.
