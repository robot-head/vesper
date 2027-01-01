# Chapter 1: generic default metadata word encoding

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The exact pure `generic_word` and `generic_fallback` declarations in
`packages/vesper-check-data/src/world.ves` encode a generic bound
and optional interned default type/row index in a single u64 word.

The low eight bits preserve the supplied u8 bound for every
fallback input. The high 56-bit rank is zero for None, and for
Some(i) is (i+1) mod 2^56. On an arbitrary encoded u64 word
the actual decoder returns None precisely when its high rank
is zero; otherwise it returns that rank minus one.

The None case round-trips for every bound. A supplied Some
index round-trips exactly iff i≤2^56−2 (72057594037927934).
The next value 2^56−1 aliases absence; any larger out-of-domain
index whose biased residue is nonzero aliases a smaller
present index. These statements describe actual wrapping
encoding, not a rejection or admission guard: the original
helpers are unchanged. Decoding an arbitrary raw word and
re-encoding with its low byte preserves the entire original
u64 word.

No claim is made that a checked type or row table guarantees
the admitted index bound, or that arbitrary decoded bound
ranks are semantically valid modalities. This proof is of the
pure actual metadata word arithmetic, not mutable table replay,
default resolution, type checking, or native ABI.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source includes only the exact original
GENERIC_BOUND_BITS constant and generic_word/generic_fallback
definitions. Source checking expects empty diagnostics and
default/nonoptimized extraction expects identical bytes.
The emitted module GenericDefaultWordExtract is imported by
GenericDefaultWordProof, whose targets and concrete controls
expect kernel acceptance and only standard axioms.

Append GenericDefaultWordControl.probe to those definitions.
Independent widened u128 encoding and arithmetic raw-word
decoding compare actual results, bound bytes and round-trips.
All 256 bound bytes are paired with absence and index
boundaries, including 56-bit and u64 extrema. Deterministic
full-width raw and fallback words expand coverage.
Evaluator and native expect42 after 16138 checks.

Seven independent source substitutions change the bias,
absence, field shift, bound preservation or decoder test/index.
Each changed source expects checking, changed emission, kernel
compilation and rejection of an unchanged concrete witness.
No full symbolic mutant replay is asserted.
