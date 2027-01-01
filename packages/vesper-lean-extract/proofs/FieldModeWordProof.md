# Chapter 1: checked-world field mode word encoding

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The exact pure `mode_word`, `field_mode_word` and
`field_of_mode_word` declarations in
`packages/vesper-check-data/src/world.ves` serialize and
reconstruct the checked field modality and temperature bytes.

For arbitrary u64 modality rank and u8 temperature rank,
the actual `mode_word` is the bitwise OR of the modality
and 256 times the temperature. Addition is exact only under
the disjoint-low-byte premise modality<256; callers of
`field_mode_word` meet that premise because Field.modality
and Field.temperature are u8. Thus every actual Field encodes
its two bytes as modality+256·temperature, with rank <65536.
Decoding that word with the original name and type preserves
the complete Field record, including both identifiers.

For arbitrary raw u64 word the actual decoder preserves
supplied name/type, takes the low byte as modality and the
next byte as temperature, ignoring all upper bits.
Re-encoding yields raw rank modulo 65536; equality with
the original word holds exactly when its rank is <65536.
This projection is idempotent. The helpers do not reject
upper bits or arbitrary mode values; this describes actual
encoding, not legal modality or temperature admission.

No claim is made about checked modality semantics, field
temperature legality, type checking, mutable table replay,
or native ABI/layout.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source contains the exact original Field
declaration, TEMPERATURE_SHIFT, and the three named pure
functions from the above source. Source checking expects
empty diagnostics; optimized/nonoptimized emission expects
identical bytes. The emitted module FieldModeWordExtract
is imported by FieldModeWordProof. Kernel acceptance and
standard Lean axioms are expected.

Append FieldModeWordControl.probe to the exact definitions.
Independent widened byte arithmetic covers all 256×256 field
mode/temperature combinations, checking the actual encoded
rank and the reconstructed record, plus arbitrary raw words
with upper bits set and deterministic full-width words.
Evaluator and native expect42 after 73741 input checks
(417857 component comparisons).

Eight independent source substitutions alter shift, combination,
modality preservation, decoded modality/temperature, both
identifiers or encoder order. Each changed source expects
empty check diagnostics, changed emission, kernel module
compilation and rejection of an unchanged concrete witness.
No complete symbolic mutant replay is asserted.
