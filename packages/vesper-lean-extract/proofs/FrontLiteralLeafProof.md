# Chapter 1: front-end literal classification and scalar admission

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the exact pure `hex_value`,
`scalar_escape` and `integer_radix` declarations in
`packages/vesper-front/src/util.ves`.

For every byte, the actual hex helper returns the corresponding
0–15 digit for ASCII 0–9, A–F or a–f, and the reserved invalid
rank 16 otherwise. Upper and lower case hex letters agree.
The proof exhausts the finite byte domain in the kernel and derives
the general range and classification properties. The actual radix
helper selects 2, 8 or 16 for the respective upper/lower b, o, x
prefixes; all other byte ranks select decimal 10.

For arbitrary u64 candidate scalar and arbitrary u64 next position,
the actual `scalar_escape` rejects exactly values greater than
0x10ffff or in the surrogate interval [0xd800,0xdfff]. Every admitted
value is preserved by the actual u32 conversion, and the supplied next
position is returned unchanged. Rejected values return None.
There is no restriction on the next position in this pure helper.
This describes Unicode scalar membership, not the syntax of the full
source string, a UTF-8 encoding/decoding theorem, a span proof,
or the grammar or cursor validity of callers.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source includes the exact three original declarations from
the above file and no unrelated definitions. The generated module is
FrontLiteralLeafExtract; default and nonoptimized emission expect
identical bytes and empty check diagnostics. The associated
FrontLiteralLeafProof expects kernel acceptance with only standard
axioms and all concrete controls accepted.

Append FrontLiteralLeafControl.probe to the exact input. It checks all
256 byte ranks against an independent hex alphabet and explicit radix
match, tests scalar boundary and next-position pairs, every surrogate
rank, and deterministic full u64 and bounded scalar candidate values.
Evaluator and native expect42 for 10908 comparisons.

The independent negative source substitutions alter decimal/hex
boundaries, capital digit rank, invalid digit sentinel, Unicode
upper bound, surrogate edges, preservation of next position,
octal lowercase and default radix. Each changed source expects
checking, changed emission, kernel module compilation and rejection
of an unchanged concrete witness.

No general lexer, parser, escape scanning, integer magnitude,
or full source/text correspondence theorem is asserted.
