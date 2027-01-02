# Chapter 1: lexer word field and prefix arithmetic

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual pure `field`, `byte_of` and
`prefix_word` declarations in `packages/vesper-front/src/lex.ves`
and their exact pure dependencies `narrow` and `shl` in
`packages/vesper-front/src/util.ves`.

For arbitrary u64 word and u32 bit count, the rank of the actual
field is (word / 2^(count mod 64)) mod 256. The actual byte index
uses wrapping multiplication by eight and the wrapping bit count,
hence its rank is (word / 256^(index mod 8)) mod 256.
For indices 0 through 7 that is precisely the little-endian byte at
that index. Outside that interval it repeats periodically; no
out-of-bounds rejection is claimed.

For arbitrary u64 word and u64 length, the actual prefix rank is
word mod 256^min(length,8). The mask is exact for lengths below eight;
full words and oversize lengths preserve the entire word.
The prefix operation is idempotent, preserves any of the first
min(length,8) bytes, and zeros bytes above that prefix within the
eight-byte word.

The lexer uses these pure operations for punctuation and scan routing,
packed table field reads, and the prefix word sent to keyword or symbol
processing. This is not a proof of those callers, the lookup tables,
source text bounds, UTF-8, the full lexer or grammar.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input is the exact original five declarations named above
with unrelated module code omitted. Default and nonoptimized emission
expect identical bytes and source checking empty. The emitted module
LexerWordExtract is imported by LexerWordProof, whose theorem targets
and controls expect kernel acceptance and only standard Lean axioms.

Append LexerWordControl.probe to the exact input. It compares actual
prefix and byte operations against widened u128 positional arithmetic
and checks every bit-count residue and its repeat period on 12 boundary
words and 512 deterministic words. Evaluator and native expect42
after 77028 comparisons.

Independent negative substitutions alter the field count, byte stride,
prefix width threshold, mask and count multiplication. Each changed
source expects empty diagnostics, changed emission, kernel module
compilation and rejection of an unchanged concrete witness.
No full symbolic mutant replay is asserted.
