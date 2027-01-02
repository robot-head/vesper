# Chapter 1: packed punctuation selection and dots cursor arithmetic

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The exact pure `punct` and `dots` helpers in
`packages/vesper-front/src/lex.ves` choose packed punctuation
rows and dot-family token ranks. The standalone proof includes
their exact `field`, `add`, and `inc` dependencies.

For any packed u64 table row, candidate byte, and u64 cursor,
the actual packed lookup tests byte lane 2 before byte lane 4.
A match at the first returns the rank in lane 3; otherwise a
match at the second returns lane 5. Both advance by two.
If neither matches, the rank is lane 1 and the advancement is
one. If both match, the first has priority even when the
two stored result ranks differ. This describes the actual
selection for arbitrary rows, not authenticity of the table.

For arbitrary second and third bytes, the actual dots helper
returns rank 42 with width 1 when the second byte is not '.';
otherwise rank 76 and width 3 when the third is '=', and rank
75 with width 2 in the remaining case. The caller supplies a
word whose first character is a dot; this leaf has no such
argument and does not prove that caller admission.

Both cursor results are exact modular u64 additions. Under
explicit no-wrap premises cursor≤2^64−3 for packed punctuation
and cursor≤2^64−4 for dots, they advance strictly, by at most
two and three bytes respectively. This does not show that any
input has that many remaining source bytes.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source contains the exact original five pure
definitions: `add` and `inc` from
`packages/vesper-front/src/util.ves`, and `field`, `punct`,
`dots` from the lexer. Default/nonoptimized emission
expects identical bytes and empty diagnostics; emitted module
LexerPunctuationExtract is imported by LexerPunctuationProof.
Kernel acceptance and standard axioms are expected.

Append LexerPunctuationControl.probe to the exact input.
Independent widened u128 arithmetic decodes the packed row
and computes the cursor. An independent match selects the
dot family. All 256×256 second/third byte pairs are tested
for dots at a fixed cursor, alongside boundary cursor cases,
explicit collision rows, every candidate byte in each
boundary row, and deterministic generated rows. Evaluator
and native expect42 after 90148 pair checks (180296 component
comparisons).

Eight independent source substitutions alter match precedence,
result fields, widths and dot/equal discrimination. Each
changed source expects checking, changed emission, kernel
module compilation and rejection of an unchanged matching
concrete witness. No full symbolic mutant replay is asserted.
No proof of punctuation table generation, full dispatch,
scanner bounds, complete lexer or grammar is asserted.
