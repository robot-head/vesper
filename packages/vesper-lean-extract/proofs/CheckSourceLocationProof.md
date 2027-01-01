# Chapter 1: compiler source-location marker arithmetic

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).

The pure helpers `srcloc_is_realtime` and `srcloc_source` in
`packages/vesper-check-data/src/util.ves` classify and decode the
high-bit marker used for instructions expanded from a Realtime function.
The backend's `is_expanded` combines that classification with a
present-source-location indicator; the proof here is of the pure
marker helpers, not of the mutable instruction-table lookup or of
Realtime verification.

For arbitrary u32 rank x, the actual classification is true exactly
when 2^31 ≤ x < 2^32−1. The all-ones sentinel is not tagged.
The actual decode is identity on a plain low-half source location
and on the absent sentinel. Otherwise it strips the high marker bit
and maps the tagged reserved unknown payload 2^31−2 to absent.
Equivalently the resulting absent rank occurs precisely for inputs
2^32−2 and 2^32−1. The result is untagged and decoding is idempotent.
For a known payload rank strictly smaller than 2^31−2,
adding the high marker bit produces a tagged rank whose decode is
exactly the original payload. The assumption explicitly excludes
reserved unknown and all-ones payloads, and the proof does not
assert that arbitrary source text offsets satisfy that premise.
The untagged rank 2^31−2 itself remains unchanged; it is the
tagged representation that is reserved.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input comprises the exact three SRCLOC constant declarations
and two original helper definitions from the source above. The
standalone emitted module is CheckSourceLocationExtract. Both default
and nonoptimized emission expect identical bytes, source diagnostics
empty, and kernel acceptance of CheckSourceLocationProof with only
standard Lean axioms. Actual concrete controls exercise all marker
boundaries and paired deterministic inputs.

Append CheckSourceLocationControl.probe after those exact declarations
for independent widened u64 arithmetic classification, decode,
untagged-result and idempotence checks over 13 boundary values
and 4096 deterministic u32 word pairs. Evaluator and native expect
42 for all 32820 comparisons.

Independent source substitutions include erroneous absent admission,
wrong/reversed marker bit, failure to strip the marker, off-by-one
low mask, retaining reserved unknown, decoding plain ranks, and wrong
unknown tag. Each expects source checking, emitted kernel module
compilation and rejection of an unchanged false concrete witness.

No source-span attribution, emitted instruction mutation, full
Realtime verifier, effect-confinement, native ABI or implementation
correctness beyond the actual pure helper arithmetic is asserted.
