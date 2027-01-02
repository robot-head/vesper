# Chapter 1: compiler layout field-offset and alignment arithmetic

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the exact pure `next_offset`,
`fits_i32`, `max_u32` and `align_up` helpers in
`packages/vesper-check-layout/src/lib.ves`.

For arbitrary i32 offset and u32 size, the actual widened i64
sum is the mathematical signed offset plus unsigned size;
its range is [−2^31, 6442450942], wholly representable in i64.
The actual `fits_i32` predicate admits exactly the nonnegative
signed i32 range [0,2^31−1]. Their combination is exact: for
nonnegative initial offset, accepted size is at most
2^31−1−offset. Re-narrowing the accepted result to i32 preserves
the mathematical byte displacement.

For power-of-two alignment 2^k (0≤k<32), the actual u32 mask
arithmetic rounds the modular intermediate sum down to an
aligned value. Its exact rank is
2^k·(((offset+2^k−1) mod 2^32)/2^k).
With the explicit nonwrap premise offset+2^k−1<2^32 this is
the usual ceiling alignment, yielding a multiple of 2^k in
[offset,offset+2^k). If the original offset rank is at most
2^31−1, that nonwrap premise follows automatically for every
admitted power-of-two alignment. No rejection or correctness
claim is made for zero/non-power-of-two alignment.

The actual tuple layout caller accumulates offsets using
`next_offset`, rejects when `fits_i32` fails before narrowing,
and takes max(align_up(offset,8),8) for the product size.
Under the accepted nonnegative offset-rank premise, this tail
size is a multiple of 8, at least 8 and at least the accumulated
offset, and at most 2^31. The rounded total size may reach 2^31,
which remains a u32 size, not an admitted signed field displacement.
This is a proof of the actual pure arithmetic helpers and their
explicit caller arithmetic premises, not an arbitrary
mutable layout construction, packed field placement, native ABI
or memory safety theorem.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input includes the complete original declaration
of MAX_FIELD_OFFSET and the exact original definitions of
next_offset, fits_i32, max_u32 and align_up from
`packages/vesper-check-layout/src/lib.ves`. Omit unrelated
declarations. Expected diagnostics empty; optimized/nonoptimized
actual Lean output byte-identical. Compile emitted module
`CheckLayoutOffsetExtract` in the same module path as
`CheckLayoutOffsetProof.lean`; theorem and concrete controls
expect kernel acceptance and standard Lean axioms.

The actual primary `CheckLayoutOffsetControl.probe` is appended
verbatim to that input. It compares actual offset sums to
widened signed i128 arithmetic, range and max decisions to
independent arithmetic, and every admitted alignment to
widened u64 arithmetic/division of the modular sum. It includes
signed boundary and unsigned high-size inputs, every power-of-two
alignment, explicit tail/fit controls and fixed xorshift values.
Evaluator and native expect42 with 9496 comparisons.

Independent source substitutions narrow size signed, add before
widening, zero-extend signed offset, remove lower range bound,
exclude exact upper bound, alter ceiling rounding and mask,
or reverse maximum selection. Each changed source expects
checking, emission and compilation; unchanged matching concrete
actual witness expects rejection.
