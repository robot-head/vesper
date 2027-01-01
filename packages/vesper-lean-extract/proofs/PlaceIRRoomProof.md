# Chapter 1: Place IR exact-read reservation headroom

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns actual pure `with_room` in
`packages/vesper-place-ir/src/lib.ves`, its two original headroom
constants, and exact `add` dependency in
`packages/vesper-check-data/src/util.ves`.

The actual exact-read reservation caller applies this helper to
table counts before requesting spare capacity. The arithmetic
helper computes rank (n+floor(n/8)+65536) mod 2^64 for every
u64 row count n. The mathematical sum fits precisely through
n=16397105843297320959; this last admitted arithmetic rank
returns 18446744073709551614. The next count returns zero
because the sum is exactly 2^64. For all larger u64 ranks
the sum wraps exactly once.

Under the explicit nonwrap premise the output is strictly
larger than the count, with spare rank exactly floor(n/8)+65536.
It is strictly monotonic in that range and between successive
counts increases by one, or by two at multiples of eight.
For ranks beyond the nonwrap boundary the actual wrapped answer
is strictly smaller than the input. The growth iff theorem
is of arithmetic only, not an implementation rejection path;
the helper does not itself reject or saturate large counts.

No claim is made that decoded row counts satisfy this premise,
that an allocator can provide the requested capacity, that
actual table reservation succeeds or that concurrent rewrite
or resource policy is enforced. The original source is unchanged.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
Scratch source is the exact original `add` helper plus
EXACT_READ_ROOM_ROWS, EXACT_READ_ROOM_SHARE and `with_room`.
Source checking expects empty diagnostics and default/nonoptimized
emission expects the same bytes. The emitted module
PlaceIRRoomExtract is imported by PlaceIRRoomProof.
Kernel acceptance and standard axioms are expected.

Append PlaceIRRoomControl.probe to that exact source. Independent
widened u128 arithmetic computes capacity, fits, strict growth
or shrink, spare rank and safe successor step. Boundary values
include zeros, share-step boundaries, maximum ranks and a
neighborhood of the exact no-wrap threshold. Deterministic
full-u64 values expand coverage. Evaluator and native expect42
after 8247 row-count checks.

Independent negative substitutions modify fixed and fractional
headroom, omit either term, round the share upward, saturate
instead of wrapping, or apply fixed slack before fractional
headroom. Each changed source expects checking, changed emission,
kernel module compilation and rejection of an unchanged
concrete witness. No symbolic mutant replay is asserted.
