# Chapter 1 item 24: reference guest capacity growth boundary

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
The actual pure `grow` leaf from
`tools/ddc-path-b/guest/src/bytes.ves` is proved for arbitrary
unsigned 64-bit length, capacity and requested extra count.

Write M=2^64 and need=length+extra in unbounded natural arithmetic.
The helper returns zero if length exceeds capacity or need≥M.
Otherwise, if 2·capacity<M it returns max(need,2·capacity);
if doubling would overflow it returns need. The proof derives
both wrapping comparisons from the actual emitted leaf; no
unbounded addition or doubling is assumed inside the source.

## Reserve boundary

The actual generated-runtime template in
`tools/ddc-path-b/core/src/storage.ves` first returns without calling
the hook when length≤capacity and extra≤capacity−length. A
mathematical model of this guard is equivalent to length≤capacity
and need≤capacity. On the negation of that guard (the actual hook
call domain), the emitted grow result is nonzero exactly when
length≤capacity and need<M. On success the new capacity is
strictly greater than old capacity, covers need, fits u64,
covers the previous live length and leaves room for extra.
For a valid input outside the call domain, the helper may return
zero without an impossible growth (e.g. zero requested and
unrepresentable doubling). The zero sentinel statement is not
generalized outside the guard premise.

The proof concerns the actual source arithmetic leaf and the
mathematical predicate represented by the caller's textual guard.
It does not establish generated C execution, allocator or memory
copy safety, byte-product allocation bounds, native ABI, general
typed extraction or independent build fidelity.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input is the complete original `pub fn grow`
declaration from `tools/ddc-path-b/guest/src/bytes.ves` extracted
verbatim, without changing any operation. No inferred replacement
or other functions are included. Expected Vesper diagnostics
are empty and optimized/nonoptimized actual Lean output
byte-identical. Compile module `GuestGrowthExtract` in the same
module path as `DdcGuestGrowthProof.lean`. The proof and concrete
emitted controls expect kernel acceptance and only standard axioms.

The actual primary probe `DdcGuestGrowthControl.probe` is appended
verbatim to that leaf. It compares actual growth to independently
widened u128 arithmetic, including direct return rank and the
modeled reserve guard/nonzero/capacity conditions. Every ordered
triple of sixteen boundary words plus explicit threshold inputs
is exercised. Expected evaluator and native result42 with
4144 comparisons.

Independent source mutations omit either invalid guard, reverse
the overflow test, omit doubling overflow guard (outside-hook
control), select wrong geometric/fallback result, change the
doubling base or reverse the geometric threshold. Each changed
source expects check/emission/kernel compilation; its unchanged
concrete witness expects rejection.
