# Chapter 1 item 24: reference guest resource-budget arithmetic

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual pure `policy_growth`
and `policy_validate_limits` leaves in
`crates/vesper-loom-sandbox/vesper/src/lib.ves`.

The proof establishes arbitrary UInt64 subtraction, addition
rank/overflow and the mathematical subtraction guard underlying
checked and saturating addition. Actual `sat_add` and `add_checked`
are included in finite emitted and typed comparisons only, not
an arbitrary kernel theorem of those two source functions.
No conclusion is made about aggregate transport acceptance from
saturating totals alone.

For resource replacement, write
total=aggregate−current+desired in unbounded natural arithmetic.
The actual `policy_growth` accepts exactly when current≤aggregate,
current≤desired and total≤cap. Malformed/shrinking requests and
unrepresentable total produce (false,2^64−1); for representable
requests respecting both current bounds the diagnostic is the
actual total, even over cap. Accepted totals cover the old
aggregate and desired amount and cannot exceed cap.

The actual DDC mount `blob` routine uses this helper with current0,
aggregate equal to its cursor, desired equal to blob length and
cap equal to raw slice length. Under precisely these arguments
the arithmetic acceptance is equivalent to cursor+length≤cap.
On acceptance the returned end is cursor+length, cannot wrap,
lies between cursor and cap, and end−cursor equals length.
This is a proof of the actual pure helper at that caller
premise, not a theorem about the mutable mount parser, blob
limit check, file/path authorization or actual storage access.

The actual `policy_validate_limits` returns priority error
codes zero fuel (1), zero memory (2), zero instances (3),
zero backstop (4), otherwise OK (0). It accepts exactly the
nonzero numerical limits with a nonzero backstop.

No host sandbox enforcement, allocator, memory/ABI, general
typed extraction or independent build-fidelity claim is made.

## Replay inputs and expected results

Use the official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input includes the exact original declarations
of U64_MAX, LIMIT_OK, LIMIT_ZERO_FUEL, LIMIT_ZERO_MEMORY,
LIMIT_ZERO_INSTANCES, LIMIT_ZERO_BACKSTOP, and the complete
original definitions of sat_add (including its annotation),
policy_growth, policy_validate_limits and add_checked from
`crates/vesper-loom-sandbox/vesper/src/lib.ves`; omit unrelated
declarations. Expected source diagnostics are empty and
optimized/nonoptimized actual Lean output byte-identical.
Compile module `GuestBudgetPolicyExtract` in the same module path
as `DdcGuestBudgetPolicyProof.lean`; kernel accepts all
source-linked theorems and concrete controls with only standard
axioms.

The actual primary `DdcGuestBudgetPolicyControl.probe` is appended
verbatim to that source. It uses independent widened u128
arithmetic on ordered tuples of twelve boundary inputs for the
saturating, checked, growth, cursor/span and limit-priority
controls. Expected evaluator with 100,000,000 fuel and native
result42 with 26208 comparisons.

Independent changed source definitions reject equality of
current and aggregate, omit shrink/overflow checks, make cap
exclusive, change over-cap diagnostics or replacement
subtraction, alter saturation, reject exact-maximum addition
or reorder limit precedence. Each changed source expects
check/emission/kernel compilation; its unchanged corresponding
concrete witness expects rejection.
