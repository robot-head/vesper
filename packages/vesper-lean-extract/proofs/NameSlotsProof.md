# Chapter 1 item 21: checker-input name table capacity

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual total Option-valued Lean emission of
`name_slots_for` in `packages/vesper-check-data/src/input.ves`. The helper starts
with 4096 hash slots and doubles until at least four slots per input name.
The source `read_ctx` bounds its input count by the byte length divided by
eight. The arithmetic of that clamp gives count at most 2^61−1 (the actual
reader and decoder are outside this proof).

For any word count at most 2^61, the threshold 4·count fits a word. Starting
from exponent 12, the loop reaches the least exponent j with 12≤j≤63 and
4·count≤2^j; every earlier eligible power is strictly too small. Each
doubling on that admitted route is in range, and if j>12 then the returned
capacity's half is insufficient. The least exponent is unique.

The actual emitted entry consumes two fuel units, each doubling consumes
three, and stopping consumes three. At most 51 doublings are needed, so
158 fuel units suffice. Both count=2^61 and count=2^61−1 succeed at 158
and exhaust at 157 in the concrete emitted route. The source helper
does not reject counts outside this domain; four concrete wrap-alias
controls illustrate that this is not a total capacity theorem for arbitrary
unadmitted counts. No allocation, memory availability, hash insertion,
whole decoder, partial-to-total extraction equivalence or native ABI theorem
is asserted.

## Replay inputs and expected results

Use the official Vesper bootstrap-vesper-4 x86_64 Linux pin (SHA-256
9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38)
and Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36).
The scratch extraction input consists of the original NAMES_NEW_SLOTS,
SLOTS_PER_NAME, WORD_BYTES and name_slots_for declarations from
`packages/vesper-check-data/src/input.ves`, with module name NameSlotsExtract.
The companion typed probe is appended to those declarations. Its independent
widened threshold, power-of-two test and predecessor minimality conditions
cover power boundaries and pseudorandom admitted words plus explicit
outside-domain wrap aliases; the expected result is 42 after 8358 comparisons.

The Lean module checks the actual generated recurrence, arbitrary admitted
least-power result, arithmetic clamp and 170 concrete boundary controls with
standard Lean axioms only. The six mutation controls substitute the seed 4096 with 2048 or 8192,
threshold factor 4 with 2, stop comparison >= with > or <, and doubling
factor 2 with 4. The unchanged concrete witness expects 4096 for count 0
(seed changes) or 1024 (strict stop); the other witness expects 8192 for
count 1025. Each genuine changed emitted source must contradict the
corresponding concrete witness. No full symbolic mutant replay.
