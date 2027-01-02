# Chapter 1: bounded outer Wasm core-section traversal

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone composition proves the actual original
`module_declares_continuations`, `skip_value_types` and `read_leb`
from packages/vesper-wasm-backend/src/module.ves, including the previously
uncovered outer core section loop. It imports no prior proof PR modules.

The actual section header reads its ID then the unsigned size word.
The decoded size-word cursor plus payload size is the source's next
section cursor, with u64 wrapping arithmetic. Under the explicit
no-wrap size bound, that next cursor grows strictly and equals the
original position plus one ID byte, the consumed size-word length
(one to ten), and the decoded size.

The bounded outer-spine premise supplies a finite maximum number of
non-Type sections. Each visited non-Type section must advance strictly
to an endpoint at or before the word length of the input. At the first
Type section, the decoded type count is at most the supplied type limit
and its parameter/result lists meet the per-list count bound of the
actual skipper theorem. Reaching end of input terminates false. The
numeric hop theorem bounds the number of modeled non-Type jumps by
both the supplied count and the original remaining-byte rank. The
actual outer loop, with its emitted call route, matches this model
including actual read of section size, actual skip to the endpoint,
actual return on first Type section and actual EOF termination. The
source correspondence theorem gives sufficient fuel
5·non-Type section bound+9·type count limit+7·per-list count limit+61
for the full emitted core detector. Concrete exact boundaries include
10/9 for one empty skipped section then EOF,16/15 for one skipped
section then continuation, and 21/20 for two skipped sections then
continuation.

A Type section's declared endpoint is not checked by the actual
continuation detector within that branch; the existing internal helper
is permissive. This is not complete Wasm validation, arbitrary
malformed-section termination, security admission, component scanning,
native ABI, opaque partial-to-total equivalence, or independent
compiler build fidelity.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The exact original scratch source contains S_TYPE, TYPE_CONT, TYPE_FUNC,
PREAMBLE_BYTES, LEB_MORE, LEB_PAYLOAD, LEB_PAYLOAD_BITS, LONGEST_LEB,
TYPE_REF_NULL, TYPE_REF and the three named source definitions.
The resulting WasmOuterScanExtract module is imported by the proof,
which expects 43 audited theorem targets (33 standalone dependencies,
10 new outer progress/route/result theorems) with standard axioms and
86 concrete generated-source controls.

The typed companion uses original ULEB_SINGLE_MAX and uleb from enc.ves,
then the above decoder declarations and WasmOuterScanControl.probe.
It emits varied non-Type section IDs and payload sizes including
multi-byte sizes, with type-like bytes inside skipped payloads, then
either a first Type section or EOF. The Type branch has constructed
function rows with scalar/reference values and continuation, invalid,
or exhausted ending. Evaluator/native expect42 after 8192 actual checks; use an
explicit bounded evaluator fuel of 1000000000 for the large probe.

Eight genuine source mutations change preamble 8 to 9, ignore decoded
size in the endpoint, add one to the endpoint, advance the ID cursor by
two instead of one, invert Type selection, change Type tag 1 to 2,
subtract one from the next-section jump, or include EOF in the loop
guard.
Every changed source must check and emit, kernel-compile and
contradict its unchanged actual concrete witness. No full symbolic
mutation replay.
