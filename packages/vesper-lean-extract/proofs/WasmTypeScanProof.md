# Chapter 1: Wasm first type-section continuation detection

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual `read_leb`,
`skip_value_types` and `module_declares_continuations`
from packages/vesper-wasm-backend/src/module.ves.

The bounded internal read is a permissive ten-byte unsigned word reader,
with zero for a missing byte and modular cursor. A value-type row always
consumes its lead byte; 99 and 100 additionally consume a word from
that actual reader. The skip-count operation decodes its initial count
using that reader and skips precisely the count's rows. Each row uses
between one and eleven cursor units; the initial count uses between one
and ten. The exact modular cursor and nonwrap size bound hold under
the explicitly stated arithmetic premise. The actual generated skipper
entry has sufficient fuel 7·decoded count+56. Its direct no-wrap
cursor theorem bounds the returned next cursor by the initial position
plus [1+count,10+11·count].

For the actual core-module detector, the proof targets the case where
the initial section at offset eight is Type (1) and that byte is in
bounds. The source consumes the section-size word and count; within
this branch it does not use the section-size endpoint to validate the
type rows. It returns true on form 93, false at count exhaustion,
end of input or any non-function form, and on form 96 uses the actual
value-type skipper for the parameter and result lists before continuing.
The model bounds each skipped row-count within an explicit limit and
retains the actual branch/EOF rules. For this first Type section,
9·decoded type count+7·per-list count limit+61 fuel units suffice.
Concrete exact boundaries include 61/60 for a reference skip with
all ten index-group continuation bits, 11/10 for a first continuation,
and 21/20 for a function with empty lists followed by a continuation.

This is not a Wasm validator, a proof of arbitrary outer section traversal,
a component decoder, a security-admission theorem, partial-to-total
equivalence, native ABI or independent compiler build fidelity.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction input contains exact original S_TYPE, TYPE_CONT,
TYPE_FUNC, PREAMBLE_BYTES, LEB_MORE, LEB_PAYLOAD, LEB_PAYLOAD_BITS,
LONGEST_LEB, TYPE_REF_NULL, TYPE_REF and the three named source
definitions. The emitted WasmTypeScanExtract module is imported by the
proof, with no pending proof module imports. Kernel acceptance
expects 33 audited theorem targets and 136 actual concrete controls.

The typed probe additionally uses the exact original ULEB_SINGLE_MAX and
uleb from enc.ves. It constructs paired value types with scalar and
reference leads, checks both exact cursor boundaries, builds first
type sections with multiple function forms, varied parameter/result
counts and size words, and checks continuation, invalid-form, exhausted
count and EOF endings. These synthetic tests intentionally preserve the
internal detector's ignored size endpoint, not complete format validity.
Evaluator/native expect42 after 6144 checks (2048 cursor boundaries
and 4096 detector cases).

Ten genuine source mutations change reference lead 100 to 101 or 99 to
98, skip-row loop count to count+1, remove reference extra-read, change
continuation form 93 to 94, function form 96 to 97, Type section ID 1 to 2,
type loop count to count−1, remove the result-list skip, or invert the
invalid-form guard. Each actual
changed emission must kernel-compile and contradict the corresponding
unchanged concrete witness. No full symbolic mutation replay.
