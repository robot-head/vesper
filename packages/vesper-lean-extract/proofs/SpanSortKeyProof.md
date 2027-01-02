# Chapter 1: checked span sort-key packing and coarse order

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the exact pure `span_key` helper,
`SpanRow` declaration and bit-width constants in
`packages/vesper-check-data/src/world.ves`.

The arithmetic specification uses start divided by 2^32 as file
rank and start modulo 2^32 as offset. Length is min(end−start,63)
with natural subtraction (zero for a reversed span).
For file rank at least 2047 the actual prefix saturates all
42 high bits. Otherwise it packs the file and an offset/length
rank; an offset at least 33554431 saturates both remaining
prefix fields. The lower 22 bits are a row index, explicitly
premised to have rank <4194304, matching the source key
sorting caller's documented capacity bound. This proof does
not prove that the mutable caller always establishes it.

Actual key rank equals coarse rank times 4194304 plus the row
index. The index and prefix decode exactly and the prefix is
independent of the index. The coarse prefix is monotonic for
lexicographic natural rank ordering by (start,end). Therefore
a strictly smaller prefix implies strictly smaller original
span order. Equal prefixes need the full span comparator; no
strict-order implication for equal prefixes is asserted.
The existing sorting caller uses the masked prefix first and
full row comparison on ties. This proof does not quantify
over the mutable heapsort, row lookup bounds, permutation,
stable sort or allocation behavior.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source contains the exact original SpanRow declaration,
SOURCE_OFFSET_BITS/MASK and seven SPAN_* key constants
and original span_key definition. Source checking expects
empty diagnostics; default/nonoptimized emission expects
identical bytes. The emitted module SpanSortKeyExtract
is imported by SpanSortKeyProof, which expects kernel
acceptance and standard axioms.

Append SpanSortKeyControl.probe to those declarations.
Independent widened u128 arithmetic computes the key and
its prefix/index ranks. The probe compares coarse order
against full (start,end) rank order at boundary file,
offset, length and index values, with deterministic
full-width and lower-file inputs. Evaluator and native
expect42 after 18274 key/order checks.

Seven independent source substitutions alter packing shifts,
file/offset saturation, reversed-span handling or index
preservation. Each changed source expects empty diagnostics,
changed emission, kernel module compilation and rejection of
an unchanged concrete witness. No full symbolic mutant replay
or full heapsort theorem asserted.
