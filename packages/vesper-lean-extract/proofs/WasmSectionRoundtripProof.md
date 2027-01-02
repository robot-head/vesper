# Chapter 1: actual Wasm section framing and payload roundtrip

Part of [Chapter 1](https://github.com/robot-head/vesper/issues/7802).
This standalone proof connects the precise original `section` producer
in packages/vesper-wasm-backend/src/module.ves with `append` and
`uleb` in enc.ves and the original `read_leb` decoder. Under explicit
word-length bounds, emitted bytes preserve the whole prefix, append the
section ID, a canonical ULEB body size, and the original body.
Actual section emission agrees at fuel `extra+35`, including the actual pure array append. The actual size reader at `readerExtra+54` starts after the ID, decodes precisely the body
length, and leaves the cursor at the payload start. The body interval
extract agrees exactly with the original body; any trailing suffix does
not change size decoding.

The proof concerns the emitted total Option computation and explicit
word-length premises. It is not an assertion of complete module format
validity, arbitrary malformed input validation, allocation behavior,
native ABI, or partial-to-total equivalence.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction contains exact original ULEB_SINGLE_MAX,
LEB_MORE, LEB_PAYLOAD, LEB_PAYLOAD_BITS, LONGEST_LEB, uleb,
read_leb, append and section. The standalone proof imports only the actual
generated WasmSectionRoundtripExtract, not any preceding proof PR. The proof includes 51 audited targets and 13 concrete emitted controls, including reader sizes 127,128,129.
The typed companion WasmSectionRoundtripControl.probe checks
4,608 combinations of body lengths 0 through 383, prefix lengths
0 through 3 and IDs 0,1,255. Evaluator/native expect42 (evaluator fuel 1000000000) after
checking exact prefix, header, body bytes, cursor, size and suffix.
Six genuine source mutations change the section ID, body size,
omit body, reorder body and length, append extra byte, and reorder
header. Each changed emitted module must contradict its unchanged
concrete baseline witness; no full symbolic mutant replay.
