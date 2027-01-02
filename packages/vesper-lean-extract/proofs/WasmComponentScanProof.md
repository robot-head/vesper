# Chapter 1: bounded Wasm component continuation dispatch

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual original public
`declares_continuations` wrapper and its actual source dependencies
`module_declares_continuations`, `skip_value_types`, `read_leb`
in packages/vesper-wasm-backend/src/module.ves.

The layer byte at index six selects the component path exactly when
it is Some(1). Any other byte or missing byte takes the actual core
detector. A bounded component spine requires that each post-size
cursor is at or before the input word length. The actual size guard
rejects when decoded size exceeds the remaining length; under the
post-size cursor premise this is precisely the natural endpoint
exceeding that word length. An admitted size yields an exact,
nonwrapping endpoint. The actual selected embedded core bytes are the
half-open body interval; the array extraction has the decoded size
and its indexed bytes agree with the underlying body under the
stated bound.

Within the component branch, non-core section IDs are skipped.
The selected core-section ID invokes the actual bounded core
continuation detector on the extracted body. True returns immediately;
false continues to the next component endpoint. The bounded spine
requires strict forward jumps, endpoints within the word length and
the stated core/type/value-type bounds for embedded core modules.
The actual total emitted wrapper agrees with this modeled result
at fuel `extra + 9*n + 5*coreLimit + 9*typeLimit + 7*rowLimit + 104`, where `n` bounds component sections and the other limits bound each embedded core scan. The noncomponent route agrees with the core model at fuel at least `5*coreLimit + 9*typeLimit + 7*rowLimit + 64`. The modeled successful skips are bounded by both `n` and the remaining word-length rank. The proof includes 54 audited targets and 67 concrete emitted controls.

The existing internal decoder is permissive; this is not complete
component/Wasm validation, arbitrary malformed termination, security
admission, a native ABI theorem, partial-to-total extraction equivalence
or independent compiler build fidelity. The core Type branch still
does not validate the declared section endpoint.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch extraction contains exact original S_TYPE, TYPE_CONT,
TYPE_FUNC, PREAMBLE_BYTES, LEB_MORE, LEB_PAYLOAD, LEB_PAYLOAD_BITS,
LONGEST_LEB, TYPE_REF_NULL, TYPE_REF, LAYER_AT, COMPONENT_LAYER,
COMPONENT_CORE_MODULE and the four named source functions. The emitted
WasmComponentScanExtract module is imported by the standalone proof
with no earlier proof PR imports.

For the typed companion, add original ULEB_SINGLE_MAX and uleb from
enc.ves and WasmComponentScanControl.probe. It constructs positive and
negative core bodies with emitted non-Type sections and scalar/reference
type rows, embeds them in components with a decoy non-core payload,
and covers first true, skipped false, oversize rejection, zero-length
core, EOF and noncomponent direct routes. Evaluator/native expect42
after 6144 compound checks (7168 public detector calls), with an explicit evaluator budget of 1000000000.

Eight paired source mutations vary the layer index/value/branch, core
section ID and selection, inclusive size comparison, slice endpoint,
and size-header cursor. The emitted variants must compile and reject
the unchanged actual witnesses in the proof. Two further changed
emissions (next jump and reversed size comparison) have concrete
negative witnesses only. No full symbolic mutant replay.
