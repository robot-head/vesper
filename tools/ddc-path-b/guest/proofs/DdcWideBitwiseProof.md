# Chapter 1 item 24: reference guest wide bitwise operators

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the actual wide integer bitwise branches of the
reference guest runtime.

## Source and mathematical contract

`tools/ddc-path-b/core/src/ops.ves::arithmetic` generates wide runtime
calls through `v_wop`. The operation selector maps bitwise AND, OR and
XOR to V_AND, V_OR and V_XOR. The adapter in
`tools/ddc-path-b/core/src/abi.ves::integers` names the
`wide::wide` implementation in
`tools/ddc-path-b/guest/src/wide.ves`.

Represent a wide value by rank lo + 2^64 * hi, where lo and hi are
UInt64 limbs. Rank is below 2^128. Its modulus and quotient with
respect to 2^64 recover the low and high limbs. Bitwise AND, OR and
XOR commute with these limb projections. Thus each actual two-limb
bitwise result corresponds exactly to the mathematical bitwise
operation on the ranks.

The caller theorems quantify arbitrary operand limbs, sign selection,
mode words and incoming fault words. The bitwise branches return
before other arithmetic policy decisions. Each theorem states both
the exact returned rank and preservation of the incoming fault.
The universal rank interpretation concerns the same 128 bits for
signed and unsigned values; it does not reinterpret negative values
as unbounded mathematical integers.

The proof does not cover other arithmetic operations, complete
translation, C adapter ABI layout, independent compiler builds or
release acceptance.

## Standalone replay

Use the repository-pinned Aspect CLI, official Vesper
`bootstrap-vesper-4` x86_64 Linux executable (SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).

For an isolated local replay without usage or OTLP reporting, set the
Aspect process environment to `DO_NOT_TRACK=1`,
`OTEL_TRACES_EXPORTER=none`, `OTEL_LOGS_EXPORTER=none` and
`OTEL_METRICS_EXPORTER=none`; do not supply collector endpoints or
user-level exporter configuration. Invoke the native Aspect task,
substituting the tool paths:

```text
aspect proofs ddc-wide-bitwise -- VESPER LEAN
```

The task reads the actual guest source and constants from the
checkout, extracts the complete wide module in scratch space, and
requires clean diagnostics, equal optimized and unoptimized
extraction, kernel acceptance of the theorems and concrete controls,
and standard Lean axioms only. Independent source mutations change
the AND high-word operator, OR low-word operator, XOR high-word
operand and incoming fault preservation. Each changed source must
check, emit and produce a kernel-checked generated module; its
unchanged theorem suite and corresponding concrete changed-output
control must be rejected.

The primary differential consumer executes the actual guest branches
against primary Vesper u128 and i128 bitwise operators. The limb
boundary set covers zero, one, values around bit 32, the signed
threshold and all-ones words. All 4,096 ordered pairs exercise three
operations, each under V_WRAP, V_CHECK and V_SATURATE in both signed and
unsigned interpretations (73,728 actual guest calls). Each comparison
checks all returned bits and a nonzero fault sentinel. Expected
evaluator and Linux native result is 42. This finite differential
control complements the universal kernel theorem.
