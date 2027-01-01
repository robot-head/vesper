# Chapter 1 item 24: reference guest unsigned wide multiplication

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the unsigned wrapping, checked and saturating
multiplication branches of the reference guest's 128-bit runtime.

## Source and mathematical contract

`tools/ddc-path-b/core/src/ops.ves::arithmetic` emits wide runtime
calls through `v_wop`. Multiplication selects V_MUL; `*%`, ordinary
`*` and `*|` select V_WRAP, V_CHECK and V_SATURATE respectively.
The adapter in `tools/ddc-path-b/core/src/abi.ves::integers` names
`wide::wide` in `tools/ddc-path-b/guest/src/wide.ves`.

Represent two UInt64 limbs by rank lo + M*hi, where M=2^64 and
W=M*M=2^128. The proof includes the actual 64-by-64 source
multiplication lemma needed for the full product, using its four
32-bit partial products and carry decomposition.

For arbitrary input pairs a and b, the actual full product uses
z=multiply(a.lo,b.lo), x=multiply(a.lo,b.hi), and
y=multiply(a.hi,b.lo). The mathematical product is

```text
z.lo + M*(z.hi + x.lo + y.lo)
     + W*(x.hi + y.hi + a.hi*b.hi)
```

The returned rank is the product modulo W. The overflow flag is
true exactly when the mathematical product is at least W: the
high-high product, either cross high word, or either carry in
the high-word accumulation. The actual helper sets the flag
independently of its incoming value.

The caller theorems quantify arbitrary unsigned operand limbs and
incoming UInt32 fault words. V_WRAP preserves the incoming fault
and returns the wrapped product. V_CHECK returns the same wrapped
payload, including on overflow, and assigns V_OVERFLOW precisely
on the overflow branch; otherwise it preserves the incoming fault.
V_SATURATE clamps overflow to UINT128_MAX and preserves the
incoming fault. This is a standalone source-linked proof; it does
not require another proof module from the repository.

Signed multiplication, division, other operations, C adapter ABI
layout, an independent reference compiler build and release
acceptance are outside this theorem's scope.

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
aspect proofs ddc-wide-product -- VESPER LEAN
```

The task reads actual source and constants from the checkout,
extracts the complete wide module in scratch space, and requires
clean diagnostics, equal optimized and unoptimized extraction,
kernel acceptance of the theorems and concrete controls, and
standard Lean axioms only.

Independent source mutations omit the high-high overflow term,
a cross high word, the first high-word carry or the second
high-word carry; alter the checked fault code; and swap the
saturating endpoints. Each changed source must check and emit,
and its generated module must kernel-compile. The unchanged
theorem suite and corresponding changed-output concrete control
must be rejected.

The primary differential compares the actual guest branches with
the primary u128 `*%`, `*|` and ordinary multiplication under a
typed `Fail[ArithOverflow]` handler. The eight-element limb
boundary set gives 4,096 ordered full-width operand pairs and
12,288 actual guest calls across three modes. The returned payload
is compared even on checked failure; a nonzero incoming fault
sentinel is checked for preservation or replacement. Expected
evaluator and Linux native result is 42. The finite differential
complements the arbitrary-input kernel proof.
