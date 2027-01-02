# Chapter 1 item 24: reference guest signed wide multiplication

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the signed wrapping, checked and saturating
multiplication branches of the reference guest's wide integer runtime.

## Source and mathematical contract

`tools/ddc-path-b/core/src/ops.ves::arithmetic` emits wide runtime calls
through `v_wop`. Multiplication selects V_MUL; `*%`, ordinary `*` and
`*|` select V_WRAP, V_CHECK and V_SATURATE respectively. The adapter
in `tools/ddc-path-b/core/src/abi.ves::integers` names
`wide::wide` in `tools/ddc-path-b/guest/src/wide.ves`.

Represent the two UInt64 limbs of a value by rank lo + 2^64*hi.
Let W=2^128 and H=2^127. The actual high-word sign-bit test agrees with
the mathematical rank boundary H. Signed rank subtracts W when the sign bit
is set, giving the signed interval -H through H-1. The actual two's
complement negation gives the modular absolute magnitude for negative
operands, including the signed minimum. The mathematical signed rank
is the magnitude rank with the corresponding sign.

The standalone proof includes the actual 64-by-64 multiplication
and full unsigned 128-by-128 magnitude product lemmas. The full
product combines its three partial-product pairs and high-high term;
the magnitude payload is the mathematical magnitude product modulo
W, and its overflow flag is exact. Signed multiplication applies
the sign of the product and a bound H for negative results or H-1 for
nonnegative results, including the original magnitude overflow flag.
The combined signed overflow flag holds exactly when the signed
mathematical product lies outside the signed interval.

The caller theorems quantify arbitrary signed operand limbs and
incoming UInt32 fault words. V_WRAP returns the rank of the
mathematical signed product modulo W and preserves the incoming
fault. V_CHECK returns that same wrapped payload, including on
overflow, and assigns V_OVERFLOW precisely on the overflow branch;
otherwise it preserves the incoming fault (including an incoming
V_OVERFLOW). V_SATURATE clamps the signed value to -H or H-1 as
appropriate and preserves the incoming fault.

The source-linked proof does not require another repository proof
module. Division, other operations, C adapter ABI layout, independent
reference compiler compilation and release acceptance are outside
its scope.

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
aspect proofs ddc-wide-signed-product -- VESPER LEAN
```

The task reads the actual source and constants from the checkout,
extracts the complete wide module in scratch space, and requires
clean diagnostics, equal optimized and unoptimized extraction,
kernel acceptance of the theorem suite and concrete controls,
and standard Lean axioms only.

Independent source mutations reverse the product sign, omit left
operand magnitude conversion, reverse the signed bound comparison,
discard the magnitude overflow flag, swap the saturating endpoints,
and alter the checked fault code. Each changed source must check,
emit and produce a kernel-checked generated module; the unchanged
proof and corresponding concrete changed-output control must be
rejected.

The differential consumer compares the actual guest branches with
primary Vesper i128 ordinary multiplication under typed
`Fail[ArithOverflow]`, wrapping and saturating operators. The
eight-element limb boundary set gives 4,096 ordered full-width
operand pairs, including signed minimum/maximum, negative one, zero,
and positive/negative sign combinations. Each is exercised in
three guest modes, for 12,288 actual calls. Returned bits are compared
even on checked failure; the nonzero incoming fault sentinel is
checked for preservation or replacement. Expected evaluator and
Linux native result is 42. This finite comparison complements the
arbitrary-input kernel proof.
