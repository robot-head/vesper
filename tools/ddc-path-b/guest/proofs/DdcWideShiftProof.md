# Chapter 1 item 24: reference guest wide shift count policy

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the actual wide integer shift count dispatch and
word-boundary behavior of the reference guest runtime.

## Source and mathematical contract

`tools/ddc-path-b/core/src/ops.ves::arithmetic` generates wide runtime
calls through `v_wop`. The operation selector maps the two shift
directions to V_SHL and V_SHR. The adapter in
`tools/ddc-path-b/core/src/abi.ves::integers` names the
`wide::wide` implementation in
`tools/ddc-path-b/guest/src/wide.ves`.

Represent the count words by rank lo + 2^64 * hi. The actual checked
guard rejects exactly ranks at least 128: any nonzero high word or
low word at least 128. The rejected branch returns the all-zero pair
and assigns V_OVERFLOW. In every other branch the actual helper
receives rank modulo 128, with direction and sign as provided and
the incoming fault word preserved.

The kernel also verifies the actual shift helper at zero and at the
64-bit word boundary: zero leaves both words unchanged; a left shift
by 64 moves the low word to the high word and zeroes the low word;
an unsigned right shift by 64 moves the high word to the low word and
zeroes the high word. Signed right shift by 64 fills the high word
with all ones exactly when the sign bit is set, which agrees with
the numerical high-word sign threshold.

The caller and count theorems quantify arbitrary operand limbs,
count limbs, sign choice, mode words and incoming fault words.
The complete arbitrary-count bit-movement semantics of the shift
helper are outside the universal kernel theorem; the finite
differential below exercises every normalized count. No other
arithmetic operations, C adapter ABI, independent compiler build or
release acceptance is claimed.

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
aspect proofs ddc-wide-shift -- VESPER LEAN
```

The task reads the actual guest source and constants from the checkout,
extracts the complete wide module in scratch space, and requires clean
diagnostics, equal optimized and unoptimized extraction, kernel
acceptance of theorems and concrete controls, and standard Lean axioms
only. Independent source mutations remove the high-count guard,
reduce the count modulo 64, reverse signed fill polarity and
replace the right-shift word crossing. Each changed source must
check, emit, and produce a kernel-checked generated module; its
unchanged theorem suite and corresponding concrete changed-output
control must be rejected.

The primary differential uses real Vesper checked shifts under
`Fail[ArithOverflow]` and wrapping u128/i128 shift builtins.
The eight-element limb boundary set gives 64 operand bit patterns.
Every count 0 through 127 and nine count boundary combinations
(including nonzero high counts and all-ones words) are exercised.
Each count is tested with both directions, both sign interpretations
and all three valid mode words (105,216 guest calls). The guest
V_SATURATE shift branch uses the same normalized-count semantics as
V_WRAP; it does not perform numerical signed or unsigned clamping.
The control checks returned bits and incoming nonzero fault sentinel,
as well as the zero result and V_OVERFLOW on checked failure.
Expected evaluator and Linux native result is 42.
