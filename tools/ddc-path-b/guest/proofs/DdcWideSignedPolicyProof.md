# Chapter 1 item 24: signed reference guest wide addition and subtraction

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This proof covers the signed checked and saturating policies of the
reference guest's wide integer runtime. It is standalone and uses the
actual emitted guest definitions.

## Source and mathematical contract

`tools/ddc-path-b/core/src/ops.ves::arithmetic` emits
`v_wop(operation,mode,sign,left,right)` for wide integer operands.
Ordinary addition and subtraction select V_CHECK; the saturating
operators `+|` and `-|` select V_SATURATE. The adapter in
`tools/ddc-path-b/core/src/abi.ves::integers` delegates to
`wide::wide` in `tools/ddc-path-b/guest/src/wide.ves`.

Let W=2^128 and H=2^127. The unsigned rank of the two
UInt64 limbs is lo + 2^64 * hi. Signed rank subtracts W when the
high sign bit is set, giving -H through H-1. For arbitrary limbs
and incoming fault words:

* The actual sign-bit test agrees with the mathematical rank boundary.
* Checked addition and subtraction return the wrapped signed result,
  including on overflow. The fault is assigned V_OVERFLOW when the mathematical sum or
  difference lies outside the signed range; otherwise the incoming
  fault is preserved (including an incoming V_OVERFLOW).
* Saturating addition and subtraction clamp the mathematical result
  to the signed range and preserve the incoming fault.

These statements concern the signed V_CHECK and V_SATURATE addition
and subtraction branches of the emitted guest function. The
source-linked proof does not establish C adapter ABI layout,
independent translator/compiler build fidelity, multiplication,
division, shift policies or release acceptance.

## Standalone replay

Use the repository-pinned Aspect CLI, official Vesper
`bootstrap-vesper-4` x86_64 Linux executable (SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).

Invoke the native Aspect task, substituting the tool paths:

```text
aspect proofs ddc-wide-signed-policy -- VESPER LEAN
```

The task reads the exact guest source and constants from the checkout
and extracts the complete wide module in scratch space. It requires
clean diagnostics, optimized and unoptimized extraction equality,
kernel acceptance of the theorem and boundary controls, and only
standard Lean axioms. The mutation controls independently change the
signed add overflow predicate, signed subtract overflow predicate,
subtraction clamp direction and checked fault code. Each changed source
must check and emit, and its generated module must kernel-compile; the
unchanged proof and corresponding changed-output concrete control must
then be rejected.

The differential consumer compares the actual guest branches with
primary Vesper i128 checked operators under the typed
`Fail[ArithOverflow]` handler, wrapping operators and saturating
operators. The boundary set covers low-word carry, high-word sign
thresholds, zero, negative one, signed minimum and signed maximum.
All 4,096 ordered operand pairs exercise four branches (16,384
operations). The control checks returned payload even for checked
errors and fault preservation for successful and saturating operations.
Expected evaluator and Linux native result is 42. This finite execution
control is distinct from the universal kernel proof.
