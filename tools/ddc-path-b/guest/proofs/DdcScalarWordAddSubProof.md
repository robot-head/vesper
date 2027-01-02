# Chapter 1 item 24: reference guest scalar addition and subtraction

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof connects the emitted `word` function from
`tools/ddc-path-b/guest/src/word.ves` to signed and unsigned scalar
addition and subtraction across all its admitted widths.

## Inputs, result and policy

The source admits width k in 1,2,4,8,16,32,64; any other width
returns zero/runtime fault. Admitted input bit patterns are narrowed
modulo W=2^k; the sign bit is H=2^(k-1). Unsigned values range from
0 to W-1; signed values range from -H to H-1 after two's-complement
decoding. The proof establishes these facts for the original mask,
sign detection and width guard, independently of other proof files.

For mathematical sum or difference z, define the lower and upper
representable values L and U. The actual modular source add and
subtract compute the wrapped bit pattern of z. Decoding that
pattern gives z when L<=z<=U, z+W below L, and z-W above U.
For either arithmetic operation and either signedness the source
overflow flag is true exactly when z falls outside [L,U]. The
actual saturation direction is correct on every flagged result.

The mode behavior is:

- V_WRAP and unrecognized mode values return the wrapped result,
  preserving the arbitrary incoming fault.
- V_CHECK returns the same wrapped payload; sets overflow fault 2
  exactly on mathematical overflow, otherwise preserves incoming fault.
- V_SATURATE returns the nearest representable endpoint on overflow,
  otherwise the normal result, and preserves incoming fault.

Each returned payload is below W. The source-specific checked
overflow payload is retained even though a typed primary handler
may discard that result. The separate primary probe compares
the checked error code and the wrapping primary result on fault,
and compares checked success or saturating result directly.

The proof concerns actual emitted scalar guest V_ADD/V_SUB
semantics, not unrelated arithmetic operations, a full typed source
translator theorem, native ABI, independent compiler build fidelity
or release acceptance. Primary typed comparisons exercise 8,16,32,64
integer types; 1,2,4 are admitted internal guest widths only.

## Replay inputs and expected results

Use official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit
`6be762c4573d467cf3159beda61a8e74cc269a36`).

The scratch extraction input copies exact declarations of V_OVERFLOW,
V_RUNTIME, V_WRAP, V_SATURATE, V_CHECK, V_ADD, V_SUB, V_MUL, V_DIV,
V_REM, V_SHL, V_SHR, V_AND, V_OR, V_XOR, WORD_BITS, WORD_MASK and
SIGN_BIT from `tools/ddc-path-b/guest/src/lib.ves`, followed by
the complete source of `tools/ddc-path-b/guest/src/word.ves`
beginning at `const HASH_OFFSET`. The source module import is
omitted because the constants are present directly. Expected
diagnostics are empty; optimized and unoptimized emitted Lean
outputs are byte-equal. The generated module name is
`ScalarWordAddSubExtract`. Its compiled module is an input to
`DdcScalarWordAddSubProof.lean` in the same module search path.
The theorem suite and actual concrete controls expect kernel
acceptance and standard Lean axioms only.

The separate primary probe `DdcScalarWordAddSubControl.probe`
is appended verbatim to the scratch source module. For each primary
width it exercises 16 raw boundary patterns including narrowed
upper bits where applicable, ordered pairs, both operations,
three modes and signed/unsigned types. The typed Fail handler and
wrapping payload comparison distinguish fault from payload.
Evaluator and native expect 42 and exact count 12288.

Concrete actual emitted controls cover all seven widths, signed
and unsigned positive/negative overflow, both mode policies,
narrowed operands, ordinary no-overflow results and arbitrary
incoming fault/mode. Separate genuine source substitutions change
either result mask, unsigned carry/borrow comparison, signed
add/sub overflow sign condition, subtraction saturation direction,
signed negative saturation endpoint, or checked fault code.
Each mutated source should separately check/emit/compile; its
corresponding unchanged actual concrete witness should reject.
