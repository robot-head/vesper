# Wide integer magnitude step

`MagnitudeStep.lean` relates the extracted Vesper `magnitude_step` from
`packages/vesper-front/src/util.ves` to mathematical natural-number
arithmetic. The two `UInt64` input words represent
`hi.toNat * 2^64 + lo.toNat`.

* `Vesper.Magnitude.invalid` proves rejection of any radix outside
  {2, 8, 10, 16}, or any digit greater than or equal to its radix.
* `Vesper.Magnitude.exact` proves that, for a valid radix and digit, the
  step computes `N = (hi.toNat * 2^64 + lo.toNat) * radix.toNat + digit.toNat`.
  It returns the high and low words of N exactly when N fits in 128 bits
  (N < 2^128), and `none` otherwise.

The proof uses `UInt64.toNat` identities and natural-number arithmetic.
It checks the emitted limb arithmetic, including the extracted
`checked_mul_u64` and `checked_add_u64` dependencies, before proving the
model's range condition. Its public theorems depend only on the
standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

## Replay

Use the repository-pinned Lean 4.37.1 and a Vesper executable with Lean
extraction support. In a scratch directory, copy the following three
declarations verbatim from `packages/vesper-front/src/util.ves`, keeping
their order, into a standalone file named `magnitude.ves`:

1. `const MAGNITUDE_LIMB_BITS`
2. `const MAGNITUDE_LIMB_MASK`
3. `pub fn magnitude_step`

Place one blank line between the two constants and the function.
No handwritten or generated substitute for any declaration belongs in
this input. The compiler supplies the referenced checked arithmetic
functions during extraction.

Run the following commands from the scratch directory, with the tools
on PATH:

```text
vesper emit --emit lean magnitude.ves -o MagnitudeExtracted.lean
vesper emit --no-opt --emit lean magnitude.ves -o MagnitudeNoOpt.lean
lean -o MagnitudeExtracted.olean MagnitudeExtracted.lean
```

Compare the two emitted Lean files byte-for-byte. Copy
`MagnitudeStep.lean` from this directory into the scratch directory.
Set `LEAN_PATH` to the scratch directory and run:

```text
lean MagnitudeStep.lean
```

The two `#print axioms` declarations report the trusted assumptions of
the public theorems. They must not include any generated native-check
axioms or `sorryAx`. To exercise the proof's source sensitivity,
independently mutate the digit guard from `>=` to `>`, remove the high-word
carry argument by replacing it with zero, or omit the lower limb from
the low-word recombination. Repeat extraction and compilation for each
mutation, in its own scratch directory, and check that the unchanged
proof rejects every mutant.

This is a per-step arithmetic correspondence proof. It does not establish
the lexer grammar, source bounds, separator handling, suffix or sign
semantics, the loop folding digits, or end-to-end compiler correctness.
