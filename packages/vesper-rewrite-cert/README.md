# Checking rewrite certificates

`@vesper/rewrite-cert` checks binary rewrite chains independently of
`@vesper/optimize`. Its input is a byte slice. It uses no compiler state.
Run the package tests or inspect a compiler-produced example from the
repository root with a native Vesper CLI.

```sh
vesper test packages/vesper-rewrite-cert
vesper build tools/ddc-path-b/replay -o replay
VESPER_WASM_REWRITE_CERT=1 vesper build --target wasm32-wasip2 tools/ddc-path-b/tests/checked.ves -o checked.wasm
./replay checked.wasm.vrwc
```

The example gives the following proof.

```text
integer 2 i64 2 -> 0 by 0
  2 = 0 rule 1 0
```

At source site 2, proof row 0 establishes that term 2 (`x + 0`) equals
term 0 (`x`). Rule 1 binds its variable to term 0. The independent reader
checks the equation. The [optimizer](../vesper-optimize/README.md) also
checks both endpoints against its trees before installing the change.
A site is meaningful only within its source module. The
[build audit](../../tools/ddc-path-b/README.md#reading-the-test-evidence)
binds the module, output and certificate to the same signed recipe.

## API

- `encode_chain` takes a sequence of `RewriteStepWire` values. It checks
  each encoded step and returns the complete version 2 chain.
- `verify_rewrite_certificate_chain` requires version 2. `decode_chain`
  checks the same conditions and returns the typed steps. To read one
  step at a time, call `rewrite_reader`, then `next` exactly `len()` times
  on the same immutable slice. A failed read leaves the cursor at the
  rejected step. A chain has passed only after the last read succeeds.
- `cert_error_step` returns the zero-based index, or the step count for
  trailing bytes. `cert_error_reason` and `cert_reason_text` describe the
  refusal. `verify_certificates` also accepts version 1, whose integer
  steps contain prefix terms and no site. The bootstrap gate requires
  version 2.

The [native conformance test](../../tools/ddc-path-b/tests/vectors/src/main.ves)
uses the same fixtures as the unit evaluator. It writes 96 rule applications,
a mixed chain covering all five domains and exact-boundary inputs.
`aspect bootstrap test-rewrite-chain` feeds each file to the standalone
reader and checks the rejection of an extra byte after a full 1 MiB chain.

## Version 2 format

Integers are little-endian and fixed width. There is no padding. The
header contains ASCII `VRWC`, byte 2 and a `u16` step count in 1 through
4,096. Each step begins with a one-byte tag and a `u32` source site.
The site `u32::MAX` is reserved. The reader rejects unknown tags,
truncation, trailing bytes and inputs larger than 1 MiB.

| Tag | Payload in wire order |
| --- | --- |
| 1 | Integer width, term and proof counts, input, output, conclusion, terms, proofs |
| 2 | `u16` operation count followed by a destination trace |
| 3 | Handler opcode 1, linearity byte 1 and `u16` state words, or opcode 2 and `u32` live linear count zero |
| 4 | Four `u64` values for base, used, capacity and grade, then a `u16` count and pairs of `u64` size and alignment |
| 5 | Width, scalar operation, vector operation, `u64` elements remaining, byte lane count and pairs of byte indices |

Width bytes 0 through 3 mean `u8`, `u32`, `u64` and `i64`. Operation
bytes 0 through 2 mean addition, subtraction and multiplication.

### Integer steps

Counts and indices are `u16`, with zero-based indices. A step has
1–4,096 terms and 1–8,192 equalities. A term starts with a byte tag.
Tag 1 carries an `i128` literal that fits the step's width. Tag 2 carries
a `u32` input identifier. Tags 3 and 4 carry a checked or wrapping
operation and two earlier term indices. Leaves have depth one. The
maximum term depth is 128. Shared subtrees need only one entry.

A proof row contains a tag byte, its two term indices, then the
following fields. Every proof reference points to an earlier row.

| Tag | Rule | Extra fields |
| --- | --- | --- |
| 0 | Reflexivity | None |
| 1 | Application | Rule byte, substitution count byte, one to three term indices and a guard index |
| 2 | Congruence | The left and right child proofs |
| 3 | Symmetry | The proof to reverse |
| 4 | Transitivity | Two proofs with a common middle term |

For application, `u16::MAX` means no guard. A rule discarding an
expression needs a total leaf or a proof equating that expression with
one. Without this check, replacing `(x + 1) * 0` with zero would hide
overflow. Congruence keeps the operator and its overflow behavior. The
conclusion row must connect exactly the declared input and output.
[The checker](src/dag.ves) follows the 24 rule IDs in
[`RewriteWitness.lean`](../../lean/RewriteWitness.lean), including the
checked and wrapping constant folds.

### Side conditions

Each destination operation starts with a byte. Hole identifiers and
ages are `u32`. A sort byte of 0 denotes an inline field and 1 a boxed
cell.

| Opcode | Operation | Extra fields |
| --- | --- | --- |
| 1 | Open block | Fresh root, sort |
| 2 | Fill constructor | Parent, sort, first child, `u16` child count, child sort |
| 3 | Fill leaf | Hole, sort, value age |
| 4 | Close block | None |
| 5 | Give up | Hole |
| 6 | Fail block | None |

Each trace is nonempty. Every child is fresh, belongs to the parent's
age and needs a distinct fill or give-up. A constructor can expose at
most 256 children. No block can close with open holes. A successful
block cannot have given up a hole. A value from a younger block cannot
fill an older hole.

A region step records at least one allocation. The reader checks that
the limit fits, the grade fits the unused capacity and every alignment
is a positive power of two. Each request charges padding plus size.
A SIMD step describes a full 128-bit wrapping pointwise operation. The
operations must agree and both source indices for lane `i` must be `i`.
The remaining length must cover every lane. The scalar tail lies outside
the step.

The byte checker establishes these local facts under the interpretation
of the recorded inputs. It cannot infer the number of live resources
from a binary handler record or prove that the supplied source and
machine code correspond. Chapter 10 distinguishes those obligations from
the [Lean results](../../lean/RewriteWitness.lean) on the decoded proofs.
