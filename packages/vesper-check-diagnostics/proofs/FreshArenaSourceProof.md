# Actual source fresh wire arena correspondence

This item-7 proof slice covers the source symbolic scalar allocator
and source wire arena append. It is independent of source parser,
solver correctness, cross-frame representation or runtime ownership.
It does not assert that a fixture's symbolic version key in a
different proof universe is a real arena offset.

## Source projection

The standalone [FreshArenaReplay.md](FreshArenaReplay.md) contains
the original source functions `fresh_val`, `intern`, `typed`,
`unknown`, `opaque`, and `shape`, together with Sundance
`fresh`, `make`, `truth`, `opposite`, and `input_bit`.
The bodies are unchanged. The source functions' qualified
dependencies are flattened into one replay module. The retained
source locks are:

| Path | Git blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |
| packages/vesper-sundance/src/bitvec.ves | 842a70e2903d9f88bc9e3c81e88f2cdae2370911 |
| packages/vesper-sundance/src/word_proof.ves | e9680323a219be36458e138767885a87cd10f6cc |
| packages/vesper-sundance/src/dpll.ves | 996728abdc85d9a4c71f23c0725ada9986a7477a |

The replay `Prover` contains precisely the accessed `ctx` and
`wires` fields. Its `Builder` preserves input count and gate rows
and supplies observation-only record fields; these functions do not
read or update the record fields. The fixture supplies a Context
(input budget, next index, falsity/assumption IDs) rather than proving
the real graph constructor or semantic truth of its literals.

## Kernel statements

- `FreshArenaProof.lean`: the exact emitted finite fresh allocation
  loop, success guard for non-Boolean kinds, and actual intern append
  and fresh-value return composition.
- `FreshArenaRead.lean`: accumulated bit count, old-prefix and new
  input-bit reads; actual scalar fresh-value output and state.
- `FreshArenaSegments.lean`: successful source allocation determines
  the precise descriptor, new arena size and retained prefix.
  Two actual consecutive signed/unsigned allocations have adjacent,
  nonoverlapping source arena segments, and both selected words remain
  readable. The final descriptor address calculation requires the
  explicitly stated nonwrapping arena-size bound.

These theorems quantify over supplied Context/arena and the original
successful finite evaluation at the stated fuel. Guard premises
include the exact input capacity/width and source next-index check,
not an invented solver outcome. Native controls also cover Boolean
width, opaque/unknown, exhausted capacity, next-index wrap, and
prefix preservation. The universal scalar success theorem does not
claim arbitrary malformed-context graph validity or input wire
injectivity outside the valid graph/input bound.

## Replay

In a scratch directory, save the code block in the replay file as
`FreshArena.ves` and copy the three Lean files alongside it.
Use the repository's bootstrap-vesper-4 and Lean 4.37.1 pins.

- `vesper check FreshArena.ves --json` expects an empty diagnostic list.
- `vesper build FreshArena.ves --no-opt -o FreshArena-native` builds the native controls. Running `./FreshArena-native` expects exit 42.
- `vesper emit FreshArena.ves --emit lean -o FreshArena.lean` normally emits the actual source definitions.
- With the scratch directory in Lean's module search path, kernel-check
  `FreshArena.lean` followed by `FreshArenaProof.lean`,
  `FreshArenaRead.lean`, and `FreshArenaSegments.lean` using Lean's
  `--trust=0 -o <module>.olean <module>.lean` command.

The printed axioms should be only `propext`, `Classical.choice`,
and `Quot.sound`, or none. This replay is deliberately standalone
and does not change manuscript proof gates.

