# Selected source strong-update post metadata

The proof scope is two distinct ordinary unsigned scalar formal parameters of width at most 64, each with no pre-predicate and a same-width strong-update refinement containing a direct binary Eq between its current binder and the other old formal name. The native observer uses the real compiler parser and interner. It extracts actual before/after type nodes, alias resolution, type/name/list/expr table indices, declared pass mode, predicate state and selected raw operand/name records. It is not a theorem of full source checking or solver soundness. The observer's explicit aggregate helpers return false; the ordinary scalar guard excludes the aggregate branches and no aggregate semantics is asserted.

The finite source projection uses exact selected production bodies with array/table adapters. In particular, actual source `named` uses a finite byte-spelling lookup instead of the real interner, and actual aggregate helper calls are constrained by the ordinary scalar guard. The native raw stream anchors these table inputs to the actual source. The fixture's synthetic Summary ordinal type id and Eq spelling adapter code do not equal arbitrary source type or symbol ids.

## Replay

First replay [the native observer](PostMetadataObserverReplay.md) and [the finite source](PostMetadataFiniteReplay.md). Use Lean 4.37.1 with trust 0. The original generated module has the partial recursive result type Shape without a Nonempty instance. In the generated Metadata.lean only, immediately before `mutual\n  structure «Pred»  where`, insert the following single line:

```lean
instance : Nonempty Shape := ⟨⟨0, 0⟩⟩
```

The adapted generated file SHA-256 is `1a14423cdea74e98a5c1ed4fa333b20e78ea9e0ac0adab1cbbc31a261afcf4c6`; removing this exact line and its terminating newline restores the raw generated SHA-256. All theorem equations use the emitted fuel functions, not the opaque partial definition or an assumed default result.

Place generated Metadata.lean and the three handwritten Lean modules in the same scratch import root and set LEAN_PATH to that directory. Compile the modules in this order with `lean --trust=0 -o NAME.olean NAME.lean`:

1. Metadata
2. MetadataData
3. MetadataConcrete
4. MetadataCuts

MetadataData contains exact finite source table inputs independently decoded from the native observer stream. MetadataConcrete checks eight complete selected row results from the real finite inputs. MetadataCuts proves the arbitrary selected-operand continuation under actual input expression-kind, name and suffix-query equalities. The printed axioms are limited to propext, Classical.choice and Quot.sound.

No source lookup, nominal type, source runtime, arbitrary metadata, production solver, or whole Chapter 1 theorem follows from these bounded ordinary metadata statements.

## Source declaration locks

The replay source functions and row representations are anchored to these repository blobs:

- `packages/vesper-check-diagnostics/src/source_proof.ves`: `50c405dba5d549578633d4dd3bfd522c913bd22a`
- `packages/vesper-check-diagnostics/src/source_contracts.ves`: `a99ec19764a78386f7e7873bdd01b7460d2ec433`
- `packages/vesper-ast/src/lib.ves`: `b24f4e8beccbee99e3bfaebefe87494698969822`
- `packages/vesper-ast/src/lower.ves`: `d41f387445cfe0008ae185e2c0b9ff1a86d38ce0`
- `packages/vesper-ast/src/refined_values.ves`: `ad16687ab103ebe14a5b89e7b1f531be7608b549`
- `packages/vesper-std/intern/src/lib.ves`: `cbea81b71f839d33257d38dd94afdc38de68a0fc`
- `packages/vesper-check-data/src/util.ves`: `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`
- `packages/vesper-check-diagnostics/src/modes_4axis.ves`: `680d8d4ee612dcb7bd5d51138038427b2b7cf304`
- `packages/vesper-sundance/src/terms.ves`: `8eb32f8458b5b8628ffb0c13115de59a33daa8d8`

The package manifests for the linked native observer resolve to the repository's AST, parser, name intern and I/O package closure. The observer and finite replay require the compiler's normal package and source modes; they do not rely on an unmerged proof module or a manuscript gate.
