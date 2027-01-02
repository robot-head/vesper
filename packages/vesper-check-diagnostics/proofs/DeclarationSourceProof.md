# Actual selected declaration and post metadata

The direct declaration observer selects a unique ordinary direct `swap` call using the actual parsed AST and actual global function-name scan, records its exact declaration parameter-list pointer and two parameter storage rows, and confirms its unique outer-block caller statement and preceding simple bindings. The finite replay selects those actual parameters, invokes the original finite metadata function separately at the two parameter indices, and retains the actual source IDs. The fixture-specific Summary ordinal type and Eq spelling code are separate from actual source identity.

The kernel checks four complete direct-site equations, eight complete parameter metadata equations, four complete direct-post-metadata executions, and an arbitrary emitted outer composition under exact selected-site and metadata-read equations. The two focused source mutations have changed full site equations and exclude the original site result. No proof of arbitrary source parser, source typechecker, runtime frame identity, callee effects, solver soundness, or Chapter 1 criterion closure follows. Native lexical observations do not prove a runtime Frame.locals lookup, and the actual numeric interpretation of a wire valuation remains a semantic premise.

## Replay

First replay [the actual native observer](DeclarationObserverReplay.md) and [the finite source](DeclarationFiniteReplay.md). Use Lean 4.37.1 with trust 0. In the normally emitted Declaration.lean, immediately before `mutual\n  structure «Pred»  where`, insert the same single type-only instance as the original metadata replay:

```lean
instance : Nonempty Shape := ⟨⟨0, 0⟩⟩
```

The adapted generated file SHA-256 is `4e0bab5d53ef8d1a9d267537d72b39170d02cfddac64dda415bb703e9826d1ff`; removing the exact line and terminating newline restores the normal emitted bytes. All checked equations use the fuel-based emitted definitions, not a partial default.

Put the generated Declaration.lean and the handwritten proof files in a scratch import root; set LEAN_PATH to it and use `lean --trust=0 -o NAME.olean NAME.lean` in this order:

1. Declaration
2. DeclarationData
3. DeclarationCuts
4. DeclarationCase0
5. DeclarationCase1
6. DeclarationCase2
7. DeclarationCase3

The axiom audits allow only propext, Classical.choice and Quot.sound. The source-mutation replay is in [DeclarationMutationReplay.md](DeclarationMutationReplay.md).

## Source and dependency locks

The declaration observer and its source projections are anchored to these repository blobs. They do not rely on unmerged proof imports or CI/manuscript gate edits.

- `packages/vesper-check-diagnostics/src/source_proof.ves`: `50c405dba5d549578633d4dd3bfd522c913bd22a`
- `packages/vesper-check-diagnostics/src/source_contracts.ves`: `a99ec19764a78386f7e7873bdd01b7460d2ec433`
- `packages/vesper-ast/src/lib.ves`: `b24f4e8beccbee99e3bfaebefe87494698969822`
- `packages/vesper-ast/src/lower.ves`: `d41f387445cfe0008ae185e2c0b9ff1a86d38ce0`
- `packages/vesper-ast/src/refined_values.ves`: `ad16687ab103ebe14a5b89e7b1f531be7608b549`
- `packages/vesper-std/intern/src/lib.ves`: `cbea81b71f839d33257d38dd94afdc38de68a0fc`
- `packages/vesper-check-data/src/util.ves`: `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`
- `packages/vesper-check-diagnostics/src/modes_4axis.ves`: `680d8d4ee612dcb7bd5d51138038427b2b7cf304`
- `packages/vesper-sundance/src/terms.ves`: `8eb32f8458b5b8628ffb0c13115de59a33daa8d8`
- `packages/vesper-ast/Loom.toml`: `19f5e0feae059812ea71232df5d01880d399ddd8`
- `packages/vesper-std/arena/Loom.toml`: `1b930fcf194f27d78af5e8c64a31c1e68a63f10d`
- `packages/vesper-std/intern/Loom.toml`: `ba9d2664c0e88dce252766026621064e2a99c505`
- `packages/vesper-std/fs/Loom.toml`: `c593c680faf48d872792688d7a7db1709da952c8`
- `packages/vesper-std/sugar/Loom.toml`: `588b8de95bff5c8624c628c0097c97e39cfcc4c5`
- `packages/vesper-std/fmt/Loom.toml`: `c6da49f0f57455ab1ebb929ceab5829602c7e85f`
- `packages/vesper-serde/Loom.toml`: `97b0e67752eefa3ac73fd30402bad79bd1ae5105`
- `packages/vesper-check-data/Loom.toml`: `d8fcadc7a644ac67a15b0b29f4b95007eba99341`
- `packages/vesper-front/Loom.toml`: `b1059650e2a1abd8ad7dbd902f994ff815c7d857`
- `packages/vesper-std/io/Loom.toml`: `2bd156bfacb15a035d6b4df45f3bee4bc18679d6`
- `packages/vesper-ffi/Loom.toml`: `dbbc97847a2717c17a2cc76d2791a191f84fab82`
- `packages/vesper-lanes/Loom.toml`: `a94873907ed808074cf90e6a38bbc6a082ddda00`
- `packages/vesper-bench/attribute/Loom.toml`: `331d16c1e84876b55ec51cd7efcc81c536419f7b`
- `packages/vesper-std/core/Loom.toml`: `f241c1b01a40d41b5c22f3b5255bea6877556050`
