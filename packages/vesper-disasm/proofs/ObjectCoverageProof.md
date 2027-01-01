# ABI object symbol table correspondence

The source boundary for Chapter 1 item 23 is the relocatable-object
symbol reader in `packages/vesper-disasm/src/object.ves`.
The ABI checker in `packages/vesper-tool-semver/src/object.ves` consumes
these rows. Its `embedded` operation finds the local data symbol
`vesper_abi_record_v1`, recovers the record, checks target agreement,
and calls `covers`. Its `defined` predicate counts matching nonempty
exported code rows via `symbol_named` and `object_field`.
ELF, Mach-O, and COFF share the extracted bounds and selection helpers.

The kernel proof imports Lean definitions extracted from the current
Vesper source:
- `span_exact`: the span guard is equivalent to the mathematical
  half-open extent fitting in the containing size.
- `table_exact`: table admission requires positive entry size and
  containment of the mathematical table extent, for all UInt64 inputs.
- `selected_exact`: the four selection modes identify exactly the
  specified code/data and external/local classifications.
- `field_exact`: under a representable array length, valid full row,
  and column below five, the accessor returns the mathematical
  row/column index without wrapped multiplication or addition.

These results leave arbitrary binary decoding, complete symbol
coverage, digest and provenance verification, native call correctness,
and semver comparison as separate obligations. Name matching is an
executable control, not a theorem: extraction does not model its
sequence equality.

## Replay

Supply a native Vesper compiler with Lean extraction support and
Lean 4.37.1. Run the standalone Aspect task from the checkout:

`aspect proofs object-coverage -- VESPER LEAN`

The task extracts the current source declarations, checks that optimized
and unoptimized output agree, compiles the generated Lean module, and
checks the correspondence theorems and concrete controls. It accepts
only standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`selected_exact` is axiom-free.

The mutation controls change the span or table bound to strict
inequality, omit the external-code filter, and change the five-word
row stride. Every mutant must type-check and emit a kernel-compilable
module, but fail the unchanged proof. Removing the zero-entry-size
guard must instead fail source checking with E0401.

The native task also builds five real Vesper ABI objects (x86_64 ELF,
Mach-O, and COFF; AArch64 ELF and Mach-O), and reads them using the
current disassembler package. A lossless hexadecimal transport supplies
the bytes to the evaluator and native probe. Each object must have the
expected format, a unique nonempty exported function and local ABI
record of the expected architecture, correct selection exclusions,
and no matching nonexistent or wrongly decorated symbol. A 16-byte
truncated prefix must yield no exported code. Both probe engines
return 42. The probe neither executes nor links the generated libraries.
