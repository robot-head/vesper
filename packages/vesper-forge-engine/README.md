# Stage 2 Forge

The Stage 2 driver in `@vesper/driver-commands` dispatches `forge check`,
`expand`, `migrate` and `lean` directly to `run_forge` in
`@vesper/cli-engine-commands`. That command calls `forge_source` without
a host callback. The engine returns the command output,
the error bytes and any provenance manifest. The CLI creates the
requested manifest exclusively before printing the dependent Lean
module. An existing file survives a failed command.

## From source to evidence

1. Read bounded, regular input files, validate the policy and expand
   local sugars. Keep the original bytes for source digests.
2. Bind the package namespace and grants. Resolve quotation names,
   assign fresh local names and render the expansion. Compose the
   quotation and sugar maps before reporting locations in the input.
   Carry each sugar's introduced ranges and capture modes through that
   composition. Check the resulting places and substituted effect rows
   against the declaration at the call site.
3. Run the source checker and derive the authority graph from checked
   calls and operations. Each set of direct or transitive requirements
   grows independently as the checker resolves effects and generic
   substitutions. A denied grant stops emission.
4. Charge the type tables, function and data headers, and binding maps
   against the metadata limit. Reuse the checked types and lowered AST
   when constructing evidence for JSON, source output and Lean provenance.
   Migration lists the distinct effects introduced by an invocation in
   declaration order and validates the new sugar declarations.

Ordinary compilation still diagnoses legacy expression macros with
`E0145`. It does not implicitly opt a package into Forge.

## Rejections and internal failures

A language rejection has a stage and an explanation. For example,
the authority walk returns the unsupported verdict for a closure or
a handler, and the resource checks identify the limit that was crossed.
The strict source parser runs before binding. A failed parse stops there.

The following internal failures are distinct from language rejections.
The CLI stops without producing a successful artifact or trying a Rust
implementation. The differential harness counts each one as a decline.

| Signal | What to investigate |
| --- | --- |
| `V_UNKNOWN` | An item or expression the strict parser and the binding walk disagree about, missing checked types, or a header that could not be encoded. |
| `FoundUnknown` | The underlying checker declined, or its diagnostic fields exceeded the metadata budget. |
| `declined_run` | The signals above, invalid internal text or maps, a failed reparse, or incomplete lowering, authority, migration or Lean evidence. |

When adding a new source form, compare both a well-typed case and a
rejection against the reference. Check the two streams and exit status
for each verb. A matching exit status alone can hide a failed check.

## Validation and migration

The `cli_front_answers_as_recorded` test in `vesper-stage2-gate`
bootstraps the compiler and builds the CLI. It compares the Forge
commands with recorded Rust answers, including failure status and
diagnostic spans. It also checks mixed sources and manifest creation.
Set `VESPER_FORGE_BENCH_REFERENCE` to an optimized Rust CLI executable
to collect paired timings during the test. Measurements include command
startup and exclude compiler builds.

Run the integration tests with the repository toolchain.

```text
cargo +1.100.0 test --locked -p vesper-stage2-gate --test cli_front cli_front_answers_as_recorded -- --nocapture
cargo +1.100.0 test --locked -p vesper-stage2-gate --test seed_runner stage2_runs_imported_catalog
cargo +1.100.0 test --locked -p vesper-stage2-gate --test seed_runner stage2_expands_hygienic_call_sugar_with_lazy_syntax
```

The second test builds packages using standard library imports, executes
the resulting Wasm, and checks invalid channel transitions, register
capabilities, proof obligations and destination writes. It also verifies
that importing an initializer under an alias preserves the `out` marker.
The third test exercises public helper resolution in sibling modules.
An import from the same package starts at `self::`. A dependency import
starts at the defining package. An existing import, alias or caller
declaration cannot change which public helper an expansion calls.

The recorded corpus covers 6,101 Forge comparisons. The same test
generates additional cases for resource limits, rejected quotations,
mixed sugar and macro inputs, handler selection, shadowed identifiers,
concrete and generic effect instances, and authority graphs spanning
multiple machine words. Set
`VESPER_FORGE_BENCH_REFERENCE` to enable live comparisons for these
cases as well as timings. A decline fails the Forge differential test.

The #7361 bootstrap matched all 6,101 recorded and 768 generated
Forge comparisons with zero declines. The sugar flip gate matched all
4,032 comparisons. Over 12 ABBA epochs the median time for sugar
expansion was 1.827× Rust's time (interval 1.784–1.999×), up from
1.72×. The gate records speed separately from correctness.

The Forge CLI benchmark compares a fresh Rust process with a prepared
Stage 2 component across 16 commands per epoch. The median ratio over
12 ABBA epochs went from 5.618× to 4.937×. The expansion path now
shares the parsed syntax tree with the checker and reuses its types
for lowering and metadata accounting. The timings include startup, so
the change in ratio cannot be attributed to these passes alone.

The shipped Stage 2 commands do not launch a Rust frontend. A failed
internal check stops the command. Do not count it as a language
diagnostic in a comparison. The hybrid macro row decoder and the
registration hooks for expansion and macro inputs have been removed.
The seed compiler, package loader and editor previews still consume Rust
frontend APIs. The sugar flip gate assigns retirement of the seed
expander to the Rust compiler retirement lane (SH6 lane 2).
