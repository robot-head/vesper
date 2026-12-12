# Stage 2 documentation for #595

The Vesper implementation lives in `@vesper/doc-engine`, `@vesper/doc` and
`@vesper/cli-commands`. The native hybrid keeps its existing Rust doc engine.
No crate has switched defaults.

## Using the Stage 2 CLI

- `vesper doc PACKAGE --json` checks the files and produces a package-wide
  search index. `--search NAME` matches a substring of a qualified path,
  ignoring ASCII case. Exact names and evidence determine the ranking.
- `vesper doc PACKAGE --bundle NEW_DIR` writes the overview, pages, offline
  signature list and JSON index. Links prefer a declaration in the current
  file. Elsewhere a name must be unique or qualified by the source file stem,
  as in `[fees::charge]`. Unknown and ambiguous links report source byte spans.
- Place `Funs.lean` and `Specs.lean` at the package root. Contents appear as
  escaped expandable source on the overview and checked pages. The renderer
  never executes this text.
- `vesper proof-audit Specs --root BUILD --theorem Ledger.charge_eq --store DIR`
  prints the JSON report and publishes accepted evidence to Loom CAS.
  Save stdout verbatim. `vesper doc PACKAGE --json --proof-audit REPORT
  --olean-store DIR` uses those bytes to derive the certificate keys.
  An existing report can also be published with `vesper doc store-olean
  --proof-audit REPORT --root BUILD --store DIR --json`. Use `default` for
  the normal user store. Bundle downloads come from the verified snapshot.
- Write `@proof(Ledger.charge_eq)` on a separate doc line above a declaration.
  All anchors must resolve to accepted kernel-replayed evidence. A theorem
  using policy-approved axioms earns an audited badge. A theorem with no
  axioms earns a proved badge. Methods use their own documentation. The
  report supplier and Lean toolchain are trusted. A content hash establishes
  byte identity and cannot establish provenance or implementation correctness.

## Analysis and limits

The footprint pass tracks parameter identities through local copies, shadowing,
projections and direct calls in one checked module. A bounded worklist propagates
the strongest use per path across recursive call edges. Copying an aggregate
reads its parent path. Changes to the copy do not write back to the source.
Heatmaps keep declared access separate from the inferred uses.

The package reader snapshots bounded, portable paths, skips nested packages and
checks each source independently. Cross-file documentation links do not perform
import resolution. Unsupported language features and query forms still decline.
Remaining work includes structural and row-polymorphic queries, generic
conformances, version diffs, linear typestates, package capability ceilings,
wire layouts and WCSD. The offline signature list uses browser Find.
The portable CAS writer uses exclusive creation and byte checks. It does not
repair corrupt objects or provide the native store's concurrent maintenance.

## Verification

Run `aspect acceptance check-doc-stage2 -- --binary PATH_TO_STAGE2_VESPER` to
check real rendered output, scope and recursion, disambiguation, proof policy,
report identity, corruption handling and deterministic bundles. The
`tests/fixtures/doc_stage2` audit is synthetic. Its three-byte certificate
exercises content binding without requiring or simulating a Lean replay.

The full Stage 2 CLI compiled from the bootstrap seed. Local execution used
a focused WASI entry point for `doc_packed` because standalone Wasmtime
lacks the full CLI's host imports. The acceptance task passed. Comparing
the engine's output with the recorded `cli_front` cases produced 56 matches
and 12 declines for the helper inputs and 467 matches and 86 declines each
for JSON and HTML on existing source paths. No answered output differed.
This comparison excludes generated broken-input copies and does not check
the CLI exit status. No live Lean replay, native CLI differential, flip gate
or speed measurement was run.
