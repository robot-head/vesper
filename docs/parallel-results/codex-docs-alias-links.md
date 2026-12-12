# Stage 2 documentation for #595, #6617 and #1338

This work continues `61656d489` on `codex/doc-package-595` with upstream
`6a091156d` merged at `ef64e0ec9`. Implementation commit `e92ffe64c`
tracks #7368.

The Vesper implementation lives in `@vesper/doc-engine`, `@vesper/doc` and
`@vesper/cli-commands`. The native hybrid keeps its existing Rust doc engine.
No crate has switched defaults.

## Using the Stage 2 CLI

- `vesper doc PACKAGE --json` checks the files and produces a package-wide
  search index. `--search NAME` matches a substring of a qualified path,
  ignoring ASCII case. Exact names and evidence determine the ranking.
- `vesper doc FILE --json --query QUERY.json` reads a structural contract.
  `--search 'in Point.{x} -> u64'` filters by types, modes, passing
  conventions, projections and effects. Repeated type parameters must have
  consistent instantiations. Search checks canonical implementations and
  their bounds recursively. Explicit models never witness implicit bounds.
  An effect ceiling can instantiate a row variable with its residual effects.
- `vesper doc PACKAGE --baseline OLD_PACKAGE --json` compares the two
  packages' public interfaces with the compiler's semver rules. Both
  directories need a Loom.toml with the same package name. The release
  decision and required bump appear under `semver` and on the bundle
  overview. A rejected bump is a comparison result. An invalid interface
  or package mismatch fails the command.
- `vesper doc PACKAGE --bundle NEW_DIR` writes the overview, pages, offline
  signature search and JSON index. The search page embeds data as escaped
  JSON and authorizes its bundled script by SHA-256. It needs no server.
  Names can refer to local declarations, imported items and module aliases,
  file stems (`[fees::charge]`) or paths (`[accounts::math::increment]`).
  Unknown and ambiguous links report source byte spans.
- `--wire LAYOUTS.json` adds nested Bridge field spans, little-endian record
  bytes and SVG rulers to file documentation. Linear state diagrams
  distinguish consuming and inout transitions. Reachability only means
  that some path reaches discharge. Mode tables enumerate accepted and
  rejected argument modes. The package summary lists declared effects,
  open rows, common badges and effects outside the manifest ceiling.
- Place `Funs.lean` and `Specs.lean` at the package root. Contents appear as
  escaped expandable source on the overview and checked pages. The renderer
  never executes this text.
- `vesper proof-audit Specs --root BUILD --theorem Ledger.charge_eq --store DIR --json`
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

The reader snapshots bounded, portable paths and skips nested packages.
Packages with imports or version comparisons use the compiler's package
assembler, module bindings and merged check. Path dependencies contribute
to checking. The documented root supplies pages and exports. The command
does not download registry dependencies. Source sets without imports or
a comparison retain file-level checking and a shared declaration catalog.

`--wcsd-stack [--target TRIPLE]` uses the Cranelift host and shared backend
prologue decoders. It lowers closed scalar functions with direct calls,
checks emitted call sites, relocations and frame sizes, and computes the
longest reachable path. It reports an unavailable reason for unsupported
bodies, generic definitions, cycles or unsupported prologues. On the
three-function Realtime chain the measured x86-64 path was 48 bytes and
the AArch64 path was 32 bytes. The WASI host can supply a default triple
through `VESPER_CRANELIFT_HOST`.

## Verification

Use `aspect acceptance check-doc-stage2 -- --binary STAGE2` for native
execution. For a full WASI CLI, compose the Cranelift and receipt-checker
components with `wac plug` and use `--wasm COMPONENT` or
`--trusted-precompiled LOCAL_CWASM` with Wasmtime. Optional arguments
follow the runtime selector in this order.

- `--replay LEAN NATIVE_STAGE2_PROOF_CLI NATIVE_REFERENCE` builds the
  supplied Lean modules, replays the kernel audit, compares the audit
  bytes, exchanges CAS objects, compares downloads with the actual
  .olean files and rejects same-size corruption.
- `--compare NATIVE_REFERENCE` replays all three documentation families
  of `cli_front` and its `doc` option cases against a current native
  build, including generated syntax errors. The task fails on a decline,
  exit mismatch or any difference in stdout or stderr.

Both full `packages/vesper-cli` builds passed the acceptance task with
`--compare` and `--replay`. The WASI build ran with both real host components
under Wasmtime 51.0.1 (2m 38s). The Linux x86-64 executable built with
`vesper-port-build --stage2-exe` and linked against `libvesper_cranelift_sys.a`
passed in 2m 26s. Its default-target WCSD JSON for the Realtime chain
matched the native reference byte for byte.

Each runtime matched all 2,286 current-source cases. These include the
original 990 matches and 184 declines, the generated negative inputs and
six CLI option cases.

| Family | Matches | Declines | Differences |
| --- | ---: | ---: | ---: |
| helper-doc-json | 68 | 0 | 0 |
| doc-json | 1,106 | 0 | 0 |
| doc | 1,106 | 0 | 0 |
| doc options | 6 | 0 | 0 |

The separate pinned comparison matched 2,278 of 2,280 source answers. The two
remaining records are the JSON and HTML of
`examples/native-pulse/ticket_tally.ves`. Its struct literal was reformatted
in `f7a8f9830` after the answers in `13826f086`. Using the source from the
recording revision reproduces both recorded BLAKE3 hashes. The current
source gives identical output in both CLIs. No golden was changed.

One additional negative probe outside the corpus changes the ledger's
`deposit` to write `tx.id` through `inout tx.{total}`. The Stage 2
ownership checker declines this invalid projection. Rust diagnoses
`E0304`. Neither command publishes documentation for the invalid input.
The accepted field update and the linear leak and double-use errors
(`E0302` and `E0303`) are covered in the acceptance task.

Lean 4.35.0 replayed `Ledger.charge_eq` with two constants and no axioms.
The Linux run used the same full Stage 2 executable for `proof-audit`
and `doc`. Its audit report and the native reference report were
byte-identical. For the WASI acceptance run a native Stage 2
entry point invoked `run_proof_audit`, since the WASI guest cannot start
Lean. Documentation linked both Funs.olean (4,552 bytes) and
Specs.olean (3,976 bytes) from both stores. The small synthetic fixture
remains a separate test of audit policy and byte binding. The portable
writer uses exclusive creation and byte checks. Concurrent maintenance
and repair remain the native store's responsibility.

`aspect ci flip-gate -- doc` passed against the release build with
`RUSTFLAGS='-C target-cpu=native'`. All nine non-benchmark tests in
`self_host_doc` passed. The renderer differential found zero differences.
The render workload measured a Vesper/Rust ABBA ratio of 0.89×
[0.85×, 1.18×] over 12 pairs on this shared Linux x86-64 worker.
This gate covers the renderers. It does not establish a speed ratio or
complete language coverage for the full CLI. The Rust command remains
the default and no Rust implementation was removed.

The release compiler accepted `@vesper/doc`, `@vesper/doc-engine`,
`@vesper/cli-engine-commands`, `@vesper/driver-commands` and
`@vesper/backend-checks`. All five standard
`self_host_backend_checks` tests passed. The additional
`optimized_package_agrees` test reported zero differences in 28 runs.

The offline script passed `node --check`. Its SHA-256 matched the embedded
content security policy. Running the matcher in V8 against the embedded
indices for signatures, bounded conformances and imports gave the same
paths, links, scores, exact matches, badges and substitutions as the CLI
for 13 queries. All 12 returned links had matching destination anchors.
This was a script and HTML check without a graphical browser.

`vesper fmt --check` passed for all 49 touched Vesper files. Stage 2
`vesper lint FILE --json` reported no findings (4 checked, 45 partial).
Both `aspect maintenance bazel sync-loom-files -- --check` and
`aspect maintenance bazel sync-build-files -- --check` passed.
`aspect ci check-automation-policy -- --base origin/main` passed.
