# E5 and E6 compiler checklist

Tracking issues [#3912](https://github.com/robot-head/vesper/issues/3912),
[#6798](https://github.com/robot-head/vesper/issues/6798) and
[#7363](https://github.com/robot-head/vesper/issues/7363).

## Integration with `73fd438c7` on 2026-12-14

- Stage B and C built at `248391d48` had the same SHA-256 digest,
  `997895fcc762034e2808cb60a699d11ad9bd34df35c74d0a46f5779e4a378dfa`.
- At `d3d10dcf1`, the Loom CAS binding matched the generated file and all
  11 library tests passed. The Windows PowerShell tests passed 194 cases
  and detected all 765 scored mutations. Seven declared equivalents were
  excluded. The [Windows object job](https://github.com/robot-head/vesper/actions/runs/49360080438/job/151904434599)
  trapped in IR forwarding before Windows could link or run the CLI.
- The staged WASI CLI passed six focused Forge runs for E0200 and E0144.
  Typed lint suppressed an unused capability under the nearest manifest
  and reported L0102 with exit 1 under an explicit deny policy.
  The CLI self-check stopped during package loading.

Unless a revision is given, the remaining results describe the 2026-12-13
builds based on `6a091156d`. Repeat the full CLI self-check, native suite
and Windows run on the integrated branch before retiring Rust code.

## Shipped compiler

- [x] E5 switched the default to Stage 2 in `095fd8f76` (#6663).
  [BUILD.bazel](../../BUILD.bazel) now builds `//:vesper_shipped` from
  `//:vesper_shipped_stage2` on Unix and Windows. There is no hybrid selector.
- [x] E6 removed `crates/vesper-hybrid`, its generated bindings, workflow and
  hybrid comparison gates in `5fce381e9` (#6955). The historical
  `hybrid_tests` tag and `Hybrid driver tests` job select
  [CLI tests](../../crates/vesper-cli-tests/BUILD.bazel). The tag does not
  select a different compiler.
- [x] Retire the `Ffi[HybridDriver]` declarations, platform imports and WASM
  dispatch entries. Both package resolution and Stage 2 use the Vesper host.
  Nested commands pass their own parsed options to the session.
  The two entry points share the semantic check, IR renderer and verified
  artifact encoder. The old IR and verified build paths no longer read
  results from a Rust session.
- [x] Share the Vesper test, documentation, Forge, lint and verification
  commands across both entry points. Removed their `HybridCommands`
  callbacks and platform imports.
- [x] Removed the final `Ffi[HybridCommands]` declarations, the driver engine
  package and the CLI override. The [LSP differential](../../tests/self_host_lsp_core.rs)
  invokes the same Vesper session as the CLI.
- [ ] Confirm zero discrepancies and zero declines in the integrated LSP
  replays, including chunked reads and proof timers.
- [ ] The standalone Rust reference in `src/` and `//:bin/vesper` is separate
  from E6. Track retirement in [#7037](https://github.com/robot-head/vesper/pull/7037).
  Keep the reference until its own differential gates pass.

## Repeat the checks

Build the reference and shipped executables and run the [Aspect task](../../.aspect/stage2-cli-check.axl).
Pass a composed `vesper-cli.wasm` in place of the executable to check the WASI
host. The task precompiles the component once, then runs each command in a
fresh process. It uses the repository's pinned Wasmtime to execute the generated
WASI component on either host.

```sh
bazel build //:bin/vesper //:vesper_shipped
aspect ci stage2-cli-check -- bazel-bin/shipped/vesper
aspect ci stage2-cli-check -- bazel-bin/shipped/vesper --self-check
aspect ci shipped-differential -- bazel-bin/bin/vesper bazel-bin/shipped/vesper
bazel test //crates/vesper-cli-tests/...
```

For the native script test, put `vesper-script-sandbox` beside the compiler
or on `PATH`. The task checks the exit value returned by the sandboxed program.
Set `VESPER_REQUIRE_QEMU=1` with `qemu-system-riscv64` and
`qemu-system-aarch64` on PATH to require both boards to boot, print the
computed result and exit cleanly. Without it, the task checks the ELF type,
machine and entry address. The additional `--self-check` requires an empty
JSON diagnostic list and a zero exit code for `packages/vesper-ebpf-load`,
`packages/vesper-codegen-scalar/emit` and `packages/vesper-cli`. On WASI
the task caps guest memory at 6, 8 and 16 GiB respectively.
An unsupported command, a decline or a process failure fails its check.

## Command and target evidence

The Stage 2 gate passed on the WASI component and the linked x86-64 Linux
CLI, including nine QEMU boots per board on each run. The native compiler
was built with the phased Stage 2 executable builder. The largest sampled
process RSS was 9,884,616 KiB during inlining. The shipping differential
matched all 133 cases, including the 126 verified builds described below.
Each row describes the tested input.

The first native Linux `vesper-cli-tests` run on this branch completed 140
test binaries and doc-test groups with **530 passed, 168 failed, 40 ignored**.
It predates the typed native fuzz, standalone sugar, named-entry verifier,
Bridge and transactional LSP fixes. The run included tests requiring Lean
4.35.0, which was missing at the time. All 15 affected tests passed in a
focused rerun with Lean installed. The baseline counts above are unchanged.

The second full Linux run with Lean 4.35.0 completed all 140 groups
(138 integration test binaries plus the library and doc tests).
It recorded **609 passed, 89 failed, 40 ignored**. The failures span 29
test binaries, including 21 tests of regions and their backends and 14
documentation tests. These counts precede the JIT entry fixes below.

The rebuilt x86-64 Linux CLI matched all 133 shipped differential cases.
Across the same 19 selected CLI binaries, the result improved from 132
passed and 38 failed to **155 passed and 15 failed**, with none ignored.
The remaining failures cover diagnostics (2), Forge (3), macro preview
(1), platform interop (1), recovery (4), standard library models (2) and
the test runner (2). Standalone `jit --include-tests` now returns 9 on
WASI and native Linux. Native JIT returned the same values as Rust for all
six signed and unsigned 8-, 16- and 32-bit test entries. The platform
interop case still fails on lowering the match in the constants fixture.
The next native gate failure was Boolean test object generation under
`--engines all`.

On WASI, `forge check` matched the reference on stdout, stderr and exit
status for all 38 parameter and tuple fixtures and all seven macro preview
fixtures. The authority digest now includes data declarations in name
order. Six more comparisons covered struct and enum headers, field modes,
tuple fields and multiple declarations. Eleven malformed or oversized
quotation cases also matched, including the metadata limit.

The LSP session differential matched Rust on 16 `vesper/macroPreview`
requests over open buffers, invalid parameters, stale versions and a
closed document. No request wrote to the proof ledger. Four source buffers
under four client capability combinations produced 16 byte-identical
diagnostic publications. Eleven recovery status responses matched Rust,
including changed body lengths before damaged code, a generic function,
an unchanged source and a closed document. On Linux the three live
recovery status responses for a rejected edit, its successful retry and a
stale version matched Rust. The native LSP CLI suite passed all five tests.

| Surface | Evidence | Remaining coverage |
| --- | --- | --- |
| `test` (#6606) | The task checks passing and failing tests, mixed comment and attribute cases, filters, wrapper-name collisions, duplicate labels and malformed argument lists. The evaluator passed 190 cases across `vesper-std/fmt`, `vesper-std/collections`, `vesper-std/sugar` and `vesper-prism-h3/vesper`. Their names, locations, results and verdicts matched Rust. | Other package suites, native JIT selection and `--engines all`. |
| `test --mutate` | Twelve standalone Stage 2 WASI comparisons matched reference output and exit status, including trait and model methods, baseline fuel, filtering, pagination and `--no-opt`. The CLI task also replays an in-memory dependency edit against a named case and checks the dependency file stayed unchanged. | Broader package and foreign-library replay. |
| Anvil properties and SimPulse | Sixteen WASI comparisons matched reference stdout, stderr and exit status. They cover all nine scalar carriers, pins, invalid labels, shrinking, fuel, mutation, fault-free schedules, network partitions, clock skew, torn writes and a custom fault profile. Seven failure capsules and their seven keys were byte-identical to the reference. | Native execution and cache comparisons. |
| Verdict cache and budget gates | All 18 WASI cache comparisons matched Rust on stdout, stderr and exit status across model, reachable function, field, alias and negative-test edits. The task also checks corruption recovery, `--no-cache` and mixed test order. Unmeasured budgets fail a passing unit, and failed assertions keep their own message. | Native comparison and actual budget measurement. |
| `test --doc` | Twelve WASI file and directory cases matched the reference verdicts, values and diagnostic locations. They include two entries sharing a helper, a combined package, a duplicate-name fallback and a mismatched `compile_fail`. Eight SimPulse reports matched Rust, including replay, contract failures and device limits. The ledger example returned 43 on both runs. | The WASI evaluator differs from native execution in engine, batch and coverage fields. Exercise shared JIT execution and mixed entry coverage on a native host. |
| `doc` (#6617) | The executable fixture and a three-module package matched Rust byte for byte. The task verifies search order, paths with spaces, effect ceilings, nested package exclusion and exclusive file creation with `-o`. | Native documentation suite and remaining output formats. |
| `forge` (#6623) | All 97 comparisons matched Rust on stdout, stderr and exit status. They cover 29 checks, 18 expansions, 21 migrations and 29 Lean extractions. The suite exercises grants, transitive effects, Lean markers and both orders of call and infix sugar expansion. | The standalone policy path also matched 11 runs and seven checks. Compare package and import handling. |
| `sim-host` (#6622) | The JIT differential matched all 148 protocol and 29 suspension streams, with zero declines. Cases include signed integer boundaries, arity errors, unknown constructors, writes and resumes. | The Linux CLI also passed suspend, write, resume and drop. Compare the full load corpus. |
| `lsp` (#6625) | The Linux CLI served a framed initialize, shutdown and exit session and returned the same invalid-envelope errors as Rust for null parameters. | Compare full editing sessions. WASI lacks `read_wait` and `write_all`. |
| Script entry | Executed a standalone script with a zero result. The Linux CLI ran a second script through `--sandbox` and returned its computed exit code 14. | WASI lacks the native sandbox helper. |
| `--target bpf` (#6565) | The counter, firewall and TC guard EM_BPF objects and reports matched Rust byte for byte both with and without optimization. | A kernel load requires a suitable Linux host. |
| `--target wasm32-wasip2` (#6590) | The shapes and remainder components matched Rust byte for byte both with and without optimization. Wasmtime returned `(12, 110)` and `1.5`. An unhandled `Net` produced the same error. Stage 2 also compiled `extend_reversed.ves` in both modes and returned 42, matching the evaluator. The Rust Wasm backend rejects that operation. | Wider package routing is tracked in #7355. |
| Freestanding (#6601) | Booted nine images per board at `0x80000000` on RISC-V virt and `0x40080000` on AArch64 virt. The default and custom entries printed 14 and 42. An unoptimized three-function graph printed 27, the indexed call printed 20, the handler printed 42 and the checked sum printed 1049. Three failure cases per board printed the expected error type, PC, cause and trap value and exited 3. | Wider handler and stack-bound differentials. |
| `--codegen verified` (#6558) | All 126 Linux ELF builds matched the reference bytes, exit status and output. The 21 fixtures ran with and without optimization on x86-64 and under QEMU user mode on AArch64 and RISC-V. Each fixture returned the same status and output in all six runs. The gate also checked the COFF and Mach-O paths on failed object writes. | Native Windows and macOS links. |
| Compiler flags | `run` returned 42 with `--no-opt`, `--no-ast-opt` and `--no-ir-opt`. Four invalid verifier combinations matched the reference diagnostics. | Native full suite. |
| Native verification | For x86-64 Linux the five verifier selections emitted identical object bytes to the reference. `--verify=all` matched CLIF and the policy report. The verifier rejected recursion, an exhausted stack budget and forbidden realtime effects without replacing the output. Three capability fixtures including generic `ConstTime` matched the reference objects. Both direct and closure calls to `fmod` in `Realtime` code gave the same diagnostic as Rust. Eight invalid policies matched Rust's messages and source locations. | All 32 named-entry comparisons matched for x86-64 and AArch64 with and without optimization. Check cold helpers and other targets. |
| `tool-facts` | Checked the schema, kind and payload of `publish`, `chroma`, `shot`, `top` and `lint`, including the lint source list. Thirteen `shot --doctest` documents matched the reference, including type errors, a missing entry, a wrapped statement, `compile_fail`, mixed verdict ordering and fuel exhaustion. Nineteen `bench` JSON reports matched the reference on the same Cranelift host, including step counts and assembly. | Linux `fuzz-serve` passed evaluator, native calls, coverage, fuel and failure checks. Windows `top` passed under Wine (#7344). A native run is pending. |
| `lint` (#6616) | Six interface comparisons matched the reference on compatibility, edits and refusal text. The directory gate checks sorted paths, nested package exclusion, policy provenance, errors and denials. A broken sibling prevents replacing a file. On Linux a certified edit retained a comment, checked clean and left no edits on a second pass. | The Vesper catalog reports 31 rules and can include additional diagnostics such as L0606. |
| Package checks (#6504) | `vesper-driver`, `vesper-source-discovery` and `vesper-schema-outputs` returned `[]` under `check --json`. The pinned-buffer fixture accepts a read and rejects a resize. Nine pinned-package cases matched the reference diagnostics and spans, including a generated `Pinned::address` beside an unrelated `T` binder. A package with only `Eq`, `Ord` and `Hash` conformances now checks foreign slice arguments too. The bounded slice case combines `Ord`, `Eq` and `Telemetrable`. Its invalid element type and generic body both produce localized E0200 diagnostics. | Recheck the native CLI on each platform. |
| `.vsys` packages | A valid package checked clean and returned 14 through `run`. CLIF and object emission preserved the foreign call to `labs`. All four commands returned the same two E0200 diagnostics for the invalid package. The Stage 2 executable builder matched Rust in 34 cross-target `.vsys` comparisons, including a trait implementation and a checked C string call whose success value is a copy scalar. The phased and single-process builders produced identical BLAKE3 fixture objects and link plans for all four targets. | On Linux, `run` and `jit` both returned 42 from an aliased `labs` call. A missing foreign declaration produced the reference Bridge message and byte range. The package's implicit Realtime policy rejected `fmod` without overwriting the existing output. Check other hosts. |

### Freestanding comparison

Sixteen distinct RISC-V fixtures matched the reference byte for byte,
including signed and unsigned results, enum and inout arguments, a user
function named `raise`, a handled effect and two failure types. For the
same sixteen AArch64 images the only differences were loads of unaligned
address literals.
The reference abort image timed out in QEMU. The Vesper linker emits
`ADR` for those loads so the CPU can compute the address before the MMU
is enabled. The [differential test](../../tests/self_host_freestanding.rs)
checks that each replacement preserves the destination register, target
address and instruction layout.

## Remaining qualification

- [x] Resolve bounded slice argument types with the Pact first pass. The
  mixed-prelude fixture above checks both success and diagnostic paths.
- [ ] Repeat the CLI self-check on the integrated branch. The earlier
  Stage 2 WASI component ran `check packages/vesper-cli --json` with
  exit 0 and `[]` in 28m46.75s. Peak RSS was 13,695,816 KiB (13.06 GiB)
  under a 14.875 GiB guest limit. The reference returned `[]` on the
  earlier snapshot. Both compilers now accept `packages/vesper-native-lib`
  after fixing the target name type in the CPU diagnostic.
  The schedule explorer keeps its first failure by swapping buffers.
  Three schedule cases matched Rust on both streams, exit code, replay
  capsule and key. The checker also accepts the original reduced field
  move followed by a loop exit. Six invalid loop variants still decline
  with `ownership-move` where Rust reports E0303 or E0312.
  The scope checks now use the locations of parsed type names and effect row tails.
  A slice bound named `e` alongside an effect generic `e` checks clean. Four focused
  inputs matched Rust, including a skipped test block, a package-local type
  with the same spelling as a generic, and a real E0101 in live code.
  Ten effect-row cases matched on stdout, stderr and exit code, including
  E0406 for undeclared tails and a combined E0400 and E0406.
  All 48 type-diagnostic comparisons matched, including unknown names
  and type argument counts. The gate also checks literal and tuple
  trait receivers and generic parameters in derived implementations.
  The atomic checker retains worker signatures while reclaiming decoded
  bodies. A valid worker with shared atomic data checks clean, while a
  generic worker gets E0823. Lowering identifies the generated lookup that
  lends a loop element by its instruction index. Repeated matches on a
  borrowed enum now check clean for both `ChunkSeq` and `Slice`, and moving
  the payload still reports E0305. Both `vesper-cert` and `vesper-sundance`
  checked clean. All 11 focused post-check differential tests passed.
  The non-copy iteration comparison matched all nine E0213 cases with no
  declines. The CLI gate also checks the span on an array of named `Str`
  constants and accepts a loop over the corresponding string literals.
- [x] `check packages/vesper-ebpf-load --json` exited 0 with `[]` under a
  6 GiB guest memory cap. Handler field and whole-binding assignment
  regressions also returned `[]`. A handler inside a loop accepts an early
  return and reports E0302 if it leaves a live linear value. A guarded match
  reports E0303 at the second use of the consumed value.
- [x] `check packages/vesper-codegen-scalar/emit --json` exited 0 with
  `[]` under an 8 GiB guest memory cap. The successive-join IR test
  matched Rust for the original program and five mutants.
- [x] Record full native CLI suite results (#6602), including the live LSP and
  sandbox paths. On the Linux build with JIT entry fixes both direct and
  sandboxed script execution returned the expected exit code 14.
- [ ] Resolve the remaining native failures and repeat the full suite.
  Track checker declines in #6558 and #6580.
- [ ] Record the historical E5 ABBA measurements (#6615) if both revisions
  can be reproduced. Use `scripts/ci/flip-gate/vesper-shipped.json` to compare the Rust
  reference and Stage 2.
  These smoke checks provide no speed number or zero-difference claim.
- [x] Windows link and run (#6595) passed on `b28190761` in the
  [scheduled Windows job](https://github.com/robot-head/vesper/actions/runs/48738945195/job/149956660489).
  [The workflow](../../.github/workflows/windows-vesper-cli.yml) produces the
  COFF object and link plan on Linux. Windows builds the static Cranelift
  library, links `vesper.exe`, runs `--version`, builds and runs native
  examples and checks `vesperw.exe`. This evidence predates this branch.
  The job now also runs [three `tool-facts top` cases](../../scripts/windows/test-tool-facts-top.ps1)
  for #7344. On the branch snapshot used for the first Linux run, the
  phased builder produced x86-64 Windows COFF with peak sampled RSS
  9,744,332 KiB. MinGW-w64 linked the plan and the static Cranelift library.
  Under Wine, the PE32+ executable reported `x86_64-windows` and passed the
  three cases without a diagnostic override. Empty and consumed produced
  no obligations. Live produced one `Ticket` with serial 0. The scheduled
  native Windows run of the updated revision remains pending.
  macOS link and run passed on `e967d702` in [run 48745289176](https://github.com/robot-head/vesper/actions/runs/48745289176).
  The later pre-Wave-41 runs `49083276078` and `49087231346` failed
  in `stage2-cli-object` on `3069dafb`.
  Leave Platforms dispatches and reruns to a maintainer.
