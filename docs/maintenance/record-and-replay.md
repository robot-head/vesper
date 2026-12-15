# Record and replay: Rust tests as goldens

Matt decided on 2026-12-14 that the Rust tests (344k lines) are not ported one by
one. Each crate's cases are recorded once, from the Rust tests at the
`rust-compiler-final` tag, stored as goldens, and replayed from a Vesper test.
No Rust test crate is kept. Issue #7782; first crate: `vesper-span`.

Two kinds of Rust test, two recipes:

| Kind | Where | What is recorded | Replayed by |
|---|---|---|---|
| Library tests of a port crate | `crates/<name>/tests` | every call the tests make into the Vesper package, with its result | `crates/<name>/replay`, a Vesper package |
| Command-line tests | `crates/vesper-cli-tests` | every `vesper` invocation: arguments, input files, exit status and output | `tests/cli/<name>`, a Vesper package that runs `$VESPER` through the Anvil black box |

`aspect acceptance test-goldens` runs every replay package (any package with a
`data/*.calls` file) with `vesper test`, and the mutants below.

## The golden: "calls v1"

Text, one record per line, sorted, so a change shows as a small diff and two
recordings merge by union (`packages/vesper-test-golden/src/lib.ves` reads it):

```
#golden calls v1 span
#provenance rust-compiler-final 37b28997 2026-12-14
@07fb044f8d5fdf27 w20000,8001,100000,200000,100,40000,100,400,100,20000
position s61f09fa680 w0,5 @09b8a1e136e155e7 n1 -> ok w1,0
position s61f09fa680 w0,5 @09b8a1e136e155e7 n9 -> err w4,0
```

- A call is the function name, its arguments, `->`, `ok` or `err`, and the result.
- A token is `n<hex>` (one word: a scalar, or a one-word value), `w<hex>,<hex>,...`
  (words: a struct or enum in its export-ABI layout, or a `Slice[u64]`), `s<hex>`
  (the bytes of a string or byte slice), or `@<id>`.
- A token longer than 48 characters is a blob, `@<fnv1a-64 of the token>`, defined once
  on an `@` line. The same text or line table appears in hundreds of calls.
- `ok` is a return, `err` a raised `Fail`. Calls with the same arguments and result are
  one row.
- Command-line rows: `<command> <arg>... -> ok <stdout>` for exit status 0, and
  `-> err n<status> <stdout> <stderr>` otherwise (`result_at` reads token `k`).

The words are the export ABI's, so a recorded value is exactly what the Rust binding
passed to the Vesper object: `Abi::put` of each argument, the bytes of each `&str`.

## Recording a library crate (once, at the tag)

The Rust tests of a port crate call a generated binding (`port/binding.rs`), which calls
the Vesper object. The recorder is a patch to the tag, `tools/goldens/rust-recorder.patch`:
`vesper-port-abi` gets a `record` feature (the runtime that writes the golden), and
`vesper-port-harness` rewrites the binding the compiler generates so that every `pub fn`
reports its arguments and result. It handles the flat export ABI: scalars and `Abi`
values, `&str`, `&[u8]`, `&[T]`, and `()`, scalar, `Abi`, `String` and `Vec<T>` results,
alone or under `Result`. It lists the functions it cannot record.

```sh
git worktree add ../tag rust-compiler-final && cd ../tag
git apply /path/to/tools/goldens/rust-recorder.patch
git lfs pull --include bootstrap/stage2-seed/stage2.wasm
cargo build --release -p vesper --bin vesper        # 8 minutes on 4 cores
export VESPER_PORT_COMPILER=$PWD/target/release/vesper VESPER_PORT_RECORD=1
export VESPER_RECORD_OUT=/path/to/span.calls
export VESPER_RECORD_PROVENANCE="rust-compiler-final $(git rev-parse --short HEAD) $(date +%F)"
cargo test -p vesper-span --features vesper-port-abi/record --test span --test port_memory
git checkout crates/*/port/binding.rs               # the instrumented bindings
```

`VESPER_PORT_RECORD` makes the harness write the instrumented binding instead of
checking it, so run it in a scratch worktree. The recording is repeatable: running it
again gives the same file. Copy it to `crates/<name>/replay/data/<name>.calls`.

## Replaying (the Vesper side)

`crates/vesper-span/replay` is the template (`Loom.toml`, `src/main.ves`, `data/span.calls`,
`mutants.json`). The package depends on the crate's Vesper package and on
`@vesper-test/golden` (`packages/vesper-test-golden`: `index`, `call`, `arg`, `result`,
the decoders `decode_word(s)` and `decode_bytes`, the writers `push_word(s)` and
`push_bytes`, and `matches`). `include_str("data/<name>.calls")` embeds the golden, so a
replay test is pure (no file access); only `data/` files are package assets for Bazel.

For each exported function the glue decodes the arguments from the words, calls the
function under a `handle Fail[...]`, encodes the result as the same tokens, and `matches`
compares them with the recorded ones. One `@test` per function, with a floor on the
number of rows (`LEAST_*`) so an emptied golden cannot pass. Run it with
`vesper test crates/<name>/replay --fuel 200000000`; the span replay needs under 30M
steps per test.

The glue is the part that costs: about 75 lines of Vesper per exported function
(span: 8 functions and 7 types in 590 lines). It is regular, because the binding states
every signature and type layout, so it can be generated (see the cost table).

## Adequacy: mutants

A replay that no change can fail proves nothing. `replay/mutants.json` lists edits to the
Vesper source (`file`, the text `from` that occurs once, `to`) and the tests that must
then fail (`fails`). `aspect acceptance test-goldens` applies each, runs the replay, and
restores the file. The span mutants are the three divergence edits the Rust tests used
to catch (`EDITS` in `crates/vesper-span/build.rs`); each fails exactly one replay test.
A crate's replay is not done until the Rust tests' own divergence edits fail it.

## Command-line tests (Anvil black box)

`crates/vesper-cli-tests` has 146 files that spawn `$VESPER` and assert on status, stdout
and stderr. They are recorded and replayed with no per-test glue:

1. Record (at the tag, `tools/goldens/rust-cli-recorder.patch`). `vesper-cli-shim` stands
   in for the compiler: it runs the real one with the same arguments, directory, stdin and
   environment, passes everything through, and appends one row per run,
   `vesper <argv> <files> <stdin> <cwd> -> ok n<status> s<stdout> s<stderr>`. The files are
   the test's scratch directory (the first directory under the temp directory that an
   argument names) as it was before the run; its path is written `$S` and the repository
   `$R`, in the arguments and in the output. `vesper-cli-record` runs every test of every
   test binary on its own with the shim, and keeps a test's rows only if the test passed.
   ```sh
   cargo test -p vesper-cli-tests --no-run          # prints the test binaries
   vesper-cli-record <shim> <real vesper> <repo> out.calls <test binary>...
   vesper-glue trim out.calls tests/cli/<name>/data/cli.calls 250   # vesper-glue: PR #7812
   ```
2. Replay. `@vesper-test/cli` (`packages/vesper-test-cli`) makes a fresh scratch directory,
   writes the files, runs `$VESPER` there through the black box with the arguments (`$S`
   and `$R` put back, and the working directory as recorded), and requires the same status,
   stdout and stderr. A package is a golden and a `main` that calls
   `replay_all($VESPER, $VESPER_REPO, include_str("data/cli.calls"), least)` and exits 0 or 1
   (`tests/cli/recorded`). It is built into an executable, not run by `vesper test`: a unit
   test gets no environment, file or process host in the Stage 2 test engine, and
   `aspect acceptance test-goldens` builds and runs every package under `tests/cli/` with
   `VESPER` and `VESPER_REPO` set. A row that differs is named on stderr (`cli row 7 differs`);
   `vesper-glue drop in out 7` removes it.
3. Delete the Rust files and their `BUILD` entries.

Measured at the tag: 714 tests in 145 binaries, 433 pass on the tag's Rust compiler
(2,065 rows), 281 fail or time out there because they were written against the Stage 2
compiler. Record with `<real vesper>` set to the shipped Stage 2 compiler instead: a test
that passes there has validated every row it recorded. `tests/cli/recorded` replays 243 of
the 2,057 rows (check, run, emit, build, forge, jit, lint, verify, lsp, fmt, test, graph).
Rows that cannot replay faithfully, about 2%, are dropped: output that depends on a
build cache (`--ui=ansi` progress), on the name of the scratch directory (the default
library name comes from it), or on which tools are installed (a `vesper-attest` "was not
found next to the executable" answer, or Lean missing): the shipped installation has them.
The shim also records nothing for a scratch directory with a symlink or a read-only file.

Tests that inspect more than output (files the command wrote, a long-running server, a
signal) need the interactive half of the black box (`start_piped`, `poll`); they are a
small share of the 146 files (`lsp_cli`, `anvil_cli`, `*_serve`).

## Cost per crate

Measured on the 26 crates of lanes R9 and R10 (`crates/*/port/binding.rs` at main). An
export is "flat" when the recorder handles it (no `&mut` handle, mirror or callback
argument); "stateful" ones need a recorder that also logs the state a handle passes
through, which does not exist yet.

| Crate | Rust test lines | Exports | Flat | Stateful |
|---|--:|--:|--:|--:|
| ebpf | 10,713 | 164 | 134 | 30 |
| alloc | 9,499 | 26 | 3 | 23 |
| kinetic | 8,253 | 77 | 41 | 36 |
| serde | 7,760 | 40 | 15 | 25 |
| quarry | 7,221 | 124 | 64 | 60 |
| grammar | 7,138 | 37 | 28 | 9 |
| silicon | 6,977 | 107 | 25 | 82 |
| chorus | 5,736 | 97 | 23 | 74 |
| tensor | 5,407 | 60 | 29 | 31 |
| ignis | 4,184 | 57 | 25 | 32 |
| crucible | 3,623 | 40 | 7 | 33 |
| warp-tcp | 3,097 | 63 | 32 | 31 |
| resonance | 3,014 | 37 | 14 | 23 |
| bench | 2,848 | 41 | 41 | 0 |
| fusion | 2,542 | 32 | 23 | 9 |
| vault | 1,771 | 23 | 11 | 12 |
| aura | 1,565 | 41 | 6 | 35 |
| warp-bbr | 1,519 | 43 | 17 | 26 |
| semver | 1,493 | 4 | 4 | 0 |
| warp-shard | 1,375 | 30 | 6 | 24 |
| warp-crypto | 1,244 | 50 | 12 | 38 |
| warp-wheel | 1,149 | 35 | 6 | 29 |
| beacon | 903 | 17 | 8 | 9 |
| simpulse | 817 | 26 | 4 | 22 |
| simd | 787 | 18 | 11 | 7 |
| **Total** | **101,250** | **1,299** | **599** | **700** |

(Whole tree, 62 port crates: 2,579 exports, 1,309 flat, 18 crates entirely flat.)

Sizing from the span pilot (about 75 lines of replay glue per export, 1 record run per
crate, 1 to 3 mutants):

- Crates that are entirely flat (`bench`, `semver`, the loom family, `forge`, `lint`,
  `nexus`): about one lane-day each by hand, a few hours with a generator.
- Flat functions of the other crates: 599 exports, about 45k lines of hand-written glue,
  which is the reason to generate it.
- Stateful functions: 700 exports. They need the recorder to log handle state and the
  replay to rebuild it (a sequence of calls on a handle id). This is the real new work;
  it should be done once in `vesper-port-abi` and the glue generator, not per crate.

What a golden does not cover: assertions about the Rust wrapper types themselves
(budgets surfaced as Rust errors, `Debug` text, `Send` bounds), which die with the Rust
crate; and outputs the Rust tests never looked at are recorded as what the Vesper port
returned, so they pin behaviour rather than prove it.

## Not built yet

- A glue generator (AXL, from `port/binding.rs`: field order, enum tags, signatures).
- A recorder for stateful exports (`&mut` handles, mirrors, callbacks).
- The command-line recording launcher.
- The Stage 2 `vesper test` has not run these replays (the box that built them had only
  the tag's compiler): `aspect acceptance test-goldens` in the acceptance job is their
  first Stage 2 run.
