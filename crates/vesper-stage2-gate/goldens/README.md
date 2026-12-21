# Recorded answers

What a command printed, recorded from a reference compiler and compared with
`vesper` by the gate tests, so the gate needs no second compiler to run.

One directory per suite (`cli_test_engine/`, `cli_front/`), one
`<family>.answers` file per command family, one tab-separated row per case:
`case`, exit status, stdout, stderr. A stream is `=<escaped text>` when it is
UTF-8 of at most 1,024 bytes (diagnostics and usage text, readable in a
diff), else `blake3:<hex>:<length>`. Rows are sorted by case, so changes to
different cases merge cleanly. A `#recorded-by rust <commit> <date>` header
identifies the reference compiler.

## Compare recorded answers

Run `aspect acceptance test-engine` to check `vesper test` against the
recorded answers and run the Anvil package. To select a standalone CLI
component, use `aspect acceptance test-engine -- path/to/cli.wasm`.
`VESPER_TEST_ENGINE_ONLY` selects commands by substring or selects the Anvil
package with `anvil_package`. Set `VESPER_TEST_ENGINE_SHOW=1` to inspect the
actual output. The summary reports declines separately from answers.
`aspect ci tests test-engine` checks decline detection and output normalization.

`aspect ci tests gate-answers` checks the answer format and recording modes.
The CLI runners check the inline size limit and binary stream digests when
they build the Anvil driver.

Run `aspect acceptance test-front` for the front-end matrix. A standalone
component is optional, as in `aspect acceptance test-front -- path/to/cli.wasm`.
Set `VESPER_CLI_FRONT_ONLY` to a command family such as `check-json` or a
helper group such as `forge`, `modes`, `wasm`, `components` or `facts` for a
focused replay. `aspect ci tests gate-front` checks refusal classification
and fixture discovery. `aspect acceptance test-front-lint` tests typed lint
and `aspect acceptance test-front-wide` checks wide builds with Stage A.

## Change an answer on purpose

Set `VESPER_GOLDEN_BLESS=1` for a complete local run with
`aspect acceptance test-engine` or `aspect acceptance test-front`. Filtered runs
and output inspection leave the file untouched. Review the diff before
committing it. The command updates changed rows, adds new answers and removes
obsolete rows. Both runners keep existing rows for declined commands.
A normal comparison fails on missing answers and obsolete rows.

## Re-record from the reference compiler

Build `vesper` at the tag `rust-compiler-final`. Set
`VESPER_GOLDEN_RECORD=<path to that vesper>` and
`VESPER_GOLDEN_PROVENANCE="rust <commit> <date>"`, then run
`aspect acceptance test-engine` or `aspect acceptance test-front`.
The recorder runs each case twice in separate scratch directories and
fails if an answer differs between runs.

## `wasm_seed/`: what the wasm builds of the compiler's packages answer

`aspect acceptance test-wasi-io` checks the front end's parse tables against recorded digests.

- `front-parse-tables.digests`: for each file of the front end's corpus
  (`examples`, `packages/vesper-front/src`), the digest of the parse tables
  `@vesper/front` writes. A row is `<path>\t<blake3:hex:len of the source>\t
  <blake3:hex:len of the tables>`. The corpus changes with every edit of an
  example, so a row binds only a file whose source still has the recorded
  digest; the test fails if fewer than `MIN_FRONT_TABLES_BOUND` files still
  match. `VESPER_GOLDEN_BLESS=1` records every file's tables from the build
  under test.

The recorded request and response of the wasm backend are in
`tests/wasm-probes/package-io-fs/wasm-backend-answers-the-recorded-request/tree`.
