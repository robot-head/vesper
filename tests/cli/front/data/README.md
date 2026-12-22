# Front-end command replay

The package in `tests/cli/front` runs the compiler named by `$VESPER` on the repository named by
`$VESPER_REPO` and compares what it answers with the files here.

```sh
vesper build tests/cli/front -o /tmp/front-replay
VESPER=$(command -v vesper) VESPER_REPO=$PWD WASMTIME_BIN=$(command -v wasmtime) /tmp/front-replay
```

`aspect acceptance test-goldens` builds and runs it. The component cases run only when
`$WASMTIME_BIN` names a Wasmtime CLI.

## Contents

- `answers/<family>.golden`: the recorded answers. The first line is `#vesper-answers v1`, then
  comments, then one row per case: the case, the exit status, stdout and stderr, separated by
  tabs. A stream is `=` and its text, with `\\`, `\t`, `\n`, `\r` and `\xNN` escapes, or
  `blake3:<digest>:<length>` when it is longer than 1,024 bytes or is not UTF-8. The scratch
  directory reads `$DIR`, the repository `$REPO` and a measured time `0`.
- `options.txt`: command lines with no source, one a line, arguments separated by tabs.
- `scratch/`: input files, copied into the scratch directory without their `.in` ending.
- `routes/cases.txt`: cases with their own sources. A row is the files the case needs as
  `name=stem` pairs, then the arguments, separated by tabs. `routes/files/<stem>.in` holds each
  file. An argument `{x:N}` stands for `N` letters.
- `components/steps.txt`: the component builds and runs, one step a line, with the files of
  `components/files/`.

## Recording

`VESPER_GOLDEN_BLESS=1` rewrites the rows whose answer differs, adds the rows of new cases and
removes the rows of cases that are gone. Review the difference before committing it. A case that
`vesper` declines as not yet supported is not recorded.
