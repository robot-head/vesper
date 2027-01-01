# @vesper-std/cli

Use `@cli` on one non-generic struct in a Vesper **script**. The launcher
derives the parser, builds the script natively and calls `main` with the
parsed struct. The parameter can borrow it with `in` or consume it with
`sink`. Return an integer for the exit status or `Unit` for success.

Save this example as `copies.ves`. With `--verbose` it returns the requested
count as its exit status.

```vesper
#!/usr/bin/env vesper
/// Check the requested number of copies.
@cli
struct Args {
    /// Number of copies to make.
    copies: u16 is 1..=100,
    out_path: String,
    verbose: bool,
    label: Option[String],
}

fn main(in args: Args) -> u16 {
    if args.verbose { args.copies } else { 0 }
}
```

```text
vesper copies.ves --help
vesper copies.ves --copies=3 --out-path "build file" --verbose
vesper run --aot copies.ves -- -v -c 3 -o "build file"
vesper copies.ves 3 -- -output
```

## Arguments

- A snake_case field such as `out_path` gives `--out-path`. It gets `-o`
  when no other field starts with `o`. The name `help` and short option
  `-h` are reserved. The struct and field `///` comments appear in help.
- A `bool` is false unless its switch is present. Other fields take a
  value, separated by a space or attached with `=` to either spelling.
  `Option[T]` makes a value optional. An empty string still counts as a value.
- `String` checks UTF-8. For native argument bytes, import
  `use @vesper-std/script::OsStr;` and use `OsStr` or `Option[OsStr]`.
- Integer arguments use decimal digits. Signed types also accept a leading
  `+` or `-`. The parser checks the full range of the declared type,
  including `i128` and `u128`. A refinement such as `is -4..=12` includes
  both endpoints. In the declaration, bounds can use Vesper integer
  prefixes and digit separators.
- Positional arguments fill unassigned value fields in declaration order.
  A lone `-` and negative decimal numbers count as values. For other values
  beginning with a dash, use `--out-path=-output` or put them after `--`. With
  `vesper run`, the first `--` after the script path separates launcher
  arguments from script arguments.
- `--help` and `-h` write to stdout and exit with status 0. Missing
  required values, invalid values, repeated or unknown options and excess
  arguments produce a diagnostic on stderr and status 2. Help and usage
  errors return before the script's `main` runs.

## Dependencies

The default launcher and `run --aot` support native scripts. An unfenced
script gets its standard dependencies automatically. If the launcher
cannot find them, set `VESPER_STD_PATH` to the checkout's
`packages/vesper-std` directory. If you copy that directory, keep
`vesper-ffi` beside it. The native `env`, `fs` and `process` packages
resolve `../../vesper-ffi` from their manifests.

A fenced script declares the generated dependency and grants its effects.
For the example above, put this block after the shebang and before the
struct documentation.

```vesper
//! ```loom
//! capability_ceiling = ["Fail", "Alloc", "Ffi[StdEnv]", "Ffi[StdFs]"]
//! [dependencies]
//! "@vesper-std/cli" = { version = "^0.1", effects = ["Fail", "Alloc", "Ffi[StdEnv]", "Ffi[StdFs]"] }
//! ```
```

For `OsStr`, also declare `@vesper-std/script` with `Fail` and `Alloc`.

## Runtime API

`field_spec(long, short, flag)` takes the full option spellings, including
dashes. Use an empty short spelling to disable it. `collect` reads the
process arguments after the program name. `parse_args` accepts a
`Slice[ChunkSeq[u8]]` of those arguments directly. Both take the field
specifications and the two help spellings, and return `Arguments::CliHelp`,
`Arguments::CliInvalid(message)` or `Arguments::CliValues(entries)`.

Entries follow field order. Use `supplied` for presence and `field_bytes`
for an owned copy of a value. A present switch has an empty byte buffer.
For a missing field or an out-of-range index, `supplied` returns `false`
and `field_bytes` returns `Option::None`.

The derived wrapper checks required fields, converts values and applies
bounds after collection. For manual conversions, `parse_i64`, `parse_u64`,
`parse_i128` and `parse_u128` consume a full byte slice and report
`ParseIntError` for empty input, invalid digits or overflow.
