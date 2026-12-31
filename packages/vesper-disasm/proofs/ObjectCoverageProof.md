# Chapter 1 item 23: ABI object symbol table correspondence

Part of #7802. This is evidence for the boundary between a compiler-emitted
relocatable object and the symbol rows used for native metadata coverage.
It does not close Chapter 1 item 23.

## Source boundary

Tested on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`. The exact source
is `packages/vesper-disasm/src/object.ves`. The ABI checker in
`packages/vesper-tool-semver/src/object.ves` consumes these real
`object_symbols` rows: `embedded` finds the local data symbol
`vesper_abi_record_v1`, calls `record::recover`, checks target agreement,
and calls `covers`. Its `defined` predicate calls `symbol_named` and
`object_field` and counts exactly one matching nonempty exported code row.
The same row-selection and guard definitions are used by the ELF, Mach-O
and COFF readers.

The kernel proof uses the actual extracted functions, with original
constants and definitions copied verbatim. It proves:
* `span_exact`: the guard is equivalent to a natural-number half-open
  extent inside the containing size.
* `table_exact`: table admission is equivalent to positive entry size
  and the mathematical table extent being contained in the object, for
  all UInt64 start/count/entry/size inputs.
* `selected_exact`: the four selection modes give exactly the code/data
  and external/local decisions of the actual source.
* `field_exact`: under a representable array length, valid full row,
  and column below five, the actual emitted accessor returns precisely
  the mathematical row/column index, without wrapped multiplication or
  addition.

This is **not** a proof of decoding arbitrary objects or of authenticity,
complete symbol coverage, release provenance, native call correctness,
or the `semver` comparison. The actual name-matching function is included
in executable tests, not the theorem: the pinned Lean extractor declined
its sequence equality (`ChunkSeq::eq` not modeled, after isolating its
inlined byte-constant restriction). The actual object construction and
reader results below are finite execution evidence. In particular,
`record::recover`'s interval/digest handling is a separate obligation.

## Kernel replay

Use official `bootstrap-vesper-4` x86_64 Linux executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`
and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
In a scratch directory with `ObjectCoverageProof.lean`, write `leaf.ves`
from these definitions of object.ves:

```vesper
pub const OBJECT_FIELDS: u64 = 5;
pub const OBJECT_ARCH: u64 = 0;
pub const OBJECT_NAME_START: u64 = 1;
pub const OBJECT_NAME_END: u64 = 2;
pub const OBJECT_CODE_START: u64 = 3;
pub const OBJECT_CODE_END: u64 = 4;
const BYTE_BITS: u64 = 8;
const ELF_MAGIC: u64 = 0x464c457f;
const MACHO_MAGIC: u64 = 0xfeedfacf;
const MACHO_PREFIX: u8 = b'_';
const COFF_MACHINE_AMD64: u64 = 0x8664;
const COFF_MACHINE_ARM64: u64 = 0xaa64;
pub const OBJECT_PREFIX_BYTES: u64 = 4;
const MACHINE_BYTES: u64 = 2;

pub copy enum Symbols {
    ObjectFunctions,
    ObjectExportedCode,
    ObjectExportedData,
    ObjectLocalData,
}

pub copy enum ObjectFormat {
    Elf64,
    MachO64,
    Coff,
    Unrecognized,
}



fn span_in_bounds(start: u64, len: u64, size: u64) -> bool {
    start <= size && len <= (size -% start)
}

fn table_in_bounds(start: u64, count: u64, entry_size: u64, size: u64) -> bool {
    if entry_size == 0 || start > size {
        return false;
    }
    count <= ((size -% start) / entry_size)
}

fn selected(selection: Symbols, code: bool, external: bool) -> bool {
    match selection {
        Symbols::ObjectFunctions => code,
        Symbols::ObjectExportedCode => code && external,
        Symbols::ObjectExportedData => !code && external,
        Symbols::ObjectLocalData => !code && !external,
    }
}

pub fn object_field(in rows: Slice[u64], row: u64, column: u64) -> u64 {
    rows.try_get((row *% OBJECT_FIELDS) +% column).unwrap_or(0)
}
```

```sh
vesper check leaf.ves --json
vesper emit leaf.ves --emit lean > LeafExtract.lean
vesper emit leaf.ves --emit lean --no-opt > LeafNoOpt.lean
cmp LeafExtract.lean LeafNoOpt.lean
LEAN_PATH=. lean -o LeafExtract.olean LeafExtract.lean
LEAN_PATH=. lean ObjectCoverageProof.lean
```

Checked with empty diagnostics, identical emitted files (SHA-256
`618a371844a601c7f4d55688dc5cb3adf82b1973aaa27d18ded039fa4375892a`)
and all four kernel theorems plus ten concrete controls passing.
`selected_exact` is axiom-free. The other three report only
`propext`, `Classical.choice`, `Quot.sound`.

For each source mutation, use a fresh copy of leaf.ves and the original
proof, repeat check, emission and generated module compilation, then
attempt the unchanged proof. Each of the following variants checked,
emitted and kernel-compiled the generated definition but failed the
unchanged proof:

1. `start <= size` in span_in_bounds to `start < size`.
2. `count <= ((size -% start) / entry_size)` to
   `count < ((size -% start) / entry_size)`.
3. `Symbols::ObjectExportedCode => code && external` to
   `Symbols::ObjectExportedCode => code`.
4. `row *% OBJECT_FIELDS` to `row *% 4` in the row accessor.

The type checker independently rejects removal of the zero-entry-size
guard in table_in_bounds (E0401; division's failure effect is no longer
handled). That rejected program is not a successful extraction mutant.

## Emitted native-object controls

Use the exact main source package closure `@vesper/disasm` and
`@vesper-std/fmt`. In the scratch directory, create `fixture.ves`:

```vesper
pub fn twice(in x: u64) -> u64 { x +% x }
pub const ANSWER: u64 = 42;
```

Build actual objects, not an inferred model of native layouts:

```sh
vesper build --lib --lib-name coverage --embed-abi fixture.ves -o fixture.o
for target in x86_64-apple-darwin x86_64-pc-windows-msvc aarch64-unknown-linux-gnu aarch64-apple-darwin; do
    vesper build --lib --lib-name coverage --embed-abi --target "$target" fixture.ves -o "$target.o"
done
```

All five builds succeeded; object file identification matched ELF64 x86_64,
Mach-O x86_64, COFF x86_64, ELF64 AArch64 and Mach-O AArch64, respectively.
No cross-target binaries are executed. Create a consumer alongside the
repository packages directory, with the following `consumer/Loom.toml`:

```toml
[package]
name = "@proof/object-authority"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
[dependencies]
"@vesper/disasm" = { version = "^0.1", path = "../packages/vesper-disasm" }
```

Convert the actual binary bytes losslessly to lowercase hexadecimal text
with no newline (a scratch input transport only), then use the package's
`bytes_from_hex` to recover the bytes:

```sh
python - <<'PY'
from pathlib import Path
for p in Path('.').glob('*.o'):
    Path('consumer/' + p.stem + '.hex').write_text(p.read_bytes().hex())
PY
```

Place this at `consumer/src/main.ves`:

```vesper
use @vesper/disasm::object::{ObjectFormat, Symbols, object_format, object_symbols, object_field, symbol_named, OBJECT_FIELDS, OBJECT_ARCH, OBJECT_CODE_START, OBJECT_CODE_END, OBJECT_NAME_START, OBJECT_NAME_END};
use @vesper/disasm::listing::{ARCH_X86_64, ARCH_AARCH64};
use @vesper/disasm::text::bytes_from_hex;

const FN_NAME: Str = "vesper_coverage_twice";
const RECORD: Str = "vesper_abi_record_v1";
fn hits(in bytes: Slice[u8], in rows: Slice[u64], in name: Slice[u8], arch: u64) -> u64 {
    let mut count: u64 = 0;
    for i in 0..(rows.len() / OBJECT_FIELDS) {
        if symbol_named(in bytes, in rows, i, in name) {
            let start = object_field(in rows, i, OBJECT_CODE_START);
            let end = object_field(in rows, i, OBJECT_CODE_END);
            if start < end && end <= bytes.len() && object_field(in rows, i, OBJECT_ARCH) == arch {
                count = count +% 1;
            }
        }
    }
    count
}
fn verify(in hex: Str, fmt: ObjectFormat, arch: u64) -> bool {
    let bytes = bytes_from_hex(in hex);
    let raw = bytes.as_slice();
    if object_format(in raw) != fmt { return false; }
    let code = object_symbols(in raw, Symbols::ObjectExportedCode);
    let local = object_symbols(in raw, Symbols::ObjectLocalData);
    let pub_data = object_symbols(in raw, Symbols::ObjectExportedData);
    if hits(in raw, in code.as_slice(), in FN_NAME.as_bytes(), arch) != 1
        || hits(in raw, in local.as_slice(), in RECORD.as_bytes(), arch) != 1
        || hits(in raw, in code.as_slice(), in RECORD.as_bytes(), arch) != 0
        || hits(in raw, in local.as_slice(), in FN_NAME.as_bytes(), arch) != 0
        || hits(in raw, in pub_data.as_slice(), in RECORD.as_bytes(), arch) != 0
        || hits(in raw, in code.as_slice(), in "vesper_coverage_absent".as_bytes(), arch) != 0
        || hits(in raw, in code.as_slice(), in "_vesper_coverage_twice".as_bytes(), arch) != 0
    { return false; }
    let truncated = object_symbols(in raw[0..16], Symbols::ObjectExportedCode);
    truncated.is_empty()
}
pub fn main() -> i64 {
    if !verify(in include_str("fixture.hex"), ObjectFormat::Elf64, ARCH_X86_64) { return 1; }
    if !verify(in include_str("x86_64-apple-darwin.hex"), ObjectFormat::MachO64, ARCH_X86_64) { return 2; }
    if !verify(in include_str("x86_64-pc-windows-msvc.hex"), ObjectFormat::Coff, ARCH_X86_64) { return 3; }
    if !verify(in include_str("aarch64-unknown-linux-gnu.hex"), ObjectFormat::Elf64, ARCH_AARCH64) { return 4; }
    if !verify(in include_str("aarch64-apple-darwin.hex"), ObjectFormat::MachO64, ARCH_AARCH64) { return 5; }
    42
}
```

```sh
vesper check consumer --json
vesper run consumer
vesper build consumer -o consumer_bin
./consumer_bin
```

Check returned empty diagnostics; evaluator output and Linux x86_64
native consumer exit were both 42. Each of the five objects passed nine
checks: expected format, unique positive-length exported routine and
private data record of the expected architecture, no record in exported
code/data, no routine in local data, no nonexistent or wrong-decorated
symbol, and no exported code from a 16-byte truncated prefix. This shows
the actual reader following the visibility and row-index rules against
real compiler output and exercising Mach-O name normalization. The
consumer does not execute or link any of the produced libraries.

The separate `vesper semver --abi fixture.o fixture.o --json` command
was attempted, but the pinned release did not include the external
`vesper-semver` tool. No semver admission or tamper-digest result is
claimed.
