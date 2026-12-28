# A second build of the Stage 2 compiler

Chapter 10 asks whether the Stage 2 component agrees with the compiler
described by the source. Build it along two paths and compare the **second**
outputs. The first outputs even have different formats.

| Path | First compiler built from the source | Component it builds from the source |
| --- | --- | --- |
| A | The WebAssembly seed builds `stage1_A.wasm` | `stage2_A.wasm` |
| B | The Vesper reference translator and CompCert build the Linux executable `stage1_B` | `stage2_B.wasm` |

A further build with `stage2_A.wasm` produces `stage3_A.wasm`. Compare the
bytes of A's second and third outputs for a fixed point. Then compare the
third output with B's second output. Keep the component wrapper and metadata
in both comparisons.

## Running the checks

Run these commands at the repository root on Linux with a native `vesper`
and Aspect on `PATH`. Supply `--vesper /path/to/vesper` or
`--ccomp /path/to/ccomp` to select specific executables. The reference
build needs a little-endian x86-64 or AArch64 target, Linux headers,
`close_range`, seccomp, a C preprocessor, assembler and linker, Boehm GC
(`libgc.so.1`) and a licensed installation of [CompCert](https://compcert.org/)
with C11 and `-fstruct-passing` support. CompCert is distributed separately.

```sh
aspect bootstrap test-ddc-reference
```

This test needs no seed. It checks the Vesper parser and guest libraries,
translates six programs, builds each with CompCert and runs it through the
same entry point as the native compiler. The examples include Unicode,
wide arithmetic and all 65,536 input pairs for signed and unsigned byte
addition, subtraction and multiplication. The test checks the results of
wrapping, saturating and checked operations. It also checks malformed
source trees and refusals of invalid mount images.

The full test needs Git LFS, Wasmtime 51.0.1, WAC 0.12.1, Lean 4.37.1,
`sha256sum` and the static library used by `@vesper/crypto`. Aspect
locates the library through the workspace Bazel target. Alternatively
pass `--crypto-archive /absolute/path/to/libvesper_crypto_sys.a` to any
task that builds an audit executable. Use a fresh work directory on a
filesystem that permits execution. Keep the checkout fixed. The two paths
read it at different times.

```sh
git lfs pull --include=bootstrap/stage2-seed/stage2.wasm
aspect bootstrap stage2 -- which
aspect bootstrap test-ddc --work target/ddc-test
cmp target/ddc-test/stage2_A.wasm target/ddc-test/stage3_A.wasm
cmp target/ddc-test/stage3_A.wasm target/ddc-test/stage2_B.wasm
```

The task performs both comparisons before creating test evidence. It also
compares the write-ahead log example from §1.4 across the native compiler
and both final components, then runs its transaction cases. Omitting
`--work` selects a temporary directory. The full build requires enough
memory for a native compiler with a 12 GiB address-space limit.

## Following the translation

```sh
vesper build tools/ddc-path-b -o reference
./reference . packages/vesper-stage2
./reference . packages/vesper-stage2 target/ddc-c
```

The first invocation parses all function bodies. The second translates
from the entry point. It writes a header, C11 translation units, the
runtime, a symbol map and the source image. Use a new output directory.

1. [The driver](src/source.ves) resolves local dependencies relative to each
   Loom manifest. It retains the exact bytes of modules, embedded sources,
   system declarations and WASI variants. [The front end](core/src/items.ves)
   has its own lexer, declaration tables and [expression parser](core/src/parse.ves).
   It accepts the subset used by the Stage 2 source. It expects a well-typed
   program with local, single-line dependency declarations.
2. [Code generation](core/src/program.ves) resolves calls and specializes
   functions and layouts as it encounters them. The translator reads no
   seed, compiler IR, compiler index or cached object. It translates the
   [Vesper guest](guest/src/lib.ves) and the Loom policy with the program.
   The [platform adapter](core/src/platform.ves) supplies the Linux ABI.
   CompCert compiles the generated C11 with optimization disabled.
3. The [native Loom guest](../../crates/vesper-loom-sandbox/README.md#native-stage-2-guest)
   installs a [seccomp filter](core/src/filter.ves) and resource limits
   before reading the image on standard input. The only artifact it may
   publish is `/out/stage2.wasm` on standard output. The build starts it
   with an empty environment apart from explicit compiler settings.
4. Both paths compile `packages/vesper-stage2` with entry `main`,
   `VESPER_STAGE2_HEAP_PAGES=262144` and `VESPER_STAGE2_SYMS=1`.
   The WAL build requests a core module with `VESPER_STAGE2_CORE=1`
   and the default heap. A Wasmtime cache is local to the host and
   contributes no bytes to the comparisons.

The native Vesper compiler used to build the translator and reader, the
translator, runtime, C and system toolchain, operating system and hosts
are trusted inputs. A host compiler descended from the same seed can
introduce a common fault. Ruling that out requires an independently trusted
translator executable. CompCert's correctness theorem begins with the C
program. A byte match neither proves that the Vesper-to-C translation is
faithful nor establishes the correctness of Stage 2 on arbitrary programs.

## Reading the test evidence

The self-build requests no AST rewrite chain. The CLI built by
`stage3_A.wasm` compiles four separate examples with
`VESPER_WASM_REWRITE_CERT=1`. Each `.wasm.vrwc` belongs to one source
module. The [standalone Vesper reader](replay/src/main.ves) verifies it,
decodes the steps and checks an exact re-encoding. See the
[wire format](../../packages/vesper-rewrite-cert/README.md).

| Source | Result | What the test checks |
| --- | ---: | --- |
| `checked.ves` | 7 | The input and replacement of `x + 0` |
| `chain.ves` | 42 | Congruence and transitivity with a named multiplier |
| `literal.ves` | 42 | Multiplication by literal zero uses the earlier proof that `x + 0` is total |
| `arena.ves` | 812 | A tail resumption and an aligned allocation at the same source site |

The task runs the six reference examples and the allocator and overflow
controls with and without optimization. With one byte too little the
allocator takes the exhaustion branch and returns 808. A request for a
nonempty certificate for this case or the isolated overflow fails. The task
also checks refusal of a package or an unoptimized build when a certificate
is requested, and a failed write of either output.

A separate, unsigned control, [all-bytes.ves](tests/all-bytes.ves), compares
the two products in Chapter 10 for all 256 byte inputs. It checks both a
named zero and the inlined literal (`literal-bytes.ves`). Only the total
addition may be discarded in the latter. Both programs must return 256
through their WebAssembly entry. A process exit code loses the high bit.

```sh
aspect bootstrap test-rewrite-chain --compiler target/ddc-test/compiler.wasm
vesper build tools/ddc-path-b/replay -o replay
./replay target/ddc-test/checked.wasm.vrwc
aspect bootstrap replay-ddc --work target/ddc-test
```

The first command repeats the examples with an existing composed CLI.
It also generates unsigned conformance vectors for every arithmetic rule,
the four side conditions, both size limits and an over-limit refusal.
The last command builds the [evidence reader](evidence/src/main.ves) from
this checkout. It never runs a program from the evidence directory or
creates a signature. To build the reader once and use it repeatedly, run

```sh
aspect bootstrap build-ddc-auditor --output ddc-auditor
./ddc-auditor replay target/ddc-test
```

The replay inputs are listed below. Keep their relative paths intact.

- `c/source.loom`, `stage1_B`, `stage2_A.wasm`, `stage3_A.wasm`,
  `stage2_B.wasm`, `compiler.wasm` and `wal.wasm`
- `BootstrapDdc.olean`, `RewriteWitness.olean` and the two `.axioms` reports
- Each example's `.ves`, `.wasm` and `.wasm.vrwc` files
- `recipe.txt`, `signed-recipe.json`, `stage3-test.lock`,
  `test-policy.json` and `test-evidence.json`
- Each platform and example's `test-*.json` statements and `test-*.bin`
  report data

The [audit library](audit/src/lib.ves) checks the sorted image, refuses
ambiguous paths and recomputes the source root. The [evidence reader](evidence/src/inputs.ves)
uses `@vesper-std/toml` to follow local dependencies from the checkout
independently of the translator. It checks that the image contains exactly
the required files and compares each file byte for byte. The signed recipe
covers the additional sources for the CLI, reference toolchain, examples
and audit. The reader also measures both Lean interfaces and checks the
names and allowed axioms of all requested roots against the Lean sources. The report is a signed input. Use the [manuscript proof
checks](../../docs/manuscript/README.md) for kernel replay.

`recipe.txt` records tool versions, build options and SHA-256 measurements
of the tools, translations and intermediate files. `signed-recipe.json`
binds that record to BLAKE3 measurements of the checkout, image, CLI,
transaction example and four sets of example files. Offline replay
checks the record. Reproducing the intermediate measurements requires
the full build. A `.replay` listing is for inspection only.

## Trust and hardware

Each statement binds the source root, package, version, target, sandbox
contract, builder, artifact and derivation. The report data contain the
32-byte compiler digest followed by a 32-byte commitment to the lock,
recipe, native compiler, proof inputs, platform and certificate. The gate
requires at least three distinct Lila operators and respects a higher
registry threshold. It checks key identities, validity, revocation,
statement times and Ed25519 signatures.

The test writer uses deterministic, public test seeds, a fixed test clock
and simulated report fields. Its signatures exercise the verifier and
provide no release authority. The test lock stays in the work directory,
identifies itself as test evidence and sets `aegis_tdx_snp_attested` to
`false`. The release policy requires this field to be `true`.
A production caller uses [`audit_ddc_release`](production/src/lib.ves)
with an independently supplied lock, registry, time, measurements and
collateral floors. It authenticates a TDX quote or SEV-SNP report through
Aegis and checks a separate derivation for hardware. A bare report field
cannot establish a hardware identity.

The following negative test accepts both test bindings for `checked.ves`
and then requires both hardware parsers to reject their 64-byte fields.
It needs no hardware credentials.

```sh
aspect bootstrap test-ddc-report-rejection --work target/ddc-test
```
