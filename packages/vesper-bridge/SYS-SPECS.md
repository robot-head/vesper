# `.vsys` library descriptors

`parse(source, triple)` in `@vesper/bridge` reads the `sys module` `source` for the
target `triple` and returns its library descriptor, without running build scripts,
package tools, a C compiler, or foreign code. [Chapter 16 of the
manuscript](../../docs/manuscript/README.md) specifies the module language.
[`@vesper/vsys`](../vesper-vsys) reads and validates the module and writes canonical
bytes, and `decode` reads those bytes into a `Library`. This is independent of
`WireLayout`: native C scalar signatures and byte-oriented wire representations have
different contracts.

A module that yields no descriptor is a `Refusal` with a kind and a diagnostic:
`Target` for an unlisted triple, `Syntax` when the module reader refuses the source,
`Type` when the module's library cannot be built, and `Link` when the module declares
no library.

The target triples and their conventions are:

| Target | Convention | Pointer/size_t width | Endianness |
| --- | --- | --- | --- |
| `x86_64-unknown-linux-gnu` | `sysv64` | 64 | little |
| `aarch64-unknown-linux-gnu` | `aapcs64` | 64 | little |
| `aarch64-apple-darwin` | `darwin64` | 64 | little |
| `x86_64-pc-windows-msvc` | `win64` | 64 | little |
| `riscv64gc-unknown-linux-gnu` | `lp64d` | 64 | little |

Cross-target descriptors do not depend on host endianness or `usize`. The descriptor
records C calling conventions and signed scalar carriers; it does not assign
registers or stack slots or produce a trampoline. The code generator that emits the
call implements the target's complete C calling convention, including narrow integer
extension rules.

## What a descriptor records

A `Library` holds the module's name, target and convention, link mode and name, the
artifact digest, its enums, wire structs and handle types, and its functions. A
`sys module` declares no artifact digest (`Loom.lock` pins it), so the descriptor of a
parsed module carries the all-zero digest. `verify_artifact(library, bytes)` checks
artifact bytes against the digest a descriptor records. Content equality does not
establish origin, actual linker selection, safe behavior, or authority.

A function's return is a supported scalar, `bool`, a declared enum, nothing (C
`void`), an address, a handle or an optional handle, a C string, or a scalar with a
refinement such as `Validated[(v: u64 where v != 0)]`, which `validate` checks against
the interval the refinement allows. A parameter is a scalar, `bool` or enum value, a
C string, a handle, or a borrowed slice or single-element pointer.

A borrowed slice expands in place to a C pointer followed by `size_t` **element
count**, not byte count; the C stride is the element's wire size. A non-optional slice
is non-null even when empty; an optional slice admits exactly `(NULL, 0)` as `None` (a
null pointer with a nonzero length is `NullSliceWithLength`). `slice_layout` gives
element size, alignment, direction and nullability. Read-only slices use a const
pointer and unique slices a mutable pointer. Neither is a by-value C slice struct, and
the library does not infer a real API's signature from a header.

A native slice with a separately declared length parameter uses the canonical
`nocapture-slice-data` tag. `BySliceData` records its scalar element and access;
`abi_signature` assigns one pointer carrier, not an additional count. The length's
own parameter supplies its own carrier. The canonical tag does not identify the
length parameter, so the boundary report cannot authenticate the borrowed byte
range. `check_arguments` and `prepare_call` refuse this argument shape rather
than treat it as a single pointee or infer a count from the other parameters.

A borrowed single-element pointer is exactly one C pointer. `in` is a const pointee;
`out` and `inout` are unique pointees the callee may write (`out` additionally
declares that the callee writes before reading). Only an optional pointer admits null.
`pointer_layout` gives the pointee's size, alignment, direction and nullability.

A handle is one pointer-sized word the library owns, passed by value. A `sink`
parameter marks a finalizer. A handle result that is not optional refuses null. The
descriptor records the contract only; the source checker (`vesper::ffi_lowering`)
enforces exactly-once finalization.

### Layout checks against the C header

`c_layout_probe(layout, c_type, include)` renders a C11 program
that prints `sizeof`, `_Alignof`, and `offsetof`/`sizeof` of every field
(nested fields by `outer.inner` path) of the C type as the header declares it.
The caller compiles and runs it with the target C compiler;
`check_c_layout(layout, output)` returns every mismatch: `Size`, `Alignment` (C needs
a stronger alignment than the wire layout checks for, as with byte-aligned
explicit-endian fields), `FieldOffset`, `FieldSize`, `MissingField`, or
`Malformed` for output that is not the probe's.

### Per-assumption boundary checks

`assumptions(library, function)` lists every assumption of a signature with
when it can be checked (`BeforeCall`, `AfterReturn`, `WithGuard`,
`Unverifiable`). `check_arguments` reports each before-call assumption of
each argument separately (`ValidBits`, `NonNull`, `Aligned`, `InBounds`,
`Disjoint`) without stopping at the first violation; `prepare_call` fails with
the first of them. `check_boundary` adds the
after-return checks: return validity; `NoCaptureViaReturn` (a returned pointer
inside a borrowed range is `ReturnAliasesBorrow`); `SingleElement` and
`WithinLength`, checked only when the caller supplies a guard observation of
the bytes just past the borrow before and after the call
(`GuardOverwritten`); and `NoRetention`, which is always `Unchecked`.

A wire struct's fields are `u8/i8`, native `u16..i64` (natural alignment,
little-endian on every accepted target), explicit `u16be/u32le/...` (byte
aligned), `ByteArray[N]`, `ZeroPad[N]` (1 <= N <= 1 MiB) or another wire struct.
Layouts compile through `layout`: implicit padding, `usize`,
`bool`, enums, recursion and unknown structs are errors, and a pointee is at
most 1 MiB. A struct has at most 256 fields.

A descriptor exposes an address result as `Result[u64, ForeignInvalid]`. The address
must meet the alignment of its pointee. Only a nullable result may return zero. The
error preserves the original address in `raw`. An address carries no ownership or
permission to dereference it.

## Raw returns and owned failures

Logical `bool` uses **C `uint8_t`**, and logical enums use their explicit unsigned
integer carrier. They do not import C `_Bool` or C implementation-defined enum
representations. A caller must capture total-bit raw values, never first create
an unchecked Rust bool, enum or reference. Exact-width bits are stored in `u64`;
narrow signed returns are first cast through the corresponding unsigned width
(for example `i16 as u16 as u64`). Higher bits are checked rather than truncated.
Void uses zero bits.

`validate_return(library, capture_return(function, bits, owner))` checks integer width,
boolean 0/1, enum membership, and pointer nullability/alignment. Signed values
are explicitly sign-extended after the width check. A validated address remains
an integer wrapper: no reference, allocation provenance, mapped-memory validity,
aliasing, dereference permission or foreign ownership is inferred. An optional
`validate_non_error(library, value, codes)` rejects at most 256 caller-specified sentinel bit
patterns while retaining the raw value and owner on failure.

Both success and failure return ownership of the caller-supplied `owner`. An
invalid value keeps the validation error, the raw bits and the owner. No
foreign handle finalizer is run implicitly, and a handle argument is
`RawArgument::RawBits` and must be non-null.

`prepare_call(library, function, arguments, owner)` validates argument shape/scalar
bits, slice nullability, integer element alignment, checked byte lengths,
`isize` byte bounds, address-range overflow, and overlapping ranges when
either slice is mutable. `RawArgument::RawPointer` is checked for
null (allowed only for `Option[T]`), pointee alignment, range overflow, and
overlap with every other slice or pointer range when either side is written.
Only `Option` slices permit a null address, and only with length zero;
non-null addresses of empty slices still satisfy element alignment. Shared overlaps and adjacent unique ranges
are allowed. Preparation returns flattened typed carriers plus owner, or the
complete original arguments and owner on any error. These are numerical checks;
the embedding remains responsible for actual live allocations, their borrow
permissions and all foreign behavior. No foreign code is called here.

## Bounds and descriptor identity

A module's source is at most 256 KiB and 65536 tokens, a name at most 128 bytes and a
string at most 4096 bytes.

`identity_text` is `vesper.vsys/1:blake3:<digest>`. Its digest hashes canonical bytes
with schema, library name, complete explicit target/convention/pointer contract,
link mode, name and artifact digest, every enum and variant, ordered parameters
including access, nocapture and element types, return-validity contracts,
single-pointer direction, nullability and pointee, slice nullability and wire-struct
elements (as a separate `nocapture-slice/2` tag, so integer non-null slices keep
their base-schema bytes), and, only when present, a trailing `wire-structs` section
with every field. Enum, function and wire-struct declarations and enum variants sort
by name; parameter order is significant. Every byte field is prefixed by its
little-endian u32 length; collection counts are framed little-endian u64 fields, and
optional strings have explicit some/none tags. Whitespace, comments and declaration
order do not affect identity.

The identity is a descriptor content key. It is not a library provenance
certificate, Loom capability, executable-code certificate or header verifier.
`@vesper/bridge` does not synthesize `Ffi[Lib]`, check package ceilings,
implement source borrowing, load or link libraries, emit native calls, prove
`nocapture`, or force finalization. The MPK/PKU and POE isolation domains are
`@vesper/isolation`; no `.vsys` call is lowered through them.
