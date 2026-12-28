# @vesper/codegen-freestanding

Freestanding images (`vesper build --target riscv64imac-unknown-none-elf` and
`aarch64-unknown-none`) and the Windows object handling that needs no code
emission. `@vesper/native-backend` also uses its byte, ELF and object helpers.

## Images

`vesper build` for either triple (`packages/vesper-cli/src/freestanding.ves`)
writes a bootable ELF image for the target's QEMU `virt` board, with 128 MiB of
RAM and a 16 KiB stack. `main` takes no parameters, handles all of its effects
and returns `i64`, `u64`, `u32`, `u8`, `bool` or Unit. The image prints
`vesper: main() = <value>` on the board's serial port and exits the emulator
with status 0. A trap prints `vesper: abort: <reason>` and exits with status 3,
and an unexpected exception exits with status 4.

```sh
qemu-system-riscv64 -machine virt -cpu rv64,f=false,d=false,zfa=false -bios none \
  -m 128M -nographic -monitor none -serial stdio -kernel a.out
qemu-system-aarch64 -machine virt -cpu cortex-a53 -m 128M -nographic \
  -monitor none -serial stdio -semihosting-config enable=on,target=native -kernel a.out
```

What an image can hold differs by target:

| | `aarch64-unknown-none` | `riscv64imac-unknown-none-elf` |
|---|---|---|
| `f32` and `f64` | Supported; the stub enables the floating-point unit | Refused; the core has none |
| Trap report | `unexpected exception` with the program counter, status 4: the AArch64 code generator records no trap sites | `<reason>` and the program counter, status 3 |

An image has no libc, allocator or Pulse runtime, so a program that allocates or
calls a foreign function does not build. The build also refuses recursion, an
indirect call and a `main` that needs more than the stack.

## Modules

| File | Contents |
|---|---|
| `src/stub.ves` | The entry stubs and their assembler (labels, fixups, literals), `exit_stack_bytes` |
| `src/obj.ves` | Relocatable ELF64 reads (`parse_object`, relocation chains) and `write_stub_object`, with a suffix-sorted, tail-merged string table |
| `src/link.ves` | The static linker (`Linker`), the trap-table fill and `compare_code` |
| `src/elf.ves` | `write_executable`, `read_executable` |
| `src/script.ves` | `linker_script` |
| `src/stack.ves` | The worst-case stack depth of an image (entry `freestanding_stack`): prologue frames and the call relocations; recursion and indirect calls are refused |
| `src/windows.ves` | `coff_inspect` (entry `freestanding_coff_inspect`) |
| `src/windows_link.ves` | `link_command` (entry `freestanding_windows_link_command`): the Windows linker command line |
| `src/utf8.ves` | `check_utf8`, for COFF long section names |
| `src/codes.ves` | The ELF64 constants the modules share |
| `src/error.ves` | Error codes and fields of a result |
| `src/util.ves` | Byte reads and writes, the request reader |
| `src/lib.ves` | The entries |

Each entry takes one request buffer (little-endian words and length-prefixed
strings) and returns one result buffer: a status word (0 for success, else an
error code from `error.ves` followed by the error's fields), then the entry's
fields.

## Runtime object

The sub-package [`runtime/`](runtime) (`@vesper/codegen-freestanding-runtime`,
entry `freestanding_runtime`) emits the image's runtime object through
`@vesper/cranelift-native`. The runtime request accepts an optional
little-endian word after the trap entries. A value of `1` requests formatted
Cranelift IR; otherwise the length-prefixed CLIF field in the response is
empty.

## Limitations

Silicon's interrupt analysis of an image (the whole image runs with interrupts
masked), the `.xdata`/`.pdata` writer over unwind records, the target checks,
and finding and running the Windows linker and assemblers are not in this
package.
