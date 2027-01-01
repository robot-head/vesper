# @vesper/codegen-freestanding

Freestanding images (`vesper build --target riscv64imac-unknown-none-elf`,
`aarch64-unknown-none` and `x86_64-unknown-none`) and the Windows object handling
that needs no code emission. `@vesper/native-backend` also uses its byte, ELF and object helpers.

## Images

`vesper build` for one of the triples (`packages/vesper-cli/src/freestanding.ves`)
writes a bootable ELF image for the target's QEMU board (`virt`, or for x86_64
`microvm`), with 128 MiB of RAM and a 256 KiB stack (512 KiB on RISC-V). `main` takes no parameters, handles all of its effects
and returns `i64`, `u64`, `u32`, `u8`, `bool` or Unit. The image prints
`vesper: main() = <value>` on the board's serial port and exits the emulator
with status 0. A trap prints `vesper: abort: <reason>` and exits with status 3,
and an unexpected exception exits with status 4. An x86_64 failure reaches QEMU
through its `isa-debug-exit` device, which turns status `s` into `2s + 1`, so
status 4 arrives as 9. Its success is a reset, which ends QEMU with status 0
under `-no-reboot`.

The x86_64 image carries the PVH note, so `qemu -kernel` enters it in 32-bit
protected mode with no firmware support. Its stub enters long mode with the first
gigabyte identity-mapped.

`vesper build --unikernel` builds the x86_64 PVH image, or the AArch64
direct-boot image with `--target aarch64-unknown-none`. It takes no other target.

```sh
qemu-system-riscv64 -machine virt -cpu rv64,f=false,d=false,zfa=false -bios none \
  -m 128M -nographic -monitor none -serial stdio -kernel a.out
qemu-system-aarch64 -machine virt -cpu cortex-a53 -m 128M -nographic \
  -monitor none -serial stdio -semihosting-config enable=on,target=native -kernel a.out
qemu-system-x86_64 -machine microvm -m 128M -nographic -monitor none \
  -serial stdio -no-reboot -device isa-debug-exit,iobase=0xf4,iosize=4 -kernel a.out
```

What an image can hold differs by target:

| | `aarch64-unknown-none` | `riscv64imac-unknown-none-elf` | `x86_64-unknown-none` |
|---|---|---|---|
| `f32` and `f64` | Supported; the stub enables the floating-point unit | Refused; the core has none | Supported; the stub enables SSE |
| Trap report | `unexpected exception` with the program counter, status 4: the AArch64 code generator records no trap sites | `<reason>` and the program counter, status 3 | `unexpected exception` with the program counter, QEMU status 9: the x86_64 code generator records no trap sites |

An image has a heap, from its end to the end of RAM, so strings, boxes and
sequences work. A request that does not fit fails as it does on a hosted target.
The runtime object defines the C library routines that compiled code calls:
`malloc`, `free`, `calloc`, `realloc`, `memcpy`, `memmove`, `memset`, `exit`,
and `write`, whose standard output and standard error are the serial port
(`runtime/src/heap.ves`). There is no other C library and no Pulse runtime, so a
program that starts threads or calls a foreign function does not build. The build
also refuses recursion, an indirect call and a `main` that needs more than the
stack.

## The board

A service reaches the image's board through
[`@vesper-std/board`](../vesper-std/board). `with_board` handles its `Stdio`
effect with the serial port and its `Clock` effect with a counter: the
time-stamp counter on x86_64, whose rate it measures against the PIT, the generic
timer on AArch64 and the `time` register on RISC-V. Standard input is at its end,
and `sleep_ns` waits on the counter.

```vesper
use @vesper-std/board::with_board;
use @vesper-std/io::{IoError, Stdio, println_str};

fn service() -> u64 eff [Stdio, Fail[IoError]] {
    println_str(in "ready");
    0
}

fn main() -> u64 eff [Ffi[VesperBoard]] {
    handle Fail[IoError] in {
        with_board(inout || service())
    } with {
        return v => v,
        raise(_error) => 1,
    }
}
```

A bare-metal build links no library. The `vesper-board` link of this package is
the exception: it names routines that the image itself defines.

### Block device

`with_disk` handles `Storage` with the board's virtio block device, over
virtio-mmio: the file `/dev/vda`, of the device's size. Opening any other path
finds nothing, and what would change a directory or the size is unsupported.
`sync_all` and `sync_data` flush the device's write cache. The driver keeps one
request outstanding and polls for its completion.

```sh
qemu-system-aarch64 -machine virt -cpu cortex-a53 -m 128M -nographic -semihosting \
    -global virtio-mmio.force-legacy=false \
    -drive file=disk.img,format=raw,if=none,id=disk \
    -device virtio-blk-device,drive=disk -kernel service.elf
```

The same options attach the disk to `qemu-system-riscv64 -machine virt` and to
`qemu-system-x86_64 -machine microvm`.

### Network

`with_net` handles `Net` with the board's virtio network device, over
virtio-mmio. It takes the image's `Interface`: its address, the length of its
network's prefix and its gateway. `user_network()` is the one QEMU's user
networking expects, 10.0.2.15/24 behind 10.0.2.2.

UDP sockets work: bind, connect, send and receive. The image answers ARP for
its address, and finds the hardware address it sends to, while it receives.
A datagram carries at most 1472 bytes, since the image neither fragments nor
reassembles. A socket holds 16 unread datagrams and drops the next.

TCP listeners work: bind, accept with or without a timeout, read, write,
shutdown and close, over the endpoint of `@vesper/warp-tcp`. A service has up to
16 connections at once, each with a 32 KiB receive window and up to 64 KiB
written and not yet acknowledged; a listener keeps 8 that wait to be accepted.
The image takes no interrupts, so segments arrive and timers run only while the
service is in a `Net` operation. When the handled computation returns,
`with_net` goes on for up to 3 seconds to deliver what was written. Making a
connection and name resolution are unsupported.

```sh
qemu-system-aarch64 -machine virt -cpu cortex-a53 -m 128M -nographic -semihosting \
    -global virtio-mmio.force-legacy=false \
    -netdev user,id=net,hostfwd=udp:127.0.0.1:5555-:7 \
    -device virtio-net-device,netdev=net -kernel service.elf
```

The same options attach the device to `qemu-system-riscv64 -machine virt` and
to `qemu-system-x86_64 -machine microvm`. Here a datagram sent to port 5555 of
the host reaches the image's port 7.

## Modules

| File | Contents |
|---|---|
| `src/stub.ves` | The entry stubs and their assembler (labels, fixups, literals), `exit_stack_bytes` |
| `src/obj.ves` | Relocatable ELF64 reads (`parse_object`, relocation chains) and `write_stub_object`, with a suffix-sorted, tail-merged string table |
| `src/link.ves` | The static linker (`Linker`), the trap-table fill and `compare_code` |
| `src/elf.ves` | `write_executable`, `read_executable` |
| `src/script.ves` | `linker_script` |
| `src/stack.ves` | The worst-case stack depth of an image (entry `freestanding_stack`): prologue frames and the call relocations; recursion and indirect calls are refused. On x86_64 the frame patterns are looked for at every byte, which can only overstate a depth |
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
