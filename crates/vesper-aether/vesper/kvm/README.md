# Linux x86-64 KVM guest tests

Run `aspect acceptance test-host-packages --compiler /path/to/vesper`
from the repository root. The task requires the replay marker even when
the device is unavailable. To run the standalone compiler, use
`aspect acceptance test-host-packages --stage2 bazel-bin/vesper-cli.wasm`
with Wasmtime on PATH. Run the pure request and exit-boundary unit tests
with `vesper test crates/vesper-aether/vesper/kvm`.

The runner follows the two KVM guests in `../../src/linux_host.rs`.
The real-mode program at guest physical address 0x1000 reads the
read-only byte 0xa5 at 0x2000, writes it to port 0x10 and halts.
The protected-mode PVH guest runs in a separate VM with 2 MiB of RAM.
Its built-in ELF loads at 1 MiB. The guest follows EBX to Xen's
`hvm_start_info`, writes the low bytes of its magic and version to
port 0x10 in order and halts.

Both paths verify the complete memory-slot plan before creating the VM.
The shared `@vesper/aether-boot` package contains the existing Aether
slot verifier, PVH ELF parser and their common helpers. Cargo and Bazel
use the same source for the library and its differential tests.
The PVH loader writes the GDT, start info, RAM map and command line.
It installs the cached segments, descriptor table, control registers,
entry address and EBX before the first run.

## Replay

Before opening the device, the binary runs seventeen deterministic traces
through the same setup, register initialization, exit loop and cleanup as
the live path. The fixtures model the Linux x86-64 UAPI with synthetic
file descriptors. They use real anonymous mappings and never send
synthetic descriptors to the kernel.

The real-mode success trace checks API and feature queries, VM creation, both
memory slots, vCPU creation, mapping, register reads and writes, then
three KVM_RUN calls returning EINTR, I/O and HLT. The replay checks
request order, arguments, descriptor ownership and cleanup. It inspects
the actual serialized 32-byte memory region, 312-byte special registers
and 144-byte general registers at offsets from `linux/kvm.h` and
`asm/kvm.h`. The exit fixture writes raw bytes into the mapping so
the normal reader must decode the 48-byte header and follow data_offset.

The eleven failures cover missing read-only support, VM, memory,
mapping and register setup failures, a fatal run error, an offset
outside the mapping, a count crossing the boundary, halt before output,
wrong output and interrupt budget exhaustion. Each must stop at its
expected request with the expected status.

The five PVH traces verify the one-slot mapping, guest bytes, GDT, start
info, memory map, command line, all flat segment registers, TSS and vCPU
entry state. They cover a successful boot without read-only slot support,
a missing second byte, reversed order, excess output and a rejected
register write.

## Test inventory

The Rust `boot`, `pvh_port`, `slot_plan`, `slot_plan_port` and `kvm`
suites passed 17 tests with `--features vesper-port,kvm`. The last two
hardware cases checked unavailability. The smoke runner exercises only
the built-in guests. The public host's typed error and return values,
arbitrary guest support, VirtIO device wiring, UFFD lifetimes and
seccomp installation remain outside its coverage. Rust still owns the
production Linux KVM interface.

Release ABBA with the native Stage 2 object measured the shared PVH ELF
parser at 7.779× Rust (95% median interval 7.747–7.898) and the slot-plan
workload at 10.697× (10.598–10.722) on this shared Linux host. These are CPU workloads.
There is no guest performance result. Reproduce with

```
cargo +1.100.0 test --release -p vesper-aether --features vesper-port --test abba_pvh --test abba_slot_plan -- --ignored --nocapture
```

## Live result

After all traces pass the program prints `Aether KVM_RUN replay passed`.
Exit 0 requires both live guests to pass. Exit 77 means that opening
`/dev/kvm` or probing the required features failed. Exit 1 indicates a
failed trace, allocation, output or live run. A successful replay alone
gives no evidence that the host permits virtualization.

Both compiler paths passed the seventeen traces on an unprivileged Linux
x86-64 host and returned 77 on the live probe. The Rust probe reported
permission denied opening `/dev/kvm` (errno 13). No permissions were
changed. The four pure unit tests passed in the evaluator.
