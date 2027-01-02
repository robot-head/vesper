# Aether macOS Hypervisor.framework host

`@vesper/aether-hvf` provides the macOS ARM64 `Hypervisor.framework` host
backend for Vesper Aether microVMs. It binds `Hypervisor.framework` through
`sys/hvf.vsys` and page allocation through `sys/vm_mem.vsys`, validates guest
IPA slot plans with `@vesper/aether-boot`, emits VMGenID device-tree nodes with
`@vesper/aether-devices`, and dispatches PL011 UART, VirtIO MMIO, and Aether
Control/VMGenID MMIO exits (`0x0a00_4000`, magic `"ATHR"`).

## Running tests

`vesper test packages/vesper-aether-hvf` executes the slot-validation, device
tree, and deterministic MMIO/quiesce replay tests on any host platform without
`Hypervisor.framework`. Live VM execution (`probe_hvf`, `run_hvf_guest`) targets
Apple Silicon macOS hosts with the `com.apple.security.hypervisor` entitlement.
