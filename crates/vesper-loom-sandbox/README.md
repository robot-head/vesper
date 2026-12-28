# vesper-loom-sandbox

The Loom sandbox's Vesper library, the sandbox's interfaces and the guest components that exercise them.

- `vesper/` is the Vesper package `@vesper/loom-sandbox`: resource limits, guest paths, transport and quotation checks. `@vesper/loom-host` (`packages/vesper-loom-host`), the sandbox that runs build steps and Forge macros, uses it.
- `wit/` declares the sandbox's interfaces. `wit/run-foreign` is served by `vesper-wasi-host` (`packages/vesper-tool-wasi-host`).
- `fixtures/` holds the guest components, written in Vesper: `guest/` is the step probe and `quotation/guest/` the quotation component. `wasi/` declares the WASI imports they call (`sys/*.vsys`, typed by `wit/imports.wit`), and `step-abi/` holds the types of the step world.

`vesper build --target wasm32-wasip2` writes a component of a WIT world when `VESPER_WASM_WORLD` names the world's WIT file and `VESPER_WASM_WORLD_IMPORTS` the WIT of the imported interfaces. The package exports the functions of the world's one interface, under the same names with `_` for `-`, and reaches the host through `link wasm_import` `.vsys` modules.

```sh
aspect crate loom-sandbox build                  # rebuild the step fixture
aspect crate loom-sandbox build-quotation        # rebuild the quotation fixture
```

## Native Stage 2 guest

The [independent compiler build](../../tools/ddc-path-b/README.md) compiles
this Vesper package into its guest. The [platform adapter](../../tools/ddc-path-b/core/src/platform.ves)
initializes the runtime, applies resource limits, closes descriptors above
standard error and installs a Linux seccomp filter before reading the
source image. The [filter generator](../../tools/ddc-path-b/core/src/filter.ves)
uses `@vesper/aether-seccomp` to compile and check each target's policy. Failure to apply the policy aborts the step. The guest can use
its three streams and manage its own memory. It cannot open files,
create sockets or start another process.

The [Vesper guest](../../tools/ddc-path-b/guest/src/mount.ves) mounts
the input in memory. The image starts
with `LOOMDDC1` and the file count. Each record holds a length-prefixed
guest path under `/source/` and length-prefixed file contents. Counts and
lengths are little-endian 64-bit words. The only component output is
`/out/stage2.wasm` on standard output. Diagnostics go to standard error.
The guest applies the Vesper library's path and capacity checks and
charges fuel at generated execution points. The host also caps address
space, stack, file size, CPU time and elapsed time.

Run `aspect bootstrap test-ddc-reference` to exercise this entry point
and the filter under CompCert. The translator and linker run outside
the guest as trusted build tools.
