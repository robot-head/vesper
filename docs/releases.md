# Releases

Every merge wave is released on
[GitHub](https://github.com/robot-head/vesper/releases/latest) as `wave-N`,
with one archive per host and `SHA256SUMS`.

| Archive | Host |
| --- | --- |
| `vesper-wave-N-x86_64-linux.tar.xz` | Linux x86-64, glibc 2.38 or later |
| `vesper-wave-N-aarch64-macos.tar.xz` | macOS 26 or later on Apple silicon |
| `vesper-wave-N-x86_64-windows.zip` | Windows x86-64 |

An archive holds one folder with `vesper`, the `vesper-<tool>` programs it
runs, the receipt checker with its runtime, and the standard library's sources
under `share/vesper`. Unpack it and run `vesper` from that folder, or put the
folder on `PATH`. A native build needs GCC or Clang on Linux and macOS and
the MSVC build tools on Windows. The Windows archive omits `vesper-anvil`,
`vesper-fetch` and `vesper-registry`.

The [SQL checker](../packages/vesper-sql/README.md)
uses `vesper-loom-step` and `vesper-quarry-sql.wasm` beside the compiler.
The archive includes the query runtime under `share/vesper/packages/vesper-sql`.
Run `vesper run share/vesper/examples/quarry-sql` from the unpacked directory
to check a query against the bundled migration. The example returns zero.

These releases are separate from the `bootstrap-vesper-N` prereleases, which
[pin the compiler the build boots from](../bootstrap/README.md#host-compilers).

## How a release is made

The [`Release` workflow](../.github/workflows/release.yml) runs on a push to
`main`, and releases when the head commit is a wave merge, a commit titled
`Wave N: ...`. Such a run [needs no approval](ci-platforms.md#manual-approval).

- Linux builds the shipped compiler with Bazel and the tools with it.
- Linux builds the object of `packages/vesper-cli` for macOS and Windows. Each
  of those hosts links it and builds the tools with the linked compiler.
- Each host keeps its archive only if the unpacked `vesper` builds and runs
  [`examples/fibonacci.ves`](../examples/fibonacci.ves). A toolchain with the
  Loom host also runs the packaged SQL example. Linux and macOS also
  run [a script that imports a standard package](../tests/fixtures/release/std_script.ves.in).
- The release is published when the Linux archive exists. A host that fails
  leaves its archive out, a tool that does not build is left out of its
  archive and named in the release text, and either one fails the run.

Start the workflow by hand on `main` to release a commit that has no release
yet. A commit after the newest wave merge is released as `wave-N-<short sha>`.
A pull request that changes the workflow or its tasks builds the three archives
and publishes nothing.
