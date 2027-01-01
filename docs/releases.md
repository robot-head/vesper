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
folder on `PATH`. `vesper build` needs the host C
toolchain: GCC or Clang on Linux and macOS, the MSVC build tools on Windows.
`vesper-anvil`, `vesper-fetch` and `vesper-registry` do not build for Windows.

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
  [`examples/fibonacci.ves`](../examples/fibonacci.ves). Linux and macOS also
  run [a script that imports a standard package](../tests/fixtures/release/std_script.ves.in).
- The release is published when the Linux archive exists. A host that fails
  leaves its archive out, a tool that does not build is left out of its
  archive and named in the release text, and either one fails the run.
- Re-running the failed jobs of that run adds the archives the release lacks.
  Published archives are not replaced.

Start the workflow by hand on `main` to release a commit that has no release
yet. A commit after the newest wave merge is released as `wave-N-<short sha>`.
A pull request that changes the workflow or its tasks builds the three archives
and publishes nothing.
