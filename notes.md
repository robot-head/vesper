All three Vesper bootstrap compilers use [the same source commit](https://github.com/robot-head/vesper/commit/8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026) (`8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`). Each archive contains the compiler under `vesper-bootstrap-4/`.

The Linux x86-64 executable requires glibc 2.38 or later. The Apple silicon executable targets macOS 26.0 or later. Keep its ad hoc signature intact by leaving the binary unstripped.

The Linux build uses Bazel's `//:vesper_shipped_compiler` target. The [macOS build](https://github.com/robot-head/vesper/actions/runs/52542894383) and [Windows build](https://github.com/robot-head/vesper/actions/runs/52542898742) link and test the native executables on their respective hosts.

## Archive checksums

| Archive | SHA-256 |
| --- | --- |
| `vesper-bootstrap-4-x86_64-unknown-linux-gnu.tar.xz` | `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d` |
| `vesper-bootstrap-4-aarch64-apple-darwin.tar.xz` | `e6e427fa41b6dc03674a01b939d409aee13b65b4914641c2cac622fe6941aa96` |
| `vesper-bootstrap-4-x86_64-pc-windows-msvc.zip` | `55f3a042593ccee67d8192a91cb7a5e8be70bae28e305dedc3eb40ca299db48f` |
