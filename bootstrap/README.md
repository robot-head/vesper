# Bootstrap inputs

## Stage 0 evidence

`stage0_seed.lock` records the exact source, tool versions, two seed builds,
corpus objects and Path B transcript for a measured Rust compiler.
`stage1.lock` binds its complete bytes, including comments, through
`parent_seed_lock`. The tool versions describe that measurement. The current
build pins live in [MODULE.bazel](../MODULE.bazel) and [lean-toolchain](../lean-toolchain).

Run `cargo +1.101.0 test --locked -p vesper-codegen-verified` on main to
validate the records and their link. A fresh measurement builds the Rust
compiler at `rust-compiler-final` in a separate, clean worktree. The current
checkout supplies the corpus, Lean reference and lock recorder. On Linux
x86-64 with GCC, Aspect, Rust 1.101.0 and Lean 4.35.0 on the path, run

```sh
git worktree add --detach ../vesper-seed 19b46099cfda0c8fb224b86762ede6fd60a0fa28
VESPER_RUST_SEED_ROOT=../vesper-seed RUSTUP_TOOLCHAIN=1.101.0 aspect bootstrap run
```

The command builds the seed twice from clean targets and compares the
corpus results with the Lean reference. It writes the source revision,
tools and measurements to `../vesper-seed/target/bootstrap/stage0.fresh.lock`.
Set `OUT` to choose a different output file. A change to the committed
root requires a matching Stage 1 measurement and review of the full chain.

## Stage 1 evidence

Set `VESPER` to the Linux x86-64 Stage 2 compiler built from this checkout.
With the committed Stage 0 lock in place, verify that two builds agree with
each other and with the committed results across both backends.

```sh
aspect bootstrap run -- stage1 --reproduce --outcome --require-cross-backend
```

For a Stage 0 refresh, keep that measurement in
`target/bootstrap-stage1/stage1.fresh.lock`. Review the new Stage 0 evidence,
then copy it to `bootstrap/stage0_seed.lock`. Measure again with the same
compiler in a separate directory.

```sh
WORK=target/reparent OUT=target/reparent/stage1.lock aspect bootstrap run -- stage1 --reproduce --record --require-cross-backend
diff -u target/bootstrap-stage1/stage1.fresh.lock target/reparent/stage1.lock
```

Only `parent_seed_lock` should differ. Copy the new record to
`bootstrap/stage1.lock`, run the verification crate's tests and commit
both locks together.

## Host compilers

[compiler.json](compiler.json) pins the source commit and archive SHA-256
for each host. Bazel uses these compilers to build the Stage 2 driver.
Build each release with the previous compiler from one commit across all
three hosts. Verify the archive digests before updating the manifest.
Run `aspect ci tests workflows` to check the pins. The SIMD host checks
use the same archives through `bazel run //:simd_host_replay`.

Release 2 has two source revisions. Linux and macOS use `34b634e80` and
Windows uses `d4f05a87`. Both resolve `packages/vesper-cli` to the Git tree
`1dc74da9af74b9ea09846520444f929d62ae8536`. The [source comparison](https://github.com/robot-head/vesper/compare/d4f05a874965f5e7f93b094d5383e8b7242fbee2...34b634e80796a6964e9ecdc42de277ad88864b09)
covers manuscript tooling, proofs and website files. The [macOS](https://github.com/robot-head/vesper/actions/runs/51545005042)
and [Windows](https://github.com/robot-head/vesper/actions/runs/51538403586)
builds supply the host-specific objects. The macOS executable carries an
ad hoc signature and must remain unstripped.
