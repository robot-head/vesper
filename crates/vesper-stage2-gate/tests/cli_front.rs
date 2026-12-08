//! The Rust-free `vesper` (packages/vesper-cli) against the shipped
//! compiler on the front-end commands, `check` and `emit` (hybrid deletion
//! E2, #2922, part of #1397).
//!
//! Stage B (today's Stage 2 built by itself, as `//:vesper-cli.wasm` is
//! built) builds `@vesper/cli` into a component, which runs in process under Wasmtime
//! until Stage 2 links it natively (crates/vesper-port-harness/tests/
//! stage2_executable.rs). Each case runs both compilers with the same
//! arguments in the repository root. An answer that says the command is
//! not in the Rust-free `vesper` yet is a decline; every other answer must
//! equal the shipped compiler's byte for byte: exit status, stdout and
//! stderr.
//!
//! Cargo's scheduled bootstrap job supplies [`DEFAULT_COMPILER_ENV`] as
//! the reference compiler when [`REFERENCE_ENV`] is absent.
//!
//! The cases are every single-file `.ves` source under the corpus roots
//! (outside a package), as `check`, `check --json`, `emit --emit cst` and
//! `emit --emit interface` (with and without `--package`),
//! and each one with a syntax error appended. Beside them run the
//! option and usage cases of `lint`, `forge`, `doc` and `test` ([`OPTION_CASES`],
//! @vesper/cli-engine-commands, #2921), whose engines the Rust-free `vesper`
//! still refuses (also a decline). The reference compiler is
//! [`REFERENCE_ENV`]; without it the test says so and passes, unless it
//! runs under Bazel.
mod support;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use support::cli::Answer;
use support::*;

/// The shipped `vesper` to compare with.
const REFERENCE_ENV: &str = "VESPER";
/// The Rust-free `vesper`, relative to the repository.
const CLI_PACKAGE: &str = "packages/vesper-cli";
/// The unimplemented pass and backend messages of the CLI front end.
const PASS_NOT_YET: &str = "not yet in the Rust-free vesper (#2922)";
const BACKEND_NOT_YET: &str = "this command's backend is not yet in the Rust-free vesper (#2922)";
/// The rest of the CLI's message after a command name.
const COMMAND_NOT_YET: &str = ": not yet in the Rust-free vesper (#2831)";
/// The rest of the engine refusal after a command name.
const ENGINE_REFUSED: &str = "` is not available in the Rust-free vesper yet: its engine is still the Rust compiler's (#1996)";
/// Help, option and usage cases that run without an engine. The common CLI
/// help is printed directly and by compile commands. The command-specific
/// options are handled by @vesper/cli-engine-commands (#2921).
const OPTION_CASES: &[&[&str]] = &[
    &[],
    &["--help"],
    &["-h"],
    &["check", "--help"],
    &["check", "-h"],
    &["emit", "--help"],
    &["emit", "-h"],
    &["migrate", "--call-modes", "--help"],
    &["migrate", "--call-modes", "-h"],
    &["migrate", "--call-modes"],
    &["migrate", "--call-modes", "x.ves", "--bogus"],
    &["migrate", "--call-modes", "x.ves", "--write", "extra"],
    &["migrate", "--usage-modes", "--help"],
    &["migrate", "--usage-modes", "-h"],
    &["migrate", "--usage-modes"],
    &["migrate", "--usage-modes", "x.ves", "--bogus"],
    &["migrate", "--usage-modes", "x.ves", "--write", "extra"],
    &["lint", "--help"],
    &["lint", "-h"],
    &["lint", "--bogus"],
    &["lint", "a.ves", "b.ves"],
    &["lint", "--config"],
    &["forge", "--help"],
    &["forge"],
    &["forge", "--bogus"],
    &["forge", "expand"],
    &["forge", "check", "x.ves", "--policy"],
    &["doc", "--help"],
    &["doc", "--json", "--bogus"],
    &["doc", "--bogus"],
    &["doc", "store-olean"],
    &["test", "--help"],
    &["test", "--bogus"],
    &["test", "--bogus", "--json"],
    &["test", "--doc", "--mutate"],
    &["test", "--engines"],
    &["test", "--engines", "x"],
    &["test", "x.ves", "--engines", "all", "--mutate"],
    &["test", "--fuel"],
    &["test", "--fuel", "abc"],
    &["proof-audit", "--help"],
    &["proof-audit", "-h"],
    &["proof-audit"],
    &["proof-audit", "--bogus"],
    &["proof-audit", "--root"],
    &["proof-audit", "--root", "a", "--root", "b"],
    &["proof-audit", "--theorem"],
    &["proof-audit", "--theorem", "not a name"],
    &["proof-audit", "--allow-axiom"],
    &["proof-audit", "--allow-axiom", "not a name"],
    &["proof-audit", "--allow-axiom", "sorryAx"],
    &["proof-audit", "--lean"],
    &["proof-audit", "--lean", "a", "--lean", "b"],
    &["proof-audit", "--timeout"],
    &["proof-audit", "--timeout", "0"],
    &["proof-audit", "--timeout", "abc"],
    &["proof-audit", "--timeout", "301"],
    &[
        "proof-audit",
        "--theorem",
        "Vesper.Demo.ok",
        "--root",
        "no-such-dir",
    ],
    &["verify", "--refute"],
    &["verify", "--refute", "x.ves"],
    &["verify", "--refute", "--help"],
    &["verify", "x.ves", "--refute", "--fuel", "10"],
];
/// The directories whose single-file sources are cases.
const CORPUS_ROOTS: &[&str] = &["examples", "tests/fixtures"];
/// The directories whose package subdirectories are cases of the package
/// load (#4224): `check` loads the package first, and the driver reports a
/// manifest or I/O error of the load in Vesper.
const PACKAGE_ROOTS: &[&str] = &[
    "tests/fixtures/packages/reject",
    "tests/fixtures/packages/accept",
];
/// Sources past this size are left out (the front end's display profile
/// prints them raw, which the syntax cases already cover).
const MAX_SOURCE_BYTES: u64 = 256 * 1024;
/// Appended to a source for its syntax-error case: an item that does not
/// parse.
const SYNTAX_ERROR: &str = "\nfn broken( {\n";
/// The progress meter: at least this many cases must be answered (not
/// declined), all of them as the shipped compiler answers. Raise it as the
/// front end grows. It was 3463 until #3029 (checked diagnostics) made the
/// checker decline three sources it used to answer, each in 4 cases:
/// lockstep/reject_type_mismatch.ves, lockstep/reject_unknown_operation.ves
/// and self_host_check/linear_temporary.ves (all under tests/fixtures). It is
/// 5150 since error-free programs answer `check` (#3934) and `emit hir
/// --no-ast-opt`, and 7141 since `emit --emit ir` answers (#4084). The AST
/// 7272 since the package load answers its manifest and I/O errors (#4224), and
/// 7672 since the wasm build reads packages at all (an OS, a lexical
/// `canonicalize`, #4321), and 7686 since the Vesper checker answers the
/// packages whose diagnostics it computes (the merged module), and 7714 since
/// the post-checks run over it too, and 7859 since `emit hir` and `emit ir`
/// answer packages (and the gate runs those cases), and 7863 since a graph
/// with sugar regions answers, and 7869 since its diagnostics print against
/// the expanded text as the compiler's do, and 9543 since `emit hir` writes
/// the parse as it is without the AST optimizer (untyped `let`s included) and
/// the optimizer's `let` annotations spell function and effect-row types
/// (#6519), and 11537 since `emit --emit lean` answers (#6558: 997 of the
/// 1,074 sources, with and without `--no-ast-opt`), and 11563 since the
/// extractor's 13 remaining sources answer as Rust does (#6583: or-patterns,
/// slice intervals, and Rust's own refusals as the command's error), and
/// 11586 since `proof-audit` and `verify --refute` route (#6603: 23 option
/// cases). The AST
/// optimizer in Vesper (`emit hir` with it on) answers more (711 of the
/// 1,008 sources' cases, measured before #4084). The default
/// `emit --emit ir` answers a program the AST optimizer leaves unchanged
/// (#4222; +150 on the 7141 base).
const MIN_ANSWERED: usize = 11586;
/// Sources whose `emit --emit hir` the AST optimizer in Vesper rewrites to an
/// equal-cost term other than the shipped compiler's (the `egg` extraction
/// order between equal-cost terms, which the Vesper search does not emulate;
/// the same four sources as `OPTIMIZE_EQUAL_COST_TIES` of
/// crates/vesper-hybrid/tests/driver.rs). Their stdout may differ from the
/// shipped compiler's; the exit status and stderr may not.
const OPTIMIZE_EQUAL_COST_TIES: &[&str] = &[
    "examples/traits/shapes.ves",
    "tests/fixtures/bounded_generics/nested.ves",
    "tests/fixtures/native_handlers/shared_locals.ves",
    "tests/fixtures/wide_literals.ves",
];
/// The tensor programs `run` answers as the shipped compiler does: none runs
/// (the AST optimizer annotates a `let` with the lowered `Tensor`, which the
/// re-check rejects, or the program has no `main`), so the answer is the
/// optimizer-validation or entry error; `build --lib` answers the same
/// validation error or the missing `pub fn`. Every valid fixture answers (8,
/// two commands each).
const TENSOR_FIXTURES: &str = "tests/fixtures/tensor_types";
const MIN_TENSOR_ANSWERS: usize = 16;
/// Libraries the export planner refuses, which `build --lib` answers before
/// any object is built (the local harness has no object backend): each is
/// answered in Rust's words (`ExportError`), one line per refused function in
/// name order.
const EXPORT_REFUSALS: &[(&str, &str)] = &[
    ("generic", "pub fn ident[T](in x: T) -> u64 { 1 }"),
    (
        "effect",
        "effect Tick { fn tick() -> u64; }\npub fn run() -> u64 eff [Tick] { Tick::tick() }",
    ),
    (
        "effect_two",
        "effect Tick { fn tick() -> u64; }\npub fn run() -> u64 eff [Tick] { Tick::tick() }\npub fn again() -> u64 eff [Tick] { Tick::tick() }",
    ),
    (
        "mixed",
        "effect Tick { fn tick() -> u64; }\npub fn a[T](in x: T) -> u64 { 1 }\npub fn b() -> u64 eff [Tick] { Tick::tick() }\npub fn c(g: fn(u64) -> u64) -> u64 { 1 }\nfn d() -> u64 { 1 }",
    ),
    (
        "labeled",
        "pub fn f() -> u64 eff [Fail[ArithOverflow]] { 1 }\neffect Tick { fn tick() -> u64; }\npub fn g() -> u64 eff [Tick] { Tick::tick() }",
    ),
    (
        "tensor_effect",
        "pub fn scale(t: Tensor[F32, [4]], u: Tensor[F32, [4]]) -> Tensor[F32, [4]] eff [Tensor] {\n    Tensor::add(t, u)\n}",
    ),
    (
        "tensor_generic",
        "pub fn project[M: dim, K: dim, N: dim](\n    x: Tensor[F32, [M, K]],\n    w: Tensor[F32, [K, N]]\n) -> Tensor[F32, [M, N]] eff [Tensor] {\n    Tensor::matmul(x, w)\n}",
    ),
    ("fn_param", "pub fn f(g: fn(u64) -> u64) -> u64 { 1 }"),
    (
        "fn_params",
        "pub fn f(g: fn(u64) -> u64, h: fn() -> u64) -> u64 { 1 }",
    ),
];
/// Every refusal above answers.
const MIN_EXPORT_REFUSALS: usize = 9;
/// The eBPF programs `build --target bpf` compiles (#6558, slice C): the
/// fixtures of tests/self_host_ebpf_backend.rs.
const BPF_FIXTURES: &str = "tests/fixtures/ebpf_backend";
/// The programs of those fixtures the Rust-free `vesper` must build.
const MIN_BPF_ANSWERS: usize = 3;
/// The target a library build names (the host triple is empty under WASI).
const LIB_TARGET: &str = "x86_64-unknown-linux-gnu";
/// The package an `emit --emit interface` case exports under.
const INTERFACE_PACKAGE: &str = "@demo/corpus";
/// The programs `build --codegen verified` compiles (#6558, slice D): the
/// fixtures of tests/self_host_verified_codegen.rs.
const VERIFIED_FIXTURES: &str = "tests/fixtures/verified_codegen";
/// The programs of those fixtures the Rust-free `vesper` must build.
const MIN_VERIFIED_ANSWERS: usize = 18;
/// The `--codegen` flags that name no generator, or a refused combination.
const VERIFIED_FLAG_CASES: &[&[&str]] = &[
    &["--codegen", "bogus"],
    &["--codegen", "verified", "--tee"],
    &[
        "--codegen",
        "verified",
        "--target",
        "mips-unknown-linux-gnu",
    ],
];
/// Differing answers printed in full before the rest are only counted.
const MAX_SHOWN: usize = 8;
/// The reference compiler already built by the scheduled bootstrap job.
const DEFAULT_COMPILER_ENV: &str = "VESPER_DEFAULT_COMPILER";

/// The arguments of each case over one source path.
fn commands(path: &str) -> Vec<Vec<String>> {
    let s = |v: &[&str]| v.iter().map(|a| a.to_string()).collect();
    vec![
        s(&["check", path]),
        s(&["check", path, "--json"]),
        s(&["emit", path, "--emit", "cst"]),
        s(&["emit", path, "--emit", "hir"]),
        s(&["emit", path, "--emit", "hir", "--no-ast-opt"]),
        s(&["emit", path, "--emit", "ir"]),
        s(&["emit", path, "--emit", "ir", "--no-ast-opt"]),
        s(&["emit", path, "--emit", "ir", "--no-opt"]),
        s(&["emit", path, "--emit", "lean"]),
        s(&["emit", path, "--emit", "lean", "--no-ast-opt"]),
        s(&["emit", path, "--emit", "interface"]),
        s(&[
            "emit",
            path,
            "--emit",
            "interface",
            "--package",
            INTERFACE_PACKAGE,
        ]),
    ]
}

fn bazel() -> bool {
    std::env::var_os("TEST_SRCDIR").is_some()
}

/// Whether `path` sits inside a package (a directory with a Loom.toml at
/// or above it, below the repository).
fn in_package(repo: &Path, path: &Path) -> bool {
    path.ancestors()
        .skip(1)
        .take_while(|d| d.starts_with(repo) && *d != repo)
        .any(|d| d.join("Loom.toml").is_file())
}

/// Read a test-data directory without dropping failed entries from the corpus.
fn fixture_entries(dir: &Path) -> impl Iterator<Item = std::fs::DirEntry> + '_ {
    std::fs::read_dir(dir)
        .unwrap_or_else(|err| panic!("read fixture directory {}: {err}", dir.display()))
        .map(move |entry| {
            entry.unwrap_or_else(|err| panic!("read fixture entry in {}: {err}", dir.display()))
        })
}

/// Every single-file source under the corpus roots, relative to `repo`, in
/// path order.
fn corpus(repo: &Path) -> Vec<String> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in fixture_entries(dir) {
            let p = entry.path();
            let kind = entry
                .file_type()
                .unwrap_or_else(|err| panic!("stat fixture {}: {err}", p.display()));
            if kind.is_dir() || kind.is_symlink() && p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "ves") {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    for root in CORPUS_ROOTS {
        walk(&repo.join(root), &mut files);
    }
    files.sort();
    files
        .into_iter()
        .filter(|p| !in_package(repo, p))
        .filter(|p| {
            p.metadata()
                .unwrap_or_else(|err| panic!("stat fixture {}: {err}", p.display()))
                .len()
                <= MAX_SOURCE_BYTES
        })
        .filter_map(|p| {
            p.strip_prefix(repo)
                .ok()
                .map(|r| r.to_string_lossy().replace('\\', "/"))
        })
        .collect()
}

/// The arguments of each case over one package directory.
fn package_commands(path: &str) -> Vec<Vec<String>> {
    let s = |v: &[&str]| v.iter().map(|a| a.to_string()).collect();
    vec![
        s(&["check", path]),
        s(&["check", path, "--json"]),
        s(&["check", path, "--include-tests"]),
        s(&["emit", path, "--emit", "cst"]),
        s(&["emit", path, "--emit", "hir"]),
        s(&["emit", path, "--emit", "hir", "--no-ast-opt"]),
        s(&["emit", path, "--emit", "ir"]),
        s(&["emit", path, "--emit", "ir", "--no-ast-opt"]),
    ]
}

/// Every package directory directly under the package roots, relative to
/// `repo`, in path order.
fn package_dirs(repo: &Path) -> Vec<String> {
    let mut dirs = Vec::new();
    for root in PACKAGE_ROOTS {
        dirs.extend(
            fixture_entries(&repo.join(root))
                .map(|e| e.path())
                .filter(|p| p.join("Loom.toml").is_file()),
        );
    }
    dirs.sort();
    dirs.into_iter()
        .filter_map(|p| {
            p.strip_prefix(repo)
                .ok()
                .map(|r| r.to_string_lossy().replace('\\', "/"))
        })
        .collect()
}

#[test]
#[should_panic(expected = "read fixture directory")]
fn missing_cli_corpus_root_fails() {
    let dir = fresh("missing-cli-corpus-root");
    std::fs::remove_dir(&dir).unwrap();
    corpus(&dir);
}

#[cfg(windows)]
fn normalize_host_stderr(stderr: Vec<u8>) -> Vec<u8> {
    String::from_utf8(stderr)
        .map(|s| {
            s.replace('\\', "/")
                .replace(
                    "The system cannot find the path specified. (os error 3)",
                    "No such file or directory (os error 2)",
                )
                .into_bytes()
        })
        .unwrap_or_else(|e| e.into_bytes())
}

#[cfg(not(windows))]
fn normalize_host_stderr(stderr: Vec<u8>) -> Vec<u8> {
    stderr
}

fn reference(exe: &Path, args: &[String], cwd: &Path) -> Answer {
    let out = Command::new(exe)
        .args(args)
        .current_dir(cwd)
        .output()
        .unwrap_or_else(|e| panic!("run {}: {e}", exe.display()));
    Answer {
        code: out.status.code().map_or(u64::MAX, |c| c as u64),
        stdout: out.stdout,
        stderr: normalize_host_stderr(out.stderr),
    }
}

fn show(answer: &Answer) -> String {
    format!(
        "exit {}\n--- stdout\n{}--- stderr\n{}",
        answer.code,
        String::from_utf8_lossy(&answer.stdout),
        String::from_utf8_lossy(&answer.stderr)
    )
}

/// Keep a rewrite that changes the emitted IR in the gate's required cases.
fn check_rewritten_ir(cli: &Compiler, exe: &Path, _repo: &Path, dir: &Path) {
    let input = dir.join("rewritten-ir.ves");
    std::fs::write(&input, "fn main() -> i64 { wrapping_add(40, 2) }\n").unwrap();
    assert_emitted_ir(cli, exe, dir, Path::new("rewritten-ir.ves"), &[]);

    // Name resolution qualifies the sibling before the optimizer folds its
    // body. Both modes must emit the reference IR, and it must change.
    let package = dir.join("rewritten-package");
    let src = package.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        package.join("Loom.toml"),
        "[package]\nname = \"@test/rewrite\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    std::fs::write(
        src.join("main.ves"),
        "use self::numbers::answer;\nfn main() -> i64 { answer() }\n",
    )
    .unwrap();
    std::fs::write(
        src.join("numbers.ves"),
        "pub fn answer() -> i64 { wrapping_add(40, 2) }\n",
    )
    .unwrap();
    let optimized = assert_emitted_ir(cli, exe, dir, Path::new("rewritten-package"), &[]);
    let original = assert_emitted_ir(
        cli,
        exe,
        dir,
        Path::new("rewritten-package"),
        &["--no-ast-opt"],
    );
    assert_ne!(optimized.stdout, original.stdout, "expected an AST rewrite");
}

/// `run` and `build --lib` of each valid tensor fixture answer as the shipped
/// compiler or decline.
fn check_tensor_programs(cli: &Compiler, exe: &Path, repo: &Path, dir: &Path) {
    let mut answered = 0;
    for entry in fixture_entries(&repo.join(TENSOR_FIXTURES)) {
        let path = entry.path();
        if path.extension().is_none_or(|x| x != "ves") {
            continue;
        }
        let rel = path
            .strip_prefix(repo)
            .unwrap_or_else(|err| {
                panic!("fixture {} outside the repository: {err}", path.display())
            })
            .to_string_lossy()
            .replace('\\', "/");
        let object = dir.join("tensor.o").to_string_lossy().into_owned();
        let commands = [
            vec![String::from("run"), rel.clone()],
            vec![
                String::from("build"),
                String::from("--lib"),
                rel.clone(),
                String::from("--target"),
                String::from(LIB_TARGET),
                String::from("-o"),
                object,
            ],
        ];
        for args in commands {
            let argv: Vec<_> = std::iter::once(String::from("vesper"))
                .chain(args.iter().cloned())
                .collect();
            let ours = cli
                .prepared
                .answer(&argv, repo)
                .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
            if is_decline(&ours, &args) {
                continue;
            }
            answered += 1;
            let theirs = reference(exe, &args, repo);
            assert!(
                ours == theirs,
                "vesper {args:?} differs from the shipped compiler:\n=== ours\n{}=== shipped\n{}",
                show(&ours),
                show(&theirs)
            );
        }
    }
    assert!(
        answered >= MIN_TENSOR_ANSWERS,
        "only {answered} tensor commands answered"
    );
}

/// `build --lib` of each [`EXPORT_REFUSALS`] library answers as the shipped
/// compiler does.
fn check_export_refusals(cli: &Compiler, exe: &Path, dir: &Path) {
    let mut answered = 0;
    for (name, source) in EXPORT_REFUSALS {
        let file = format!("{name}.ves");
        std::fs::write(dir.join(&file), format!("{source}\n")).unwrap();
        let args = vec![
            String::from("build"),
            String::from("--lib"),
            file,
            String::from("--target"),
            String::from(LIB_TARGET),
            String::from("-o"),
            dir.join(format!("{name}.o")).to_string_lossy().into_owned(),
        ];
        let argv: Vec<_> = std::iter::once(String::from("vesper"))
            .chain(args.iter().cloned())
            .collect();
        let ours = cli
            .prepared
            .answer(&argv, dir)
            .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
        if is_decline(&ours, &args) {
            continue;
        }
        answered += 1;
        let theirs = reference(exe, &args, dir);
        assert!(
            ours == theirs,
            "vesper {args:?} differs from the shipped compiler:\n=== ours\n{}=== shipped\n{}",
            show(&ours),
            show(&theirs)
        );
    }
    assert!(
        answered >= MIN_EXPORT_REFUSALS,
        "only {answered} export refusals answered"
    );
}

/// `build --target bpf` of each eBPF fixture answers as the shipped compiler
/// does, with the same object bytes, or declines.
fn check_bpf_programs(cli: &Compiler, exe: &Path, repo: &Path, dir: &Path) {
    let mut answered = 0;
    for entry in fixture_entries(&repo.join(BPF_FIXTURES)) {
        let path = entry.path();
        if path.extension().is_none_or(|x| x != "ves") {
            continue;
        }
        let rel = path
            .strip_prefix(repo)
            .unwrap_or_else(|err| {
                panic!("fixture {} outside the repository: {err}", path.display())
            })
            .to_string_lossy()
            .replace('\\', "/");
        let object = dir.join("bpf.o");
        let args = vec![
            String::from("build"),
            rel.clone(),
            String::from("--target"),
            String::from("bpf"),
            String::from("-o"),
            object.to_string_lossy().into_owned(),
        ];
        let argv: Vec<_> = std::iter::once(String::from("vesper"))
            .chain(args.iter().cloned())
            .collect();
        let _ = std::fs::remove_file(&object);
        let ours = cli
            .prepared
            .answer(&argv, repo)
            .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
        if is_decline(&ours, &args) {
            continue;
        }
        let our_object = std::fs::read(&object).ok();
        let _ = std::fs::remove_file(&object);
        answered += 1;
        let theirs = reference(exe, &args, repo);
        let their_object = std::fs::read(&object).ok();
        assert!(
            ours == theirs,
            "vesper {args:?} differs from the shipped compiler:\n=== ours\n{}=== shipped\n{}",
            show(&ours),
            show(&theirs)
        );
        assert!(
            our_object == their_object,
            "vesper {args:?} wrote another object than the shipped compiler"
        );
    }
    assert!(
        answered >= MIN_BPF_ANSWERS,
        "only {answered} eBPF builds answered"
    );
}

fn assert_emitted_ir(
    cli: &Compiler,
    exe: &Path,
    repo: &Path,
    input: &Path,
    flags: &[&str],
) -> Answer {
    let mut args = vec![
        String::from("emit"),
        input.to_string_lossy().into_owned(),
        String::from("--emit"),
        String::from("ir"),
    ];
    args.extend(flags.iter().map(|flag| String::from(*flag)));
    let argv: Vec<_> = std::iter::once(String::from("vesper"))
        .chain(args.iter().cloned())
        .collect();
    let ours = cli
        .prepared
        .answer(&argv, repo)
        .unwrap_or_else(|e| panic!("rewritten IR case trapped: {e}"));
    let theirs = reference(exe, &args, repo);
    assert_eq!(ours.code, 0, "{}", show(&ours));
    assert!(
        ours == theirs,
        "rewritten IR differs from the shipped compiler:\n=== ours\n{}=== shipped\n{}",
        show(&ours),
        show(&theirs)
    );
    ours
}

/// Declines print only the CLI's refusal. Source diagnostics can contain the
/// same words in a displayed source line or path.
fn is_decline(answer: &Answer, args: &[String]) -> bool {
    if answer.code != 1 || !answer.stdout.is_empty() {
        return false;
    }
    let Some(message) = std::str::from_utf8(&answer.stderr)
        .ok()
        .and_then(|stderr| stderr.strip_prefix("vesper: "))
        .and_then(|stderr| stderr.strip_suffix('\n'))
    else {
        return false;
    };
    matches!(message, PASS_NOT_YET | BACKEND_NOT_YET)
        || args.first().is_some_and(|command| {
            message.strip_suffix(COMMAND_NOT_YET) == Some(command.as_str())
                || message
                    .strip_prefix("`vesper ")
                    .and_then(|rest| rest.strip_suffix(ENGINE_REFUSED))
                    == Some(command.as_str())
        })
}

/// `build --codegen verified` of each verified-codegen fixture, and of the
/// refused flag combinations, answers as the shipped compiler does with the
/// same executable bytes, or declines.
fn check_verified_programs(cli: &Compiler, exe: &Path, repo: &Path, dir: &Path) {
    let mut answered = 0;
    let target = dir.join("verified.out");
    let mut cases: Vec<Vec<String>> = Vec::new();
    for entry in fixture_entries(&repo.join(VERIFIED_FIXTURES)) {
        let path = entry.path();
        if path.extension().is_none_or(|x| x != "ves") {
            continue;
        }
        let rel = path
            .strip_prefix(repo)
            .unwrap_or_else(|err| {
                panic!("fixture {} outside the repository: {err}", path.display())
            })
            .to_string_lossy()
            .replace('\\', "/");
        cases.push(vec![
            String::from("build"),
            rel,
            String::from("--codegen"),
            String::from("verified"),
            String::from("--target"),
            String::from(LIB_TARGET),
            String::from("-o"),
            target.to_string_lossy().into_owned(),
        ]);
    }
    let first = cases[0][1].clone();
    for flags in VERIFIED_FLAG_CASES {
        let mut args = vec![String::from("build"), first.clone()];
        args.extend(flags.iter().map(|flag| flag.to_string()));
        cases.push(args);
    }
    for args in cases {
        let argv: Vec<_> = std::iter::once(String::from("vesper"))
            .chain(args.iter().cloned())
            .collect();
        let _ = std::fs::remove_file(&target);
        let ours = cli
            .prepared
            .answer(&argv, repo)
            .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
        if is_decline(&ours, &args) {
            continue;
        }
        let our_binary = std::fs::read(&target).ok();
        let _ = std::fs::remove_file(&target);
        answered += 1;
        let theirs = reference(exe, &args, repo);
        let their_binary = std::fs::read(&target).ok();
        assert!(
            ours == theirs,
            "vesper {args:?} differs from the shipped compiler:\n=== ours\n{}=== shipped\n{}",
            show(&ours),
            show(&theirs)
        );
        assert!(
            our_binary == their_binary,
            "vesper {args:?} wrote another executable than the shipped compiler"
        );
    }
    eprintln!("verified builds answered: {answered}");
    assert!(
        answered >= MIN_VERIFIED_ANSWERS + VERIFIED_FLAG_CASES.len(),
        "only {answered} verified builds answered"
    );
}

#[test]
fn distinguishes_refusals_from_source_diagnostics() {
    let answer = |stderr: &str| Answer {
        code: 1,
        stdout: Vec::new(),
        stderr: stderr.as_bytes().to_vec(),
    };
    let check = [String::from("check")];
    let lint = [String::from("lint")];
    assert!(is_decline(
        &answer("vesper: not yet in the Rust-free vesper (#2922)\n"),
        &check
    ));
    assert!(is_decline(
        &answer("vesper: this command's backend is not yet in the Rust-free vesper (#2922)\n"),
        &check
    ));
    assert!(is_decline(
        &answer("vesper: lint: not yet in the Rust-free vesper (#2831)\n"),
        &lint
    ));
    assert!(is_decline(
        &answer(
            "vesper: `vesper lint` is not available in the Rust-free vesper yet: its engine is still the Rust compiler's (#1996)\n"
        ),
        &lint
    ));
    assert!(!is_decline(
        &answer(
            "[E0002] Error: expected identifier\n 1 │ fn broken( { // this operation is not available in legacy mode\nvesper: 1 syntax error(s)\n"
        ),
        &check
    ));
    assert!(!is_decline(
        &answer("vesper: not yet in the Rust-free vesper (#2922).ves: No such file or directory\n"),
        &check
    ));
}

/// The `vesper tool-facts` cases that need no corpus source: each is the
/// arguments after `tool-facts`, with `{out}` the facts file's path and
/// `{dir}` the directory of the fixtures written by [`tool_facts_fixtures`].
const TOOL_FACTS_CASES: &[&[&str]] = &[
    &[],
    &["publish"],
    &["publish", "--out", "{out}"],
    &["publish", "--out", "{out}", "--source", "{dir}/ok.ves"],
    &[
        "publish",
        "--out",
        "{out}",
        "--source",
        "{dir}/missing.ves",
        "--package",
        "@demo/x",
    ],
    &[
        "publish",
        "--out",
        "{out}",
        "--source",
        "{dir}/ok.ves",
        "--package",
        "@demo/x",
    ],
    &[
        "publish",
        "--out",
        "{out}",
        "--source",
        "{dir}/ok.ves",
        "--package",
        "notapackage",
    ],
    &[
        "publish",
        "--source",
        "{dir}/ok.ves",
        "--package",
        "@demo/x",
        "--out",
        "{out}",
    ],
    &[
        "publish",
        "--out",
        "{out}",
        "--source",
        "{dir}/broken.ves",
        "--package",
        "@demo/x",
    ],
    &[
        "publish",
        "--out",
        "{out}",
        "--source",
        "{dir}/unchecked.ves",
        "--package",
        "@demo/x",
    ],
    &[
        "publish",
        "--out",
        "{dir}/no-such-dir/facts.json",
        "--source",
        "{dir}/ok.ves",
        "--package",
        "@demo/x",
    ],
    &[
        "publish",
        "--out",
        "{out}",
        "--source",
        "{dir}/not-utf8.ves",
        "--package",
        "@demo/x",
    ],
    &["bogus", "--out", "{out}", "--source", "{dir}/ok.ves"],
    &["bogus", "--out", "{out}", "--source", "{dir}/missing.ves"],
    &["publish", "--bogus"],
    &["publish", "--out"],
    &["publish", "--source"],
    &["publish", "--package"],
    &["publish", "--fuel", "abc"],
    &["publish", "--fuel", ""],
    &["publish", "--fuel", "+"],
    &["publish", "--fuel", "-1"],
    &["publish", "--fuel", "18446744073709551616"],
    &["publish", "--steps", "18446744073709551615"],
    &["publish", "--steps", "+7"],
    &["publish", "--span", "5"],
    &["publish", "--span", "a..b"],
    &["publish", "--span", "1..2..3"],
    &["publish", "--span", "..2"],
    &["publish", "--span", "+1..+2"],
    &["publish", "--asm", "--out"],
    &["publish", "--out", "{out}", "extra"],
    &["top"],
    &["top", "--out", "{out}", "--source", "{dir}/top.ves"],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--entry",
        "main",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--entry",
        "main",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--entry",
        "main",
        "--fuel",
        "3",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--entry",
        "absent",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--entry",
        "twice",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/ok.ves",
        "--entry",
        "run",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/fails.ves",
        "--entry",
        "main",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/broken.ves",
        "--entry",
        "main",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/unchecked.ves",
        "--entry",
        "main",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/ticket.ves",
        "--entry",
        "main",
        "--fuel",
        "1000",
    ],
    &[
        "top",
        "--out",
        "{out}",
        "--source",
        "{dir}/top.ves",
        "--entry",
        "main",
        "--fuel",
        "x",
    ],
    &["--out", "{out}"],
];
/// (Reading a directory as the source is left out: WASI reports `EBADF` where
/// a native process reports `EISDIR`, so only a native run can compare it.)
/// The packages `publish` names its interface under.
const TOOL_FACTS_PACKAGES: &[&str] = &["@demo/corpus", "std/demo"];
/// At least this many `tool-facts` cases must answer (not decline).
const MIN_TOOL_FACTS_ANSWERS: usize = 1000;

/// The `--fuel` of the `top` cases over the corpus, by turns: plenty, too
/// little for most programs, and a middling amount.
const TOP_FUELS: &[&str] = &["100000", "40", "2000"];
/// The field of a `top` document that is a wall-clock measurement.
const ELAPSED_FIELD: &str = "\"elapsed_ns\":";

/// `facts` with the digits of its `elapsed_ns` replaced by `0`: two runs of
/// one program never measure the same time.
fn without_elapsed(facts: Option<Vec<u8>>) -> Option<Vec<u8>> {
    let facts = facts?;
    let text = String::from_utf8_lossy(&facts).into_owned();
    let Some(at) = text.find(ELAPSED_FIELD) else {
        return Some(facts);
    };
    let digits = at + ELAPSED_FIELD.len();
    let end = text[digits..]
        .find(|c: char| !c.is_ascii_digit())
        .map_or(text.len(), |n| digits + n);
    Some(format!("{}0{}", &text[..digits], &text[end..]).into_bytes())
}

/// The fixtures [`TOOL_FACTS_CASES`] name, in `dir`.
fn tool_facts_fixtures(dir: &Path) {
    std::fs::write(
        dir.join("ok.ves"),
        "effect Tick { fn tick() -> u64; }\npub fn run() -> u64 eff [Tick] { Tick::tick() }\npub fn id(x: u64) -> u64 { x }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("top.ves"),
        "fn main() -> u64 { let x = 20; x + 22 }\nfn twice(x: u64) -> u64 { x + x }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("fails.ves"),
        "fn main() -> u64 { let z = 0; 1 / z }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("ticket.ves"),
        "linear struct Ticket {}\nfn main() -> Ticket { Ticket {} }\n",
    )
    .unwrap();
    std::fs::write(dir.join("broken.ves"), SYNTAX_ERROR).unwrap();
    std::fs::write(dir.join("unchecked.ves"), "fn f() -> u64 { x }\n").unwrap();
    std::fs::write(dir.join("not-utf8.ves"), [0xff, 0xfe, b'\n']).unwrap();
}

/// `vesper tool-facts` answers as the shipped compiler: the exit status,
/// both streams and the facts file, over the argument cases and `publish`
/// of every corpus source (and its syntax-error twin).
fn check_tool_facts(cli: &Compiler, exe: &Path, repo: &Path, dir: &Path) {
    let fixtures = dir.join("tool-facts");
    std::fs::create_dir_all(&fixtures).unwrap();
    tool_facts_fixtures(&fixtures);
    let fixtures_text = fixtures.to_string_lossy().into_owned();
    let ours_out = dir.join("ours.json");
    let theirs_out = dir.join("theirs.json");
    let mut cases: Vec<(&Path, Vec<String>)> = TOOL_FACTS_CASES
        .iter()
        .map(|case| {
            (
                dir,
                std::iter::once("tool-facts")
                    .chain(case.iter().copied())
                    .map(String::from)
                    .collect(),
            )
        })
        .collect();
    let sources = corpus(repo);
    let broken = dir.join("tool-facts-broken");
    std::fs::create_dir_all(&broken).unwrap();
    let mut inputs: Vec<(String, PathBuf)> = Vec::new();
    for (i, rel) in sources.iter().enumerate() {
        inputs.push((rel.clone(), repo.join(rel)));
        let mut text = std::fs::read(repo.join(rel)).unwrap();
        text.extend_from_slice(SYNTAX_ERROR.as_bytes());
        let twin = broken.join(format!("{i}.ves"));
        std::fs::write(&twin, text).unwrap();
        inputs.push((format!("broken/{i}.ves"), twin));
    }
    for (n, (_, path)) in inputs.iter().enumerate() {
        let package = TOOL_FACTS_PACKAGES[n % TOOL_FACTS_PACKAGES.len()];
        cases.push((
            dir,
            [
                "tool-facts",
                "publish",
                "--source",
                &path.to_string_lossy(),
                "--package",
                package,
                "--out",
                "{out}",
            ]
            .iter()
            .map(|a| a.to_string())
            .collect(),
        ));
    }
    // `top` runs `main` of each source, with fuel enough for most and too
    // little for the rest.
    for (n, (_, path)) in inputs.iter().enumerate() {
        let fuel = TOP_FUELS[n % TOP_FUELS.len()];
        cases.push((
            dir,
            [
                "tool-facts",
                "top",
                "--source",
                &path.to_string_lossy(),
                "--entry",
                "main",
                "--fuel",
                fuel,
                "--out",
                "{out}",
            ]
            .iter()
            .map(|a| a.to_string())
            .collect(),
        ));
    }
    let (mut answered, mut declined, mut mismatches) = (0usize, 0usize, 0usize);
    let mut shown = Vec::new();
    for (cwd, template) in cases {
        let fill = |out: &Path| -> Vec<String> {
            template
                .iter()
                .map(|a| {
                    a.replace("{out}", &out.to_string_lossy())
                        .replace("{dir}", &fixtures_text)
                })
                .collect()
        };
        let _ = std::fs::remove_file(&ours_out);
        let _ = std::fs::remove_file(&theirs_out);
        let args = fill(&ours_out);
        let mut argv = vec!["vesper".to_string()];
        argv.extend(args.iter().cloned());
        let ours = cli
            .prepared
            .answer(&argv, cwd)
            .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
        if is_decline(&ours, &args) {
            declined += 1;
            continue;
        }
        answered += 1;
        let theirs = reference(exe, &fill(&theirs_out), cwd);
        // The facts file's path is in the arguments of both sides only.
        let facts = |path: &Path| std::fs::read(path).ok();
        let ours_stderr =
            String::from_utf8_lossy(&ours.stderr).replace(&*ours_out.to_string_lossy(), "{out}");
        let theirs_stderr = String::from_utf8_lossy(&theirs.stderr)
            .replace(&*theirs_out.to_string_lossy(), "{out}");
        if ours.code != theirs.code
            || ours.stdout != theirs.stdout
            || ours_stderr != theirs_stderr
            || without_elapsed(facts(&ours_out)) != without_elapsed(facts(&theirs_out))
        {
            mismatches += 1;
            if shown.len() < MAX_SHOWN {
                shown.push(format!(
                    "vesper {}\n=== ours\n{}facts: {:?}\n=== shipped\n{}facts: {:?}",
                    args.join(" "),
                    show(&ours),
                    facts(&ours_out).map(|b| String::from_utf8_lossy(&b).into_owned()),
                    show(&theirs),
                    facts(&theirs_out).map(|b| String::from_utf8_lossy(&b).into_owned()),
                ));
            }
        }
    }
    eprintln!("tool-facts: {answered} answered ({mismatches} differ), {declined} declined");
    assert!(
        mismatches == 0,
        "{mismatches} tool-facts answers differ from the shipped compiler:\n{}",
        shown.join("\n")
    );
    assert!(
        answered >= MIN_TOOL_FACTS_ANSWERS,
        "{answered} tool-facts cases answered, fewer than {MIN_TOOL_FACTS_ANSWERS}"
    );
}

#[test]
fn tool_facts_answers_as_the_shipped_compiler() {
    with_large_stack(|| {
        let Some(exe) = std::env::var_os(REFERENCE_ENV)
            .or_else(|| std::env::var_os(DEFAULT_COMPILER_ENV))
            .map(PathBuf::from)
        else {
            assert!(
                !bazel(),
                "set {REFERENCE_ENV} or {DEFAULT_COMPILER_ENV} under Bazel"
            );
            eprintln!(
                "skipped: set {REFERENCE_ENV} or {DEFAULT_COMPILER_ENV} to the shipped vesper"
            );
            return;
        };
        let exe = std::path::absolute(&exe).unwrap();
        let repo = repo();
        let dir = fresh("tool-facts");
        let b = stage_a(&dir).next_wide(&dir, "stage2_b.wasm", "stage B (built by A)");
        let out = dir.join("vesper-cli.wasm");
        let bytes = b
            .build(&dir, &[CLI_PACKAGE, "/out/vesper-cli.wasm"], &out)
            .unwrap_or_else(|e| panic!("building {CLI_PACKAGE}:\n{e}"));
        let cli = Compiler::new("vesper-cli", bytes, Some(sidecar_path(&out, ".syms")));
        check_tool_facts(&cli, &exe, &repo, &dir);
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// The `--fuel` of the two `fuzz-serve` runs over each source: plenty, and
/// too little for most evaluations.
const FUZZ_FUELS: &[&str] = &["3000", "60"];
/// The values the `eval` requests pass, by turns.
const FUZZ_ARGUMENT_VALUES: &[u64] = &[0, 1, 7, 255, u64::MAX];
/// The parameter types a fuzz target may take, as the carriers' names.
const FUZZ_CARRIERS: &[&str] = &["i64", "u64", "u32", "u8", "bool"];
/// The functions of one source the requests name.
const FUZZ_FUNCTIONS_PER_SOURCE: usize = 3;
/// The requests every run also sends, whatever the source.
const FUZZ_FIXED_REQUESTS: &[&str] = &[
    r#"{"op":"target","name":"no_such_function","role":"target"}"#,
    r#"{"op":"tail","name":"no_such_function"}"#,
    r#"{"op":"eval","name":"no_such_function","args":[]}"#,
    r#"{"op":"eval","args":[]}"#,
    r#"{"op":"eval","name":"x","args":[7]}"#,
    r#"{"op":"eval","name":"x","args":[{"carrier":"f32","value":1}]}"#,
    r#"{"op":"target","name":"x"}"#,
    r#"{"op":"check"}"#,
    r#"{"op":"bogus"}"#,
    r#"{"name":"x"}"#,
];
/// At least this many `fuzz-serve` runs must answer (not decline).
const MIN_FUZZ_SERVE_ANSWERS: usize = 100;

/// `text` as a JSON string.
fn json_text(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The functions of `source` that a fuzz campaign could target: their names
/// and parameter carriers (no generics, every parameter a carrier).
fn fuzz_functions(source: &str) -> Vec<(String, Vec<&'static str>)> {
    let mut found = Vec::new();
    for (at, _) in source.match_indices("fn ") {
        if source[..at]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_')
        {
            continue;
        }
        let rest = &source[at + 3..];
        let Some(open) = rest.find('(') else { continue };
        let name = rest[..open].trim();
        if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
            continue;
        }
        let Some(close) = rest[open..].find(')') else {
            continue;
        };
        let params = &rest[open + 1..open + close];
        let mut carriers = Vec::new();
        let mut usable = true;
        for param in params.split(',').filter(|p| !p.trim().is_empty()) {
            let ty = param.rsplit(':').next().unwrap_or("").trim();
            match FUZZ_CARRIERS.iter().find(|c| **c == ty) {
                Some(carrier) => carriers.push(*carrier),
                None => usable = false,
            }
        }
        if usable {
            found.push((name.to_string(), carriers));
        }
    }
    found.truncate(FUZZ_FUNCTIONS_PER_SOURCE);
    found
}

/// The request lines for the source `text`.
fn fuzz_requests(text: &str) -> String {
    let mut lines = vec![format!("{{\"op\":\"check\",\"text\":{}}}", json_text(text))];
    for (n, (name, carriers)) in fuzz_functions(text).iter().enumerate() {
        let quoted = json_text(name);
        lines.push(format!(
            "{{\"op\":\"target\",\"name\":{quoted},\"role\":\"target\"}}"
        ));
        lines.push(format!("{{\"op\":\"tail\",\"name\":{quoted}}}"));
        for turn in 0..2 {
            let args: Vec<String> = carriers
                .iter()
                .enumerate()
                .map(|(i, carrier)| {
                    let value =
                        FUZZ_ARGUMENT_VALUES[(n + i + turn * 2) % FUZZ_ARGUMENT_VALUES.len()];
                    let value = if *carrier == "bool" { value & 1 } else { value };
                    format!("{{\"carrier\":\"{carrier}\",\"value\":{value}}}")
                })
                .collect();
            lines.push(format!(
                "{{\"op\":\"eval\",\"name\":{quoted},\"args\":[{}]}}",
                args.join(",")
            ));
        }
    }
    lines.extend(FUZZ_FIXED_REQUESTS.iter().map(|r| r.to_string()));
    let mut text = lines.join("\n");
    text.push('\n');
    text
}

fn reference_with_stdin(exe: &Path, args: &[String], cwd: &Path, stdin: &[u8]) -> Answer {
    use std::io::Write;
    let mut child = Command::new(exe)
        .args(args)
        .current_dir(cwd)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("run {}: {e}", exe.display()));
    let mut input = child.stdin.take().expect("piped stdin");
    let bytes = stdin.to_vec();
    let writer = std::thread::spawn(move || {
        let _ = input.write_all(&bytes);
    });
    let out = child.wait_with_output().expect("wait");
    writer.join().unwrap();
    Answer {
        code: out.status.code().map_or(u64::MAX, |c| c as u64),
        stdout: out.stdout,
        stderr: normalize_host_stderr(out.stderr),
    }
}

/// `vesper tool-facts fuzz-serve` answers as the shipped compiler: the exit
/// status, both streams, over the argument cases and a batch of requests to
/// every corpus source at two fuel limits.
fn check_fuzz_serve(cli: &Compiler, exe: &Path, repo: &Path, dir: &Path) {
    let fixtures = dir.join("fuzz-serve");
    std::fs::create_dir_all(&fixtures).unwrap();
    let ok = fixtures.join("ok.ves");
    std::fs::write(
        &ok,
        "pub fn add(a: u64, b: u64) -> u64 { a + b }\npub fn neg(x: i64, flip: bool) -> i64 { if flip { 0 - x } else { x } }\npub fn small(x: u8) -> u8 { x }\nfn spin(n: u64) -> u64 { if n == 0 { 0 } else { spin(n - 1) } }\nfn boom(x: u64) -> u64 { 1 / (x - x) }\nfn generic[T](x: T) -> T { x }\n",
    )
    .unwrap();
    let broken = fixtures.join("broken.ves");
    std::fs::write(&broken, SYNTAX_ERROR).unwrap();
    let ok_text = std::fs::read_to_string(&ok).unwrap();
    let ok_requests = format!(
        "{}{{\"op\":\"eval\",\"name\":\"spin\",\"args\":[{{\"carrier\":\"u64\",\"value\":100000}}]}}\n{{\"op\":\"eval\",\"name\":\"boom\",\"args\":[{{\"carrier\":\"u64\",\"value\":3}}]}}\n{{\"op\":\"target\",\"name\":\"generic\",\"role\":\"shadow\"}}\n{{\"op\":\"target\",\"name\":\"spin\",\"role\":\"target\"}}\n",
        fuzz_requests(&ok_text)
    );
    let ok_path = ok.to_string_lossy().into_owned();
    let broken_path = broken.to_string_lossy().into_owned();
    let missing_path = fixtures.join("missing.ves").to_string_lossy().into_owned();
    let mut cases: Vec<(Vec<String>, String)> = vec![
        (vec!["tool-facts", "fuzz-serve"], String::new()),
        (vec!["tool-facts", "fuzz-serve", "--source"], String::new()),
        (
            vec!["tool-facts", "fuzz-serve", "--source", &ok_path],
            String::new(),
        ),
        (
            vec!["tool-facts", "fuzz-serve", "--fuel", "100"],
            String::new(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--fuel",
                "x",
            ],
            String::new(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--bogus",
                "1",
            ],
            String::new(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &missing_path,
                "--fuel",
                "100",
            ],
            String::new(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &broken_path,
                "--fuel",
                "100",
            ],
            String::new(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--fuel",
                "100",
            ],
            String::new(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--fuel",
                "100",
            ],
            "not json\n".to_string(),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--fuel",
                "100",
            ],
            ok_requests.replace('\n', "\r\n"),
        ),
        (
            vec![
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--fuel",
                "100",
            ],
            ok_requests.trim_end().to_string(),
        ),
    ]
    .into_iter()
    .map(|(args, stdin)| (args.into_iter().map(String::from).collect(), stdin))
    .collect();
    for fuel in FUZZ_FUELS {
        cases.push((
            [
                "tool-facts",
                "fuzz-serve",
                "--source",
                &ok_path,
                "--fuel",
                fuel,
            ]
            .iter()
            .map(|a| a.to_string())
            .collect(),
            ok_requests.clone(),
        ));
    }
    for rel in corpus(repo) {
        let path = repo.join(&rel);
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        let requests = fuzz_requests(&text);
        for fuel in FUZZ_FUELS {
            cases.push((
                [
                    "tool-facts",
                    "fuzz-serve",
                    "--source",
                    &path.to_string_lossy(),
                    "--fuel",
                    fuel,
                ]
                .iter()
                .map(|a| a.to_string())
                .collect(),
                requests.clone(),
            ));
        }
    }
    let (mut answered, mut declined, mut mismatches) = (0usize, 0usize, 0usize);
    let mut shown = Vec::new();
    for (args, stdin) in cases {
        // The wasm build has no standard-input read: hand it the requests
        // as a file.
        let mut argv = vec!["vesper".to_string()];
        argv.extend(args.iter().cloned());
        if !stdin.is_empty() {
            let requests = fixtures.join("requests.jsonl");
            std::fs::write(&requests, &stdin).unwrap();
            argv.push("--requests".to_string());
            argv.push(requests.to_string_lossy().into_owned());
        }
        let ours = cli
            .prepared
            .answer_with_stdin(&argv, dir, &[])
            .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
        if is_decline(&ours, &args) {
            declined += 1;
            continue;
        }
        answered += 1;
        let theirs = reference_with_stdin(exe, &args, dir, stdin.as_bytes());
        if ours != theirs {
            mismatches += 1;
            if shown.len() < MAX_SHOWN {
                shown.push(format!(
                    "vesper {}\nstdin:\n{}\n=== ours\n{}=== shipped\n{}",
                    args.join(" "),
                    stdin.chars().take(600).collect::<String>(),
                    show(&ours),
                    show(&theirs),
                ));
            }
        }
    }
    eprintln!("fuzz-serve: {answered} answered ({mismatches} differ), {declined} declined");
    assert!(
        mismatches == 0,
        "{mismatches} fuzz-serve answers differ from the shipped compiler:\n{}",
        shown.join("\n")
    );
    assert!(
        answered >= MIN_FUZZ_SERVE_ANSWERS,
        "{answered} fuzz-serve runs answered, fewer than {MIN_FUZZ_SERVE_ANSWERS}"
    );
}

#[test]
fn fuzz_serve_answers_as_the_shipped_compiler() {
    with_large_stack(|| {
        let Some(exe) = std::env::var_os(REFERENCE_ENV)
            .or_else(|| std::env::var_os(DEFAULT_COMPILER_ENV))
            .map(PathBuf::from)
        else {
            assert!(
                !bazel(),
                "set {REFERENCE_ENV} or {DEFAULT_COMPILER_ENV} under Bazel"
            );
            eprintln!(
                "skipped: set {REFERENCE_ENV} or {DEFAULT_COMPILER_ENV} to the shipped vesper"
            );
            return;
        };
        let exe = std::path::absolute(&exe).unwrap();
        let repo = repo();
        let dir = fresh("fuzz-serve");
        let b = stage_a(&dir).next_wide(&dir, "stage2_b.wasm", "stage B (built by A)");
        let out = dir.join("vesper-cli.wasm");
        let bytes = b
            .build(&dir, &[CLI_PACKAGE, "/out/vesper-cli.wasm"], &out)
            .unwrap_or_else(|e| panic!("building {CLI_PACKAGE}:\n{e}"));
        let cli = Compiler::new("vesper-cli", bytes, Some(sidecar_path(&out, ".syms")));
        check_fuzz_serve(&cli, &exe, &repo, &dir);
        let _ = std::fs::remove_dir_all(&dir);
    });
}
#[test]
fn cli_front_answers_as_the_shipped_compiler() {
    with_large_stack(|| {
        let Some(exe) = std::env::var_os(REFERENCE_ENV)
            .or_else(|| std::env::var_os(DEFAULT_COMPILER_ENV))
            .map(PathBuf::from)
        else {
            assert!(
                !bazel(),
                "set {REFERENCE_ENV} or {DEFAULT_COMPILER_ENV} under Bazel"
            );
            eprintln!(
                "skipped: set {REFERENCE_ENV} or {DEFAULT_COMPILER_ENV} to the shipped vesper"
            );
            return;
        };
        let exe = std::path::absolute(&exe).unwrap();
        let repo = repo();
        let dir = fresh("cli-front");
        let b = stage_a(&dir).next_wide(&dir, "stage2_b.wasm", "stage B (built by A)");
        let out = dir.join("vesper-cli.wasm");
        let bytes = b
            .build(&dir, &[CLI_PACKAGE, "/out/vesper-cli.wasm"], &out)
            .unwrap_or_else(|e| panic!("building {CLI_PACKAGE}:\n{e}"));
        let cli = Compiler::new("vesper-cli", bytes, Some(sidecar_path(&out, ".syms")));
        check_rewritten_ir(&cli, &exe, &repo, &dir);
        check_tensor_programs(&cli, &exe, &repo, &dir);
        check_bpf_programs(&cli, &exe, &repo, &dir);
        check_export_refusals(&cli, &exe, &dir);
        check_verified_programs(&cli, &exe, &repo, &dir);

        let sources: Vec<String> = corpus(&repo);
        let broken = dir.join("broken");
        std::fs::create_dir_all(&broken).unwrap();
        let mut malformed = Vec::with_capacity(sources.len());
        for (i, rel) in sources.iter().enumerate() {
            let mut text = std::fs::read(repo.join(rel)).unwrap();
            text.extend_from_slice(SYNTAX_ERROR.as_bytes());
            let rel_broken = format!("broken/{i}.ves");
            std::fs::write(dir.join(&rel_broken), text).unwrap();
            malformed.push(rel_broken);
        }
        let source_count = sources.len() + malformed.len();

        let (mut answered, mut declined, mut mismatches) = (0usize, 0usize, 0usize);
        let mut shown = Vec::new();
        let mut by_command: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        let mut cases: Vec<(&Path, Vec<String>)> = sources
            .iter()
            .flat_map(|s| commands(s).into_iter().map(|c| (repo.as_path(), c)))
            .collect();
        cases.extend(
            malformed
                .iter()
                .flat_map(|s| commands(s).into_iter().map(|c| (dir.as_path(), c))),
        );
        let packages = package_dirs(&repo);
        cases.extend(
            packages
                .iter()
                .flat_map(|p| package_commands(p).into_iter().map(|c| (repo.as_path(), c))),
        );
        cases.extend(
            OPTION_CASES
                .iter()
                .map(|c| (repo.as_path(), c.iter().map(|a| a.to_string()).collect())),
        );
        for (cwd, args) in cases {
            let mut argv = vec!["vesper".to_string()];
            argv.extend(args.iter().cloned());
            let ours = cli
                .prepared
                .answer(&argv, cwd)
                .unwrap_or_else(|e| panic!("vesper {args:?} trapped: {e}"));
            let key = args
                .iter()
                .filter(|a| a.starts_with('-') || !(a.contains(".ves") || packages.contains(a)))
                .cloned()
                .collect::<Vec<_>>()
                .join(" ");
            let row = by_command.entry(key).or_default();
            if is_decline(&ours, &args) {
                declined += 1;
                row.1 += 1;
                continue;
            }
            answered += 1;
            row.0 += 1;
            let theirs = reference(&exe, &args, cwd);
            let tie = args.iter().any(|a| a == "hir")
                && !args.iter().any(|a| a == "--no-ast-opt")
                && OPTIMIZE_EQUAL_COST_TIES
                    .iter()
                    .any(|t| args.iter().any(|a| a == t));
            // A tie may differ in the HIR on stdout only.
            let same_status = ours.code == theirs.code && ours.stderr == theirs.stderr;
            if ours != theirs && !(tie && same_status) {
                mismatches += 1;
                if shown.len() < MAX_SHOWN {
                    shown.push(format!(
                        "vesper {}\n=== ours\n{}=== shipped\n{}",
                        args.join(" "),
                        show(&ours),
                        show(&theirs)
                    ));
                }
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
        for (command, (yes, no)) in &by_command {
            eprintln!("{command}: {yes} answered, {no} declined");
        }
        eprintln!(
            "{answered} answered ({mismatches} differ), {declined} declined, over {source_count} sources",
        );
        assert!(
            mismatches == 0,
            "{mismatches} answers differ from the shipped compiler:\n{}",
            shown.join("\n")
        );
        assert!(
            answered >= MIN_ANSWERED,
            "{answered} cases answered, fewer than {MIN_ANSWERED}"
        );
    });
}
