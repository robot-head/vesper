//! The Vesper `vesper-<tool>` executables against their Rust twins (#6647).
//!
//! Each tool in [`TOOLS`] has a Vesper package under `packages/`. The test
//! builds it with the shipped compiler into `vesper-<tool>` and runs it and the
//! Rust binary of this crate on the same arguments and standard input. The
//! standard output, standard error and exit status must be equal, byte for
//! byte. A tool leaves the Rust table when its row has no difference.
//!
//! The compiler is the one `vesper_tools::compiler::locate` finds
//! (`VESPER_COMPILER`, else `vesper` on `PATH`). Without one the test says so
//! and passes, unless it runs under Bazel (`TEST_SRCDIR` is set).
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

/// One way of running a tool: in a fresh directory holding `files`, with
/// these arguments and standard input. The bytes of every file in `outputs`
/// afterwards (or that it is missing) are compared too.
struct Case {
    args: &'static [&'static str],
    stdin: &'static [u8],
    files: &'static [(&'static str, &'static [u8])],
    outputs: &'static [&'static str],
}

const fn args(args: &'static [&'static str]) -> Case {
    Case {
        args,
        stdin: b"",
        files: &[],
        outputs: &[],
    }
}

/// A run of `args` over `files`, reading back `outputs`.
const fn with_files(
    args: &'static [&'static str],
    files: &'static [(&'static str, &'static [u8])],
    outputs: &'static [&'static str],
) -> Case {
    Case {
        args,
        stdin: b"",
        files,
        outputs,
    }
}

/// A tool with a Vesper package: its name, the Rust binary, the package
/// directory under `packages/` and the cases.
struct Tool {
    name: &'static str,
    rust: &'static str,
    package: &'static str,
    cases: &'static [Case],
}

const VALID: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const UNSAMPLED: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-00";
const FLAG_BITS: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-ff";
const UPPERCASE: &str = "00-0AF7651916CD43DD8448EB211C80319C-b7ad6b7169203331-01";
const VERSION_ONE: &str = "01-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const ZERO_TRACE: &str = "00-00000000000000000000000000000000-b7ad6b7169203331-01";
const ZERO_SPAN: &str = "00-0af7651916cd43dd8448eb211c80319c-0000000000000000-01";
const NO_HYPHEN: &str = "00_0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const SECOND_HYPHEN: &str = "00-0af7651916cd43dd8448eb211c80319c_b7ad6b7169203331-01";
const THIRD_HYPHEN: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331_01";
const BAD_HEX_TRACE: &str = "00-0af7651916cd43dd8448eb211c80319g-b7ad6b7169203331-01";
const BAD_HEX_SPAN: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b716920333z-01";
const BAD_HEX_FLAGS: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-0g";
const BAD_VERSION_DIGIT: &str = "0x-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const TOO_LONG: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01-extra";

const TRACEPARENT_CASES: &[Case] = &[
    args(&[VALID]),
    args(&[VALID, "--json"]),
    args(&["--json", VALID]),
    args(&[UNSAMPLED]),
    args(&[UNSAMPLED, "--json"]),
    args(&[FLAG_BITS, "--json"]),
    args(&[UPPERCASE]),
    args(&[UPPERCASE, "--json"]),
    args(&[VERSION_ONE, "--json"]),
    args(&[ZERO_TRACE, "--json"]),
    args(&[ZERO_SPAN, "--json"]),
    args(&[NO_HYPHEN]),
    args(&[SECOND_HYPHEN, "--json"]),
    args(&[THIRD_HYPHEN]),
    args(&[BAD_HEX_TRACE, "--json"]),
    args(&[BAD_HEX_SPAN]),
    args(&[BAD_HEX_FLAGS, "--json"]),
    args(&[BAD_VERSION_DIGIT, "--json"]),
    args(&[TOO_LONG, "--json"]),
    args(&["short"]),
    args(&["short", "--json"]),
    args(&[""]),
    args(&["", "--json"]),
    args(&[]),
    args(&["--json"]),
    args(&["--help"]),
    args(&["-h"]),
    args(&["--help", "--bogus"]),
    args(&["--bogus", "--help"]),
    args(&["-x"]),
    args(&["-x", "--json"]),
    args(&["--quote\"back\\slash"]),
    args(&["--quote\"back\\slash", "--json"]),
    args(&["--tab\there", "--json"]),
    args(&["--ünïcode", "--json"]),
    args(&[VALID, VALID]),
    args(&[VALID, VALID, "--json"]),
    args(&["--json", "--json", VALID]),
];

const EXECUTABLE_BYTES: &[u8] = b"vesper";
const ARTIFACT: &str = "artifact";
const ARTIFACT_REPORT: &str = "artifact.tee.json";
/// More than two BLAKE3 chunks of 1024 bytes, so the tree has an interior
/// node (the SHA-384 and SHA-512 inputs are 96 and 128 bytes whatever the
/// file holds).
const MULTI_CHUNK_BYTES: &[u8] = &[0xa5; 3000];

const TEE_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["--help", "measure"]),
    args(&[]),
    args(&["measure"]),
    args(&["measure", "a", "b"]),
    args(&["other", "a"]),
    args(&["bogus"]),
    with_files(
        &["measure", ARTIFACT],
        &[(ARTIFACT, EXECUTABLE_BYTES)],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", ARTIFACT],
        &[(ARTIFACT, b"")],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", ARTIFACT],
        &[(ARTIFACT, MULTI_CHUNK_BYTES)],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", "./artifact"],
        &[(ARTIFACT, EXECUTABLE_BYTES)],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", "dir/artifact"],
        &[("dir/artifact", EXECUTABLE_BYTES)],
        &["dir/artifact.tee.json"],
    ),
    with_files(
        &["measure", "quote\"name"],
        &[("quote\"name", EXECUTABLE_BYTES)],
        &["quote\"name.tee.json"],
    ),
    with_files(&["measure", "missing"], &[], &["missing.tee.json"]),
    with_files(
        &["measure", "dir"],
        &[("dir/file", b"x")],
        &["dir.tee.json"],
    ),
];

const JSON_INPUT: &str = "input.json";
/// One byte past the CLI's 1 MiB bound.
const OVER_LIMIT_JSON: &[u8] = &[b' '; 1_048_577];
/// Exactly 1 MiB, so the size check passes and the parse fails.
const AT_LIMIT_JSON: &[u8] = &[b' '; 1_048_576];
/// Nesting of 64 arrays (the parser's depth budget) and of 65.
const DEPTH_64_JSON: &[u8] = &json_nested::<128>(64);
const DEPTH_65_JSON: &[u8] = &json_nested::<130>(65);

/// `depth` opening brackets then as many closing ones.
const fn json_nested<const N: usize>(depth: usize) -> [u8; N] {
    let mut bytes = [b']'; N];
    let mut at = 0;
    while at < depth {
        bytes[at] = b'[';
        at += 1;
    }
    bytes
}

/// A run of `args` over `input.json` holding `contents`.
macro_rules! json_case {
    ($args:expr, $contents:expr $(,)?) => {
        with_files($args, &[(JSON_INPUT, $contents)], &[])
    };
}

const JSON_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["check", "--help"]),
    args(&[]),
    args(&["check"]),
    args(&["check", "--json"]),
    args(&["check", JSON_INPUT, "extra"]),
    args(&["check", JSON_INPUT, "--bogus"]),
    args(&["bogus", JSON_INPUT]),
    args(&["check", "missing.json"]),
    args(&["check", "missing.json", "--json"]),
    with_files(&["check", "dir"], &[("dir/file", b"1")], &[]),
    json_case!(&["check", JSON_INPUT], b"{\"a\":[1,2,{\"b\":null}]}"),
    json_case!(
        &["check", JSON_INPUT, "--json"],
        b"{\"a\":[1,2,{\"b\":null}]}",
    ),
    json_case!(&["check", "--json", JSON_INPUT], b"[true]"),
    json_case!(&["check", JSON_INPUT], b"\"text\""),
    json_case!(&["check", JSON_INPUT], b"-1.5e3"),
    json_case!(&["check", JSON_INPUT], b"null"),
    json_case!(&["check", JSON_INPUT], b"  \n true \n"),
    json_case!(&["check", JSON_INPUT], b""),
    json_case!(&["check", JSON_INPUT, "--json"], b""),
    json_case!(&["check", JSON_INPUT], b"[1,2"),
    json_case!(&["check", JSON_INPUT, "--json"], b"[1,2"),
    json_case!(&["check", JSON_INPUT], b"{\"a\":1,\"a\":2}"),
    json_case!(&["check", JSON_INPUT, "--json"], b"{\"a\":1,\"a\":2}"),
    json_case!(&["check", JSON_INPUT], b"{} x"),
    json_case!(&["check", JSON_INPUT], b"[01]"),
    json_case!(&["check", JSON_INPUT], b"\"\xff\""),
    json_case!(&["check", JSON_INPUT], b"\"\\q\""),
    json_case!(&["check", JSON_INPUT], b"\"\\ud800\""),
    json_case!(&["check", JSON_INPUT], OVER_LIMIT_JSON),
    json_case!(&["check", JSON_INPUT, "--json"], OVER_LIMIT_JSON),
    json_case!(&["check", JSON_INPUT], AT_LIMIT_JSON),
    json_case!(&["check", JSON_INPUT], DEPTH_64_JSON),
    json_case!(&["check", JSON_INPUT, "--json"], DEPTH_64_JSON),
    json_case!(&["check", JSON_INPUT], DEPTH_65_JSON),
];

const LOCK: &str = "Loom.lock";
const CUSTOM_LOCK: &str = "custom.lock";
/// The CLI test snapshot: a root with an escaped license, a feature that
/// brings a native requirement, a dependency cycle, reserved and third-party
/// `std/lib` names, an unused package and an unused native selection.
const FULL_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@test/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@test/app","version":"1.0.0+build","edition":"2026","license":"custom \"license\"\nnotes","capability_ceiling":["Storage"]},"dependencies":{"@test/a":{"version":"^1","effects":["Storage"],"features":["native"]},"@test/b":{"version":"^1","effects":[]},"@std/lib":{"version":"^1","effects":[]},"std/lib":{"version":"^1","effects":[]}}}},{"manifest":{"package":{"name":"@test/a","version":"1.0.0+build","edition":"2026","capability_ceiling":["Storage"]},"features":{"native":{"sys_deps":["libstdc++ ^2"]}},"dependencies":{"@test/c":{"version":"^1","effects":[]}}},"features":["native"]},{"manifest":{"package":{"name":"@test/b","version":"1.0.0+build","edition":"2026"},"dependencies":{"@test/c":{"version":"^1","effects":[]}}}},{"manifest":{"package":{"name":"@test/c","version":"1.0.0+build","edition":"2026"},"dependencies":{"@test/b":{"version":"^1","effects":[]}}}},{"manifest":{"package":{"name":"@std/lib","version":"1.0.0+build","edition":"2026"}}},{"manifest":{"package":{"name":"std/lib","version":"1.0.0+build","edition":"2026"}}},{"manifest":{"package":{"name":"@test/unused","version":"1.0.0+build","edition":"2026","capability_ceiling":["Net"]}}}],"system_packages":[{"name":"libstdc++","version":"2.1.0+abi"},{"name":"unused_sys","version":"9.0.0"}]}"#;
/// The smallest valid snapshot.
const MINIMAL_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"}}}]}"#;
/// The same snapshot pretty-printed, with the members in another order.
const PRETTY_SNAPSHOT: &[u8] = b"{\n  \"packages\": [\n    {\n      \"manifest\": {\n        \"package\": {\n          \"edition\": \"2026\",\n          \"version\": \"1.0.0\",\n          \"name\": \"@t/app\"\n        }\n      }\n    }\n  ],\n  \"roots\": [{\"version\": \"^1\", \"name\": \"@t/app\"}],\n  \"schema_version\": 1\n}\n";
/// Two roots (one asks for a feature), pre-release and build versions, a
/// license with a control character and non-ASCII text, a native name that
/// needs percent-encoding, features that enable dependencies and effects.
const RICH_SNAPSHOT: &[u8] = "{\"schema_version\":1,\"roots\":[{\"name\":\"@acme/tool\",\"version\":\"^1.2.3-alpha\",\"features\":[\"extra\"]},{\"name\":\"@acme/other\",\"version\":\"~2.1\"}],\"packages\":[{\"manifest\":{\"package\":{\"name\":\"@acme/tool\",\"version\":\"1.2.3-alpha.1+build.5\",\"edition\":\"2026\",\"license\":\"日本 \\u0001 tab\\t \\\\ MIT\",\"capability_ceiling\":[\"Net\",\"Storage\"],\"forbid_unsafe_ffi\":false},\"features\":{\"extra\":{\"enables_effects\":[\"Net\"],\"deps\":[\"@acme/opt\"],\"sys_deps\":[\"libc++ >=1\",\"zlib ^1.2\"]}},\"dependencies\":{\"@acme/opt\":{\"version\":\"*\",\"effects\":[\"Net\"],\"optional\":true},\"@acme/other\":{\"version\":\"^2\",\"effects\":[\"Storage\"],\"features\":[\"b\",\"a\"]}}},\"features\":[\"extra\"]},{\"manifest\":{\"package\":{\"name\":\"@acme/other\",\"version\":\"2.1.9\",\"edition\":\"2026\",\"capability_ceiling\":[\"Storage\"]},\"features\":{\"a\":{},\"b\":{}}}},{\"manifest\":{\"package\":{\"name\":\"@acme/opt\",\"version\":\"0.0.1\",\"edition\":\"2026\",\"capability_ceiling\":[\"Net\"]}}}],\"system_packages\":[{\"name\":\"zlib\",\"version\":\"1.2.13\"},{\"name\":\"libc++\",\"version\":\"17.0.6+x\"}]}".as_bytes();
const EMPTY_ROOTS_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[],"packages":[]}"#;
const MISSING_DEPENDENCY_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"},"dependencies":{"@t/gone":{"version":"^1"}}}}]}"#;
const MISSING_ROOT_SNAPSHOT: &[u8] =
    br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[]}"#;
const VERSION_MISMATCH_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^2"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"}}}]}"#;
const ESCALATION_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"},"dependencies":{"@t/lib":{"version":"^1","effects":[]}}}},{"manifest":{"package":{"name":"@t/lib","version":"1.0.0","edition":"2026","capability_ceiling":["Net"]}}}]}"#;
const DUPLICATE_PACKAGE_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"}}},{"manifest":{"package":{"name":"@t/app","version":"1.0.1","edition":"2026"}}}]}"#;
const MISSING_NATIVE_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1","features":["n"]}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"},"features":{"n":{"sys_deps":["ssl ^3"]}}},"features":["n"]}]}"#;
const UNSAFE_FFI_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0.0","edition":"2026"},"dependencies":{"@t/ffi":{"version":"^1"}}}},{"manifest":{"package":{"name":"@t/ffi","version":"1.0.0","edition":"2026","forbid_unsafe_ffi":false}}}]}"#;
const BAD_NAME_SNAPSHOT: &[u8] =
    br#"{"schema_version":1,"roots":[{"name":"bad","version":"^1"}],"packages":[]}"#;
const BAD_VERSION_SNAPSHOT: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@t/app","version":"^1"}],"packages":[{"manifest":{"package":{"name":"@t/app","version":"1.0","edition":"2026"}}}]}"#;
const UNKNOWN_FIELD_SNAPSHOT: &[u8] =
    br#"{"schema_version":1,"roots":[],"packages":[],"extra":true}"#;
const MISSING_FIELD_SNAPSHOT: &[u8] = br#"{"schema_version":1,"packages":[]}"#;
const WRONG_TYPE_SNAPSHOT: &[u8] = br#"{"schema_version":"1","roots":[],"packages":[]}"#;

const SBOM_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["--help", "--bogus"]),
    args(&["--bogus", "--help"]),
    args(&["-x"]),
    args(&["-"]),
    args(&["a", "b"]),
    args(&["a", "--help"]),
    args(&["a", "b", "--help"]),
    args(&["--bogus", "a", "b"]),
    args(&["--quote\"back\\slash"]),
    args(&["missing.lock"]),
    args(&[""]),
    args(&[]),
    with_files(&["dir"], &[("dir/file", b"1")], &[]),
    with_files(&[], &[(LOCK, FULL_SNAPSHOT)], &[]),
    with_files(&[LOCK], &[(LOCK, FULL_SNAPSHOT)], &[]),
    with_files(&[CUSTOM_LOCK], &[(CUSTOM_LOCK, FULL_SNAPSHOT)], &[]),
    with_files(&["sub/Loom.lock"], &[("sub/Loom.lock", FULL_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, MINIMAL_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, PRETTY_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, RICH_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, EMPTY_ROOTS_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, MISSING_DEPENDENCY_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, MISSING_ROOT_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, VERSION_MISMATCH_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, ESCALATION_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, DUPLICATE_PACKAGE_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, MISSING_NATIVE_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, UNSAFE_FFI_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, BAD_NAME_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, BAD_VERSION_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, UNKNOWN_FIELD_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, MISSING_FIELD_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, WRONG_TYPE_SNAPSHOT)], &[]),
    with_files(&[], &[(LOCK, b"")], &[]),
    with_files(&[], &[(LOCK, b"{")], &[]),
    with_files(&[], &[(LOCK, b"[]")], &[]),
    with_files(&[], &[(LOCK, b"null")], &[]),
    with_files(&[], &[(LOCK, b"{} x")], &[]),
    with_files(&[], &[(LOCK, b"\xff")], &[]),
];

const TOOLS: &[Tool] = &[
    Tool {
        name: "traceparent",
        rust: env!("CARGO_BIN_EXE_vesper-traceparent"),
        package: "vesper-tool-traceparent",
        cases: TRACEPARENT_CASES,
    },
    Tool {
        name: "tee",
        rust: env!("CARGO_BIN_EXE_vesper-tee"),
        package: "vesper-tool-tee",
        cases: TEE_CASES,
    },
    Tool {
        name: "json",
        rust: env!("CARGO_BIN_EXE_vesper-json"),
        package: "vesper-tool-json",
        cases: JSON_CASES,
    },
    Tool {
        name: "sbom",
        rust: env!("CARGO_BIN_EXE_vesper-sbom"),
        package: "vesper-tool-sbom",
        cases: SBOM_CASES,
    },
];

/// Where `packages/` is: beside the crate under Cargo, in the runfiles under
/// Bazel.
fn packages() -> PathBuf {
    for base in [
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
        PathBuf::from("."),
    ] {
        let dir = base.join("packages");
        if dir.is_dir() {
            return fs::canonicalize(dir).unwrap();
        }
    }
    panic!("no packages directory beside the test")
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("vesper-tools-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// What a run left behind: its output and the bytes of each file in
/// `outputs` (`None` when missing).
#[derive(PartialEq, Debug)]
struct Outcome {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    outputs: Vec<Option<Vec<u8>>>,
}

/// Run `exe` on `case` inside the fresh directory `dir`.
fn run(exe: &Path, case: &Case, dir: &Path) -> Outcome {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).unwrap();
    for (name, bytes) in case.files {
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }
    let mut child = Command::new(exe)
        .args(case.args)
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    child.stdin.take().unwrap().write_all(case.stdin).unwrap();
    let output = child.wait_with_output().unwrap();
    Outcome {
        status: output.status.code(),
        stdout: output.stdout,
        stderr: output.stderr,
        outputs: case
            .outputs
            .iter()
            .map(|name| fs::read(dir.join(name)).ok())
            .collect(),
    }
}

#[test]
fn vesper_tools_match_their_rust_twins() {
    let compiler = match vesper_tools::compiler::locate() {
        Ok(path) => path,
        Err(e) => {
            assert!(
                std::env::var_os("TEST_SRCDIR").is_none(),
                "no shipped compiler under Bazel: {e}"
            );
            eprintln!("skipped: no shipped compiler ({e})");
            return;
        }
    };
    let packages = packages();
    let dir = scratch("differential");
    let mut differences = vec![];
    for tool in TOOLS {
        let exe = dir.join(format!(
            "vesper-{}{}",
            tool.name,
            std::env::consts::EXE_SUFFIX
        ));
        let built = Command::new(&compiler)
            .arg("build")
            .arg(packages.join(tool.package))
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "vesper build {}: {}",
            tool.package,
            String::from_utf8_lossy(&built.stderr)
        );
        for case in tool.cases {
            let rust = run(Path::new(tool.rust), case, &dir.join("rust"));
            let vesper = run(&exe, case, &dir.join("vesper"));
            if rust != vesper {
                differences.push(format!(
                    "vesper-{} {:?}\n  rust:   {rust:?}\n  vesper: {vesper:?}",
                    tool.name, case.args,
                ));
            }
        }
    }
    let _ = fs::remove_dir_all(&dir);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
