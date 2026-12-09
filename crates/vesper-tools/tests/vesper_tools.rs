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

const LOOM_TOML: &str = "Loom.toml";
const CATALOG_JSON: &str = "catalog.json";
const LOOM_LOCK: &str = "Loom.lock";
const OLD_LOCK: &str = "old.lock";
const APP_MANIFEST: &[u8] = br#"[package]
name = "@test/app"
version = "1.0.0"
edition = "2026"

[dependencies]
"@test/math" = { version = "^1", effects = [] }

[features.extra]
"#;
/// The same application with `Fs` allowed on its edge and its ceiling.
const FS_MANIFEST: &[u8] = br#"[package]
name = "@test/app"
version = "1.0.0"
edition = "2026"
capability_ceiling = ["Fs"]

[dependencies]
"@test/math" = { version = "^1", effects = ["Fs"] }

[features.extra]
"#;
/// Every table the manifest has, with a build metadata version and a native
/// requirement.
const BIG_MANIFEST_TEXT: &str = r#"[package]
name = "@test/app"
version = "1.0.0+build.5"
edition = "2026"
license = "MIT \"quoted\" é ☃ \u0001 \\ \t"
capability_ceiling = ["Fs", "Net"]
forbid_unsafe_ffi = false
vsys = ["a.vsys"]
objects = ["x.o"]

[dependencies]
"@test/math" = { version = "^1", effects = ["Fs"], features = ["fast"] }
"@test/opt" = { version = ">=1, <3", optional = true, features = ["a"] }
"@test/local" = { version = "*", path = "../local" }

[features.extra]
deps = ["@test/opt"]
enables_effects = ["Net"]
features = ["more"]
sys_deps = ["libz >=1.2"]

[features.more]

[build-sandbox]
script = "build.wasm"
wasi_read_paths = ["data"]
fuel_limit = 1000
allow_network = false

[verification]
export_lean4_specs = ["Spec"]
"#;
const BIG_MANIFEST: &[u8] = BIG_MANIFEST_TEXT.as_bytes();
const POLICY_MANIFEST: &[u8] = br#"[package]
name = "@test/app"
version = "1.0.0"
edition = "2026"

[resolver.policy]
optimize = ["zero_cve", "min_staleness"]
min_repro_attestations = 2
block_unvetted_namespaces = false
"#;
const UNSAT_MANIFEST: &[u8] = br#"[package]
name = "@test/app"
version = "1.0.0"
edition = "2026"

[dependencies]
"@test/math" = { version = "^3" }
"@test/none" = { version = "*" }
"#;
const CONFLICT_MANIFEST: &[u8] = br#"[package]
name = "@test/app"
version = "1.0.0"
edition = "2026"

[dependencies]
"@test/a" = { version = "*" }
"@test/b" = { version = "*" }
"@test/c" = { version = "*" }
"#;
const SYNTAX_MANIFEST: &[u8] = b"[package\nname = 1";
const UNKNOWN_FIELD_MANIFEST: &[u8] = br#"[package]
name = "@t/a"
version = "1.0.0"
edition = "2026"
bogus = 1
"#;
const BAD_NAME_MANIFEST: &[u8] = br#"[package]
name = "nope"
version = "1.0.0"
edition = "2026"
"#;
const BAD_VERSION_MANIFEST: &[u8] = br#"[package]
name = "@t/a"
version = "1.x"
edition = "2026"
"#;
/// Parses, then fails validation in several places.
const INVALID_MANIFEST: &[u8] = br#"[package]
name = "@t/a"
version = "1.0.0"
edition = "2026"
capability_ceiling = ["Bogus Cap"]

[features.f]
deps = ["@t/missing"]
features = ["nofeature"]
sys_deps = ["bad req"]

[build-sandbox]
allow_network = true
"#;
const NON_UTF8_MANIFEST: &[u8] = b"[package]\nname = \"@t/\xff\"\n";

/// A catalog of `@test/math` versions, each a bare package.
macro_rules! math_catalog {
    ($($version:literal),+) => {
        concat!(
            r#"{"schema_version":1,"packages":["#,
            math_catalog!(@list $($version),+),
            "]}"
        ).as_bytes()
    };
    (@list $first:literal $(, $rest:literal)*) => {
        concat!(
            r#"{"package":{"name":"@test/math","version":""#, $first, r#"","edition":"2026"}}"#
            $(, ",", r#"{"package":{"name":"@test/math","version":""#, $rest, r#"","edition":"2026"}}"#)*
        )
    };
}

const MATH_CATALOG: &[u8] = math_catalog!("1.0.0", "1.2.0", "2.0.0");
const LOW_CATALOG: &[u8] = math_catalog!("1.0.0");
const HIGH_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[
 {"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}},
 {"package":{"name":"@test/math","version":"1.5.0","edition":"2026","capability_ceiling":["Fs"]}}]}"#;
const FFI_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[
 {"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}},
 {"package":{"name":"@test/math","version":"1.5.0","edition":"2026","capability_ceiling":["Fs"],"forbid_unsafe_ffi":false}}]}"#;
const BIG_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[
 {"package":{"name":"@test/math","version":"1.2.0","edition":"2026","capability_ceiling":["Fs"]},"features":{"fast":{}}},
 {"package":{"name":"@test/math","version":"1.1.0","edition":"2026"},"features":{"fast":{}}},
 {"package":{"name":"@test/opt","version":"1.1.0","edition":"2026","license":"Apache-2.0"},"features":{"a":{"enables_effects":[]}}},
 {"package":{"name":"@test/opt","version":"2.0.0","edition":"2026"},"features":{"a":{}},"dependencies":{"@test/math":{"version":"^1.1"}}},
 {"package":{"name":"@test/opt","version":"3.0.0","edition":"2026"}},
 {"package":{"name":"@test/local","version":"1.0.0","edition":"2026"},"build-sandbox":{"script":"s.wasm","wasi_read_paths":["x","y"],"fuel_limit":5,"allow_network":false},"verification":{"export_lean4_specs":["B","A"]}}
],"system_packages":[{"name":"libz","version":"1.3.0"},{"name":"libz","version":"1.2.0"},{"name":"libpng","version":"1.6.0"}]}"#;
const POLICY_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[
 {"package":{"name":"@test/local","version":"1.0.0","edition":"2026"},"resolver":{"policy":{"optimize":["min_trust_cost"],"min_repro_attestations":null}}}]}"#;
const CONFLICT_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[
 {"package":{"name":"@test/a","version":"1.0.0","edition":"2026"},"dependencies":{"@test/c":{"version":"^1"}}},
 {"package":{"name":"@test/a","version":"0.9.0","edition":"2026"},"dependencies":{"@test/c":{"version":"^1"}}},
 {"package":{"name":"@test/b","version":"1.0.0","edition":"2026"},"dependencies":{"@test/c":{"version":"^2"}}},
 {"package":{"name":"@test/b","version":"0.9.0","edition":"2026"},"dependencies":{"@test/c":{"version":"^2"}}},
 {"package":{"name":"@test/c","version":"1.0.0","edition":"2026"}},
 {"package":{"name":"@test/c","version":"2.0.0","edition":"2026"}}
]}"#;
const SYSTEM_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}}],"system_packages":[{"name":"libz","version":"1.3.0"}]}"#;
const DUPLICATE_SYSTEM_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}}],"system_packages":[{"name":"libz","version":"1.3.0"},{"name":"libz","version":"1.3.0"}]}"#;
const EMPTY_SYSTEM_NAME_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}}],"system_packages":[{"name":"","version":"1.3.0"}]}"#;
const ROOT_TWICE_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[{"package":{"name":"@test/app","version":"1.0.0","edition":"2026"}},{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}}]}"#;
const SCHEMA_TWO_CATALOG: &[u8] = br#"{"schema_version":2,"packages":[{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}}]}"#;
const DUPLICATE_CANDIDATE_CATALOG: &[u8] = br#"{"schema_version":1,"packages":[{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}},{"package":{"name":"@test/math","version":"1.0.0","edition":"2026"}}]}"#;

/// A run over a catalog serde rejects.
macro_rules! bad_catalog {
    ($catalog:expr) => {
        resolve_case!(
            &["--catalog", CATALOG_JSON],
            &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, $catalog)],
        )
    };
}

macro_rules! app_manifest_json {
    () => {
        r#"{"package":{"name":"@test/app","version":"1.0.0","edition":"2026","license":null,"capability_ceiling":[],"forbid_unsafe_ffi":true},"features":{"extra":{"enables_effects":[],"deps":[],"features":[],"sys_deps":[]}},"dependencies":{"@test/math":{"version":"^1","effects":[],"optional":false,"features":[]}},"build-sandbox":null,"resolver":null,"verification":null}"#
    };
}

/// A lockfile of the application over `@test/math` at `$math`, with the
/// root requesting `$root_features`.
macro_rules! lock {
    ($root_features:literal, $math:literal) => {
        concat!(
            r#"{"schema_version":1,"roots":[{"name":"@test/app","version":"=1.0.0","features":"#,
            $root_features,
            r#"}],"packages":[{"manifest":"#,
            app_manifest_json!(),
            r#","features":[]},{"manifest":{"package":{"name":"@test/math","version":""#,
            $math,
            r#"","edition":"2026","license":null,"capability_ceiling":[],"forbid_unsafe_ffi":true},"features":{},"dependencies":{},"build-sandbox":null,"resolver":null,"verification":null},"features":[]}],"system_packages":[]}"#
        )
        .as_bytes()
    };
}

const APP_LOCK: &[u8] = lock!("[]", "1.2.0");
const OLD_MATH_LOCK: &[u8] = lock!("[]", "1.0.0");
const FEATURE_LOCK: &[u8] = lock!(r#"["extra"]"#, "1.2.0");
const OTHER_ROOT_LOCK: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@test/other","version":"=1.0.0","features":[]}],"packages":[]}"#;
const NO_ROOTS_LOCK: &[u8] = br#"{"schema_version":1,"roots":[],"packages":[]}"#;
const DANGLING_ROOT_LOCK: &[u8] =
    br#"{"schema_version":1,"roots":[{"name":"@test/app","version":"=1.0.0"}],"packages":[]}"#;
const WRONG_VERSION_LOCK: &[u8] = lock!("[]", "1.2.0");
const UNKNOWN_FIELD_LOCK: &[u8] = br#"{"schema_version":1,"roots":[],"packages":[],"x":1}"#;
/// The application with `Fs` allowed, over `@test/math` 1.0.0 without it.
const FS_BASELINE: &[u8] = br#"{"schema_version":1,"roots":[{"name":"@test/app","version":"=1.0.0","features":[]}],"packages":[{"manifest":{"package":{"name":"@test/app","version":"1.0.0","edition":"2026","license":null,"capability_ceiling":["Fs"],"forbid_unsafe_ffi":true},"features":{"extra":{"enables_effects":[],"deps":[],"features":[],"sys_deps":[]}},"dependencies":{"@test/math":{"version":"^1","effects":["Fs"],"optional":false,"features":[]}},"build-sandbox":null,"resolver":null,"verification":null},"features":[]},{"manifest":{"package":{"name":"@test/math","version":"1.0.0","edition":"2026","license":null,"capability_ceiling":[],"forbid_unsafe_ffi":true},"features":{},"dependencies":{},"build-sandbox":null,"resolver":null,"verification":null},"features":[]}],"system_packages":[]}"#;

/// `vesper resolve` over the files of a case, where the first arguments are
/// the manifest and the catalog (and so on); it reads back what it writes.
macro_rules! resolve_case {
    ($args:expr, $files:expr $(,)?) => {
        with_files($args, $files, &[LOOM_LOCK])
    };
}

const RESOLVE_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["--catalog", "x", "--help", "--bogus"]),
    args(&["--bogus", "--help"]),
    args(&[]),
    args(&["--bogus"]),
    args(&["-"]),
    args(&["--catalog"]),
    args(&["-o"]),
    args(&["--features"]),
    args(&["--max-decisions"]),
    args(&["--max-decisions", "0"]),
    args(&["--max-decisions", "x"]),
    args(&["--max-decisions", "-1"]),
    args(&["--max-decisions", "+"]),
    args(&["--max-decisions", "18446744073709551616"]),
    args(&["--baseline"]),
    args(&["--lockfile"]),
    args(&["--catalog", "c", "--features", "a,,b"]),
    args(&["--catalog", "c", "--features", ""]),
    args(&["--catalog", "c", "--features", "a,"]),
    args(&["a", "b"]),
    args(&["--lockfile", "x"]),
    args(&["--locked", "-o", "x"]),
    args(&["--locked", "--max-decisions", "3"]),
    args(&["--locked", "--baseline", "x"]),
    args(&["--baseline", "a", "--baseline", "b"]),
    args(&["--lockfile", "a", "--lockfile", "b", "--locked"]),
    args(&["--catalog", "missing.json"]),
    with_files(
        &["--catalog", CATALOG_JSON],
        &[(CATALOG_JSON, MATH_CATALOG)],
        &[],
    ),
    with_files(&["missing.toml", "--catalog", CATALOG_JSON], &[(CATALOG_JSON, MATH_CATALOG)], &[]),
    with_files(
        &["dir", "--catalog", CATALOG_JSON],
        &[(CATALOG_JSON, MATH_CATALOG), ("dir/file", b"x")],
        &[],
    ),
    with_files(
        &[LOOM_TOML, "--catalog", "missing.json", "--json"],
        &[(LOOM_TOML, APP_MANIFEST)],
        &[],
    ),
    with_files(
        &[LOOM_TOML, "--catalog", "dir"],
        &[(LOOM_TOML, APP_MANIFEST), ("dir/file", b"x")],
        &[],
    ),
    // A fresh resolution.
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "-o", LOOM_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "-o", LOOM_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "extra", "-o", LOOM_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "nofeature"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "nofeature", "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--max-decisions", "+5", "--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--max-decisions", "1"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    // The manifest and the written file are named by path; the staging file
    // of a failed write carries the process id, so no such run is compared.
    with_files(
        &["app.toml", "--catalog", CATALOG_JSON, "-o", "sub/out.lock"],
        &[("app.toml", APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), ("sub/keep", b"")],
        &["sub/out.lock"],
    ),
    resolve_case!(
        &["--catalog", "a.json", "--catalog", CATALOG_JSON, "-o", "x", "-o", LOOM_LOCK],
        &[
            (LOOM_TOML, APP_MANIFEST),
            ("a.json", b"not json"),
            (CATALOG_JSON, MATH_CATALOG)
        ],
    ),
    // Every table of a manifest, native packages and features.
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, BIG_MANIFEST), (CATALOG_JSON, BIG_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "extra", "-o", LOOM_LOCK, "--json"],
        &[(LOOM_TOML, BIG_MANIFEST), (CATALOG_JSON, BIG_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "more,extra,more", "-o", LOOM_LOCK],
        &[(LOOM_TOML, BIG_MANIFEST), (CATALOG_JSON, BIG_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "extra", "--max-decisions", "1"],
        &[(LOOM_TOML, BIG_MANIFEST), (CATALOG_JSON, BIG_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "extra", "--max-decisions", "2", "--json"],
        &[(LOOM_TOML, BIG_MANIFEST), (CATALOG_JSON, BIG_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, POLICY_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, BIG_MANIFEST), (CATALOG_JSON, POLICY_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, UNSAT_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, UNSAT_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, CONFLICT_MANIFEST), (CATALOG_JSON, CONFLICT_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, CONFLICT_MANIFEST), (CATALOG_JSON, CONFLICT_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--max-decisions", "3", "--json"],
        &[(LOOM_TOML, CONFLICT_MANIFEST), (CATALOG_JSON, CONFLICT_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, SYSTEM_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, DUPLICATE_SYSTEM_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, EMPTY_SYSTEM_NAME_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, ROOT_TWICE_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, SCHEMA_TWO_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, DUPLICATE_CANDIDATE_CATALOG)],
    ),
    // The manifest and catalog serde and TOML reject.
    bad_catalog!(b""),
    bad_catalog!(b"{\"schema_version\":1,"),
    bad_catalog!(b"[]"),
    bad_catalog!(b"{\"packages\":[]}"),
    bad_catalog!(br#"{"schema_version":1,"packages":[],"extra":1}"#),
    bad_catalog!(br#"{"schema_version":"1","packages":[]}"#),
    bad_catalog!(br#"{"schema_version":1,"packages":{}}"#),
    bad_catalog!(br#"{"schema_version":1,"packages":[{"package":{"name":"bad","version":"1.0.0","edition":"2026"}}]}"#),
    bad_catalog!(br#"{"schema_version":1,"packages":[{"package":{"name":"@t/a","version":"1.0","edition":"2026"}}]}"#),
    bad_catalog!(br#"{"schema_version":1,"packages":[1]}"#),
    bad_catalog!(br#"{"schema_version":1,"packages":[]} x"#),
    bad_catalog!(br#"{"schema_version":4294967296,"packages":[]}"#),
    bad_catalog!(b"

  {\"schema_version\":1,
 \"packages\":[nul]}"),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, SYNTAX_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, UNKNOWN_FIELD_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, BAD_NAME_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, BAD_VERSION_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--json"],
        &[(LOOM_TOML, INVALID_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, b""), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON],
        &[(LOOM_TOML, NON_UTF8_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    // Locked validation.
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (LOOM_LOCK, APP_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (LOOM_LOCK, APP_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, OLD_MATH_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, FEATURE_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, FEATURE_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, LOW_CATALOG), (OLD_LOCK, WRONG_VERSION_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, NO_ROOTS_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, DANGLING_ROOT_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, OTHER_ROOT_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, UNKNOWN_FIELD_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, b"")],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked", "--lockfile", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, b"[]")],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--locked"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--features", "extra", "--locked", "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (LOOM_LOCK, FEATURE_LOCK)],
    ),
    // The upgrade guard.
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK],
        &[(LOOM_TOML, FS_MANIFEST), (CATALOG_JSON, LOW_CATALOG), (OLD_LOCK, FS_BASELINE)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "-o", LOOM_LOCK, "--json"],
        &[(LOOM_TOML, FS_MANIFEST), (CATALOG_JSON, LOW_CATALOG), (OLD_LOCK, FS_BASELINE)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK],
        &[(LOOM_TOML, FS_MANIFEST), (CATALOG_JSON, HIGH_CATALOG), (OLD_LOCK, FS_BASELINE)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "--json"],
        &[(LOOM_TOML, FS_MANIFEST), (CATALOG_JSON, HIGH_CATALOG), (OLD_LOCK, FS_BASELINE)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "-o", LOOM_LOCK],
        &[(LOOM_TOML, FS_MANIFEST), (CATALOG_JSON, FFI_CATALOG), (OLD_LOCK, FS_BASELINE)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "--json"],
        &[(LOOM_TOML, FS_MANIFEST), (CATALOG_JSON, FFI_CATALOG), (OLD_LOCK, FS_BASELINE)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, APP_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, OTHER_ROOT_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, b"")],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, NO_ROOTS_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK, "--json"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, DANGLING_ROOT_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", OLD_LOCK],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG), (OLD_LOCK, UNKNOWN_FIELD_LOCK)],
    ),
    resolve_case!(
        &["--catalog", CATALOG_JSON, "--baseline", "missing.lock"],
        &[(LOOM_TOML, APP_MANIFEST), (CATALOG_JSON, MATH_CATALOG)],
    ),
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
        name: "resolve",
        rust: env!("CARGO_BIN_EXE_vesper-resolve"),
        package: "vesper-tool-resolve",
        cases: RESOLVE_CASES,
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
