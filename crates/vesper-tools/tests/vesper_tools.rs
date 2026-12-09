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
    /// Cases built at run time, from tables of file contents.
    generated: fn() -> Vec<Case>,
}

/// No generated cases.
fn no_generated() -> Vec<Case> {
    Vec::new()
}

/// The audit cases that vary only in one input: each catalog, policy or
/// snapshot of the error tables, with the example for the other two.
fn audit_generated() -> Vec<Case> {
    fn leak(
        bytes: &'static [u8],
        at: usize,
        name: &'static str,
    ) -> &'static [(&'static str, &'static [u8])] {
        let mut files: [(&'static str, &'static [u8]); 3] = [
            (AUDIT_SNAPSHOT, AUDIT_SOLUTION_JSON),
            (AUDIT_CATALOG, AUDIT_CATALOG_JSON),
            (AUDIT_POLICY, AUDIT_POLICY_JSON),
        ];
        files[at] = (name, bytes);
        Box::leak(Box::new(files))
    }
    let mut cases = vec![];
    for (at, name, table) in [
        (0, AUDIT_SNAPSHOT, AUDIT_SNAPSHOT_ERRORS),
        (1, AUDIT_CATALOG, AUDIT_CATALOG_ERRORS),
        (2, AUDIT_POLICY, AUDIT_POLICY_ERRORS),
    ] {
        for bytes in table {
            cases.push(with_files(AUDIT_ARGS, leak(bytes, at, name), &[]));
        }
    }
    cases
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

const AUDIT_SNAPSHOT: &str = "snapshot.lock";
const AUDIT_CATALOG: &str = "catalog.json";
const AUDIT_POLICY: &str = "policy.json";
const AUDIT_SOLUTION_JSON: &[u8] = br#"{
  "schema_version": 1,
  "roots": [{"name": "@org/app", "version": "^1", "features": ["native"]}],
  "packages": [
    {
      "manifest": {
        "package": {"name": "@org/app", "version": "1.0.0", "edition": "2026", "license": "MIT"},
        "features": {"native": {"sys_deps": ["libdemo ^1"]}},
        "dependencies": {},
        "build-sandbox": null,
        "resolver": null,
        "verification": null
      },
      "features": []
    }
  ],
  "system_packages": [{"name": "libdemo", "version": "1.0.0"}]
}"#;
const AUDIT_CATALOG_JSON: &[u8] = br#"{
  "schema_version": 1,
  "catalog_id": "example-local-catalog",
  "advisories": [
    {
      "id": "LOCAL-2026-001",
      "package": {"ecosystem": "native", "name": "libdemo"},
      "affected": [{"introduced": "1.0.0", "fixed": "1.1.0", "include_prerelease": true}],
      "severity": "high",
      "summary": "Illustrative local advisory, not a real CVE claim"
    }
  ],
  "native_licenses": [{"name": "libdemo", "version": "1.0.0", "expression": "MIT"}]
}"#;
const AUDIT_POLICY_JSON: &[u8] = br#"{
  "schema_version": 1,
  "minimum_severity": "high",
  "allowed_licenses": ["MIT", "Apache-2.0", "GPL-2.0-only WITH Classpath-exception-2.0"]
}"#;
const AUDIT_CLEAN_CATALOG_JSON: &[u8] = br#"{"schema_version":1,"catalog_id":"empty","advisories":[],"native_licenses":[{"name":"libdemo","version":"1.0.0","expression":"MIT"}]}"#;
const AUDIT_DENY_POLICY_JSON: &[u8] =
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":["Apache-2.0"]}"#;
const AUDIT_UNKNOWN_LICENSE_CATALOG_JSON: &[u8] = br#"{"schema_version":1,"catalog_id":"c","advisories":[],"native_licenses":[{"name":"libdemo","version":"1.0.0","expression":"Not-A-License"}]}"#;
const AUDIT_NO_LICENSE_CATALOG_JSON: &[u8] =
    br#"{"schema_version":1,"catalog_id":"c","advisories":[],"native_licenses":[]}"#;
const AUDIT_PRERELEASE_CATALOG_JSON: &[u8] = br#"{"schema_version":1,"catalog_id":"pre","advisories":[{"id":"A-1","package":{"ecosystem":"vesper","name":"@org/app"},"affected":[{"introduced":"1.0.0-alpha.1+build.5","fixed":null,"include_prerelease":false},{"introduced":"0.1.0","fixed":"1.0.0","include_prerelease":true}],"severity":"critical","summary":"tab\there \"quoted\" \u00e9 \u0001"}],"native_licenses":[{"name":"libdemo","version":"1.0.0","expression":"MIT"}]}"#;
/// A scalar of 2049 bytes (one over the string budget) as a catalog id.
const AUDIT_LONG_ID_CATALOG_JSON: &[u8] = &audit_long_string::<2132>();
const AUDIT_LONG_ID_LEN: usize = 2049;

/// `{"schema_version":1,"catalog_id":"<2049 x>","advisories":[],"native_licenses":[]}`.
const fn audit_long_string<const N: usize>() -> [u8; N] {
    const HEAD: &[u8] = br#"{"schema_version":1,"catalog_id":""#;
    const TAIL: &[u8] = br#"","advisories":[],"native_licenses":[]}"#;
    let mut bytes = [b'x'; N];
    let mut at = 0;
    while at < HEAD.len() {
        bytes[at] = HEAD[at];
        at += 1;
    }
    let mut t = 0;
    while t < TAIL.len() {
        bytes[HEAD.len() + AUDIT_LONG_ID_LEN + t] = TAIL[t];
        t += 1;
    }
    bytes
}

/// A run of `args` over the snapshot, catalog and policy given.
macro_rules! audit_case {
    ($args:expr, $snapshot:expr, $catalog:expr, $policy:expr $(,)?) => {
        with_files(
            $args,
            &[
                (AUDIT_SNAPSHOT, $snapshot),
                (AUDIT_CATALOG, $catalog),
                (AUDIT_POLICY, $policy),
            ],
            &[],
        )
    };
}

/// Catalogs whose reading or validation fails, each audited with the
/// example snapshot and policy.
const AUDIT_CATALOG_ERRORS: &[&[u8]] = &[
    br#"{"schema_version":1,"catalog_id":"c","advisories":[],"native_licenses":[],"x":1}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[]}"#,
    br#"{"schema_version":"1","catalog_id":"c","advisories":[],"native_licenses":[]}"#,
    br#"{"schema_version":-1,"catalog_id":"c","advisories":[],"native_licenses":[]}"#,
    br#"{"schema_version":4294967296,"catalog_id":"c","advisories":[],"native_licenses":[]}"#,
    br#"{"schema_version":1.5,"catalog_id":"c","advisories":[],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":1,"advisories":[],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":{},"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[1],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"x","name":"n"},"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"name":"n"},"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"vesper","name":"bad"},"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"vesper"},"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n","extra":1},"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[],"severity":"bogus","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[],"severity":3,"summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[],"severity":{"high":1},"summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[],"severity":{},"summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[],"severity":["high"],"summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[{"introduced":"1.0","fixed":null,"include_prerelease":false}],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[{"introduced":"1.0.0","include_prerelease":false}],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[{"introduced":1,"fixed":null,"include_prerelease":false}],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[{"introduced":"1.0.0","fixed":null,"include_prerelease":0}],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[{"introduced":"01.0.0","fixed":null,"include_prerelease":false}],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":"native","name":"n"},"affected":[{"introduced":"","fixed":null,"include_prerelease":false}],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[],"native_licenses":[{"name":"n","version":"1.0.0"}]}"#,
    br#"[1,"c",[],[]]"#,
    br#"[1,"c",[],[],5]"#,
    br#"["c"]"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":["native","n"],"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":[],"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":["native"],"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":["native","n","m"],"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":"native","affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[{"id":"a","package":{"ecosystem":1,"name":"n"},"affected":[],"severity":"low","summary":"s"}],"native_licenses":[]}"#,
    br#"{"x":1,"catalog_id":2}"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[],"native_licenses":[]} x"#,
    br#"{"schema_version":1,"catalog_id":"c","advisories":[],"native_licenses":[],}"#,
    br#"{"schema_version":1,"schema_version":2}"#,
    br#"{"a":{"b":1,"b":2}}"#,
    br#"null"#,
    br#""x""#,
    br#"12"#,
    br#"-"#,
    br#"tru"#,
    br#"[1,,2]"#,
    br#"{"a" 1}"#,
    br#"{1:2}"#,
    br#""#,
    br#"   
"#,
    b"\xef\xbb\xbf{}",
    br#"{"#,
    br#"{"a""#,
    br#"{"a":"#,
    br#"[1"#,
    br#"[1,"#,
    br#"{"schema_version":1,"catalog_id":"\q"}"#,
    br#"{"schema_version":1,"catalog_id":"\ud800"}"#,
    br#"{"schema_version":1,"catalog_id":"\u12"}"#,
    b"{\x22schema_version\x22:1,\x22catalog_id\x22:\x22a\x09b\x22}",
    br#"{"schema_version":01}"#,
    br#"{"schema_version":1e999}"#,
    br#"{"schema_version":-0}"#,
    br#"{"schema_version":1.0}"#,
    br#"{"schema_version":18446744073709551616}"#,
    br#"{"schema_version":nulx}"#,
    br#"{
  "schema_version": 1,
  "catalog_id": [
 1,
 2 x]}"#,
    br#"{
  "a": 1,
  "a" :
 2}"#,
];

/// Policies whose reading or validation fails (or that change the result).
const AUDIT_POLICY_ERRORS: &[&[u8]] = &[
    br#"{"schema_version":1,"minimum_severity":"low"}"#,
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":[]}"#,
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":["MIT","MIT"]}"#,
    br#"{"schema_version":2,"minimum_severity":"low","allowed_licenses":["MIT"]}"#,
    br#"{"schema_version":1,"minimum_severity":"High","allowed_licenses":["MIT"]}"#,
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":["Weird-1.0"]}"#,
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":["MIT OR Apache-2.0"]}"#,
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":[1]}"#,
    br#"{"schema_version":1,"minimum_severity":"low","allowed_licenses":["MIT"],"x":1}"#,
    br#"[1,"low",["MIT"]]"#,
    br#"[1,"low"]"#,
    br#"{"schema_version":1,"minimum_severity":{"high":null},"allowed_licenses":["MIT"]}"#,
];

/// Snapshots whose reading or validation fails.
const AUDIT_SNAPSHOT_ERRORS: &[&[u8]] = &[
    br#""#,
    br#"{}"#,
    br#"{"schema_version":1,"roots":[],"packages":[],"system_packages":[],"zz":1}"#,
    br#"{"schema_version":1}"#,
    br#"{"schema_version":"a"}"#,
    br#"{"schema_version":1,"schema_version":1}"#,
    br#"{"schema_version":1,"roots":[],"packages":[],"system_packages":[]}"#,
    br#"{"schema_version":1,"roots":[{"name":"x","version":"^1","features":[]}],"packages":[],"system_packages":[]}"#,
    br#"{"schema_version":1,"roots":[{"name":"@a/b","version":"^x","features":[]}],"packages":[],"system_packages":[]}"#,
    br#"{"system_packages":[],"packages":[],"roots":[{"name":"@a/b","version":"^1","features":[]}],"schema_version":1}"#,
    br#"[1,[],[],[]]"#,
    br#"[1,[],[]]"#,
];

const AUDIT_ARGS: &[&str] = &[
    AUDIT_SNAPSHOT,
    "--catalog",
    AUDIT_CATALOG,
    "--policy",
    AUDIT_POLICY,
];

const AUDIT_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["--bogus", "--help"]),
    args(&["--help", "--bogus"]),
    args(&["--catalog"]),
    args(&["--policy"]),
    args(&["--catalog", "a", "--catalog", "b"]),
    args(&["--policy", "a", "--policy", "b"]),
    args(&["--bogus"]),
    args(&["-"]),
    args(&["a", "b"]),
    args(&[]),
    args(&["--json"]),
    args(&["--catalog", "c.json"]),
    args(&["--policy", "p.json"]),
    args(&["s.lock", "--catalog", "c.json", "--policy", "p.json"]),
    args(&["--catalog", "c.json", "--policy", "p.json"]),
    args(&["--catalog", "q\"c", "--policy", "p.json", "--json"]),
    with_files(
        &["--catalog", "dir", "--policy", "dir"],
        &[("dir/f", b"1")],
        &[],
    ),
    // The shipped example: a finding for the native library, and its
    // variants.
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_CATALOG_JSON,
        AUDIT_POLICY_JSON
    ),
    audit_case!(
        &[
            AUDIT_SNAPSHOT,
            "--json",
            "--catalog",
            AUDIT_CATALOG,
            "--policy",
            AUDIT_POLICY
        ],
        AUDIT_SOLUTION_JSON,
        AUDIT_CATALOG_JSON,
        AUDIT_POLICY_JSON,
    ),
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_CLEAN_CATALOG_JSON,
        AUDIT_POLICY_JSON
    ),
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_CLEAN_CATALOG_JSON,
        AUDIT_DENY_POLICY_JSON
    ),
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_UNKNOWN_LICENSE_CATALOG_JSON,
        AUDIT_POLICY_JSON,
    ),
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_NO_LICENSE_CATALOG_JSON,
        AUDIT_POLICY_JSON
    ),
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_PRERELEASE_CATALOG_JSON,
        AUDIT_POLICY_JSON
    ),
    audit_case!(
        AUDIT_ARGS,
        AUDIT_SOLUTION_JSON,
        AUDIT_LONG_ID_CATALOG_JSON,
        AUDIT_POLICY_JSON
    ),
];

const TOOLS: &[Tool] = &[
    Tool {
        name: "audit",
        rust: env!("CARGO_BIN_EXE_vesper-audit"),
        package: "vesper-tool-audit",
        cases: AUDIT_CASES,
        generated: audit_generated,
    },
    Tool {
        name: "traceparent",
        rust: env!("CARGO_BIN_EXE_vesper-traceparent"),
        package: "vesper-tool-traceparent",
        cases: TRACEPARENT_CASES,
        generated: no_generated,
    },
    Tool {
        name: "tee",
        rust: env!("CARGO_BIN_EXE_vesper-tee"),
        package: "vesper-tool-tee",
        cases: TEE_CASES,
        generated: no_generated,
    },
    Tool {
        name: "json",
        rust: env!("CARGO_BIN_EXE_vesper-json"),
        package: "vesper-tool-json",
        cases: JSON_CASES,
        generated: no_generated,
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
        let generated = (tool.generated)();
        for case in tool.cases.iter().chain(&generated) {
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
