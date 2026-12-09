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

/// The argument that stands for what the last `setup` command printed
/// (trimmed): the identity a `vesper-cas` ingestion reported.
const SETUP_OUTPUT: &str = "@SETUP_OUTPUT@";

/// One way of running a tool: in a fresh directory holding `files`, after
/// the `setup` runs (each a list of arguments, run first, their output not
/// compared), with these arguments and standard input. The bytes of every file
/// in `outputs` afterwards (or that it is missing) are compared too.
struct Case {
    setup: &'static [&'static [&'static str]],
    args: &'static [&'static str],
    stdin: &'static [u8],
    files: &'static [(&'static str, &'static [u8])],
    outputs: &'static [&'static str],
}

const fn args(args: &'static [&'static str]) -> Case {
    Case {
        setup: &[],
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
        setup: &[],
        args,
        stdin: b"",
        files,
        outputs,
    }
}

/// A run of `args` over `files` after the `setup` runs.
const fn after(
    setup: &'static [&'static [&'static str]],
    args: &'static [&'static str],
    files: &'static [(&'static str, &'static [u8])],
    outputs: &'static [&'static str],
) -> Case {
    Case {
        setup,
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

const STORE: &str = "store";
const SOURCE_FILE: &str = "a.txt";
const SOURCE_BYTES: &[u8] = b"hello\n";
const TREE_FILES: &[(&str, &[u8])] = &[
    ("tree/a.txt", b"alpha\n"),
    ("tree/sub/b.bin", &[0, 1, 2, 255, 254]),
    ("tree/sub/deeper/c.txt", b"gamma"),
    ("tree/empty.txt", b""),
    ("tree/\u{e9}t\u{e9}.txt", b"accent"),
];
const COLLIDING_TREE_FILES: &[(&str, &[u8])] =
    &[("tree/Name.txt", b"one"), ("tree/name.txt", b"two")];
/// More than one 64 KiB read, so the ingestion streams.
const LARGE_BYTES: &[u8] = &[0x5c; 200_000];
const ZERO_BLOB_ID: &str =
    "b3v1:source:blob:0000000000000000000000000000000000000000000000000000000000000000";
const ZERO_TREE_ID: &str =
    "b3v1:source:tree:0000000000000000000000000000000000000000000000000000000000000000";
const PUT_SOURCE_BLOB: &[&str] = &[
    "put-blob",
    SOURCE_FILE,
    "--domain",
    "source",
    "--store",
    STORE,
];
const PUT_SOURCE_TREE: &[&str] = &["put-tree", "tree", "--domain", "source", "--store", STORE];
const MATERIALIZED_FILES: &[&str] = &[
    "dest/a.txt",
    "dest/sub/b.bin",
    "dest/sub/deeper/c.txt",
    "dest/empty.txt",
    "dest/\u{e9}t\u{e9}.txt",
];

const STORE_LAYOUT: &[u8] = b"vesper-loom-cas layout 1\n";
const HELLO_ID: &str =
    "b3v1:source:blob:5f24e5d57479f94f4891d9b41a920e0831148323a1f2d429d054fa9ada50349d";
const HELLO_OBJECT: &str = "store/objects/v1/source/blob/5f/5f24e5d57479f94f4891d9b41a920e0831148323a1f2d429d054fa9ada50349d";
/// A store whose one object holds other bytes than its name says.
const CORRUPT_STORE: &[(&str, &[u8])] = &[
    ("store/LAYOUT", STORE_LAYOUT),
    (HELLO_OBJECT, b"not hello"),
    (SOURCE_FILE, SOURCE_BYTES),
];
const EMPTY_STORE: &[(&str, &[u8])] =
    &[("store/LAYOUT", STORE_LAYOUT), (SOURCE_FILE, SOURCE_BYTES)];

const CAS_CASES: &[Case] = &[
    with_files(
        &["verify", HELLO_ID, "--store", STORE],
        CORRUPT_STORE,
        &[HELLO_OBJECT],
    ),
    with_files(&["verify", HELLO_ID, "--store", STORE], EMPTY_STORE, &[]),
    with_files(PUT_SOURCE_BLOB, CORRUPT_STORE, &[HELLO_OBJECT]),
    with_files(PUT_SOURCE_BLOB, EMPTY_STORE, &[HELLO_OBJECT]),
    with_files(
        &["verify", HELLO_ID, "--store", STORE],
        &[("store/LAYOUT", b"vesper-loom-cas layout 2\n")],
        &[],
    ),
    args(&["--help"]),
    args(&["-h"]),
    args(&["put-blob", "--help"]),
    args(&["--help", "put-blob"]),
    args(&[]),
    args(&["bogus"]),
    args(&["--store"]),
    args(&["--store", STORE]),
    args(&["--bogus"]),
    args(&["--"]),
    args(&["put-blob", "--domain"]),
    args(&["put-blob", SOURCE_FILE, "--store", STORE]),
    args(&["put-blob", SOURCE_FILE, "--domain", "source"]),
    args(&[
        "put-blob",
        SOURCE_FILE,
        "--domain",
        "bogus",
        "--store",
        STORE,
    ]),
    args(&["put-blob", "--domain", "source", "--store", STORE]),
    args(&["put-blob", "a", "b", "--domain", "source", "--store", STORE]),
    args(&[
        "put-blob",
        SOURCE_FILE,
        "--domain",
        "source",
        "--store",
        STORE,
        "--copy",
    ]),
    args(&[
        "put-blob",
        SOURCE_FILE,
        "--domain",
        "source",
        "--store",
        STORE,
        "--store",
        "other",
    ]),
    with_files(PUT_SOURCE_BLOB, &[(SOURCE_FILE, SOURCE_BYTES)], &[]),
    with_files(
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "source",
            "--store",
            STORE,
            "--json",
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    with_files(
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "interface",
            "--store",
            STORE,
            "--json",
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    with_files(
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "artifact",
            "--store",
            STORE,
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    with_files(
        &[
            "put-blob",
            "--store",
            STORE,
            SOURCE_FILE,
            "--domain",
            "source",
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    with_files(
        &["put-blob", SOURCE_FILE, "--domain=source", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    with_files(
        &[
            "put-blob", "--", "-dash", "--domain", "source", "--store", STORE,
        ],
        &[("-dash", SOURCE_BYTES)],
        &[],
    ),
    with_files(
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "source",
            "--store",
            STORE,
            "--json",
        ],
        &[(SOURCE_FILE, b"")],
        &[],
    ),
    with_files(
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "source",
            "--store",
            STORE,
            "--json",
        ],
        &[(SOURCE_FILE, LARGE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "source",
            "--store",
            STORE,
            "--json",
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "artifact",
            "--store",
            STORE,
            "--json",
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    with_files(PUT_SOURCE_BLOB, &[], &[]),
    with_files(PUT_SOURCE_BLOB, &[("a.txt/inner", b"x")], &[]),
    with_files(
        &["put-blob", "store", "--domain", "source", "--store", STORE],
        &[("store/LAYOUT", b"not a store")],
        &[],
    ),
    with_files(
        &[
            "put-blob",
            SOURCE_FILE,
            "--domain",
            "source",
            "--store",
            "plain",
        ],
        &[
            (SOURCE_FILE, SOURCE_BYTES),
            ("plain", b"a file, not a directory"),
        ],
        &[],
    ),
    with_files(PUT_SOURCE_TREE, TREE_FILES, &[]),
    with_files(
        &[
            "put-tree",
            "tree",
            "--domain",
            "interface",
            "--store",
            STORE,
            "--json",
        ],
        TREE_FILES,
        &[],
    ),
    with_files(
        &[
            "put-tree", "./tree/", "--domain", "source", "--store", STORE, "--json",
        ],
        TREE_FILES,
        &[],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &[
            "put-tree", "tree", "--domain", "source", "--store", STORE, "--json",
        ],
        TREE_FILES,
        &[],
    ),
    with_files(
        &[
            "put-tree",
            "tree",
            "--domain",
            "source",
            "--store",
            "tree/store",
        ],
        TREE_FILES,
        &[],
    ),
    with_files(
        &["put-tree", ".", "--domain", "source", "--store", STORE],
        TREE_FILES,
        &[],
    ),
    with_files(
        &[
            "put-tree",
            "tree",
            "--domain",
            "source",
            "--store",
            "tree/../store",
        ],
        TREE_FILES,
        &[],
    ),
    with_files(PUT_SOURCE_TREE, COLLIDING_TREE_FILES, &[]),
    with_files(PUT_SOURCE_TREE, &[("tree/placeholder", b"")], &[]),
    with_files(
        &[
            "put-tree", "missing", "--domain", "source", "--store", STORE,
        ],
        &[],
        &[],
    ),
    with_files(
        &[
            "put-tree",
            SOURCE_FILE,
            "--domain",
            "source",
            "--store",
            STORE,
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", SETUP_OUTPUT, "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", SETUP_OUTPUT, "--store", STORE, "--json"],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["verify", SETUP_OUTPUT, "--store", STORE, "--json"],
        TREE_FILES,
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", ZERO_BLOB_ID, "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", ZERO_TREE_ID, "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", "not-an-id", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", "b3v1:source:blob:abcd", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", "b3v2:source:blob:00", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", "b3v1:other:blob:00", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &[
            "verify",
            SETUP_OUTPUT,
            "--store",
            STORE,
            "--domain",
            "source",
        ],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", SETUP_OUTPUT, "--store", "missing"],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", SETUP_OUTPUT],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", SETUP_OUTPUT, "extra", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["verify", SETUP_OUTPUT, "--store", STORE, "--copy"],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &[],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", SETUP_OUTPUT, "dest", "--store", STORE],
        TREE_FILES,
        MATERIALIZED_FILES,
    ),
    after(
        &[PUT_SOURCE_TREE],
        &[
            "materialize",
            SETUP_OUTPUT,
            "dest",
            "--store",
            STORE,
            "--json",
        ],
        TREE_FILES,
        MATERIALIZED_FILES,
    ),
    after(
        &[PUT_SOURCE_TREE],
        &[
            "materialize",
            SETUP_OUTPUT,
            "dest",
            "--store",
            STORE,
            "--copy",
            "--json",
        ],
        TREE_FILES,
        MATERIALIZED_FILES,
    ),
    after(
        &[PUT_SOURCE_TREE],
        &[
            "materialize",
            SETUP_OUTPUT,
            "deep/er/dest",
            "--store",
            STORE,
        ],
        TREE_FILES,
        &["deep/er/dest/a.txt"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", SETUP_OUTPUT, "dest", "--store", STORE],
        &[("tree/a.txt", b"alpha\n"), ("dest/old", b"kept")],
        &["dest/old", "dest/a.txt"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", SETUP_OUTPUT, "tree", "--store", STORE],
        &[("tree/a.txt", b"alpha\n")],
        &["tree/a.txt"],
    ),
    after(
        &[PUT_SOURCE_BLOB],
        &["materialize", SETUP_OUTPUT, "dest", "--store", STORE],
        &[(SOURCE_FILE, SOURCE_BYTES)],
        &["dest"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", ZERO_TREE_ID, "dest", "--store", STORE],
        &[("tree/a.txt", b"alpha\n")],
        &["dest"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", SETUP_OUTPUT, "--store", STORE],
        &[("tree/a.txt", b"alpha\n")],
        &[],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &[
            "materialize",
            SETUP_OUTPUT,
            "dest",
            "extra",
            "--store",
            STORE,
        ],
        &[("tree/a.txt", b"alpha\n")],
        &["dest"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", SETUP_OUTPUT, "dest", "--store", "missing"],
        &[("tree/a.txt", b"alpha\n")],
        &["dest"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &[
            "materialize",
            SETUP_OUTPUT,
            "dest",
            "--store",
            STORE,
            "--domain",
            "source",
        ],
        &[("tree/a.txt", b"alpha\n")],
        &["dest"],
    ),
    after(
        &[PUT_SOURCE_TREE],
        &["materialize", "garbage", "dest", "--store", STORE],
        &[("tree/a.txt", b"alpha\n")],
        &["dest"],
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
        name: "cas",
        rust: env!("CARGO_BIN_EXE_vesper-cas"),
        package: "vesper-tool-cas",
        cases: CAS_CASES,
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

/// The prefix of the staging names `vesper-cas` gives its temporary
/// directories: process, sequence and clock in hexadecimal after it.
const STAGING_PREFIX: &[u8] = b".vesper-staging-";
const STAGING_UNIQUE: &[u8] = b"<unique>";

/// `bytes` with what follows each [`STAGING_PREFIX`] (the name differs every
/// run) replaced by [`STAGING_UNIQUE`].
fn without_staging_names(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    let mut rest = bytes;
    while let Some(at) = rest
        .windows(STAGING_PREFIX.len())
        .position(|window| window == STAGING_PREFIX)
    {
        let end = at + STAGING_PREFIX.len();
        out.extend_from_slice(&rest[..end]);
        out.extend_from_slice(STAGING_UNIQUE);
        let unique = rest[end..]
            .iter()
            .take_while(|b| b.is_ascii_hexdigit() || **b == b'-')
            .count();
        rest = &rest[end + unique..];
    }
    out.extend_from_slice(rest);
    out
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
    let mut setup_output = String::new();
    for setup in case.setup {
        let done = Command::new(exe)
            .args(*setup)
            .current_dir(dir)
            .output()
            .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
        setup_output = String::from_utf8_lossy(&done.stdout).trim().to_string();
    }
    let args: Vec<String> = case
        .args
        .iter()
        .map(|arg| arg.replace(SETUP_OUTPUT, &setup_output))
        .collect();
    let mut child = Command::new(exe)
        .args(&args)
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
        stderr: without_staging_names(&output.stderr),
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
            // Both run in the same directory, one after the other: some
            // messages name it.
            let rust = run(Path::new(tool.rust), case, &dir.join("run"));
            let vesper = run(&exe, case, &dir.join("run"));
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
