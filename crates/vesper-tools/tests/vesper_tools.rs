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

const GRAMMAR_INPUT: &str = "input.bin";
const GRAMMAR_SCHEMA: &str = "schema.json";
/// The Arrow IPC reference streams of the grammar crate's tests.
const ARROW_MODERN: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/modern-v5.arrow");
const ARROW_LEGACY: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/legacy-v4.arrow");
const ARROW_SCHEMA_ONLY: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/schema-only.arrow");
const ARROW_EMPTY_SCHEMA: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/empty-schema.arrow");
const ARROW_SUM_OVERFLOW: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/sum-overflow.arrow");
const ARROW_COMPRESSED: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/compressed.arrow");
const ARROW_DICTIONARY: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/dictionary.arrow");
const ARROW_INT32: &[u8] = include_bytes!("../../vesper-grammar/tests/fixtures/ipc/int32.arrow");
const ARROW_UNSIGNED: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/unsigned.arrow");
const ARROW_NESTED: &[u8] = include_bytes!("../../vesper-grammar/tests/fixtures/ipc/nested.arrow");
const ARROW_CUSTOM_METADATA: &[u8] =
    include_bytes!("../../vesper-grammar/tests/fixtures/ipc/custom-metadata.arrow");

/// Two fields: a `u64` and a `string`.
const PB_SCHEMA: &[u8] = br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":[{"number":1,"kind":"u64"},{"number":2,"kind":"string"}]}]}"#;
/// One field of every scalar kind, then a string and bytes.
const PB_SCALARS: &[u8] = br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":[{"number":1,"kind":"u32"},{"number":2,"kind":"u64"},{"number":3,"kind":"int32"},{"number":4,"kind":"int64"},{"number":5,"kind":"sint32"},{"number":6,"kind":"sint64"},{"number":7,"kind":"bool"},{"number":8,"kind":"fixed32"},{"number":9,"kind":"fixed64"},{"number":10,"kind":"sfixed32"},{"number":11,"kind":"sfixed64"},{"number":12,"kind":"string"},{"number":13,"kind":"bytes"}]}]}"#;
/// A message field naming message 1, and a repeated packed `u32`.
const PB_NESTED: &[u8] = br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":[{"number":1,"kind":"message","message":1},{"number":2,"kind":"u32","repeated":true}]},{"fields":[{"number":1,"kind":"string"}]}]}"#;
/// A repeated string.
const PB_REPEATED: &[u8] = br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":[{"number":1,"kind":"string","repeated":true}]}]}"#;
/// Twenty `u32` fields, more than a preview shows.
const PB_MANY: &[u8] = br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":[{"number":1,"kind":"u32"},{"number":2,"kind":"u32"},{"number":3,"kind":"u32"},{"number":4,"kind":"u32"},{"number":5,"kind":"u32"},{"number":6,"kind":"u32"},{"number":7,"kind":"u32"},{"number":8,"kind":"u32"},{"number":9,"kind":"u32"},{"number":10,"kind":"u32"},{"number":11,"kind":"u32"},{"number":12,"kind":"u32"},{"number":13,"kind":"u32"},{"number":14,"kind":"u32"},{"number":15,"kind":"u32"},{"number":16,"kind":"u32"},{"number":17,"kind":"u32"},{"number":18,"kind":"u32"},{"number":19,"kind":"u32"},{"number":20,"kind":"u32"}]}]}"#;
/// Every scalar of `PB_SCALARS` once.
const PB_SCALARS_INPUT: &[u8] = b"\x08\x2a\x10\x96\x01\x18\xff\xff\xff\xff\xff\xff\xff\xff\xff\x01\x20\xfe\xff\xff\xff\xff\xff\xff\xff\xff\x01\x28\x03\x30\x05\x38\x01\x45\x01\x00\x00\x00\x49\x02\x00\x00\x00\x00\x00\x00\x00\x55\xff\xff\xff\xff\x59\xfe\xff\xff\xff\xff\xff\xff\xff\x62\x02hi\x6a\x03\x01\x02\x03";
/// A nested message with a string, and a packed run of `u32`.
const PB_NESTED_INPUT: &[u8] = b"\x0a\x03abc\x12\x03\x01\x02\x03";
/// Twenty `u32` values.
const PB_MANY_INPUT: &[u8] = b"\x08\x01\x10\x02\x18\x03\x20\x04\x28\x05\x30\x06\x38\x07\x40\x08\x48\x09\x50\x0a\x58\x0b\x60\x0c\x68\x0d\x70\x0e\x78\x0f\x80\x01\x10\x88\x01\x11\x90\x01\x12\x98\x01\x13\xa0\x01\x14";
/// Twenty repeated strings.
const PB_REPEATED_INPUT: &[u8] = b"\x0a\x01a\x0a\x01b\x0a\x01c\x0a\x01d\x0a\x01e\x0a\x01f\x0a\x01g\x0a\x01h\x0a\x01i\x0a\x01j\x0a\x01k\x0a\x01l\x0a\x01m\x0a\x01n\x0a\x01o\x0a\x01p\x0a\x01q\x0a\x01r\x0a\x01s\x0a\x01t";

/// `prefix`, `unit` `count` times, then `suffix`: the bytes of a generated
/// fixture, `N` of them (see [`joined_len`]).
const fn joined<const N: usize>(
    prefix: &[u8],
    unit: &[u8],
    count: usize,
    suffix: &[u8],
) -> [u8; N] {
    let mut bytes = [0; N];
    let mut at = 0;
    let mut i = 0;
    while i < prefix.len() {
        bytes[at] = prefix[i];
        at += 1;
        i += 1;
    }
    let mut repeat = 0;
    while repeat < count {
        let mut i = 0;
        while i < unit.len() {
            bytes[at] = unit[i];
            at += 1;
            i += 1;
        }
        repeat += 1;
    }
    let mut i = 0;
    while i < suffix.len() {
        bytes[at] = suffix[i];
        at += 1;
        i += 1;
    }
    bytes
}

/// The length of [`joined`]'s result.
const fn joined_len(prefix: &[u8], unit: &[u8], count: usize, suffix: &[u8]) -> usize {
    prefix.len() + unit.len() * count + suffix.len()
}

/// `depth` nested empty SEQUENCEs: `N` is twice the depth.
const fn der_nested<const N: usize>() -> [u8; N] {
    let mut bytes = [0; N];
    let mut level = 0;
    while level < N / 2 {
        bytes[2 * level] = 0x30;
        bytes[2 * level + 1] = (2 * (N / 2 - 1 - level)) as u8;
        level += 1;
    }
    bytes
}

/// The Protobuf profile header of a schema file.
const PB_HEADER: &[u8] =
    br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":["#;
/// Field 2 holding 240 bytes of `a`.
const PB_LONG_STRING: &[u8] = &joined::<243>(b"\x12\xf0\x01", b"a", 240, b"");
/// A SEQUENCE of twenty NULLs, more children than a preview shows.
const DER_WIDE: &[u8] = &joined::<42>(b"\x30\x28", b"\x05\x00", 20, b"");
/// An OCTET STRING of 40 bytes.
const DER_LONG: &[u8] = &joined::<42>(b"\x04\x28", b"a", 40, b"");
/// Eight and thirty-three nested SEQUENCEs.
const DER_DEEP: &[u8] = &der_nested::<16>();
const DER_TOO_DEEP: &[u8] = &der_nested::<66>();
/// A schema whose only field names its own message.
const PB_CYCLE: &[u8] = br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":[{"number":1,"kind":"message","message":0}]}]}"#;
/// One message of 129 fields, and 129 messages.
const PB_WIDE_UNIT: &[u8] = br#"{"number":1,"kind":"u32"},"#;
const PB_WIDE_LAST: &[u8] = br#"{"number":1,"kind":"u32"}]}]}"#;
const PB_WIDE_PREFIX: &[u8] =
    br#"{"profile":"vesper.protobuf.explicit-presence/1","root":0,"messages":[{"fields":["#;
const PB_WIDE_TEXT: &[u8] = &joined::<
    { joined_len(PB_WIDE_PREFIX, PB_WIDE_UNIT, 128, PB_WIDE_LAST) },
>(PB_WIDE_PREFIX, PB_WIDE_UNIT, 128, PB_WIDE_LAST);
const PB_MESSAGES_UNIT: &[u8] = br#"{"fields":[]},"#;
const PB_MESSAGES_LAST: &[u8] = br#"{"fields":[]}]}"#;
const PB_MESSAGES_TEXT: &[u8] = &joined::<
    { joined_len(PB_HEADER, PB_MESSAGES_UNIT, 128, PB_MESSAGES_LAST) },
>(PB_HEADER, PB_MESSAGES_UNIT, 128, PB_MESSAGES_LAST);
/// An Arrow stream with a byte after its end, and one cut short.
const ARROW_TRAILING: &[u8] = &joined::<{ ARROW_MODERN.len() + 1 }>(ARROW_MODERN, b"", 0, b"x");
const ARROW_TRUNCATED: &[u8] = ARROW_MODERN.split_at(ARROW_MODERN.len() - 5).0;

/// A run of the protobuf check over `schema` and `input`.
macro_rules! pb_case {
    ($schema:expr, $input:expr $(,)?) => {
        with_files(
            &[
                "check",
                "protobuf",
                GRAMMAR_INPUT,
                "--schema",
                GRAMMAR_SCHEMA,
                "--json",
            ],
            &[(GRAMMAR_INPUT, $input), (GRAMMAR_SCHEMA, $schema)],
            &[],
        )
    };
}

/// A run of the DER check over `input` with these extra arguments.
macro_rules! der_case {
    ($args:expr, $input:expr $(,)?) => {
        with_files($args, &[(GRAMMAR_INPUT, $input)], &[])
    };
}

const GRAMMAR_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["check", "--help"]),
    args(&["--json", "-h"]),
    args(&[]),
    args(&["--json"]),
    args(&["bogus"]),
    args(&["check"]),
    args(&["check", "bogus"]),
    args(&["check", "--json"]),
    args(&["check", "der"]),
    args(&["check", "der", "--json"]),
    args(&["check", "der", GRAMMAR_INPUT, "extra"]),
    args(&["check", "der", GRAMMAR_INPUT, "--bogus"]),
    args(&["check", "der", GRAMMAR_INPUT, "--set-of", "--set-of"]),
    args(&["check", "der", GRAMMAR_INPUT, "--schema"]),
    args(&["check", "der", GRAMMAR_INPUT, "--schema", "a", "--schema", "b"]),
    args(&["check", "der", GRAMMAR_INPUT, "--schema", "a"]),
    args(&["check", "der", GRAMMAR_INPUT, "--simd-alignment"]),
    args(&["check", "arrow-ipc", GRAMMAR_INPUT, "--set-of"]),
    args(&["check", "protobuf", GRAMMAR_INPUT]),
    args(&["check", "protobuf", GRAMMAR_INPUT, "--json"]),
    args(&["check", "protobuf", GRAMMAR_INPUT, "--schema", "missing.json", "--json"]),
    args(&["check", "der", "missing.der"]),
    args(&["check", "der", "missing.der", "--json"]),
    args(&["check", "der", "dir", "--json"]),
    with_files(&["check", "der", "dir"], &[("dir/file", b"x")], &[]),
    der_case!(&["check", "der", GRAMMAR_INPUT], b"\x30\x06\x02\x01\x2a\x01\x01\xff"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x30\x06\x02\x01\x2a\x01\x01\xff"),
    der_case!(&["check", "--json", "der", GRAMMAR_INPUT], b"\x30\x00"),
    der_case!(&["check", "der", "--json", GRAMMAR_INPUT], b"\x30\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x0c\x03h\xc3\xa9"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x0c\x02\xc0\x80"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x16\x03abc"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x16\x02\xc3\xa9"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x13\x03A+1"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x13\x01@"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x01\x01\xff"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x01\x01\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x01\x01\x01"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x05\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x06\x03\x2a\x03\x04"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x03\x03\x04\xf0\xf0"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x04\x03abc"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x01\x80"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x08\x7f\xff\xff\xff\xff\xff\xff\xff"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x09\x00\xff\xff\xff\xff\xff\xff\xff\xff"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x08\x80\x00\x00\x00\x00\x00\x00\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x30\x80\x00\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\xa0\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x1f\x81\x00\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x31\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x30\x03\x02\x01"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b""),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x31\x06\x02\x01\x01\x02\x01\x02"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--set-of", "--json"], b"\x31\x06\x02\x01\x01\x02\x01\x02"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--set-of"], b"\x31\x06\x02\x01\x01\x02\x01\x02"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--set-of", "--json"], b"\x31\x06\x02\x01\x02\x02\x01\x01"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--set-of", "--json"], b"\x30\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x02\x00\x2a"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x81\x01\x2a"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x01\x01\x01\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], b"\x02\x01\x2a\x00"),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], DER_WIDE),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], DER_LONG),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], DER_DEEP),
    der_case!(&["check", "der", GRAMMAR_INPUT, "--json"], DER_TOO_DEEP),
    pb_case!(PB_SCHEMA, b"\x08\x2a"),
    pb_case!(PB_SCHEMA, b""),
    pb_case!(PB_SCHEMA, b"\x08\x00"),
    pb_case!(PB_SCHEMA, b"\x08\x2a\x12\x03abc"),
    pb_case!(PB_SCHEMA, b"\x08\xaa\x00"),
    pb_case!(PB_SCHEMA, b"\x08\x01\x08\x02"),
    pb_case!(PB_SCHEMA, b"\x18\x01"),
    pb_case!(PB_SCHEMA, b"\x08\x80"),
    pb_case!(PB_SCHEMA, b"\x12\x02\xc0\x80"),
    pb_case!(PB_SCHEMA, b"\x12\x05abc"),
    pb_case!(PB_SCHEMA, b"\x10\x01"),
    pb_case!(PB_SCHEMA, b"\x12\x03\xc3\xa9\xe2"),
    pb_case!(PB_SCHEMA, b"\x12\x01a\x08\x01"),
    pb_case!(PB_SCHEMA, b"\x00\x01"),
    pb_case!(PB_SCHEMA, b"\x08\x96\x01"),
    pb_case!(PB_SCHEMA, b"\x08\x80\x80\x80\x80\x80\x80\x80\x80\x80\x80\x01"),
    pb_case!(PB_SCALARS, PB_SCALARS_INPUT),
    pb_case!(PB_NESTED, PB_NESTED_INPUT),
    pb_case!(PB_NESTED, b"\x12\x00"),
    pb_case!(PB_NESTED, b"\x0a\x00"),
    pb_case!(PB_NESTED, b"\x0a\x05abc"),
    pb_case!(PB_NESTED, b"\x12\x03\x01\x02\x03\x12\x01\x04"),
    pb_case!(PB_NESTED, b"\x10\x01\x10\x02"),
    pb_case!(PB_REPEATED, PB_REPEATED_INPUT),
    pb_case!(PB_REPEATED, b"\x0a\x01a\x12\x01b"),
    pb_case!(PB_REPEATED, b"\x0a\x01b\x0a\x01a"),
    pb_case!(PB_MANY, PB_MANY_INPUT),
    pb_case!(PB_SCHEMA, PB_LONG_STRING),
    with_files(
        &["check", "protobuf", GRAMMAR_INPUT, "--schema", GRAMMAR_SCHEMA],
        &[(GRAMMAR_INPUT, b"\x08\x2a"), (GRAMMAR_SCHEMA, PB_SCHEMA)],
        &[],
    ),
    with_files(
        &["--schema", GRAMMAR_SCHEMA, "check", "protobuf", GRAMMAR_INPUT],
        &[(GRAMMAR_INPUT, b"\x08\x2a"), (GRAMMAR_SCHEMA, PB_SCHEMA)],
        &[],
    ),
    with_files(
        &["check", "protobuf", GRAMMAR_INPUT, "--schema", "dir", "--json"],
        &[(GRAMMAR_INPUT, b"\x08\x2a"), ("dir/file", b"x")],
        &[],
    ),
    with_files(
        &["check", "protobuf", GRAMMAR_INPUT, "--schema", "missing.json", "--json"],
        &[(GRAMMAR_INPUT, b"\x08\x2a")],
        &[],
    ),
    pb_case!(b"", b"\x08\x2a"),
    pb_case!(b"{", b"\x08\x2a"),
    pb_case!(b"[]", b"\x08\x2a"),
    pb_case!(b"null", b"\x08\x2a"),
    pb_case!(b"1", b"\x08\x2a"),
    pb_case!(b"1.5", b"\x08\x2a"),
    pb_case!(b"\"x\"", b"\x08\x2a"),
    pb_case!(b"true", b"\x08\x2a"),
    pb_case!(b"{}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"x\"}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\"}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"x\",\"root\":0,\"messages\":[]}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[]}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":1,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[]}],\"extra\":1}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[],\"extra\":1}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"extra\":true}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u65\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":7}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":null}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":\"1\",\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":-1,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":4294967296,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1.5,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"repeated\":1}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"repeated\":null}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"message\":null}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"message\":0}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":5}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":0}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":0,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":19500,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":2,\"kind\":\"u64\"},{\"number\":1,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\"},{\"number\":1,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":1,\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":null,\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":\"0\",\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":-1,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":{}}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":1}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[1]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":1}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[1]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[\"x\"]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[null]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[true]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[null]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[\"a\\\"b\\n\"]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[],\"\\u0078\":1}", b""),
    pb_case!(b"{\n  \"profile\":\"vesper.protobuf.explicit-presence/1\",\n  \"root\":0,\n  \"messages\":[ {\n \"fields\":[]\n, \"extra\" : 1 } ]\n}\n", b""),
    pb_case!(b"{\n  \"profile\":\"vesper.protobuf.explicit-presence/1\",\n  \"root\":0\n}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"r\\u006fot\":0,\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"\\u006eumber\":1,\"kind\":\"u64\"}]}]}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"message\":null}]}]}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"wrong\",\"root\":0,\"messages\":[],\"unknown\":[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\"}]}]}\n", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\"}]}]} x", b"\x08\x2a"),
    pb_case!(b"\xff", b"\x08\x2a"),
    pb_case!(&[b' '; 65537], b"\x08\x2a"),
    pb_case!(&[b' '; 65536], b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":-0,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1e2,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1E2,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1.0,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":2.50,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1.5e300,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":0.5,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":-1.5,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":4294967295,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":18446744073709551615,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":18446744073709551616,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":-9223372036854775808,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":-9223372036854775809,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1e400,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":12345678901234567890123,\"kind\":\"u64\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":-0,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":1.5,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":18446744073709551615,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":18446744073709551616,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":-1,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":1e2,\"messages\":[{\"fields\":[]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":-0}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":1.5}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":18446744073709551615}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":18446744073709551616}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"message\",\"message\":-1}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u\\u0033\\u0032\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"\\u00e9\\n\\u0001\\t\\\\\\\"\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"\xc3\x83\xc2\xa9\\ud83d\\ude00\"}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"\\u00e9x\\\"y\":1}]}]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\",\"\xc3\x83\xc2\xa9\":1}]}]}", b""),
    pb_case!(b"{\"profile\":\"a\\nb\xc3\x83\xc2\xa9\\u0001\",\"root\":\"\xc3\x83\xc2\xa9\\n\",\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":\"x\\u0000y\\u007f\",\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":[1],\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":{},\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":true,\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"{\"profile\":false,\"root\":0,\"messages\":[]}", b""),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[{\"fields\":[[1,\"u64\"]]}]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"u64\"],[2,\"string\",false]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"x\"]", b"\x08\x2a"),
    pb_case!(b"[\"x\",0]", b"\x08\x2a"),
    pb_case!(b"[1]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[],1]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[{\"fields\":[]},[]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"u64\",true,null,9]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"u64\",true,null]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"message\",false,0]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"u64\",false,0]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"u64\",1]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[[1,\"u64\",false,0,\"x\"],[2,\"u64\"]]]]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[{\"fields\":[],\"x\":1}]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[[[],1]]]", b"\x08\x2a"),
    pb_case!(b"[1,0,[]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",\"0\",[]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,1]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,{}]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[1]]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[true]]", b"\x08\x2a"),
    pb_case!(b"[\n  \"vesper.protobuf.explicit-presence/1\",\n  0\n]", b"\x08\x2a"),
    pb_case!(b"[\"vesper.protobuf.explicit-presence/1\",0,[\n [ [\n [1,\n\"u64\"\n,false,\n\n 1,\n 2] ] ]\n]]", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\"\n,\"root\":0,\"messages\":[],\"extra\"\n\t\r :\n1}", b""),
    pb_case!(b"{\r\n\t\"profile\":\"vesper.protobuf.explicit-presence/1\",\r\n\t\"root\":0\r\n}", b""),
    pb_case!(b"{\"profile\":\"vesper.protobuf.explicit-presence/1\",\"root\":0,\"messages\":[{\"fields\":[{\"number\":1,\"kind\":\"u64\"\n   \n   }]\n\n}]\n\n\n}", b"\x08\x2a"),
    pb_case!(b"{\"profile\":\"\xc3\x83\xc2\xa9\xc3\x83\xc2\xa9\",\"root\":0\n}", b""),
    pb_case!(b"  {  \"profile\" : \"vesper.protobuf.explicit-presence/1\" , \"root\" : 0 , \"messages\" : [ { \"fields\" : [ { \"number\" : 1 , \"kind\" : \"u64\" , \"repeated\" : false } ] } ] }  \n", b"\x08\x2a"),
    pb_case!(b"{\"messages\":[{\"fields\":[{\"repeated\":true,\"kind\":\"u64\",\"number\":1}]}],\"root\":0,\"profile\":\"vesper.protobuf.explicit-presence/1\"}", b"\x0a\x01\x2a"),
    pb_case!(b"{\"messages\":[{\"fields\":[{\"repeated\":true,\"kind\":\"u64\",\"number\":1}]}],\"root\":0,\"profile\":\"vesper.protobuf.explicit-presence/1\"}", b"\x08\x2a\x08\x2b"),
    pb_case!(b"{\"messages\":[{\"fields\":[{\"repeated\":true,\"kind\":\"u64\",\"number\":1}]}],\"root\":0,\"profile\":\"vesper.protobuf.explicit-presence/1\"}", b"\x0a\x03\x2a\x2b\x2c"),
    pb_case!(PB_CYCLE, b""),
    pb_case!(PB_WIDE_TEXT, b""),
    pb_case!(PB_MESSAGES_TEXT, b""),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_MODERN)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT],
        &[(GRAMMAR_INPUT, ARROW_MODERN)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_LEGACY)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--simd-alignment", "--json"],
        &[(GRAMMAR_INPUT, ARROW_MODERN)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--simd-alignment", "--json"],
        &[(GRAMMAR_INPUT, ARROW_LEGACY)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_SCHEMA_ONLY)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_EMPTY_SCHEMA)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_SUM_OVERFLOW)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_COMPRESSED)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_DICTIONARY)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_INT32)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_UNSIGNED)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_NESTED)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_CUSTOM_METADATA)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, b"not an Arrow stream")],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, b"")],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_TRAILING)],
        &[],
    ),
    with_files(
        &["check", "arrow-ipc", GRAMMAR_INPUT, "--json"],
        &[(GRAMMAR_INPUT, ARROW_TRUNCATED)],
        &[],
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
        name: "grammar",
        rust: env!("CARGO_BIN_EXE_vesper-grammar"),
        package: "vesper-tool-grammar",
        cases: GRAMMAR_CASES,
    },
    Tool {
        name: "json",
        rust: env!("CARGO_BIN_EXE_vesper-json"),
        package: "vesper-tool-json",
        cases: JSON_CASES,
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
#[derive(PartialEq)]
struct Outcome {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    outputs: Vec<Option<Vec<u8>>>,
}

impl std::fmt::Debug for Outcome {
    /// The output as text, so a difference can be read.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "status {:?} stdout {:?} stderr {:?} outputs {:?}",
            self.status,
            String::from_utf8_lossy(&self.stdout),
            String::from_utf8_lossy(&self.stderr),
            self.outputs
        )
    }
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
