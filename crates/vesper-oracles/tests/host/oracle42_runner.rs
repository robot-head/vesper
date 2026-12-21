//! Invoke the actual arithmetic oracle API, including the binary's real
//! fault peers. The Vesper consumer validates protocol, budgets and cleanup.
#[path = "../common/mod.rs"]
mod common;
#[path = "../../src/bin/arithmetic_oracle42/mod.rs"]
pub mod oracle;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;

use oracle::process::testing::{ProbeKind, ProbeLimits, probe};
use oracle::*;
use std::io::{self, Cursor, Read, Write};
use std::process::Command;
use trace::Trace;

const BINARY: &str = "VESPER_ORACLES_TEST";
const SUITE: &str = "oracles";
const WORKER: &str = env!("CARGO_BIN_EXE_arithmetic_oracle42");
const FRAME_BYTES: usize = 512;
const STDERR_BYTES: usize = 1024;
const FAULT_MS: u64 = 300;
const SHUTDOWN_MS: u64 = 1000;
const STRIDES: usize = 5;
const REQUEST_BYTES: usize = 16384;
const SEQUENCE: u64 = 73;
const FUEL: u16 = 128;

fn status<T, E>(trace: &mut Trace, result: Result<T, E>) {
    trace.words(&[u64::from(result.is_ok())]);
}

fn observation(trace: &mut Trace, item: impl std::fmt::Debug) {
    trace.bytes(format!("{item:?}").as_bytes());
}

struct ShortReader {
    bytes: Cursor<Vec<u8>>,
    limit: usize,
}
impl Read for ShortReader {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let n = out.len().min(self.limit);
        self.bytes.read(&mut out[..n])
    }
}
struct ShortWriter {
    bytes: Vec<u8>,
    limit: usize,
    flushes: usize,
}
impl Write for ShortWriter {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = bytes.len().min(self.limit);
        self.bytes.extend_from_slice(&bytes[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.flushes += 1;
        Ok(())
    }
}

#[test]
fn canonical_i128_worker_data_never_passes_through_json_numbers() {
    let mut t = Trace::default();
    for value in [
        i128::MIN,
        -18_446_744_073_709_551_616,
        -9_223_372_036_854_775_809,
        0,
        i128::from(u64::MAX) + 1,
        i128::MAX,
    ] {
        let bytes = serde_json::to_vec(&Node::Int(value)).unwrap();
        t.bytes(&bytes);
        observation(&mut t, serde_json::from_slice::<Node>(&bytes).unwrap());
        let bytes = serde_json::to_vec(&Input {
            kind: Kind::I64,
            value,
        })
        .unwrap();
        t.bytes(&bytes);
        observation(&mut t, serde_json::from_slice::<Input>(&bytes).unwrap());
        let bytes = serde_json::to_vec(&Outcome::Value(value)).unwrap();
        t.bytes(&bytes);
        observation(&mut t, serde_json::from_slice::<Outcome>(&bytes).unwrap());
    }
    for bad in [
        r#"{"int":18446744073709551616}"#,
        r#"{"int":"01"}"#,
        r#"{"int":"-0"}"#,
        r#"{"int":"+1"}"#,
        r#"{"int":"1e2"}"#,
        r#"{"int":"170141183460469231731687303715884105728"}"#,
    ] {
        status(&mut t, serde_json::from_str::<Node>(bad));
    }
    t.verdict("canonical_i128_worker_data_never_passes_through_json_numbers");
}

#[test]
fn blocking_codec_handles_every_short_header_and_payload_boundary() {
    let payload = br#"[1,"overflow",0,3]"#;
    let mut t = Trace::default();
    for stride in 1..=STRIDES {
        let mut writer = ShortWriter {
            bytes: Vec::new(),
            limit: stride,
            flushes: 0,
        };
        protocol::write_frame(&mut writer, payload, FRAME_BYTES).unwrap();
        t.words(&[writer.flushes as u64]);
        let frame = writer.bytes;
        t.bytes(&frame);
        for limit in 1..=STRIDES {
            let mut reader = ShortReader {
                bytes: Cursor::new(frame.clone()),
                limit,
            };
            t.bytes(
                &protocol::read_frame(&mut reader, FRAME_BYTES)
                    .unwrap()
                    .unwrap(),
            );
            observation(
                &mut t,
                protocol::read_frame(&mut reader, FRAME_BYTES).unwrap(),
            );
        }
        for cut in 1..frame.len() {
            let mut reader = Cursor::new(frame[..cut].to_vec());
            status(&mut t, protocol::read_frame(&mut reader, FRAME_BYTES));
        }
    }
    let mut output = ShortWriter {
        bytes: vec![9],
        limit: 1,
        flushes: 0,
    };
    status(&mut t, protocol::write_frame(&mut output, payload, 1));
    t.bytes(&output.bytes);
    let oversized = u32::try_from(FRAME_BYTES + 1).unwrap().to_le_bytes();
    let mut header = Cursor::new([oversized.as_slice(), b"unchanged payload"].concat());
    status(&mut t, protocol::read_frame(&mut header, FRAME_BYTES));
    t.words(&[header.position()]);
    t.verdict("blocking_codec_handles_every_short_header_and_payload_boundary");
}

#[test]
fn shape_validation_preserves_language_negatives_but_refuses_bad_postfix() {
    let mut t = Trace::default();
    let mut p = Program {
        kind: Kind::U8,
        inputs: vec![],
        locals: vec![],
        result: vec![],
        allow_fail: true,
    };
    for result in [
        vec![Node::Variable(Scope::Local, u16::MAX)],
        vec![Node::Call(Callee::Intrinsic(Op::Add), 0)],
        vec![Node::Int(0), Node::Int(1)],
        vec![Node::Checked(Op::Add)],
        vec![Node::Call(Callee::Intrinsic(Op::Add), 4)],
    ] {
        p.result = result;
        status(&mut t, p.validate());
    }
    p.result = vec![Node::Int(0)];
    for _ in 0..8 {
        p.result.extend([Node::Int(0), Node::Checked(Op::Add)]);
    }
    status(&mut t, p.validate());
    p.result = vec![Node::Int(0)];
    p.inputs.push(Input {
        kind: Kind::U8,
        value: 256,
    });
    status(&mut t, p.validate());
    t.verdict("shape_validation_preserves_language_negatives_but_refuses_bad_postfix");
}

#[test]
fn request_tags_and_decimal_literals_bind_exact_data() {
    let mut t = Trace::default();
    let p = Program {
        kind: Kind::U64,
        inputs: vec![Input {
            kind: Kind::U64,
            value: u64::MAX.into(),
        }],
        locals: vec![vec![Node::Int(i128::from(u64::MAX) + 1)]],
        result: vec![
            Node::Variable(Scope::Input, 0),
            Node::Variable(Scope::Local, 0),
            Node::Call(Callee::Intrinsic(Op::Mul), 2),
        ],
        allow_fail: true,
    };
    let bytes = protocol::encode_request(SEQUENCE, &p, FUEL, REQUEST_BYTES).unwrap();
    t.bytes(&bytes);
    t.bytes(&protocol::encode_request(SEQUENCE, &p, FUEL, bytes.len()).unwrap());
    status(
        &mut t,
        protocol::encode_request(SEQUENCE, &p, FUEL, bytes.len() - 1),
    );
    status(
        &mut t,
        protocol::encode_request(SEQUENCE_CAP + 1, &p, FUEL, REQUEST_BYTES),
    );
    t.verdict("request_tags_and_decimal_literals_bind_exact_data");
}

#[test]
fn strict_response_decoder_rejects_wrong_sequence_shape_and_lexical_extensions() {
    let mut t = Trace::default();
    observation(
        &mut t,
        protocol::decode_answer(0, br#"[1,"value",0,"18446744073709551615",1]"#).unwrap(),
    );
    observation(
        &mut t,
        protocol::decode_answer(
            8,
            br#"[1,"diagnostic",8,"E0002","literal_parse_range",[2,0,0]]"#,
        )
        .unwrap(),
    );
    for bad in [
        br#"[1,"value",1,"1",1]"#.as_slice(),
        br#"[1,"value",0,1,1]"#,
        br#"[1,"value",0,"-0",1]"#,
        br#"[1,"value",0,"1",1,9]"#,
        br#"[1,"value",0,"1",1e0]"#,
        br#"[1,"value",0,"\u0031",1]"#,
        br#"[1,"diagnostic",0,"E0201","literal_range",[2,0,0]]"#,
        br#"[1,"diagnostic",0,"E0201","unknown_variable",[2,1,0]]"#,
        br#"{"response":[1,"overflow",0,2]}"#,
    ] {
        status(&mut t, protocol::decode_answer(0, bad));
    }
    for row in [
        br#"[1,"fuel_exhausted",0,0]"#.as_slice(),
        br#"[1,"invariant_failure",0]"#,
    ] {
        observation(&mut t, protocol::decode_answer(0, row).unwrap_err().kind);
    }
    t.verdict("strict_response_decoder_rejects_wrong_sequence_shape_and_lexical_extensions");
}

#[test]
fn ready_and_terminal_checks_require_exact_profile_and_totals() {
    let mut t = Trace::default();
    for ready in [
        br#"[1,"ready",1,"4.35.0","vesper.arith.checked/1",63,8,3,3,4096]"#,
        br#"[1,"ready",1,"4.25.0","vesper.arith.checked/1",63,8,3,3,4096]"#,
    ] {
        status(&mut t, protocol::ready(ready));
    }
    let mut counters = protocol::Counters::default();
    counters
        .record(&OracleAnswer::Outcome {
            outcome: Outcome::Overflow,
            steps: 3,
        })
        .unwrap();
    counters
        .record(&OracleAnswer::Diagnostic {
            class: DiagnosticClass::UnknownVariable,
            blame: Blame {
                scope: 2,
                slot: 0,
                node: 0,
            },
        })
        .unwrap();
    status(
        &mut t,
        protocol::bye(br#"[1,"bye",2,1,1,0,0,1,0]"#, counters),
    );
    observation(
        &mut t,
        protocol::bye(br#"[1,"bye",2,1,1,0,1,0,0]"#, counters)
            .unwrap_err()
            .kind,
    );
    t.verdict("ready_and_terminal_checks_require_exact_profile_and_totals");
}

#[test]
fn invalid_run_limits_fail_before_any_child_is_spawned() {
    let mut t = Trace::default();
    let mut config = RunConfig {
        suite: Suite::Ci128,
        seed: 0,
        jobs: 1,
        lean: "nonexistent-lean-oracle42".into(),
        worker_exe: "nonexistent-worker-oracle42".into(),
        compiler: "nonexistent-vesper-oracle42".into(),
        artifacts: None,
        limits: HarnessLimits::default(),
    };
    config.limits.worker_cases = 0;
    for _setting in ["zero cases", "too many jobs"] {
        let failure = run(&config).unwrap_err();
        observation(&mut t, failure.error.kind);
        t.words(&[
            failure.partial.lean_spawns,
            failure.partial.rust_worker_spawns,
            failure.partial.committed_valid,
        ]);
        config.limits = HarnessLimits::default();
        config.jobs = 5;
    }
    t.verdict("invalid_run_limits_fail_before_any_child_is_spawned");
}

#[test]
fn configured_source_cap_refuses_before_oracle_request_or_compiler_worker() {
    let mut t = Trace::default();
    let config = RunConfig {
        suite: Suite::Ci128,
        seed: 0,
        jobs: 1,
        lean: std::env::var_os("VESPER_LEAN")
            .unwrap_or_else(|| "lean".into())
            .into(),
        worker_exe: WORKER.into(),
        compiler: common::vesper(),
        artifacts: None,
        limits: HarnessLimits {
            source_bytes: 1,
            ..HarnessLimits::default()
        },
    };
    let failure = run(&config).unwrap_err();
    observation(&mut t, failure.error.kind);
    observation(&mut t, failure.case_id);
    t.words(&[
        failure.partial.lean_spawns,
        failure.partial.lean_requests,
        failure.partial.rust_worker_spawns,
        failure.partial.parser_calls,
    ]);
    t.verdict("configured_source_cap_refuses_before_oracle_request_or_compiler_worker");
}

fn peer(t: &mut Trace, mode: &str, kind: ProbeKind, timeout_ms: u64) {
    let binary = process::resolve_executable(std::path::Path::new(WORKER)).unwrap();
    let mut command = Command::new(&binary);
    command.args(["--fault-peer", mode]);
    let report = probe(
        command,
        kind,
        ProbeLimits {
            frame_bytes: FRAME_BYTES,
            stderr_bytes: STDERR_BYTES,
            timeout_ms,
            shutdown_timeout_ms: SHUTDOWN_MS,
        },
    )
    .unwrap();
    observation(t, report.observed);
    t.words(&[
        u64::from(report.child_reaped),
        u64::from(report.reader_joined),
        u64::from(report.writer_joined),
        u64::from(report.stderr_joined),
        report.max_frame_bytes as u64,
        report.stderr_bytes as u64,
    ]);
}

#[test]
fn real_peer_deadline_stderr_and_truncation_reap_and_join() {
    let mut t = Trace::default();
    for (mode, kind) in [
        ("stall", ProbeKind::Stall),
        ("stderr_flood", ProbeKind::StderrFlood),
        ("truncated_payload", ProbeKind::TruncatedPayload),
        ("crash", ProbeKind::Crash),
    ] {
        peer(&mut t, mode, kind, FAULT_MS);
    }
    t.verdict("real_peer_deadline_stderr_and_truncation_reap_and_join");
}

#[test]
fn real_peer_shortwrites_are_transport_only() {
    let mut t = Trace::default();
    peer(&mut t, "short_writes", ProbeKind::ShortWrites, SHUTDOWN_MS);
    t.verdict("real_peer_shortwrites_are_transport_only");
}
