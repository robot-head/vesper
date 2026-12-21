//! The session runner through its C entry points: a scripted fiber parks on
//! yields, reads and operations nobody handles, logs every resume it gets and
//! exits with a hash of its data frame.
use crate::session_api::{CAPTURE, Capture, DRIVER_OVERRIDE};
use std::{
    cell::RefCell,
    ffi::OsString,
    fs::File,
    io::{self, Write},
};
use vesper_fiber_abi::{
    abi::{FiberContext, OP_READ, OP_YIELD, ParkRequest, exit},
    fiber::{self, EntryFn},
};

/// What the scripted fiber does at one park.
#[derive(Clone, Copy, Debug)]
enum Op {
    Yield,
    Read { len: u64, dest: u64 },
    Other(u32),
}

#[derive(Clone, Debug)]
struct Script {
    ops: Vec<Op>,
    status: u64,
    result: u64,
}

thread_local! {
    static SCRIPT: RefCell<Option<Script>> = const { RefCell::new(None) };
    static LOG: RefCell<Vec<(u32, u64)>> = const { RefCell::new(Vec::new()) };
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn fnv(mut hash: u64, bytes: &[u8]) -> u64 {
    for byte in bytes {
        hash = (hash ^ u64::from(*byte)).wrapping_mul(FNV_PRIME);
    }
    hash
}

unsafe extern "C" fn scripted(ctx: *mut FiberContext, _: u64) -> u64 {
    let script = SCRIPT.with(|s| s.borrow().clone().expect("a script"));
    // SAFETY: the case installs at least one evidence slot and runs this entry
    // on an exclusively owned ABI v2 fiber.
    unsafe {
        let identity = (*(*(*ctx).evidence).slots).identity;
        let mut base = (*ctx).data_base;
        for op in &script.ops {
            let (code, arg0, arg1) = match *op {
                Op::Yield => (OP_YIELD, 0, 0),
                Op::Read { len, dest } => (OP_READ, len, dest),
                Op::Other(code) => (code, 0, 0),
            };
            (*ctx).park = ParkRequest {
                evidence: identity,
                op: code,
                arg0,
                arg1,
                ..Default::default()
            };
            let signal = fiber::vesper_fiber_park(ctx);
            if signal.is_null() {
                return exit::ABI_VIOLATION;
            }
            base = (*signal).data_base;
            LOG.with(|log| log.borrow_mut().push(((*signal).kind, (*signal).value)));
        }
        let frame = std::slice::from_raw_parts(base as *const u8, (*ctx).data_len as usize);
        (*ctx).result = if script.status == exit::COMPLETE {
            script.result ^ fnv(FNV_OFFSET, frame)
        } else {
            script.result
        };
        script.status
    }
}

/// The slots of the driver `VESPER_PULSE_DRIVER` is checked with.
const DRIVER_ENTRIES: u32 = 64;

/// The text the entry points print before a failure.
const FAILURE_PREFIX: &str = "Pulse session failed: ";

/// How a case provides the session's input.
#[derive(Clone, Debug)]
enum Input {
    Missing,
    Regular(Vec<u8>),
    Pipe(Vec<u8>),
    Null,
}

fn open(input: &Input, serial: u64) -> Option<File> {
    match input {
        Input::Missing => None,
        Input::Null => File::open("/dev/null").ok(),
        Input::Pipe(bytes) => {
            let (reader, mut writer) = io::pipe().ok()?;
            // The pipe may hold less than a case's input, and a run may stop
            // reading early (the write then fails with a broken pipe).
            let bytes = bytes.clone();
            std::thread::spawn(move || {
                let _ = writer.write_all(&bytes);
            });
            Some(File::from(std::os::fd::OwnedFd::from(reader)))
        }
        Input::Regular(bytes) => {
            let path = std::env::temp_dir()
                .join(format!("pulse-rt-input-{}-{serial}", std::process::id()));
            std::fs::write(&path, bytes).ok()?;
            let file = File::open(&path).ok();
            let _ = std::fs::remove_file(&path);
            file
        }
    }
}

/// What a run shows from outside.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    ending: Result<i32, String>,
    line: Vec<u8>,
    resumes: Vec<(u32, u64)>,
}

/// Fiber ids differ between two runs; the text around them does not.
fn without_fiber_id(error: String) -> String {
    let Some(at) = error.find("native fiber ") else {
        return error;
    };
    let digits = at + "native fiber ".len();
    let end = error[digits..]
        .find(|c: char| !c.is_ascii_digit())
        .map_or(error.len(), |n| digits + n);
    format!("{}#{}", &error[..digits], &error[end..])
}

struct Case {
    script: Script,
    frame_bytes: u32,
    effects: u32,
    descriptor: Option<Vec<u8>>,
    input: Input,
}

fn observe(case: &Case, serial: u64) -> Seen {
    SCRIPT.with(|s| *s.borrow_mut() = Some(case.script.clone()));
    LOG.with(|log| log.borrow_mut().clear());
    let mut line = Vec::new();
    // SAFETY: `scripted` follows the fiber ABI with the one evidence slot
    // `effects` asks for (or none, which it never parks on).
    let ending = unsafe {
        run_entry(
            scripted,
            case.frame_bytes,
            case.effects,
            case.descriptor.as_deref(),
            open(&case.input, serial),
            &mut line,
        )
    }
    .map_err(without_fiber_id);
    Seen {
        ending,
        line,
        resumes: LOG.with(|log| log.borrow().clone()),
    }
}

/// Run through the entry points a compiled `main` calls, over the case's
/// input and a captured stdout and stderr.
unsafe fn run_entry(
    entry: EntryFn,
    frame_bytes: u32,
    effects: u32,
    descriptor: Option<&[u8]>,
    file: Option<File>,
    out: &mut Vec<u8>,
) -> Result<i32, String> {
    let reads = u32::from(file.is_some());
    CAPTURE.with(|c| {
        *c.borrow_mut() = Some(Capture {
            input: file,
            ..Default::default()
        });
    });
    // SAFETY: the test entry follows the fiber ABI.
    let status = unsafe {
        match descriptor {
            None => crate::vesper_pulse_run_v2(entry, frame_bytes, effects, reads),
            Some(bytes) => crate::vesper_pulse_run_typed_v2(
                entry,
                frame_bytes,
                effects,
                reads,
                bytes.as_ptr(),
                bytes.len() as u32,
            ),
        }
    };
    let capture = CAPTURE
        .with(|c| c.borrow_mut().take())
        .expect("the capture");
    out.extend_from_slice(&capture.stdout);
    if capture.stderr.is_empty() {
        return Ok(status);
    }
    let text = String::from_utf8_lossy(&capture.stderr).into_owned();
    assert_eq!(status, 1, "a failure returns the runtime error");
    Err(text
        .strip_prefix(FAILURE_PREFIX)
        .and_then(|t| t.strip_suffix('\n'))
        .expect("a failure line")
        .to_owned())
}

const INPUT: &[u8] = b"hello pulse runtime";
const FRAME_BYTES: u32 = 64;
const ONE_SLOT: u32 = 1;

fn read(len: u64, dest: u64) -> Op {
    Op::Read { len, dest }
}

fn case(ops: Vec<Op>, status: u64, result: u64, input: Input) -> Case {
    Case {
        script: Script {
            ops,
            status,
            result,
        },
        frame_bytes: FRAME_BYTES,
        effects: ONE_SLOT,
        descriptor: None,
        input,
    }
}

fn typed(mut case: Case, descriptor: &str) -> Case {
    case.descriptor = Some(descriptor.as_bytes().to_vec());
    case
}

const DESCRIPTOR: &str = r#"{"result":{"name":"result","offset":0,"shape":{"Product":[{"name":"word","offset":0,"shape":{"Integer":{"signed":false,"bits":32}}},{"name":"set","offset":8,"shape":"Bool"}]}},"failures":[{"name":"Short","offset":0,"shape":{"Integer":{"signed":true,"bits":16}}}]}"#;

fn cases() -> Vec<(&'static str, Case)> {
    let reads = || vec![Op::Yield, read(7, 0), read(100, 7), read(64, 0), Op::Yield];
    let file = || Input::Regular(INPUT.to_vec());
    vec![
        ("file", case(reads(), exit::COMPLETE, 7, file())),
        (
            "pipe",
            case(reads(), exit::COMPLETE, 7, Input::Pipe(INPUT.to_vec())),
        ),
        (
            "null",
            case(vec![read(8, 0)], exit::COMPLETE, 7, Input::Null),
        ),
        (
            "missing",
            case(vec![read(8, 0)], exit::COMPLETE, 7, Input::Missing),
        ),
        (
            "bad reads",
            case(
                vec![read(0, 0), read(8, 60), read(4097, 0), read(8, u64::MAX)],
                exit::COMPLETE,
                7,
                file(),
            ),
        ),
        (
            "unhandled",
            case(vec![Op::Other(9)], exit::COMPLETE, 7, Input::Missing),
        ),
        ("failed", case(vec![], exit::FAILED, 1, Input::Missing)),
        (
            "cancelled",
            case(vec![], exit::CANCELLED, 0, Input::Missing),
        ),
        ("abi", case(vec![], exit::ABI_VIOLATION, 0, Input::Missing)),
        ("unknown status", case(vec![], 7, 0, Input::Missing)),
        (
            "typed result",
            typed(
                case(vec![read(16, 0)], exit::COMPLETE, 0, file()),
                DESCRIPTOR,
            ),
        ),
        (
            "typed failure",
            typed(case(vec![read(16, 0)], exit::FAILED, 1, file()), DESCRIPTOR),
        ),
        (
            "bad descriptor",
            typed(
                case(vec![], exit::COMPLETE, 0, Input::Missing),
                "{\"result\":",
            ),
        ),
    ]
}

/// What each case of `cases` shows from outside: the ending, the printed line
/// and the `(kind, value)` of every resume.
type Expected = (
    &'static str,
    Result<i32, &'static str>,
    &'static str,
    &'static [(u32, u64)],
);

/// The exit status of a session whose fiber hashed an untouched frame.
const UNTOUCHED_FRAME: i32 = 1_190_987_810;
/// The exit status of the sessions that read `INPUT` into their frame.
const READ_FRAME: i32 = -1_849_638_157;
/// Resume kinds.
const VALUE: u32 = 0;
const ERROR: u32 = 1;

const FILE_RESUMES: &[(u32, u64)] = &[(VALUE, 0), (VALUE, 7), (ERROR, 14), (VALUE, 12), (VALUE, 0)];

const EXPECTED: &[Expected] = &[
    ("file", Ok(READ_FRAME), "", FILE_RESUMES),
    ("pipe", Ok(READ_FRAME), "", FILE_RESUMES),
    ("null", Ok(UNTOUCHED_FRAME), "", &[(VALUE, 0)]),
    ("missing", Ok(UNTOUCHED_FRAME), "", &[(ERROR, 9)]),
    (
        "bad reads",
        Ok(UNTOUCHED_FRAME),
        "",
        &[(VALUE, 0), (ERROR, 14), (ERROR, 22), (ERROR, 14)],
    ),
    ("unhandled", Ok(UNTOUCHED_FRAME), "", &[(ERROR, 38)]),
    ("failed", Err("native fiber # failed with code 1"), "", &[]),
    ("cancelled", Err("session did not return normally"), "", &[]),
    (
        "abi",
        Err("native fiber # violated the ABI (status 3)"),
        "",
        &[],
    ),
    (
        "unknown status",
        Err("native fiber # violated the ABI (status 7)"),
        "",
        &[],
    ),
    (
        "typed result",
        Ok(0),
        "{\"set\":true,\"word\":1819043176}\n",
        &[(VALUE, 16)],
    ),
    (
        "typed failure",
        Err("Fail[Short] 25960"),
        "",
        &[(VALUE, 16)],
    ),
    (
        "bad descriptor",
        Err("invalid session output descriptor: EOF while parsing a value"),
        "",
        &[],
    ),
];

#[test]
fn sessions_end_print_and_resume_as_recorded() {
    let cases = cases();
    assert_eq!(cases.len(), EXPECTED.len());
    for (serial, ((name, case), expected)) in cases.into_iter().zip(EXPECTED).enumerate() {
        let seen = observe(&case, serial as u64);
        let ending = seen.ending.as_ref().map(|s| *s).map_err(String::as_str);
        assert_eq!(
            (
                name,
                ending,
                String::from_utf8_lossy(&seen.line).as_ref(),
                seen.resumes.as_slice()
            ),
            (expected.0, expected.1, expected.2, expected.3),
        );
    }
}

/// Run one script over `file`, for the inputs `Input` does not make.
fn run_over(ops: Vec<Op>, file: File) -> (Result<i32, String>, Vec<(u32, u64)>) {
    SCRIPT.with(|s| {
        *s.borrow_mut() = Some(Script {
            ops,
            status: exit::COMPLETE,
            result: 1,
        });
    });
    LOG.with(|log| log.borrow_mut().clear());
    let mut line = Vec::new();
    // SAFETY: `scripted` follows the fiber ABI.
    let ending = unsafe { run_entry(scripted, FRAME_BYTES, ONE_SLOT, None, Some(file), &mut line) };
    (ending, LOG.with(|l| l.borrow().clone()))
}

/// An inherited nonblocking stdin with nothing to read yet: the runner waits
/// for the producer instead of failing the read.
#[test]
fn a_nonblocking_input_is_waited_for() {
    const WORDS: &[u8] = b"hello pulse";
    const PRODUCER_DELAY: std::time::Duration = std::time::Duration::from_millis(50);
    let (ours, mut theirs) = std::os::unix::net::UnixStream::pair().expect("a socket pair");
    ours.set_nonblocking(true).expect("nonblocking");
    let producer = std::thread::spawn(move || {
        std::thread::sleep(PRODUCER_DELAY);
        theirs.write_all(WORDS).expect("write");
        // Closing the socket ends the input.
    });
    let file = File::from(std::os::fd::OwnedFd::from(ours));
    let (ending, resumes) = run_over(vec![read(5, 0), read(32, 5), read(32, 0)], file);
    producer.join().expect("producer");
    assert!(ending.is_ok(), "{ending:?}");
    assert_eq!(resumes, [(VALUE, 5), (VALUE, 6), (VALUE, 0)]);
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn eventfd(initval: u32, flags: i32) -> i32;
}

/// A descriptor that can seek but cannot be read at an offset (an eventfd) is
/// read in order: only a regular file is read positionally.
#[cfg(target_os = "linux")]
#[test]
fn a_seekable_non_file_is_read_in_order() {
    use std::os::fd::FromRawFd;
    const COUNTER: u32 = 5;
    const COUNTER_BYTES: u64 = 8;
    // SAFETY: `eventfd` returns a new descriptor this test owns.
    let fd = unsafe { eventfd(COUNTER, 0) };
    assert!(fd >= 0, "an eventfd");
    // SAFETY: by the line above.
    let file = unsafe { File::from_raw_fd(fd) };
    let (ending, resumes) = run_over(vec![read(COUNTER_BYTES, 0)], file);
    assert!(ending.is_ok(), "{ending:?}");
    assert_eq!(resumes, [(VALUE, COUNTER_BYTES)]);
}

/// What opening the driver `VESPER_PULSE_DRIVER` names says: the error text of
/// opening the driver it named, or none when one started.
fn reference_driver_error(value: Option<&OsString>) -> Option<String> {
    use vesper_pulse::select::{Preference, SelectError, open};
    let preference = match value.cloned().map(OsString::into_string) {
        None => Ok(Preference::Auto),
        Some(Ok(text)) => Preference::parse(&text),
        Some(Err(raw)) => Err(SelectError::UnknownDriver(
            raw.to_string_lossy().into_owned(),
        )),
    };
    preference
        .and_then(|p| open::<()>(DRIVER_ENTRIES, p).map(drop))
        .err()
        .map(|e| e.to_string())
}

fn driver_values() -> Vec<Option<OsString>> {
    use std::os::unix::ffi::OsStringExt;
    let mut values: Vec<Option<OsString>> = vec![None];
    for text in [
        "",
        "  ",
        "auto",
        " AUTO ",
        "Auto\t",
        "epoll",
        " EPOLL\t",
        "ePoLl",
        "io_uring",
        "IO_URING",
        "io-uring",
        "URING",
        "uring ",
        "kqueue",
        "KQueue",
        "iocp",
        "IOCP",
        "bogus",
        "poll(2)",
        "e\"poll",
        "back\\slash",
        "ep\nol",
        "\u{a0}epoll\u{a0}",
        "\u{2003}auto\u{2003}",
        "\u{200b}",
        "\u{e9}poll",
        "\u{1f642}",
        "epol",
        "epoll2",
        "io uring",
        "auto auto",
    ] {
        values.push(Some(OsString::from(text)));
    }
    values.push(Some(OsString::from_vec(vec![0x66, 0xff, 0x6f])));
    values.push(Some(OsString::from_vec(vec![0xff])));
    values.push(Some(OsString::from_vec(b" epoll\xff".to_vec())));
    values.push(Some(OsString::from("x".repeat(5000))));
    values
}

/// `VESPER_PULSE_DRIVER` checked by the Vesper runner (the real entry
/// point) against `vesper_pulse::select::open`: the same refusal text, or
/// the session runs.
#[test]
fn the_driver_variable_is_refused_as_select_open_refuses_it() {
    let script = Script {
        ops: vec![Op::Yield],
        status: exit::COMPLETE,
        result: 1,
    };
    let mut refused = 0;
    for value in driver_values() {
        SCRIPT.with(|s| *s.borrow_mut() = Some(script.clone()));
        LOG.with(|log| log.borrow_mut().clear());
        DRIVER_OVERRIDE.with(|o| *o.borrow_mut() = Some(value.clone()));
        let mut line = Vec::new();
        // SAFETY: `scripted` follows the fiber ABI.
        let ran = unsafe { run_entry(scripted, FRAME_BYTES, ONE_SLOT, None, None, &mut line) };
        DRIVER_OVERRIDE.with(|o| *o.borrow_mut() = None);
        match reference_driver_error(value.as_ref()) {
            Some(expected) => {
                refused += 1;
                assert_eq!(ran.as_ref().err(), Some(&expected), "{value:?}");
            }
            None => assert!(ran.is_ok(), "{value:?}: {ran:?}"),
        }
    }
    assert!(refused > 10, "most values are refused");
}
