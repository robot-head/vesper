// Differential verification of `@vesper/pulse` (`crates/vesper-pulse/vesper/`):
// relocatable segmented `FrameStack`, `FrameId`, `Address`, `FrameError`,
// word/byte/address read/write, LIFO `pop`, relocation, and error invariants
// against `vesper_pulse::frames::FrameStack`.
//
// Each check is a driver package built as a native executable by the shipped
// `vesper` and run as a process; the oracle values come from this crate, the
// independent Rust reference.

use crate::frames::{Address, FrameError, FrameStack};
use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

/// The `vesper` executable the drivers are built with: the shipped compiler
/// (this test links no compiler). Left unset it is `vesper` on `PATH`.
const COMPILER_ENV: &str = "VESPER_PORT_COMPILER";
/// The `@vesper/pulse` manifest (`Loom.toml`); by default the one in
/// `../vesper` of this crate. Bazel passes the runfiles path.
const PULSE_MANIFEST_ENV: &str = "VESPER_PULSE_MANIFEST";
/// The two code generators the drivers run under: the default build and
/// `--no-opt`.
const BUILD_FLAGS: [&[&str]; 2] = [&[], &["--no-opt"]];
/// A driver's exit status when its check equals the Rust oracle's value.
const MATCHED: i32 = 0;
// Main must propagate any explicit grant on the driver entry point.
const INFER: &str = "";
const HEAP: &str = " eff [Alloc]";
const PULSE_SYS: &str = " eff [Ffi[PulseSys]]";
#[cfg(unix)]
const PULSE_BUFFER: &str = " eff [Ffi[PulseSys], Alloc]";

/// A scratch directory removed on drop.
struct Temp(PathBuf);

impl Temp {
    fn new(name: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "vesper-{name}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn pulse_package() -> PathBuf {
    let dir = match std::env::var_os(PULSE_MANIFEST_ENV) {
        Some(manifest) => Path::new(&manifest)
            .parent()
            .expect("the manifest is in a directory")
            .to_path_buf(),
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("../vesper"),
    };
    std::path::absolute(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
}

/// A file that a driver executable inherits at the same descriptor number.
#[cfg(unix)]
fn inheritable(file: &std::fs::File) {
    rustix::io::fcntl_setfd(file, rustix::io::FdFlags::empty()).expect("clear close-on-exec");
}

/// Builds the driver package `source` (a library of `entry` and its helpers,
/// with a `main` that compares `entry()` to `want` appended) as a native
/// executable with the shipped compiler, under each of [`BUILD_FLAGS`], and
/// runs it: it exits [`MATCHED`] when the Vesper value is the Rust oracle's.
fn agree(source: &str, entry: &str, row: &str, want: u64) {
    let compiler = match std::env::var_os(COMPILER_ENV) {
        Some(path) => std::path::absolute(&path).unwrap_or_else(|_| path.into()),
        None => PathBuf::from("vesper"),
    };
    for flags in BUILD_FLAGS {
        let dir = Temp::new("pulse-port");
        std::fs::create_dir_all(dir.path().join("src")).unwrap();
        let package = pulse_package().display().to_string().replace('\\', "/");
        std::fs::write(
            dir.path().join("Loom.toml"),
            format!(
                "[package]\nname = \"@test/pulse-driver\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\n\"@vesper/pulse\" = {{ version = \"^0.1\", path = \"{package}\" }}\n"
            ),
        )
        .unwrap();
        std::fs::write(
            dir.path().join("src/lib.ves"),
            format!("{source}\nfn main() -> u64{row} {{\n    if {entry}() == {want} {{ 0 }} else {{ 1 }}\n}}\n"),
        )
        .unwrap();
        let exe = dir
            .path()
            .join(format!("driver{}", std::env::consts::EXE_SUFFIX));
        let built = Command::new(&compiler)
            .arg("build")
            .arg(dir.path())
            .arg("-o")
            .arg(&exe)
            .args(flags)
            .output()
            .unwrap_or_else(|e| panic!("{}: {e}", compiler.display()));
        assert!(
            built.status.success(),
            "{entry} {flags:?}: vesper build failed\n{}{}",
            String::from_utf8_lossy(&built.stdout),
            String::from_utf8_lossy(&built.stderr)
        );
        let ran = Command::new(&exe)
            .output()
            .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
        assert_eq!(
            ran.status.code(),
            Some(MATCHED),
            "{entry} {flags:?}: the driver disagrees with the Rust oracle ({want})\n{}{}",
            String::from_utf8_lossy(&ran.stdout),
            String::from_utf8_lossy(&ran.stderr)
        );
    }
}

#[test]
fn segmented_relocation_and_word_ops_match_rust() {
    let mut stack = FrameStack::new(16).unwrap();
    let a = stack.push(16).unwrap();
    let b = stack.push(24).unwrap();
    let x = Address {
        frame: a,
        offset: 8,
    };
    let y = Address {
        frame: b,
        offset: 16,
    };
    stack.write_word(x, 20).unwrap();
    stack.write_word(y, 22).unwrap();
    stack.relocate().unwrap();
    let rust_sum = stack.read_word(x).unwrap() + stack.read_word(y).unwrap();
    stack.write_word(x, 100).unwrap();
    let rust_after = stack.read_word(x).unwrap() + stack.read_word(y).unwrap();
    let rust_depth = stack.depth() as u64;
    let rust_segs = stack.segments() as u64;
    let rust_bytes = stack.bytes() as u64;
    let popped_b = stack.pop(b).unwrap();
    let popped_a = stack.pop(a).unwrap();
    let rust_pop_lens = (popped_b.len() as u64) * 100 + (popped_a.len() as u64);
    let rust_final_depth = stack.depth() as u64;
    let rust_final_segs = stack.segments() as u64;

    let src = include_str!("drivers/frames.probe");
    let expected = rust_sum
        + rust_after * 1000
        + rust_depth * 1_000_000
        + rust_segs * 10_000_000
        + rust_bytes * 100_000_000
        + rust_pop_lens * 10_000_000_000
        + rust_final_depth
        + rust_final_segs;
    agree(src, "check", HEAP, expected);
}

#[test]
fn stored_addresses_and_stale_frame_errors_match_rust() {
    let mut stack = FrameStack::new(32).unwrap();
    let a = stack.push(16).unwrap();
    let b = stack.push(16).unwrap();
    let target = Address {
        frame: b,
        offset: 8,
    };
    let slot = Address {
        frame: a,
        offset: 0,
    };
    stack.write_address(slot, target).unwrap();
    let roundtrip = stack.read_address(slot).unwrap();
    assert_eq!(roundtrip, target);
    assert_eq!(stack.pop(a), Err(FrameError::NotTopFrame));
    stack.pop(b).unwrap();
    assert_eq!(stack.read_address(slot), Err(FrameError::StaleFrame));
    assert_eq!(stack.live_id(b.bits()), Err(FrameError::StaleFrame));
    assert_eq!(
        stack.read(
            Address {
                frame: a,
                offset: 12
            },
            8
        ),
        Err(FrameError::OutOfBounds)
    );
    assert!(matches!(FrameStack::new(0), Err(FrameError::InvalidSize)));

    let src = include_str!("drivers/errors.probe");
    let expected = 3 + 10 + 6 * 100 + 4 * 1000 + 4 * 10000 + 5 * 100000;
    agree(src, "check_errors", HEAP, expected);
}

#[cfg(target_os = "linux")]
#[test]
fn linux_epoll_pipe_roundtrip() {
    let src = include_str!("drivers/epoll.probe");
    agree(src, "check_epoll", PULSE_SYS, 100);
}

#[cfg(windows)]
#[test]
fn windows_iocp_roundtrip() {
    let src = include_str!("drivers/iocp.probe");
    agree(src, "check_iocp", PULSE_SYS, 100);
}

#[cfg(target_os = "macos")]
#[test]
fn macos_kqueue_pipe_roundtrip() {
    let src = include_str!("drivers/kqueue.probe");
    agree(src, "check_kqueue", PULSE_SYS, 100);
}

#[test]
fn driver_kind_from_name_matches_rust() {
    use crate::driver::DriverKind as RustDriverKind;

    let cases = [
        ("io_uring", Some(RustDriverKind::IoUring)),
        ("  IO-URING \n", Some(RustDriverKind::IoUring)),
        ("uring", Some(RustDriverKind::IoUring)),
        ("EPOLL", Some(RustDriverKind::Epoll)),
        ("kqueue", Some(RustDriverKind::Kqueue)),
        ("iocp", Some(RustDriverKind::Iocp)),
        ("unknown", None),
        ("", None),
    ];
    for (i, (input, expected)) in cases.iter().enumerate() {
        assert_eq!(RustDriverKind::from_name(input), *expected, "case {i}");
    }

    let src = include_str!("drivers/drivers.probe");
    let expected = 1 + 10 + 100 + 2 * 1000 + 3 * 10000 + 4 * 100000;
    agree(src, "check_names", INFER, expected);
}

#[test]
fn readiness_queue_protocol_invariants() {
    let src = include_str!("drivers/readiness.probe");
    let expected = 3
        + 10
        + 100
        + 1000
        + 10000
        + 2 * 100000
        + 1000000
        + 10000000
        + 2 * 100000000
        + 1000000000
        + 10000000000;
    agree(src, "check_queue", HEAP, expected);
}

#[test]
fn scheduler_state_machine_invariants() {
    let src = include_str!("drivers/scheduler.probe");
    let expected = 1
        + 2 * 10
        + 100
        + 2 * 10000
        + 100000
        + 1000000
        + 10000000
        + 100000000
        + 42 * 1000000000
        + 7 * 100000000000
        + 1000000000000;
    agree(src, "check_scheduler", INFER, expected);
}

#[test]
fn select_and_preference_match_rust() {
    use crate::driver::DriverKind as RustDriverKind;
    use crate::select::{Preference as RustPref, host_order as rust_host_order};

    assert_eq!(RustPref::parse("").unwrap(), RustPref::Auto);
    assert_eq!(RustPref::parse("  AUTO \n").unwrap(), RustPref::Auto);
    assert_eq!(
        RustPref::parse("epoll").unwrap(),
        RustPref::Only(RustDriverKind::Epoll)
    );
    assert!(RustPref::parse("bogus").is_err());

    let rust_order = rust_host_order();
    let rust_order_code: u64 = rust_order.iter().enumerate().fold(0u64, |acc, (i, k)| {
        let id = match k {
            RustDriverKind::IoUring => 1u64,
            RustDriverKind::Epoll => 2u64,
            RustDriverKind::Kqueue => 3u64,
            RustDriverKind::Iocp => 4u64,
        };
        acc + id * 10u64.pow(i as u32)
    });
    let rust_compiled_mask: u64 = RustDriverKind::ALL
        .iter()
        .enumerate()
        .fold(0u64, |acc, (i, k)| {
            acc + if k.compiled() { 1u64 << i } else { 0 }
        });

    let src = include_str!("drivers/preference.probe");
    let expected_auto_sel: u64 = if cfg!(target_os = "linux") {
        1
    } else if cfg!(target_os = "macos") {
        3
    } else {
        4
    };
    let expected = 1
        + 10
        + 3 * 100
        + 9 * 1000
        + rust_order_code * 10000
        + rust_compiled_mask * 1_000_000
        + expected_auto_sel * 100_000_000;
    agree(src, "check_select", HEAP, expected);
}

// These are also the only skips the Linux completion differential accepts.
fn uring_unavailable(error: &std::io::Error) -> bool {
    #[cfg(target_os = "linux")]
    {
        matches!(
            error.raw_os_error(),
            Some(libc::EPERM | libc::ENOSYS | libc::EOPNOTSUPP)
        )
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = error;
        false
    }
}

#[test]
fn seeded_work_stealing_pool_and_trace_match_rust() {
    use crate::driver::DriverKind;
    use crate::pool::{Pool, PoolConfig, TraceEvent as RustTraceEvent};
    use crate::scheduler::{Event, Resume, Step};
    use crate::select::{Preference, open};

    #[derive(Clone, Copy, Debug)]
    struct TestFiber {
        yields: u64,
        fail: bool,
        tag: u64,
    }

    impl Resume for TestFiber {
        fn resume(mut self, _event: Event) -> Step<Self> {
            if self.yields > 0 {
                self.yields -= 1;
                Step::Yield(self)
            } else if self.fail {
                Step::Failed(format!("err-{}", self.tag))
            } else {
                Step::Complete(self.tag.to_le_bytes().to_vec())
            }
        }
    }

    let cfg = PoolConfig::new(4).seed(0x5150_1234).driver_wakeup(false);
    let pool = Pool::new(cfg).expect("rust pool");
    pool.spawn(TestFiber {
        yields: 0,
        fail: false,
        tag: 10,
    });
    pool.spawn(TestFiber {
        yields: 2,
        fail: false,
        tag: 20,
    });
    pool.spawn(TestFiber {
        yields: 3,
        fail: true,
        tag: 30,
    });
    pool.spawn_pinned(
        2,
        TestFiber {
            yields: 1,
            fail: false,
            tag: 40,
        },
    )
    .unwrap();
    pool.spawn(TestFiber {
        yields: 2,
        fail: false,
        tag: 50,
    });

    const DRIVER_ENTRIES: u32 = 16;
    let out = pool
        .run_seeded(|worker| {
            let (driver, report) =
                open(DRIVER_ENTRIES, Preference::Auto).map_err(std::io::Error::other)?;
            for skipped in &report.skipped {
                if skipped.kind != DriverKind::IoUring || !uring_unavailable(&skipped.error) {
                    return Err(std::io::Error::other(report.to_string()));
                }
            }
            if worker == 0 {
                eprintln!("{report}");
            }
            Ok(driver)
        })
        .expect("rust run_seeded");

    let fnv_mix = |mut h: u64, v: u64| -> u64 {
        for b in v.to_le_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(1099511628211);
        }
        h
    };
    let mut h: u64 = 14695981039346656037;
    h = fnv_mix(h, out.completed.len() as u64);
    h = fnv_mix(h, out.failures.len() as u64);
    h = fnv_mix(h, out.abandoned as u64);
    h = fnv_mix(h, out.workers.len() as u64);
    for w in &out.workers {
        h = fnv_mix(h, w.resumed);
        h = fnv_mix(h, w.stolen);
        h = fnv_mix(h, w.steal_attempts);
    }
    h = fnv_mix(h, out.trace.len() as u64);
    for t in &out.trace {
        h = fnv_mix(h, t.step);
        h = fnv_mix(h, t.worker as u64);
        h = fnv_mix(h, t.fiber.get());
        let ev = match t.event {
            RustTraceEvent::Start => 1u64,
            RustTraceEvent::Yield => 2,
            RustTraceEvent::Io => 3,
            RustTraceEvent::Cancelled => 4,
        };
        h = fnv_mix(h, ev);
        match t.stolen_from {
            Some(v) => {
                h = fnv_mix(h, 1);
                h = fnv_mix(h, v as u64);
            }
            None => {
                h = fnv_mix(h, 0);
            }
        }
    }

    let src = include_str!("drivers/pool.probe");
    agree(src, "check_pool", INFER, h);
}

/// The readiness scenario's Vesper source for this host: the epoll driver
/// on Linux, the kqueue driver on macOS.
fn readiness_scenario(src: &str) -> String {
    if cfg!(target_os = "macos") {
        src.replace("epoll_driver_", "kqueue_driver_")
            .replace("EpollPoll", "KqueuePoll")
            .replace("@PIPE@", "PulseSys::pipe(inout fds)")
    } else {
        src.replace("@PIPE@", "PulseSys::pipe2(inout fds, 524288)")
    }
}

/// The epoll completion driver: the same scenario through
/// `@vesper/pulse`'s `EpollDriver` and `vesper_pulse::epoll::EpollDriver`,
/// over a pipe and a regular file: a read that waits for data, immediate
/// zero-length and wrong-direction completions, a stream offset refused
/// with `ESPIPE`, inline positional I/O on a file, cancellation, a stream
/// write, and a full queue.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn readiness_completion_driver_matches_rust() {
    use crate::driver::{Completion, CompletionDriver, Operation, PollError, Request, RequestId};
    #[cfg(target_os = "linux")]
    use crate::epoll::EpollDriver as Driver32;
    #[cfg(target_os = "macos")]
    use crate::kqueue::KqueueDriver as Driver32;
    use std::io::Write;
    use std::os::fd::{AsRawFd, OwnedFd};

    const QUEUE_FULL: u64 = 1000001;
    fn mix(h: u64, v: u64) -> u64 {
        (h ^ v).wrapping_mul(1099511628211)
    }
    fn hash(s: &[u8]) -> u64 {
        s.iter()
            .fold(14695981039346656037, |h, &b| mix(h, u64::from(b)))
    }
    fn code(e: &std::io::Error) -> u64 {
        match e.raw_os_error() {
            Some(c) => c as u64,
            None if e.kind() == std::io::ErrorKind::WouldBlock => QUEUE_FULL,
            None => 999,
        }
    }
    type Driver = Driver32<u32>;
    fn submit(
        h: u64,
        d: &mut Driver,
        file: &std::fs::File,
        operation: Operation,
        buffer: &[u8],
        offset: u64,
    ) -> (u64, Option<RequestId>) {
        let request = Request {
            file: file.try_clone().unwrap(),
            buffer: buffer.to_vec(),
            continuation: 0,
            operation,
            offset,
        };
        match d.submit(request) {
            Ok(id) => (mix(mix(h, 1), id.get()), Some(id)),
            Err((e, _)) => (mix(mix(h, 2), code(&e)), None),
        }
    }
    fn completions(mut h: u64, done: &[Completion<u32>], error: u64) -> u64 {
        h = mix(mix(h, done.len() as u64), error);
        for c in done {
            h = mix(h, c.id.get());
            h = match &c.result {
                Ok(n) => mix(mix(mix(h, 1), *n as u64), 0),
                Err(e) => mix(mix(mix(h, 0), 0), code(e)),
            };
            h = mix(h, hash(&c.request.buffer));
        }
        h
    }
    fn poll(h: u64, d: &mut Driver, wait: bool) -> u64 {
        match d.poll(wait) {
            Ok(done) => completions(h, &done, 0),
            Err(PollError { error, completed }) => completions(h, &completed, code(&error)),
        }
    }
    fn pipe() -> (std::fs::File, std::fs::File) {
        let (r, w) = std::io::pipe().unwrap();
        (
            std::fs::File::from(OwnedFd::from(r)),
            std::fs::File::from(OwnedFd::from(w)),
        )
    }

    let dir = Temp::new("pulse-epoll-driver");
    let file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(true)
        .read(true)
        .write(true)
        .open(dir.path().join("data"))
        .unwrap();
    inheritable(&file);

    // The scenario, in Rust.
    let mut h: u64 = 14695981039346656037;
    let mut d = Driver::new(8).unwrap();
    let (r, mut w) = pipe();
    (h, _) = submit(h, &mut d, &r, Operation::Read, &[0; 8], 0);
    h = poll(h, &mut d, false);
    w.write_all(b"hi").unwrap();
    h = poll(h, &mut d, true);
    (h, _) = submit(h, &mut d, &r, Operation::Write, &[0], 0);
    (h, _) = submit(h, &mut d, &r, Operation::Read, &[], 0);
    (h, _) = submit(h, &mut d, &r, Operation::Read, &[0; 8], 5);
    (h, _) = submit(h, &mut d, &file, Operation::Write, b"abc", 3);
    (h, _) = submit(h, &mut d, &file, Operation::Read, &[0; 6], 0);
    h = poll(h, &mut d, false);
    let id;
    (h, id) = submit(h, &mut d, &r, Operation::Read, &[0; 4], 0);
    let id = id.unwrap();
    let cancelled = matches!((d.cancel(id), d.cancel(id)), (Ok(true), Ok(false)));
    h = mix(h, u64::from(cancelled));
    h = poll(h, &mut d, false);
    (h, _) = submit(h, &mut d, &w, Operation::Write, b"xyz", 0);
    h = poll(h, &mut d, true);
    (h, _) = submit(h, &mut d, &r, Operation::Read, &[0; 8], 0);
    h = poll(h, &mut d, true);
    h = mix(h, d.pending() as u64);
    let mut d2 = Driver::new(1).unwrap();
    (h, _) = submit(h, &mut d2, &r, Operation::Read, &[0; 8], 0);
    (h, _) = submit(h, &mut d2, &w, Operation::Write, &[0], 0);
    h = mix(h, d2.pending() as u64);
    drop(d2);
    drop(d);
    let want = h;

    let src =
        include_str!("drivers/queue_driver.probe").replace("@FD@", &file.as_raw_fd().to_string());
    agree(&readiness_scenario(&src), "scenario", PULSE_BUFFER, want);
}

/// `@vesper/pulse`'s io_uring driver against `vesper_pulse::uring::IoDriver`
/// on one scenario: a pipe read before and after data, file write and read
/// at offsets, zero length, a wrong-direction write (`EBADF` from the
/// kernel), cancellation (twice), a stream write and read, the eventfd, and
/// shutdown. Completions may split across polls differently run to run, so
/// each completion's hash is summed (order-free); submits, cancels and
/// pending counts are chained.
#[cfg(target_os = "linux")]
#[test]
fn uring_completion_driver_matches_rust() {
    use crate::driver::{Completion, Operation, PollError, Request, RequestId};
    use crate::uring::IoDriver;
    use std::io::Write;
    use std::os::fd::{AsRawFd, OwnedFd};

    fn mix(h: u64, v: u64) -> u64 {
        (h ^ v).wrapping_mul(1099511628211)
    }
    fn hash(s: &[u8]) -> u64 {
        s.iter()
            .fold(14695981039346656037, |h, &b| mix(h, u64::from(b)))
    }
    fn code(e: &std::io::Error) -> u64 {
        match e.raw_os_error() {
            Some(c) => c as u64,
            None if e.kind() == std::io::ErrorKind::WouldBlock => 1000001,
            None => 999,
        }
    }
    type Driver = IoDriver<u32>;
    struct State {
        h: u64,
        sum: u64,
    }
    fn submit(
        s: &mut State,
        d: &mut Driver,
        file: &std::fs::File,
        operation: Operation,
        buffer: &[u8],
        offset: u64,
    ) -> Option<RequestId> {
        let request = Request {
            file: file.try_clone().unwrap(),
            buffer: buffer.to_vec(),
            continuation: 0,
            operation,
            offset,
        };
        match d.submit(request) {
            Ok(id) => {
                s.h = mix(mix(s.h, 1), id.get());
                Some(id)
            }
            Err((e, _)) => {
                s.h = mix(mix(s.h, 2), code(&e));
                None
            }
        }
    }
    // A poll's error is chained only when there is one: completions may
    // take a different number of polls run to run.
    fn fold(s: &mut State, done: &[Completion<u32>], error: u64) {
        if error != 0 {
            s.h = mix(s.h, error);
        }
        for c in done {
            let mut x = mix(14695981039346656037, c.id.get());
            x = match &c.result {
                Ok(n) => mix(mix(x, 1), *n as u64),
                Err(e) => mix(mix(x, 0), code(e)),
            };
            x = mix(x, hash(&c.request.buffer));
            s.sum = s.sum.wrapping_add(x);
        }
    }
    fn poll(s: &mut State, d: &mut Driver, wait: bool) {
        match d.poll(wait) {
            Ok(done) => fold(s, &done, 0),
            Err(PollError { error, completed }) => fold(s, &completed, code(&error)),
        }
    }
    fn settle(s: &mut State, d: &mut Driver) {
        while d.pending() > 0 {
            poll(s, d, true);
        }
    }
    fn pipe() -> (std::fs::File, std::fs::File) {
        let (r, w) = std::io::pipe().unwrap();
        (
            std::fs::File::from(OwnedFd::from(r)),
            std::fs::File::from(OwnedFd::from(w)),
        )
    }

    let mut d = match Driver::new(8) {
        Ok(d) => d,
        Err(e) if uring_unavailable(&e) => {
            eprintln!("io_uring unavailable: {e}");
            return;
        }
        Err(e) => panic!("io_uring setup failed: {e}"),
    };
    let dir = Temp::new("pulse-uring-driver");
    let file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(true)
        .read(true)
        .write(true)
        .open(dir.path().join("data"))
        .unwrap();
    inheritable(&file);

    // The scenario, in Rust.
    let mut s = State {
        h: 14695981039346656037,
        sum: 0,
    };
    let (r, mut w) = pipe();
    s.h = mix(s.h, u64::from(d.eventfd().is_ok()));
    submit(&mut s, &mut d, &r, Operation::Read, &[0; 8], 0);
    poll(&mut s, &mut d, false);
    s.h = mix(s.h, d.pending() as u64);
    w.write_all(b"hi").unwrap();
    settle(&mut s, &mut d);
    submit(&mut s, &mut d, &file, Operation::Write, b"abc", 3);
    settle(&mut s, &mut d);
    submit(&mut s, &mut d, &file, Operation::Read, &[0; 6], 0);
    settle(&mut s, &mut d);
    submit(&mut s, &mut d, &file, Operation::Read, &[], 0);
    submit(&mut s, &mut d, &r, Operation::Write, &[0], 0);
    settle(&mut s, &mut d);
    let id = submit(&mut s, &mut d, &r, Operation::Read, &[0; 4], 0).unwrap();
    poll(&mut s, &mut d, false);
    let first = d.cancel(id).map_err(|e| code(&e));
    let again = d.cancel(id).map_err(|e| code(&e));
    s.h = mix(
        s.h,
        u64::from(matches!((first, again), (Ok(true), Ok(false)))),
    );
    settle(&mut s, &mut d);
    submit(&mut s, &mut d, &w, Operation::Write, b"xyz", 0);
    settle(&mut s, &mut d);
    submit(&mut s, &mut d, &r, Operation::Read, &[0; 8], 0);
    settle(&mut s, &mut d);
    submit(&mut s, &mut d, &r, Operation::Read, &[0; 8], 0);
    submit(&mut s, &mut d, &r, Operation::Read, &[0; 2], 0);
    poll(&mut s, &mut d, false);
    s.h = mix(s.h, d.pending() as u64);
    match d.shutdown() {
        Ok(done) => fold(&mut s, &done, 0),
        Err(e) => fold(&mut s, &e.completed, code(&e.error)),
    }
    let want = mix(s.h, s.sum);

    let src = include_str!("drivers/uring.probe").replace("@FD@", &file.as_raw_fd().to_string());
    agree(&src, "scenario", PULSE_BUFFER, want);
}
