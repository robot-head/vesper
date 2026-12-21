//! An outside event loop (a GLib main context, another reactor) can wait on
//! a driver's pollable descriptor instead of blocking in `poll(true)`: it
//! turns readable when a completion is due and quiet again once harvested.
//! Runs on every Unix driver this host can start.
#![cfg(unix)]
pub mod observe;
use observe::Trace;
use std::{
    fs::File,
    io::{self, Write},
    os::fd::{AsRawFd, BorrowedFd},
};
use vesper_pulse::driver::{CompletionDriver, DriverKind, Operation, Request};
use vesper_pulse::select::{AnyDriver, SelectError, host_order};

const ENTRIES: u32 = 16;
const HARVEST_ROUNDS: usize = 4;
const HARVEST_MS: i32 = 1_000;
const SETTLE_MS: i32 = 50;
const WAKE_MS: i32 = 5_000;
const PAYLOAD: &[u8] = b"ping";
const READ: u32 = 7;
const CANCEL: u32 = 8;

fn drivers() -> Vec<AnyDriver<u32>> {
    let mut out = vec![];
    for &kind in host_order() {
        match AnyDriver::start(kind, ENTRIES) {
            Ok(d) => out.push(d),
            Err(SelectError::Unavailable(s)) if kind == DriverKind::IoUring => {
                eprintln!("skipping io_uring on this host: {}", s.error);
            }
            Err(e) => panic!("{kind} failed to start: {e}"),
        }
    }
    out
}

/// poll(2) the descriptor for readability with a timeout in milliseconds.
fn readable(fd: BorrowedFd<'_>, timeout_ms: i32) -> bool {
    let mut p = libc::pollfd {
        fd: fd.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
    };
    // SAFETY: one live pollfd.
    let n = unsafe { libc::poll(&mut p, 1, timeout_ms) };
    assert!(n >= 0, "poll: {}", io::Error::last_os_error());
    n == 1 && p.revents & libc::POLLIN != 0
}

fn pipe() -> (File, File) {
    let (r, w) = io::pipe().unwrap();
    (
        File::from(std::os::fd::OwnedFd::from(r)),
        File::from(std::os::fd::OwnedFd::from(w)),
    )
}

/// Harvest what is due without blocking; an outside loop may wake
/// spuriously, so allow a few empty rounds.
fn harvest(d: &mut AnyDriver<u32>) -> Vec<(u32, io::Result<usize>, Vec<u8>)> {
    let mut out = vec![];
    for _ in 0..HARVEST_ROUNDS {
        for c in d.poll(false).unwrap() {
            out.push((c.request.continuation, c.result, c.request.buffer));
        }
        if !out.is_empty() {
            break;
        }
        let fd = d.pollable_fd().unwrap();
        readable(fd, HARVEST_MS);
    }
    out
}

#[test]
fn the_pollable_descriptor_wakes_an_outside_loop_for_each_completion() {
    let mut trace = Trace::default();
    let drivers = drivers();
    trace.words(&[drivers.len() as u64]);
    for mut d in drivers {
        trace.bytes(d.kind().name().as_bytes());
        let kind = d.kind();
        eprintln!("pollable descriptor on {kind}");
        let fd = d.pollable_fd().unwrap().as_raw_fd();
        trace.words(&[fd as u64]);
        // Settle any wake-up from registration.
        let _ = d.poll(false).unwrap();
        let (r, mut w) = pipe();
        d.submit(Request {
            file: r,
            buffer: vec![0; PAYLOAD.len()],
            continuation: READ,
            operation: Operation::Read,
            offset: 0,
        })
        .map_err(|(e, _)| e)
        .unwrap();
        trace.words(&[u64::from(d.has_ready())]);
        // No poll between submit and the wait: the driver must already have
        // handed the request to the kernel.
        trace.words(&[u64::from(readable(d.pollable_fd().unwrap(), SETTLE_MS))]);
        w.write_all(PAYLOAD).unwrap();
        trace.words(&[u64::from(readable(d.pollable_fd().unwrap(), WAKE_MS))]);
        let got = harvest(&mut d);
        trace.words(&[got.len() as u64]);
        for (id, result, buffer) in got {
            trace.words(&[u64::from(id), result.unwrap() as u64]);
            trace.bytes(&buffer);
        }
        trace.words(&[
            u64::from(readable(d.pollable_fd().unwrap(), SETTLE_MS)),
            d.pending() as u64,
        ]);
        // A cancellation is a completion too: it must wake the loop
        // without a poll in between.
        let (r, _w) = pipe();
        let id = d
            .submit(Request {
                file: r,
                buffer: vec![0; PAYLOAD.len()],
                continuation: CANCEL,
                operation: Operation::Read,
                offset: 0,
            })
            .map_err(|(e, _)| e)
            .unwrap();
        trace.words(&[u64::from(d.cancel(id).unwrap())]);
        let immediate = d.has_ready();
        trace.words(&[u64::from(immediate)]);
        if !immediate {
            trace.words(&[u64::from(readable(d.pollable_fd().unwrap(), WAKE_MS))]);
        }
        let got = harvest(&mut d);
        trace.words(&[got.len() as u64]);
        for (id, _, _) in got {
            trace.words(&[u64::from(id)]);
        }
        trace.words(&[d.pending() as u64]);
    }
    trace.verdict("readiness");
}

#[test]
fn completions_finished_at_submission_are_reported_by_has_ready() {
    let mut trace = Trace::default();
    let drivers = drivers();
    trace.words(&[drivers.len() as u64]);
    for mut d in drivers {
        trace.bytes(d.kind().name().as_bytes());
        let (r, _w) = pipe();
        // A zero-length read completes without waiting for readiness.
        d.submit(Request {
            file: r,
            buffer: vec![],
            continuation: 1,
            operation: Operation::Read,
            offset: 0,
        })
        .map_err(|(e, _)| e)
        .unwrap();
        // The readiness drivers finish it at submission: the descriptor
        // never fires for it, so `has_ready` must say so. io_uring posts it
        // to the ring like any other completion.
        trace.words(&[u64::from(d.has_ready())]);
        let got = harvest(&mut d);
        trace.words(&[got.len() as u64]);
        for (id, result, _) in got {
            trace.words(&[u64::from(id), result.unwrap() as u64]);
        }
        trace.words(&[d.pending() as u64, u64::from(d.has_ready())]);
    }
    trace.verdict("empty");
}
