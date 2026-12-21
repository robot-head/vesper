//! Both ABIs expose the same register samples and floating-point frame.
use super::{
    FiberContext, Outcome, Parked, Resumption, evidence, exit, parked, request_yield, spawn,
    support, vesper_fiber_park,
};
use std::fmt::Write as _;
use vesper_fiber_abi::fiber::Exit;
use vesper_fiber_abi::fpenv::{self, Rounding};

pub(super) fn registers(host_mismatches: u64, finished: &[Exit]) {
    let mut log = format!("{host_mismatches}\n{}\n", finished.len());
    for e in finished {
        writeln!(log, "{}\n{}\n{}", e.status, e.word(0), e.word(1)).unwrap();
    }
    support::verdict("callee_saved_registers_survive_interleaved_switches", &log);
}

fn code(r: Rounding) -> u64 {
    match r {
        Rounding::Nearest => 0,
        Rounding::Down => 1,
        Rounding::Up => 2,
        Rounding::TowardZero => 3,
    }
}

/// Data words (128-byte frame): [0] rounding at start, [1] flags at start, then per resume:
/// [2] rounding, [3] flags seen, [4] 1/3 bits, [5] -1/3 bits (resume 1),
/// [6..10) resume 2. `arg` 1: round up and raise inexact; otherwise round down
/// and raise divide-by-zero.
unsafe extern "C" fn fp_entry(ctx: *mut FiberContext, arg: u64) -> u64 {
    // SAFETY: running context, 128-byte data frame, evidence slot 0.
    unsafe {
        let mut base = (*ctx).data_base as *mut u64;
        *base = code(fpenv::current().rounding());
        *base.add(1) = u64::from(fpenv::exception_flags());
        if arg == 1 {
            fpenv::set_rounding(Rounding::Up);
            std::hint::black_box(fpenv::div_bits(1.0, 3.0));
        } else {
            fpenv::set_rounding(Rounding::Down);
            std::hint::black_box(fpenv::div_bits(1.0, 0.0));
        }
        for i in 0..2 {
            request_yield(ctx);
            let signal = vesper_fiber_park(ctx);
            if signal.is_null() {
                return exit::ABI_VIOLATION;
            }
            base = (*signal).data_base as *mut u64;
            let out = base.add(2 + 4 * i);
            *out = code(fpenv::current().rounding());
            *out.add(1) = u64::from(fpenv::exception_flags());
            let (third, neg_third) = fpenv::rounding_fingerprint();
            *out.add(2) = third;
            *out.add(3) = neg_third;
            // Leave only this fiber's original flag behind for the next park.
            fpenv::clear_exception_flags();
            if arg == 1 {
                std::hint::black_box(fpenv::div_bits(1.0, 3.0));
            } else {
                std::hint::black_box(fpenv::div_bits(1.0, 0.0));
            }
        }
        exit::COMPLETE
    }
}

pub(super) fn floating_point() {
    let ev = evidence();
    let saved = fpenv::current();
    let nearest = fpenv::rounding_fingerprint();

    // SAFETY: until the restore below the host runs only integer code and
    // the asm arithmetic in `fpenv`.
    unsafe { fpenv::set_rounding(Rounding::TowardZero) };
    fpenv::clear_exception_flags();
    let mut ks: Vec<Option<Parked>> = [1u64, 2]
        .iter()
        .map(|&a| Some(parked(spawn(fp_entry, a, &ev).start())))
        .collect();
    let mut host_modes = vec![fpenv::current().rounding()];
    let mut host_flags = vec![fpenv::exception_flags()];
    let mut done = vec![];
    while ks.iter().any(Option::is_some) {
        for k in ks.iter_mut() {
            let Some(p) = k.take() else { continue };
            let evidence = p.request().evidence;
            match p.resume(Resumption::value(evidence, 0)).unwrap() {
                Outcome::Parked(next) => *k = Some(next),
                Outcome::Exited(e) => done.push(e),
            }
            host_modes.push(fpenv::current().rounding());
            host_flags.push(fpenv::exception_flags());
        }
    }
    // SAFETY: restoring the test thread's environment.
    unsafe { fpenv::install(saved) };
    fpenv::clear_exception_flags();

    // The observations begin after the native floating-point environment
    // is restored. No formatting or process launch happens on a fiber.
    const SAVED_WORDS: usize = 2;
    const RESUME_WORDS: usize = 4;
    const RESUMES: usize = 2;
    let mut log = format!(
        "{:?}\n{:?}\n",
        saved.control(),
        fpenv::FpEnv::DEFAULT.control()
    );
    writeln!(
        log,
        "{}\n{}\n{}\n{}",
        nearest.0,
        nearest.1,
        fpenv::FLAG_INEXACT,
        fpenv::FLAG_DIVIDE_BY_ZERO
    )
    .unwrap();
    writeln!(log, "{}", host_modes.len()).unwrap();
    for mode in host_modes {
        writeln!(log, "{}", code(mode)).unwrap();
    }
    writeln!(log, "{}", host_flags.len()).unwrap();
    for flag in host_flags {
        writeln!(log, "{flag}").unwrap();
    }
    writeln!(log, "{}", done.len()).unwrap();
    for e in &done {
        writeln!(log, "{}", e.status).unwrap();
        for index in 0..SAVED_WORDS + RESUME_WORDS * RESUMES {
            writeln!(log, "{}", e.word(index)).unwrap();
        }
    }
    support::verdict(
        "fp_rounding_and_status_flags_are_owned_by_each_context",
        &log,
    );
}
