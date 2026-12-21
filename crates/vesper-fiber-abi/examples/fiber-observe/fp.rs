//! A native ABI entry probes real arithmetic on each resume. It reloads
//! the data pointer from the resume signal after every context switch.
use std::any::Any;
use std::io;
use std::rc::Rc;
use vesper_fiber_abi::abi::{EFFECT_ASYNC, OP_YIELD};
use vesper_fiber_abi::abi::{FLAG_FP_ENV_SAVED, FiberContext, ParkRequest, exit};
use vesper_fiber_abi::evidence::{EvidenceRegistry, EvidenceVector, Installation};
use vesper_fiber_abi::fiber::vesper_fiber_park;
use vesper_fiber_abi::fpenv::{self, Rounding};
use vesper_fiber_abi::pulse::{Completed, NativeTask};
use vesper_fiber_abi::{Fiber, FiberConfig};
use vesper_pulse::io_driver::Request;
use vesper_pulse::scheduler::{Driver, Finished, PollError, Scheduler};

fn code(r: Rounding) -> u64 {
    match r {
        Rounding::Nearest => 0,
        Rounding::Down => 1,
        Rounding::Up => 2,
        Rounding::TowardZero => 3,
    }
}

const PARKS: usize = 2;
const PER_RESUME: usize = 3;
const RECORD_WORDS: usize = 1 + PARKS * PER_RESUME;
const UP: u64 = 1;
const DOWN: u64 = 2;

/// Native fiber entry written in Rust against the ABI: records the
/// environment it starts with, installs its own rounding mode (`arg`: 1 = up,
/// otherwise down), parks twice, and records what it observes after each
/// resume. Data words: `[start, (rounding, 1/3 bits, -1/3 bits) per resume]`.
unsafe extern "C" fn fp_entry(ctx: *mut FiberContext, arg: u64) -> u64 {
    // SAFETY: `ctx` is the running context handed to this entry; the data
    // frame has RECORD_WORDS words; slot 0 of the evidence vector exists.
    unsafe {
        let mut base = (*ctx).data_base as *mut u64;
        *base = code(fpenv::current().rounding());
        fpenv::set_rounding(if arg == UP {
            Rounding::Up
        } else {
            Rounding::Down
        });
        let identity = (*(*(*ctx).evidence).slots).identity;
        for i in 0..PARKS {
            (*ctx).park = ParkRequest {
                evidence: identity,
                op: OP_YIELD,
                ..Default::default()
            };
            let signal = vesper_fiber_park(ctx);
            if signal.is_null() {
                return exit::ABI_VIOLATION;
            }
            base = (*signal).data_base as *mut u64;
            let (third, neg_third) = fpenv::rounding_fingerprint();
            *base.add(1 + PER_RESUME * i) = code(fpenv::current().rounding());
            *base.add(2 + PER_RESUME * i) = third;
            *base.add(3 + PER_RESUME * i) = neg_third;
        }
        (*ctx).result = 0;
        exit::COMPLETE
    }
}

fn spawn(arg: u64, evidence: &Rc<EvidenceVector>) -> Fiber {
    let code: Rc<dyn Any> = Rc::new(());
    // SAFETY: `fp_entry` is static code following the entry contract.
    unsafe {
        Fiber::new(
            fp_entry,
            arg,
            evidence.clone(),
            code,
            FiberConfig {
                data_bytes: RECORD_WORDS * size_of::<u64>(),
                ..Default::default()
            },
        )
    }
    .unwrap()
}

struct NoIo;
impl Driver<NativeTask> for NoIo {
    fn submit(&mut self, r: Request<NativeTask>) -> Result<(), (io::Error, Request<NativeTask>)> {
        Err((io::Error::other("no I/O"), r))
    }
    fn poll(&mut self, _: bool) -> Result<Vec<Finished<NativeTask>>, PollError<NativeTask>> {
        Ok(vec![])
    }
    fn pending(&self) -> usize {
        0
    }
    fn cancel_all(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub fn inspect(modes: &[&str]) -> super::Result<()> {
    let mut registry = EvidenceRegistry::new();
    let evidence = Rc::new(
        EvidenceVector::install(&mut registry, &[Installation::parking(EFFECT_ASYNC)]).unwrap(),
    );
    let fresh = spawn(UP, &evidence);
    // SAFETY: this context is live and has not yet started.
    let flags = unsafe { (*fresh.context_ptr()).flags };
    println!("saved {}", flags & FLAG_FP_ENV_SAVED != 0);
    drop(fresh);

    let saved = fpenv::current();
    let nearest = fpenv::rounding_fingerprint();
    let mut s = Scheduler::new(NoIo);
    for mode in modes {
        let argument = match *mode {
            "up" => UP,
            "down" => DOWN,
            _ => return Err("unknown rounding".into()),
        };
        s.spawn(NativeTask::new(spawn(argument, &evidence), None));
    }
    // The scheduler context runs with a non-default mode of its own.
    // SAFETY: only integer scheduler code and asm arithmetic run until the
    // restore below.
    unsafe { fpenv::set_rounding(Rounding::TowardZero) };
    let mut scheduler_modes = vec![];
    while !s.is_idle() {
        s.tick(false).unwrap();
        scheduler_modes.push(fpenv::current().rounding());
    }
    // SAFETY: restoring the test thread's original environment.
    unsafe { fpenv::install(saved) };

    println!("nearest {:x} {:x}", nearest.0, nearest.1);
    println!(
        "scheduler {scheduler_modes:?} {}",
        fpenv::current().control() == saved.control()
    );
    while let Some(bytes) = s.take_completed() {
        let done = Completed::decode(&bytes).unwrap();
        print!("status {}", done.status);
        for i in 0..RECORD_WORDS {
            print!(" {:x}", done.word(i));
        }
        println!();
    }
    println!("failure {:?}", s.take_failure());
    Ok(())
}
