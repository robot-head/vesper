//! Script the production scheduler and scoped runtime through their
//! Rust-only APIs. A deterministic driver controls error and completion
//! delivery. The kernel mode uses all native drivers the host can open.
use std::fs::File;
use std::io;
use std::task::Poll;
use vesper_fiber_abi::escrow::PulseWorkerShard;
use vesper_fiber_abi::evidence::EvidenceRegistry;
use vesper_fiber_abi::pulse::NativeRuntime;
use vesper_fiber_abi::pulse::{Completed, NativeTask};
use vesper_native_encoder_tests::{fiber::Prototype, prototype};
use vesper_pulse::io_driver::Request;
use vesper_pulse::scheduler::{Driver, Finished, PollError, Scheduler};
use vesper_pulse::select::{self, AnyDriver, Preference};

/// Local fixture driver: completes reads with a fixed payload, or an error.
struct FixtureDriver {
    requests: Vec<Request<NativeTask>>,
    payload: Vec<u8>,
    error: Option<i32>,
    cancelled: bool,
    relocate_while_pending: bool,
    submitted: usize,
    completion_bytes: Option<usize>,
}

impl FixtureDriver {
    fn new(payload: &[u8]) -> Self {
        Self {
            requests: vec![],
            payload: payload.to_vec(),
            error: None,
            cancelled: false,
            relocate_while_pending: false,
            submitted: 0,
            completion_bytes: None,
        }
    }
}

impl Driver<NativeTask> for FixtureDriver {
    fn submit(
        &mut self,
        mut request: Request<NativeTask>,
    ) -> Result<(), (io::Error, Request<NativeTask>)> {
        self.submitted += 1;
        if self.relocate_while_pending {
            // The continuation is owned by the driver while I/O is pending;
            // its suspended data storage can move under that ownership.
            request.continuation.parked_mut().unwrap().relocate_data();
        }
        self.requests.push(request);
        Ok(())
    }
    fn poll(&mut self, _: bool) -> Result<Vec<Finished<NativeTask>>, PollError<NativeTask>> {
        Ok(self
            .requests
            .drain(..)
            .map(|mut request| {
                let result = if self.cancelled {
                    Err(vesper_pulse::driver::cancelled_error())
                } else if let Some(code) = self.error {
                    Err(io::Error::from_raw_os_error(code))
                } else {
                    let n = self.payload.len().min(request.buffer.len());
                    request.buffer[..n].copy_from_slice(&self.payload[..n]);
                    Ok(self.completion_bytes.unwrap_or(n))
                };
                Finished { request, result }
            })
            .collect())
    }
    fn pending(&self) -> usize {
        self.requests.len()
    }
    fn cancel_all(&mut self) -> io::Result<()> {
        self.cancelled = true;
        Ok(())
    }
}

fn drain<D: Driver<NativeTask>>(s: &mut Scheduler<NativeTask, D>) {
    while !s.is_idle() {
        s.tick(true).unwrap();
    }
    while let Some(bytes) = s.take_completed() {
        let c = Completed::decode(&bytes).unwrap();
        let inbox = &c.data[prototype::INBOX..][..prototype::READ_LEN as usize];
        println!(
            "done {} {} {} {:x} {inbox:?}",
            c.status,
            c.result,
            c.word(0),
            c.word(1)
        );
    }
    while let Some(f) = s.take_failure() {
        println!("{f}");
    }
}

fn kernel(entries: u32, arg: u64) -> super::Result<()> {
    let mut drivers = Vec::new();
    for &kind in select::host_order() {
        match AnyDriver::<NativeTask>::start(kind, entries) {
            Ok(d) => drivers.push((kind, d)),
            Err(_) => println!("unavailable {kind}"),
        }
    }
    let _ = select::open::<NativeTask>(entries, Preference::Auto).map_err(|e| e.to_string())?;
    let proto = Prototype::load();
    let (ev, _) = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    for (kind, driver) in drivers {
        println!("driver {kind}");
        let mut s = Scheduler::new(driver);
        for file in [File::open("packet")?, vesper_fiber_abi::pulse::null_file()?] {
            s.spawn(NativeTask::new(
                proto.spawn_pulse_read(arg, ev.clone())?,
                Some(file),
            ));
            drain(&mut s);
        }
    }
    Ok(())
}

fn fixture(
    entry: &str,
    delivery: &str,
    ticks: usize,
    cancels: usize,
    args: &[&str],
) -> super::Result<()> {
    let mut driver = FixtureDriver::new(&std::fs::read("packet")?);
    match delivery {
        "read" => (),
        "move" => driver.relocate_while_pending = true,
        other if other.starts_with("error=") => {
            driver.error = Some(other["error=".len()..].parse()?)
        }
        other if other.starts_with("bytes=") => {
            driver.completion_bytes = Some(other["bytes=".len()..].parse()?)
        }
        _ => return Err("unknown delivery".into()),
    }
    let mut s = Scheduler::new(driver);
    let proto = Prototype::load();
    let mut registry = EvidenceRegistry::new();
    let (ev, clock) = prototype::pulse_read_evidence(&mut registry)?;
    for arg in args {
        let arg = arg.parse()?;
        let fiber = match entry {
            "pulse" | "missing" => proto.spawn_pulse_read(arg, ev.clone())?,
            "nested" => proto.spawn_nested(arg, prototype::nested_evidence(&mut registry)?)?,
            _ => return Err("unknown scheduler entry".into()),
        };
        let file = if entry == "pulse" {
            Some(vesper_fiber_abi::pulse::null_file()?)
        } else {
            None
        };
        s.spawn(NativeTask::new(fiber, file));
    }
    for _ in 0..ticks {
        s.tick(false).unwrap();
    }
    let driver = s.driver();
    println!("before {} {}", driver.submitted, driver.pending());
    for _ in 0..cancels {
        s.cancel_all()?;
    }
    drain(&mut s);
    // SAFETY: ev owns the clock and all fibers have stopped.
    println!("after {} {}", s.driver().submitted, unsafe { *clock });
    Ok(())
}

fn worker(slots: usize, width: usize, error: i32, steps: &[&str]) -> super::Result<()> {
    thread_local! {
        static REAPED: std::cell::RefCell<Vec<(u8,u64)>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let mut driver = FixtureDriver::new(&[0; prototype::READ_LEN as usize]);
    if error != 0 {
        driver.error = Some(error);
    }
    let shard = PulseWorkerShard::admit_batch(1, slots, slots, width).ok_or("admission")?;
    let mut runtime = NativeRuntime::with_escrow(driver, shard);
    let proto = Prototype::load();
    let (ev, _) = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    let mut tokens = Vec::new();
    let mut ids = Vec::new();
    let mut owner = None;
    for &step in steps {
        let (op, value) = step.split_once('=').unwrap_or((step, ""));
        match op {
            "batch" => {
                if owner.is_none() {
                    owner = Some((
                        proto.spawn_pulse_read(1, ev.clone())?,
                        Some(vesper_fiber_abi::pulse::null_file()?),
                    ));
                }
                let mut prepared = false;
                let acquired = runtime.spawn_with_escrow_batch(
                    &mut owner,
                    value.parse()?,
                    |payload, first| {
                        println!("compensate {} {first}", payload[0]);
                        if std::mem::replace(&mut payload[0], 1) == 0 {
                            Poll::Pending
                        } else {
                            Poll::Ready(())
                        }
                    },
                    |_, bytes| {
                        prepared = true;
                        bytes[0] = 0;
                    },
                );
                print!("batch {prepared} {} ", owner.is_some());
                if let Some((id, token)) = acquired {
                    println!("{}", token.operations());
                    ids.push(id);
                    tokens.push(token);
                } else {
                    println!("none");
                }
            }
            "group" => {
                for index in 0..value.parse::<usize>()? {
                    let fiber = proto.spawn_pulse_read(index as u64, ev.clone())?;
                    let (id, token) = runtime
                        .spawn_with_escrow(
                            &mut Some((fiber, Some(vesper_fiber_abi::pulse::null_file()?))),
                            |payload, cqe| {
                                REAPED.with_borrow_mut(|pairs| pairs.push((payload[0], cqe)));
                                Poll::Ready(())
                            },
                            |_, bytes| bytes[0] = index as u8,
                        )
                        .ok_or("no group slot")?;
                    tokens.push(token);
                    ids.push(id);
                }
            }
            "one" => println!(
                "single {}",
                tokens.last().ok_or("no ticket")?.complete(value.parse()?)
            ),
            "at" => {
                let (idx, answer) = value.split_once(':').ok_or("ticket:result")?;
                println!(
                    "at {}",
                    tokens
                        .last()
                        .ok_or("no ticket")?
                        .complete_at(idx.parse()?, answer.parse()?)
                );
            }
            "reverse" => {
                for (i, token) in tokens.iter().enumerate().rev().skip(value.parse()?) {
                    println!(
                        "reverse {i} {} {}",
                        token.complete(i as u64),
                        token.complete(i as u64)
                    );
                }
            }
            "tick" | "until" => {
                for _ in 0..value.parse::<usize>()? {
                    if op == "until" && runtime.live().is_empty() {
                        break;
                    }
                    runtime.tick(false).unwrap();
                }
                println!(
                    "tick {} {}",
                    runtime.live().len(),
                    runtime.pending_reapers()
                );
            }
            "cancel" => runtime.cancel()?,
            "drain" | "shutdown" | "wait" => {
                let budget = value.parse()?;
                let result = if op == "drain" {
                    runtime.drain(budget, false)
                } else {
                    runtime.shutdown(budget, op == "wait")
                };
                // The ring rotates while waiting for terminal completions.
                // Its order is private, so expose the full set per drain.
                REAPED.with_borrow_mut(|pairs| {
                    pairs.sort_unstable();
                    for (payload, cqe) in pairs.drain(..) {
                        println!("reap {payload} {cqe}");
                    }
                });
                match result {
                    Err(retry) => {
                        runtime = retry.runtime;
                        println!(
                            "retry {} {}",
                            runtime.live().len(),
                            runtime.pending_reapers()
                        );
                    }
                    Ok(done) => {
                        println!("finished {} {}", done.records.len(), done.failures.len());
                        for record in done.records {
                            println!(
                                "record {:?} {} {}",
                                ids.iter().position(|id| *id == record.fiber_id),
                                record.status,
                                record.cancelled.is_some()
                            );
                        }
                        return Ok(());
                    }
                }
            }
            _ => return Err("unknown worker action".into()),
        }
    }
    Err("runtime not drained".into())
}

pub fn inspect(args: &[&str]) -> super::Result<()> {
    match args {
        ["kernel", entries, arg] => kernel(entries.parse()?, arg.parse()?),
        ["fixture", entry, delivery, ticks, cancels, inputs @ ..] => {
            fixture(entry, delivery, ticks.parse()?, cancels.parse()?, inputs)
        }
        ["worker", slots, width, error, steps @ ..] => {
            worker(slots.parse()?, width.parse()?, error.parse()?, steps)
        }
        _ => Err("unknown scheduler request".into()),
    }
}
