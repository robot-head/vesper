//! Feed exactly the same spawn and yield stream to the host scheduler and SimPulse.
pub mod observe;
use observe::Trace;
use std::io;
const NO_VICTIM: u64 = u64::MAX;
use vesper_pulse::{
    driver::{Completion, CompletionDriver, DriverKind, PollError, Rejected, Request, RequestId},
    pool::{Pool, PoolConfig, Spawner},
    scheduler::{Event, Resume, Step},
};
use vesper_simpulse::Workers;

// Never touch the host clock or require io_uring in a sandbox.
struct NoIo;
impl<T> CompletionDriver<T> for NoIo {
    fn kind(&self) -> DriverKind {
        DriverKind::Epoll
    }
    fn pending(&self) -> usize {
        0
    }
    fn submit(&mut self, _: Request<T>) -> Result<RequestId, Rejected<T>> {
        unreachable!()
    }
    fn cancel(&mut self, _: RequestId) -> io::Result<bool> {
        unreachable!()
    }
    fn cancel_all(&mut self) -> io::Result<()> {
        Ok(())
    }
    fn poll(&mut self, _: bool) -> Result<Vec<Completion<T>>, PollError<T>> {
        Ok(vec![])
    }
}

const CHILDREN: usize = 93;
const YIELDS: usize = 7;
const PIN_INTERVAL: usize = 5;
const SEEDS: u64 = 16;
const MAX_IDLE: usize = 1024;
const BACKLOG: usize = 12;

struct Job {
    spawn: Option<Spawner<Job>>,
    left: usize,
}

fn job() -> Job {
    Job {
        spawn: None,
        left: YIELDS,
    }
}

impl Resume for Job {
    fn resume(mut self, _: Event) -> Step<Self> {
        if let Some(spawn) = self.spawn.take() {
            for i in 0..CHILDREN {
                if i.is_multiple_of(PIN_INTERVAL) {
                    spawn.spawn_pinned(0, job()).ok().unwrap();
                } else {
                    spawn.spawn(job()).ok().unwrap();
                }
            }
        }
        if self.left == 0 {
            return Step::Complete(Vec::new());
        }
        self.left -= 1;
        Step::Yield(self)
    }
}

#[test]
fn seeded_pulse_and_simpulse_match_every_dispatch() {
    let mut trace = Trace::default();
    for workers in [1, 2, 5, 8] {
        for seed in 0..SEEDS {
            for slot in [false, true] {
                let pool = Pool::new(PoolConfig::new(workers).seed(seed).lifo_slot(slot)).unwrap();
                let spawn = pool.spawner();
                let mut sim = Workers::new(seed, workers as u64);
                let root = spawn
                    .spawn_pinned(
                        0,
                        Job {
                            spawn: Some(spawn.clone()),
                            ..job()
                        },
                    )
                    .ok()
                    .unwrap()
                    .get();
                trace.words(&[
                    workers as u64,
                    seed,
                    u64::from(slot),
                    root,
                    sim.spawn(0, true, false),
                ]);
                for _ in 0..BACKLOG {
                    trace.words(&[spawn.spawn(job()).ok().unwrap().get(), sim.inject()]);
                }
                let host = pool.run_seeded(|_| Ok(NoIo)).unwrap();
                let mut left = vec![YIELDS + 1; CHILDREN + BACKLOG + 1];
                let mut first = true;
                trace.words(&[host.trace.len() as u64]);
                for entry in host.trace {
                    let d = (0..MAX_IDLE)
                        .map(|_| sim.next())
                        .find(|d| d.task != 0)
                        .expect("lost runnable job");
                    trace.words(&[
                        entry.fiber.get(),
                        entry.worker as u64,
                        entry.stolen_from.map_or(NO_VICTIM, |w| w as u64),
                        d.task,
                        d.worker,
                        d.stolen,
                        d.victim,
                    ]);
                    if d.task == root && first {
                        first = false;
                        for i in 0..CHILDREN {
                            sim.spawn(0, i.is_multiple_of(PIN_INTERVAL), slot);
                        }
                    }
                    let n = &mut left[d.task as usize - 1];
                    *n -= 1;
                    trace.words(&[u64::from(sim.retire(*n != 0))]);
                }
                trace.words(&[host.workers.len() as u64]);
                for worker in host.workers {
                    trace.words(&[worker.stolen]);
                }
            }
        }
    }
    trace.verdict("host_workers");
}
