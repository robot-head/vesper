pub mod observe;
use observe::Trace;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use vesper_simpulse::{
    Error, IoResult, Journal, Simulator, TaskId, TaskState, TraceEvent, WakeReason,
};

// No Clone implementation: all runs exercise moved ownership, not snapshots.
struct Owner {
    label: u64,
    drops: Arc<AtomicUsize>,
}
impl Drop for Owner {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
    }
}
fn owner(label: u64, drops: &Arc<AtomicUsize>) -> Owner {
    Owner {
        label,
        drops: drops.clone(),
    }
}

impl Trace {
    fn drop_count(&mut self, drops: &AtomicUsize) {
        self.words(&[drops.load(Ordering::SeqCst) as u64]);
    }

    fn reason(&mut self, reason: WakeReason) {
        match reason {
            WakeReason::Start => self.bytes(b"Start"),
            WakeReason::Yield => self.bytes(b"Yield"),
            WakeReason::Timer(id) => {
                self.bytes(b"Timer");
                self.words(&[id.get()]);
            }
            WakeReason::Io { completion, result } => {
                self.bytes(b"Io");
                self.words(&[completion.get()]);
                match result {
                    IoResult::Success { bytes } => {
                        self.bytes(b"Success");
                        self.words(&[bytes]);
                    }
                    IoResult::Error { code } => {
                        self.bytes(b"Error");
                        self.words(&[code as u64]);
                    }
                    IoResult::Cancelled => self.bytes(b"Cancelled"),
                }
            }
        }
    }

    fn state(&mut self, state: Option<TaskState>) {
        match state {
            Some(TaskState::WaitingIo { completion }) => {
                self.bytes(b"WaitingIo");
                self.words(&[completion.get()]);
            }
            Some(TaskState::Sleeping {
                completion,
                deadline_ns,
            }) => {
                self.bytes(b"Sleeping");
                self.words(&[completion.get(), deadline_ns]);
            }
            Some(TaskState::Running) => self.bytes(b"Running"),
            Some(TaskState::Ready) => self.bytes(b"Ready"),
            Some(TaskState::Finished) => self.bytes(b"Finished"),
            None => self.bytes(b"None"),
        }
    }

    fn error(&mut self, error: Option<Error>) {
        match error {
            Some(Error::UnknownCompletion(id)) => {
                self.bytes(b"UnknownCompletion");
                self.words(&[id.get()]);
            }
            Some(Error::TaskStillRunning(id)) => {
                self.bytes(b"TaskStillRunning");
                self.words(&[id.get()]);
            }
            Some(Error::TaskFinished(id)) => {
                self.bytes(b"TaskFinished");
                self.words(&[id.get()]);
            }
            Some(Error::ReplayMismatch { expected, .. }) => {
                self.bytes(b"ReplayMismatch");
                self.words(&[u64::from(expected.is_some())]);
            }
            Some(Error::ReplayUnconsumed { remaining }) => {
                self.bytes(b"ReplayUnconsumed");
                self.words(&[remaining as u64]);
            }
            Some(Error::UnsupportedVersion(v)) => {
                self.bytes(b"UnsupportedVersion");
                self.words(&[u64::from(v)]);
            }
            Some(Error::ForeignToken) => self.bytes(b"ForeignToken"),
            Some(Error::InvalidJournal(_)) => self.bytes(b"InvalidJournal"),
            Some(Error::ClockOverflow) => self.bytes(b"ClockOverflow"),
            Some(other) => self.bytes(format!("{other:?}").as_bytes()),
            None => self.bytes(b"None"),
        }
    }
}

fn exercise(sim: &mut Simulator<Owner>, drops: &Arc<AtomicUsize>, trace: &mut Trace) {
    for label in 0..3 {
        sim.spawn(owner(label, drops)).unwrap();
    }
    let mut events = vec![];
    for _ in 0..3 {
        let token = sim.next_task().unwrap().unwrap();
        events.push((token.task().get(), sim.now_ns(), token.reason()));
        sim.yield_task(token).unwrap();
    }
    for _ in 0..3 {
        let token = sim.next_task().unwrap().unwrap();
        events.push((token.task().get(), sim.now_ns(), token.reason()));
        let label = token.payload().label;
        sim.schedule_io(
            token,
            10 + label,
            if label == 1 {
                IoResult::Error { code: 5 }
            } else {
                IoResult::Success { bytes: label }
            },
        )
        .unwrap();
    }
    while let Some(token) = sim.next_task().unwrap() {
        events.push((token.task().get(), sim.now_ns(), token.reason()));
        drop(sim.finish(token).unwrap());
    }
    trace.words(&[u64::from(sim.is_complete())]);
    trace.bytes(&serde_json::to_vec(&events).unwrap());
    trace.bytes(sim.journal().to_json().unwrap().as_bytes());
}

#[test]
fn seeded_schedule_and_serialized_replay_are_identical() {
    let mut trace = Trace::default();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut first = Simulator::new(123);
    exercise(&mut first, &drops, &mut trace);
    let journal = Journal::from_json(&first.journal().to_json().unwrap()).unwrap();
    trace.bytes(journal.to_json().unwrap().as_bytes());
    let mut same_seed = Simulator::new(123);
    exercise(&mut same_seed, &drops, &mut trace);

    let mut replay = Simulator::replay(journal.clone()).unwrap();
    exercise(&mut replay, &drops, &mut trace);
    replay.finish_replay().unwrap();

    trace.drop_count(&drops);
    trace.verdict("seeded");
}

#[test]
fn each_fixed_runnable_task_runs_once_per_round() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(5);
    let ids = (0..8).map(|n| sim.spawn(n).unwrap()).collect::<Vec<_>>();
    for id in ids {
        trace.words(&[id.get()]);
    }
    for _ in 0..50 {
        let mut round = vec![];
        for _ in 0..8 {
            let token = sim.next_task().unwrap().unwrap();
            round.push(token.task());
            sim.yield_task(token).unwrap();
        }
        for id in round {
            trace.words(&[id.get()]);
        }
        trace.words(&[sim.now_ns()]);
    }
    trace.verdict("rounds");
}

#[test]
fn seed_changes_choices_but_does_not_change_fairness() {
    let mut trace = Trace::default();
    fn order(seed: u64) -> Vec<TaskId> {
        let mut sim = Simulator::new(seed);
        for n in 0..16 {
            sim.spawn(n).unwrap();
        }
        (0..16)
            .map(|_| {
                let token = sim.next_task().unwrap().unwrap();
                let id = token.task();
                sim.finish(token).unwrap();
                id
            })
            .collect()
    }
    for seed in [1, 2] {
        for id in order(seed) {
            trace.words(&[id.get()]);
        }
    }
    trace.verdict("seeds");
}

#[test]
fn virtual_clock_only_jumps_when_nothing_can_run() {
    let mut trace = Trace::default();
    const DAY_NS: u64 = 86_400_000_000_000;
    let mut sim = Simulator::new(8);
    sim.spawn(0).unwrap();
    sim.spawn(1).unwrap();
    let sleeping = sim.next_task().unwrap().unwrap();
    let timer = sim.sleep(sleeping, DAY_NS).unwrap();
    trace.words(&[timer.get()]);
    for _ in 0..10 {
        let runnable = sim.next_task().unwrap().unwrap();
        trace.words(&[sim.now_ns()]);
        sim.yield_task(runnable).unwrap();
    }
    let runnable = sim.next_task().unwrap().unwrap();
    trace.words(&[sim.now_ns()]);
    sim.finish(runnable).unwrap();
    let awakened = sim.next_task().unwrap().unwrap();
    trace.words(&[sim.now_ns()]);
    trace.reason(awakened.reason());
    sim.finish(awakened).unwrap();
    trace.verdict("virtual_clock");
}

#[test]
fn zero_duration_timer_is_delivered_without_clock_jump() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(8);
    sim.spawn(()).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    let timer = sim.sleep(token, 0).unwrap();
    let awakened = sim.next_task().unwrap().unwrap();
    trace.words(&[timer.get(), sim.now_ns()]);
    trace.reason(awakened.reason());
    trace.words(&[sim
        .journal()
        .events
        .iter()
        .filter(|e| matches!(e, TraceEvent::ClockAdvance { .. }))
        .count() as u64]);
    sim.finish(awakened).unwrap();
    trace.verdict("zero_timer");
}

#[test]
fn external_io_quiescence_is_not_completion_or_time_advance() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(0);
    let id = sim.spawn(42).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    let request = sim.park_io(token).unwrap();
    trace.words(&[
        request.get(),
        u64::from(sim.next_task().unwrap().is_some()),
        u64::from(sim.is_complete()),
        sim.pending_count() as u64,
        sim.now_ns(),
    ]);
    trace.state(sim.task_state(id));
    sim.complete_io(request, IoResult::Success { bytes: 42 })
        .unwrap();
    let token = sim.next_task().unwrap().unwrap();
    trace.words(&[sim.finish(token).unwrap()]);
    trace.verdict("quiescent");
}

#[test]
fn cancellation_does_not_release_io_and_success_can_win_the_race() {
    let mut trace = Trace::default();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut sim = Simulator::new(0);
    let id = sim.spawn(owner(42, &drops)).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    let request = sim.park_io(token).unwrap();
    trace.words(&[
        request.get(),
        u64::from(sim.request_cancel(id).unwrap()),
        u64::from(sim.request_cancel(id).unwrap()),
        u64::from(sim.next_task().unwrap().is_some()),
        sim.pending_count() as u64,
    ]);
    trace.drop_count(&drops);
    sim.complete_io(request, IoResult::Success { bytes: 1 })
        .unwrap();
    let token = sim.next_task().unwrap().unwrap();
    trace.words(&[u64::from(token.cancel_requested())]);
    trace.reason(token.reason());
    drop(sim.finish(token).unwrap());
    trace.drop_count(&drops);
    trace.verdict("race");
}

#[test]
fn duplicate_and_timer_completions_do_not_consume_owners() {
    let mut trace = Trace::default();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut sim = Simulator::new(0);
    sim.spawn(owner(1, &drops)).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    let timer = sim.sleep(token, 10).unwrap();
    trace.words(&[timer.get()]);
    trace.error(sim.complete_io(timer, IoResult::Cancelled).err());
    trace.words(&[sim.pending_count() as u64]);
    let token = sim.next_task().unwrap().unwrap();
    let io = sim.park_io(token).unwrap();
    sim.complete_io(io, IoResult::Cancelled).unwrap();
    trace.words(&[io.get()]);
    trace.error(sim.complete_io(io, IoResult::Cancelled).err());
    trace.drop_count(&drops);
    let token = sim.next_task().unwrap().unwrap();
    trace.reason(token.reason());
    drop(sim.finish(token).unwrap());
    trace.drop_count(&drops);
    trace.verdict("duplicate");
}

#[test]
fn manual_completion_removes_delayed_injection() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(0);
    sim.spawn(()).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    let id = sim
        .schedule_io(token, 100, IoResult::Error { code: 5 })
        .unwrap();
    sim.complete_io(id, IoResult::Success { bytes: 1 }).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    sim.finish(token).unwrap();
    trace.words(&[
        u64::from(sim.next_task().unwrap().is_some()),
        sim.now_ns(),
        sim.pending_count() as u64,
    ]);
    trace.verdict("manual");
}

#[test]
fn tokens_cannot_cross_simulators_and_errors_return_the_payload() {
    let mut trace = Trace::default();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut a = Simulator::new(0);
    let mut b = Simulator::new(0);
    let id = a.spawn(owner(42, &drops)).unwrap();
    let token = a.next_task().unwrap().unwrap();
    let failed = b.yield_task(token).unwrap_err();
    trace.error(Some(failed.error));
    trace.words(&[failed.token.payload().label, id.get()]);
    trace.state(a.task_state(id));
    trace.error(a.next_task().err());
    drop(a.finish(failed.token).unwrap());
    trace.drop_count(&drops);
    trace.verdict("tokens");
}

#[test]
fn corrupt_dispatch_batch_preserves_clock_pending_timer_and_payload() {
    let mut trace = Trace::default();
    let mut record = Simulator::new(0);
    record.spawn(()).unwrap();
    let token = record.next_task().unwrap().unwrap();
    let timer = record.sleep(token, 10).unwrap();
    let token = record.next_task().unwrap().unwrap();
    record.finish(token).unwrap();
    let mut journal = record.journal().clone();
    let last_dispatch = journal
        .events
        .iter_mut()
        .rev()
        .find(|e| matches!(e, TraceEvent::Dispatch { .. }))
        .unwrap();
    if let TraceEvent::Dispatch { at_ns, .. } = last_dispatch {
        *at_ns = 11;
    }
    let drops = Arc::new(AtomicUsize::new(0));
    let mut replay = Simulator::replay(journal).unwrap();
    let id = replay.spawn(owner(42, &drops)).unwrap();
    let token = replay.next_task().unwrap().unwrap();
    trace.words(&[timer.get(), replay.sleep(token, 10).unwrap().get()]);
    trace.error(replay.next_task().err());
    trace.words(&[replay.now_ns(), replay.pending_count() as u64]);
    trace.state(replay.task_state(id));
    trace.drop_count(&drops);
    // Repeated rejected transitions neither consume the trace nor release data.
    trace.error(replay.next_task().err());
    trace.drop_count(&drops);
    drop(replay);
    trace.drop_count(&drops);
    trace.verdict("corrupt");
}

#[test]
fn rejected_replay_transition_and_spawn_return_owned_inputs() {
    let mut trace = Trace::default();
    let mut record = Simulator::new(0);
    record.spawn(()).unwrap();
    let token = record.next_task().unwrap().unwrap();
    record.finish(token).unwrap();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut replay = Simulator::replay(record.journal().clone()).unwrap();
    replay.spawn(owner(1, &drops)).unwrap();
    let token = replay.next_task().unwrap().unwrap();
    let error = replay.yield_task(token).unwrap_err();
    trace.error(Some(error.error));
    trace.drop_count(&drops);
    drop(replay.finish(error.token).unwrap());
    replay.finish_replay().unwrap();
    let error = replay.spawn(owner(2, &drops)).unwrap_err();
    trace.error(Some(error.error));
    trace.drop_count(&drops);
    drop(error.payload);
    trace.drop_count(&drops);
    trace.verdict("rejected");
}

#[test]
fn journal_versions_unknown_fields_and_unconsumed_suffix_are_rejected() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(0);
    sim.spawn(()).unwrap();
    let journal = sim.journal().clone();
    let replay = Simulator::<()>::replay(journal.clone()).unwrap();
    trace.error(replay.finish_replay().err());
    let mut unsupported = journal;
    unsupported.version = 2;
    trace.error(Simulator::<()>::replay(unsupported).err());
    trace.error(Journal::from_json(r#"{"version":1,"seed":0,"events":[],"new_field":1}"#).err());
    trace.error(Journal::from_json("not JSON").err());
    trace.verdict("versions");
}

#[test]
fn running_task_blocks_virtual_time_progress() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(0);
    let id = sim.spawn(()).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    trace.words(&[id.get()]);
    trace.error(sim.next_task().err());
    trace.words(&[sim.now_ns()]);
    sim.finish(token).unwrap();
    trace.error(sim.request_cancel(id).err());
    trace.verdict("running");
}

#[test]
fn cancelled_io_failure_replays_without_early_release() {
    let mut trace = Trace::default();
    fn run(trace: &mut Trace, sim: &mut Simulator<()>) {
        let task = sim.spawn(()).unwrap();
        let token = sim.next_task().unwrap().unwrap();
        let completion = sim.schedule_io(token, 50, IoResult::Cancelled).unwrap();
        sim.request_cancel(task).unwrap();
        let token = sim.next_task().unwrap().unwrap();
        trace.words(&[completion.get(), sim.now_ns()]);
        trace.reason(token.reason());
        trace.words(&[u64::from(token.cancel_requested())]);
        sim.finish(token).unwrap();
    }
    let mut recording = Simulator::new(321);
    run(&mut trace, &mut recording);
    let mut replay = Simulator::replay(recording.journal().clone()).unwrap();
    run(&mut trace, &mut replay);
    replay.finish_replay().unwrap();
    trace.words(&[u64::from(replay.is_complete())]);
    trace.verdict("cancelled");
}

#[test]
fn clock_overflow_returns_the_running_owner() {
    let mut trace = Trace::default();
    let drops = Arc::new(AtomicUsize::new(0));
    let mut sim = Simulator::new(0);
    sim.spawn(owner(42, &drops)).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    sim.sleep(token, u64::MAX).unwrap();
    let token = sim.next_task().unwrap().unwrap();
    trace.words(&[sim.now_ns()]);
    let failed = sim.sleep(token, 1).unwrap_err();
    trace.error(Some(failed.error));
    trace.drop_count(&drops);
    drop(sim.finish(failed.token).unwrap());
    trace.drop_count(&drops);
    trace.verdict("overflow");
}

#[test]
fn simultaneous_due_completions_are_delivered_before_dispatch_in_id_order() {
    let mut trace = Trace::default();
    let mut sim = Simulator::new(42);
    for _ in 0..3 {
        sim.spawn(()).unwrap();
    }
    let mut ids = vec![];
    for _ in 0..3 {
        let token = sim.next_task().unwrap().unwrap();
        ids.push(
            sim.schedule_io(token, 10, IoResult::Success { bytes: 1 })
                .unwrap(),
        );
    }
    let token = sim.next_task().unwrap().unwrap();
    trace.words(&[sim.pending_count() as u64]);
    for id in ids {
        trace.words(&[id.get()]);
    }
    for event in &sim.journal().events {
        match event {
            TraceEvent::IoCompleted {
                at_ns, completion, ..
            } => {
                trace.bytes(b"IoCompleted");
                trace.words(&[*at_ns, completion.get()]);
            }
            TraceEvent::Dispatch { at_ns, .. } => {
                trace.bytes(b"Dispatch");
                trace.words(&[*at_ns]);
            }
            _ => {}
        }
    }
    trace.bytes(b"Done");
    sim.finish(token).unwrap();
    while let Some(token) = sim.next_task().unwrap() {
        sim.finish(token).unwrap();
    }
    trace.words(&[u64::from(sim.is_complete())]);
    trace.verdict("simultaneous");
}

#[test]
fn unknown_event_fields_are_not_silently_ignored() {
    let mut trace = Trace::default();
    trace.error(
        Journal::from_json(
            r#"{"version":1,"seed":0,"events":[{"Spawn":{"task":1,"at_ns":0,"extra":42}}]}"#,
        )
        .err(),
    );
    trace.verdict("unknown_fields");
}
