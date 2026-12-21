pub mod sample;

use std::{
    cell::RefCell,
    rc::Rc,
    time::{Duration, Instant},
};
use vesper_bench::*;
#[derive(Default)]
struct State {
    events: Vec<&'static str>,
    setups: usize,
    runs: usize,
    teardowns: usize,
    discards: usize,
    after: usize,
}
type Shared = Rc<RefCell<State>>;
/// Spins until `Instant` (the harness's `InstantClock`) visibly advances, so a
/// measured window that encloses this body can never read zero. A trivial body
/// can finish inside one tick of a coarse clock (seen on Windows MSVC CI),
/// which the harness correctly rejects as `Error::ZeroDuration`.
fn busy_until_clock_advances() {
    let start = Instant::now();
    while start.elapsed() < Duration::from_micros(1) {
        std::hint::spin_loop();
    }
}
struct Case {
    state: Shared,
    fail_run: bool,
    fail_teardown: bool,
}
impl BenchCase for Case {
    type Input = usize;
    type Output = usize;
    type Error = &'static str;
    fn setup(&mut self, _: Invocation) -> Result<usize, Self::Error> {
        let mut s = self.state.borrow_mut();
        s.events.push("setup");
        s.setups += 1;
        Ok(s.setups)
    }
    fn run(&mut self, input: usize) -> Result<usize, Self::Error> {
        let mut s = self.state.borrow_mut();
        s.events.push("run");
        s.runs += 1;
        if self.fail_run && s.runs == 2 {
            Err("body")
        } else {
            busy_until_clock_advances();
            Ok(std::hint::black_box(input))
        }
    }
    fn teardown(&mut self, _: usize) -> Result<(), Self::Error> {
        let mut s = self.state.borrow_mut();
        s.events.push("teardown");
        s.teardowns += 1;
        if self.fail_teardown {
            Err("cleanup")
        } else {
            Ok(())
        }
    }
    fn discard(&mut self, _: usize) {
        let mut s = self.state.borrow_mut();
        s.events.push("discard");
        s.discards += 1;
    }
}
struct Observer {
    state: Shared,
    fail_before: bool,
    fail_after: bool,
    completions: Vec<WindowCompletion>,
}
impl WindowObserver for Observer {
    type Token = Invocation;
    type Observation = usize;
    type Error = &'static str;
    fn before_window(&mut self, i: Invocation, n: usize) -> Result<Invocation, Self::Error> {
        crate::sample::sample("before-operations", &(n));
        self.state.borrow_mut().events.push("before");
        if self.fail_before {
            Err("before")
        } else {
            Ok(i)
        }
    }
    fn after_window(&mut self, i: Invocation, c: WindowCompletion) -> Result<usize, Self::Error> {
        crate::sample::pair("after-identity", &(i), &(c.invocation));
        let mut s = self.state.borrow_mut();
        s.events.push("after");
        s.after += 1;
        self.completions.push(c);
        if self.fail_after {
            Err("after")
        } else {
            Ok(s.after)
        }
    }
}
fn config() -> RunConfig {
    RunConfig {
        epochs: 2,
        warmup_epochs: 1,
        operations_per_window: 3,
        ..RunConfig::default()
    }
}
fn case(s: &Shared) -> Case {
    Case {
        state: s.clone(),
        fail_run: false,
        fail_teardown: false,
    }
}
fn observer(s: &Shared) -> Observer {
    Observer {
        state: s.clone(),
        fail_before: false,
        fail_after: false,
        completions: Vec::new(),
    }
}
#[test]
fn actual_abba_hooks_have_identity_counts_and_untimed_setup_cleanup_order() {
    crate::sample::collect(
        "observations/actual_abba_hooks_have_identity_counts_and_untimed_setup_cleanup_order",
        || {
            let s = Shared::default();
            let mut o = observer(&s);
            let run = run_abba_observed(config(), &mut case(&s), &mut case(&s), &mut o).unwrap();
            crate::sample::sample("observations", &(run.observations().len()));
            crate::sample::sample("pairs", &(run.report().pairs().len()));
            let (report, windows) = run.into_parts();
            crate::sample::sample("calls", &(report.total_body_calls()));
            for (n, w) in windows.iter().enumerate() {
                crate::sample::pair("epoch", &(w.invocation.epoch), &(n / 4));
                crate::sample::pair("window", &(w.invocation.window), &(n % 4));
                crate::sample::pair(
                    "arm",
                    &(w.invocation.arm),
                    &([Arm::Baseline, Arm::Candidate, Arm::Candidate, Arm::Baseline][n % 4]),
                );
                crate::sample::pair("warmup", &(w.invocation.warmup), &(n < 4));
                crate::sample::pair("observation", &(w.observation), &(n + 1));
                crate::sample::pair("invocation", &(w.completion.invocation), &(w.invocation));
                crate::sample::sample("planned", &(w.completion.planned_operations));
                crate::sample::sample("attempted", &(w.completion.attempted_operations));
                crate::sample::sample("successful", &(w.completion.successful_operations));
                crate::sample::sample("body", &(w.completion.body));
                crate::sample::sample("clock", &(w.completion.clock));
            }
            let expected = [
                "setup", "setup", "setup", "before", "run", "run", "run", "after", "teardown",
                "teardown", "teardown",
            ];
            for window in s.borrow().events.chunks_exact(expected.len()) {
                crate::sample::pair("events", &(window), &(expected));
            }
        },
    )
}
#[test]
fn before_failure_discards_all_prepared_without_body_or_after() {
    crate::sample::collect(
        "observations/before_failure_discards_all_prepared_without_body_or_after",
        || {
            let s = Shared::default();
            let mut o = observer(&s);
            o.fail_before = true;
            let e = run_abba_observed(config(), &mut case(&s), &mut case(&s), &mut o).unwrap_err();
            if let ObservedRunError::Observer {
                error,
                cleanup_errors,
                completion,
            } = e
            {
                crate::sample::sample("phase", &(error.phase, cleanup_errors, completion));
            };
            let s = s.borrow();
            crate::sample::sample(
                "counts",
                &(s.setups, s.runs, s.after, s.discards, s.teardowns),
            );
        },
    )
}
#[test]
fn after_failure_retains_completion_and_cleans_all_outputs() {
    crate::sample::collect(
        "observations/after_failure_retains_completion_and_cleans_all_outputs",
        || {
            let s = Shared::default();
            let mut o = observer(&s);
            o.fail_after = true;
            let e = run_abba_observed(config(), &mut case(&s), &mut case(&s), &mut o).unwrap_err();
            if let ObservedRunError::Observer {
                error,
                cleanup_errors,
                completion: Some(c),
            } = e
            {
                crate::sample::sample("phase", &(error.phase));
                crate::sample::sample("errors", &(cleanup_errors));
                crate::sample::sample("successful", &(c.successful_operations));
                crate::sample::sample("body", &(c.body));
            }
            let s = s.borrow();
            crate::sample::sample("counts", &(s.runs, s.after, s.discards, s.teardowns));
        },
    )
}
#[test]
fn body_primary_retains_observer_error_and_cleanup_failures() {
    crate::sample::collect(
        "observations/body_primary_retains_observer_error_and_cleanup_failures",
        || {
            let s = Shared::default();
            let mut o = observer(&s);
            o.fail_after = true;
            let mut a = case(&s);
            a.fail_run = true;
            a.fail_teardown = true;
            let e = run_abba_observed(config(), &mut a, &mut case(&s), &mut o).unwrap_err();
            if let ObservedRunError::Run {
                error: RunError::Baseline(f),
                observer_error: Some(o),
                completion: Some(c),
            } = e
            {
                crate::sample::sample("phase", &(f.phase));
                crate::sample::sample("error", &(f.error));
                crate::sample::sample("errors", &(f.cleanup_errors));
                crate::sample::sample("observer", &(o.phase));
                crate::sample::sample("body", &(c.body));
                crate::sample::sample(
                    "operations",
                    &(
                        c.planned_operations,
                        c.attempted_operations,
                        c.successful_operations,
                    ),
                );
                crate::sample::sample("clock", &(c.clock));
            }
            let s = s.borrow();
            crate::sample::sample("counts", &(s.runs, s.after, s.discards, s.teardowns));
        },
    )
}
#[test]
fn teardown_primary_after_observer_failure_still_cleans_every_output() {
    crate::sample::collect(
        "observations/teardown_primary_after_observer_failure_still_cleans_every_output",
        || {
            let s = Shared::default();
            let mut o = observer(&s);
            o.fail_after = true;
            let mut a = case(&s);
            a.fail_teardown = true;
            let e = run_abba_observed(config(), &mut a, &mut case(&s), &mut o).unwrap_err();
            if let ObservedRunError::Run {
                error: RunError::Baseline(f),
                observer_error: Some(_),
                completion: Some(c),
            } = e
            {
                crate::sample::sample("phase", &(f.phase));
                crate::sample::sample("errors", &(f.cleanup_errors));
                // Completion is body/clock state, not a promise about later teardown.
                crate::sample::sample("body", &(c.body));
                crate::sample::sample("successful", &(c.successful_operations));
            }
            crate::sample::sample("teardowns", &(s.borrow().teardowns));
        },
    )
}
#[test]
fn invalid_config_calls_neither_observer_nor_setup() {
    crate::sample::collect(
        "observations/invalid_config_calls_neither_observer_nor_setup",
        || {
            let s = Shared::default();
            let mut o = observer(&s);
            let mut c = config();
            c.max_total_calls = 1;
            if let Err(ObservedRunError::Run { completion, .. }) =
                run_abba_observed(c, &mut case(&s), &mut case(&s), &mut o)
            {
                crate::sample::sample("completion", &completion);
            };
            crate::sample::sample("events", &(s.borrow().events.len()));
        },
    )
}
