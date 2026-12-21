pub mod sample;

use std::{cell::RefCell, rc::Rc};
use vesper_bench::*;
#[derive(Clone, Debug, PartialEq)]
enum Event {
    Setup(Invocation),
    Run(Arm),
    Teardown(Arm),
}
struct Case {
    arm: Arm,
    events: Rc<RefCell<Vec<Event>>>,
}
impl BenchCase for Case {
    type Input = u64;
    type Output = u64;
    type Error = String;
    fn setup(&mut self, i: Invocation) -> Result<u64, String> {
        self.events.borrow_mut().push(Event::Setup(i));
        Ok(7)
    }
    fn run(&mut self, mut n: u64) -> Result<u64, String> {
        self.events.borrow_mut().push(Event::Run(self.arm));
        for _ in 0..100 {
            n = n.wrapping_mul(1664525).wrapping_add(1013904223);
            std::hint::black_box(n);
        }
        Ok(n)
    }
    fn teardown(&mut self, _: u64) -> Result<(), String> {
        self.events.borrow_mut().push(Event::Teardown(self.arm));
        Ok(())
    }
}
#[test]
fn actual_monotonic_provider_executes_counted_setup_run_teardown_in_abba_order() {
    crate::sample::collect(
        "execution/actual_monotonic_provider_executes_counted_setup_run_teardown_in_abba_order",
        || {
            let events = Rc::new(RefCell::new(Vec::new()));
            let mut a = Case {
                arm: Arm::Baseline,
                events: events.clone(),
            };
            let mut b = Case {
                arm: Arm::Candidate,
                events: events.clone(),
            };
            let config = RunConfig {
                epochs: 6,
                warmup_epochs: 1,
                operations_per_window: 3,
                ..RunConfig::default()
            };
            let report = run_abba(config, &mut a, &mut b).unwrap();
            crate::sample::sample("provider", &(report.provider()));
            crate::sample::sample("unit", &(report.unit()));
            crate::sample::sample("provider-name", &(report.provider().as_str()));
            crate::sample::sample("unit-name", &(report.unit().as_str()));
            crate::sample::sample("calls", &(report.total_body_calls()));
            crate::sample::sample("epochs", &(report.epochs().len()));
            crate::sample::sample("pairs", &(report.pairs().len()));
            crate::sample::ordering("elapsed", &(report.elapsed_run_nanos()), &(0));
            for epoch in report.epochs() {
                crate::sample::sample("sequence", &(epoch.windows.map(|w| w.arm)));
                for w in epoch.windows {
                    crate::sample::ordering("window-duration", &w.elapsed_nanos, &0);
                    crate::sample::sample("window-operations", &w.operations);
                }
                crate::sample::sample("operations-per-arm", &(epoch.pair.operations_per_arm()));
            }
            let events = events.borrow();
            crate::sample::sample("events", &(events.len()));
            for (window, chunk) in events.as_chunks::<9>().0.iter().enumerate() {
                let arm =
                    [Arm::Baseline, Arm::Candidate, Arm::Candidate, Arm::Baseline][window % 4];
                for (i, event) in chunk[..3].iter().enumerate() {
                    if let Event::Setup(invocation) = event {
                        crate::sample::pair("setup-arm", &(invocation.arm), &(arm));
                        crate::sample::pair("operation", &(invocation.operation), &(i));
                        crate::sample::pair("warmup", &(invocation.warmup), &(window < 4));
                    }
                }
                crate::sample::pair(
                    "runs",
                    &(chunk[3..6]),
                    &(std::array::from_fn::<_, 3, _>(|_| Event::Run(arm))),
                );
                crate::sample::pair(
                    "teardowns",
                    &(chunk[6..]),
                    &(std::array::from_fn::<_, 3, _>(|_| Event::Teardown(arm))),
                );
            }
        },
    )
}
#[test]
fn invalid_configs_execute_no_callbacks() {
    crate::sample::collect("execution/invalid_configs_execute_no_callbacks", || {
        let events = Rc::new(RefCell::new(Vec::new()));
        let mut a = Case {
            arm: Arm::Baseline,
            events: events.clone(),
        };
        let mut b = Case {
            arm: Arm::Candidate,
            events: events.clone(),
        };
        for config in [
            RunConfig {
                epochs: 0,
                ..RunConfig::default()
            },
            RunConfig {
                epochs: 65,
                ..RunConfig::default()
            },
            RunConfig {
                operations_per_window: 0,
                ..RunConfig::default()
            },
            RunConfig {
                operations_per_window: 65537,
                ..RunConfig::default()
            },
            RunConfig {
                warmup_epochs: 65,
                ..RunConfig::default()
            },
            RunConfig {
                max_total_calls: 1,
                ..RunConfig::default()
            },
            RunConfig {
                max_elapsed_nanos: 0,
                ..RunConfig::default()
            },
        ] {
            crate::sample::sample("invalid", &(run_abba(config, &mut a, &mut b)));
            crate::sample::sample("events", &(events.borrow().len()));
        }
    })
}

#[test]
fn measurement_only_accepts_one_epoch_but_analysis_remains_inconclusive() {
    crate::sample::collect(
        "execution/measurement_only_accepts_one_epoch_but_analysis_remains_inconclusive",
        || {
            let events = Rc::new(RefCell::new(Vec::new()));
            let mut a = Case {
                arm: Arm::Baseline,
                events: events.clone(),
            };
            let mut b = Case {
                arm: Arm::Candidate,
                events,
            };
            let config = RunConfig {
                epochs: 1,
                warmup_epochs: 0,
                operations_per_window: 1,
                ..RunConfig::default()
            };
            let report = run_abba(config, &mut a, &mut b).unwrap();
            crate::sample::sample("calls", &(report.total_body_calls()));
            crate::sample::sample(
                "decision",
                &(analyze_pairs(report.pairs(), 0).unwrap().decision),
            );
        },
    )
}

#[test]
fn actual_callback_error_reports_correct_arm_phase_and_cleans_unrun_inputs() {
    crate::sample::collect(
        "execution/actual_callback_error_reports_correct_arm_phase_and_cleans_unrun_inputs",
        || {
            struct FailureCase {
                runs: usize,
                discards: usize,
                fail: bool,
            }
            impl BenchCase for FailureCase {
                type Input = ();
                type Output = ();
                type Error = String;
                fn setup(&mut self, _: Invocation) -> Result<(), String> {
                    Ok(())
                }
                fn run(&mut self, _: ()) -> Result<(), String> {
                    self.runs += 1;
                    if self.fail {
                        Err("target error".into())
                    } else {
                        Ok(())
                    }
                }
                fn discard(&mut self, _: ()) {
                    self.discards += 1;
                }
            }
            let mut a = FailureCase {
                runs: 0,
                discards: 0,
                fail: false,
            };
            let mut b = FailureCase {
                runs: 0,
                discards: 0,
                fail: true,
            };
            let error = run_abba(
                RunConfig {
                    epochs: 1,
                    warmup_epochs: 0,
                    operations_per_window: 2,
                    ..RunConfig::default()
                },
                &mut a,
                &mut b,
            )
            .unwrap_err();
            crate::sample::sample("display", &(error.to_string()));
            if let RunError::Candidate(failure) = error {
                crate::sample::sample("phase", &(failure.phase));
                crate::sample::sample("window", &(failure.invocation.window));
                crate::sample::sample("error", &(failure.error));
            }
            crate::sample::sample("counts", &(a.runs, b.runs, b.discards));
        },
    )
}
