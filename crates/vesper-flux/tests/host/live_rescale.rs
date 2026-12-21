//! Live rescaling: the worker count changes at a barrier while the job runs.
//! Keyed state moves between running workers bin by bin (nothing is read
//! back from storage, nothing restarts), and every output must equal both the
//! single-executor reference and a fixed-parallelism cluster run. Faults are
//! injected at every scheduler step around the reconfiguration.
pub mod observations;
use std::collections::BTreeMap;
use vesper_flux::*;
use vesper_loom_cas::Store;

fn l() -> Limits {
    Limits::default()
}
/// orders ⋈ customers on customer id, joined again with a region table on
/// region: the second join always re-shuffles (an exchange), so both input
/// and exchange state migrate.
fn circuit() -> Circuit {
    let mut b = CircuitBuilder::new(l()).unwrap();
    let orders = b.input(2).unwrap(); // (cust, amount)
    let customers = b.input(2).unwrap(); // (cust, region)
    let regions = b.input(2).unwrap(); // (region, tax)
    let j = b.equijoin(orders, customers, 0, 0).unwrap();
    let r = b.equijoin(j, regions, 3, 0).unwrap();
    let out = b
        .map(
            r,
            vec![Field::Column(0), Field::Column(1), Field::Column(5)],
        )
        .unwrap();
    b.finish(out).unwrap()
}
fn workload(epochs: usize) -> Vec<TickInput> {
    let mut out = Vec::new();
    for e in 0..epochs as i64 {
        let orders: Vec<_> = (0..5)
            .map(|i| (vec![(e * 5 + i) % 9, e * 10 + i], 1))
            .chain((e >= 2).then(|| (vec![((e - 2) * 5) % 9, (e - 2) * 10], -1)))
            .collect();
        let customers: Vec<_> = if e < 2 {
            (0..9).map(|c| (vec![c, (c + e) % 3], 1)).collect()
        } else if e == 4 {
            vec![(vec![1, 2], -1), (vec![1, 0], 1)]
        } else if e == 6 {
            vec![(vec![7, 1], -1), (vec![7, 2], 1)]
        } else {
            Vec::new()
        };
        let regions: Vec<_> = if e == 0 {
            (0..3).map(|r| (vec![r, 10 * r], 1)).collect()
        } else if e == 5 {
            vec![(vec![2, 20], -1), (vec![2, 25], 1)]
        } else {
            Vec::new()
        };
        out.push(TickInput {
            deltas: vec![
                ZSet::consolidate(2, &orders, l()).unwrap(),
                ZSet::consolidate(2, &customers, l()).unwrap(),
                ZSet::consolidate(2, &regions, l()).unwrap(),
            ],
        });
    }
    out
}
fn reference(inputs: &[TickInput]) -> Vec<ZSet> {
    let mut e = circuit().executor();
    inputs.iter().map(|t| e.tick(t).unwrap()).collect()
}
fn new_store() -> (tempfile::TempDir, Store) {
    let dir = tempfile::tempdir().unwrap();
    // Faults are simulated inside the process, so the page cache always
    // survives them: flushing to disk would only measure the disk (it made
    // this suite take most of an hour on Windows CI). durable.rs and
    // sources_sinks.rs keep exercising the flushed store.
    let store = Store::open_unsynced(dir.path().join("cas")).unwrap();
    (dir, store)
}
fn config(workers: usize, mode: CheckpointMode, rescales: &[(u64, usize)]) -> ClusterConfig {
    ClusterConfig {
        mode,
        seed: 11,
        live_rescales: rescales
            .iter()
            .map(|&(after_epoch, workers)| LiveRescale {
                after_epoch,
                workers,
            })
            .collect(),
        ..ClusterConfig::new(workers, vec![0, 0, 0])
    }
}
fn epochs_once(sink: &mut MemorySink, expected: &[ZSet], _what: &str) {
    let outs = sink.outputs().unwrap();
    observations::pair(
        "epochSequence",
        &(outs.iter().map(|(e, _)| *e).collect::<Vec<_>>()),
        &((0..expected.len() as u64).collect::<Vec<_>>()),
    );
    let got: Vec<ZSet> = outs.into_iter().map(|(_, z)| z).collect();
    observations::pair("exactlyOnce", &got, &expected);
}
fn total(expected: &[ZSet]) -> ZSet {
    let mut t = ZSet::empty(3, l()).unwrap();
    for d in expected {
        t = t.plus(d, l()).unwrap();
    }
    t
}

#[test]
fn live_rescale_to_every_worker_count_matches_fixed_parallelism() {
    observations::collect(
        "live_rescale_to_every_worker_count_matches_fixed_parallelism",
        || {
            let inputs = workload(8);
            let expected = reference(&inputs);
            for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
                for from in 1..=4 {
                    // A fixed-parallelism cluster run of the same job.
                    let (_d, store) = new_store();
                    let fixed = run_cluster_with(
                        &circuit(),
                        &inputs,
                        &mut MemorySink::new(),
                        &store,
                        &config(from, mode, &[]),
                        &[],
                    )
                    .unwrap();
                    observations::pair("fixed", &fixed.outputs, &expected);
                    for to in (1..=5).filter(|t| *t != from) {
                        let what = format!("{mode:?} {from}->{to}");
                        let (_d, store) = new_store();
                        let mut sink = MemorySink::new();
                        let run = run_cluster_with(
                            &circuit(),
                            &inputs,
                            &mut sink,
                            &store,
                            &config(from, mode, &[(3, to)]),
                            &[],
                        )
                        .unwrap_or_else(|e| panic!("{what}: {e}"));
                        observations::pair("outputs", &run.outputs, &fixed.outputs);
                        observations::pair("materialized", &run.materialized, &total(&expected));
                        observations::sample("noRescale", &run.rescale.is_none());
                        observations::sample("noRecovery", &run.recoveries.is_empty());
                        observations::sample("offline", &run.recovery_rescales);
                        observations::sample("migrations", &run.migrations.len());
                        let m = run.migrations[0];
                        observations::pair(
                            "geometry",
                            &(m.after_epoch, m.from_workers, m.to_workers),
                            &(3, from, to),
                        );
                        observations::ordering("rows", &m.rows_total, &(0));
                        observations::ordering("boundedMovement", &m.rows_moved, &m.rows_total);
                        observations::ordering("moved", &m.rows_moved, &(0));
                        // The new layout is committed at the barrier, with no outputs.
                        let at_barrier: Vec<_> = run
                            .committed
                            .iter()
                            .filter(|c| c.after_epoch == 3)
                            .collect();
                        observations::sample("barriers", &at_barrier.len());
                        observations::pair("manifest", &at_barrier[1].manifest, &m.manifest);
                        observations::pair("watermark", &run.watermark, &(expected.len() as i64));
                        epochs_once(&mut sink, &expected, &what);
                    }
                }
            }
        },
    );
}

#[test]
fn repeated_live_rescales_up_and_down() {
    observations::collect("repeated_live_rescales_up_and_down", || {
        let inputs = workload(10);
        let expected = reference(&inputs);
        for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
            for schedule in [
                vec![(1, 4), (5, 1), (7, 3)],
                vec![(3, 1), (5, 5)],
                vec![(1, 1), (3, 3), (5, 2), (7, 4)],
            ] {
                let what = format!("{mode:?} {schedule:?}");
                let (_d, store) = new_store();
                let mut sink = MemorySink::new();
                let run = run_cluster_with(
                    &circuit(),
                    &inputs,
                    &mut sink,
                    &store,
                    &config(2, mode, &schedule),
                    &[],
                )
                .unwrap_or_else(|e| panic!("{what}: {e}"));
                observations::pair("outputs", &run.outputs, &expected);
                let done: Vec<_> = run
                    .migrations
                    .iter()
                    .map(|m| (m.after_epoch, m.to_workers))
                    .collect();
                observations::pair("schedule", &done, &schedule);
                epochs_once(&mut sink, &expected, &what);
            }
        }
    });
}

/// Inject `make(step)` at every step of the fault-free run of a 2 -> 3
/// (and 3 -> 2) live rescale. Every run must reproduce the reference with
/// every epoch in the sink once. Returns how many faults hit a
/// reconfiguration window and how many offline rescales recoveries did
/// (only whole-cluster crashes do them).
fn sweep(
    from: usize,
    schedule: &[(u64, usize)],
    mode: CheckpointMode,
    make: impl Fn(u64) -> Fault,
) -> (usize, usize) {
    sweep_with(config(from, mode, schedule), make)
}
fn sweep_with(cfg: ClusterConfig, make: impl Fn(u64) -> Fault) -> (usize, usize) {
    let (_d, store) = new_store();
    let inputs = workload(8);
    let expected = reference(&inputs);
    let (from, schedule, mode) = (cfg.workers, cfg.live_rescales.clone(), cfg.mode);
    let base = run_cluster_with(
        &circuit(),
        &inputs,
        &mut MemorySink::new(),
        &store,
        &cfg,
        &[],
    )
    .unwrap();
    observations::pair("base", &base.outputs, &expected);
    let (mut window, mut offline) = (0, 0);
    let mut phases: BTreeMap<CheckpointPhase, usize> = BTreeMap::new();
    for step in 1..=base.steps {
        let fault = make(step);
        let what = format!(
            "{mode:?} {from}->{schedule:?} {:?} at step {step}",
            fault.kind
        );
        let mut sink = MemorySink::new();
        let run = run_cluster_with(&circuit(), &inputs, &mut sink, &store, &cfg, &[fault])
            .unwrap_or_else(|e| panic!("{what}: {e}"));
        observations::pair("outputs", &run.outputs, &expected);
        observations::pair("materialized", &run.materialized, &total(&expected));
        observations::sample("recoveries", &run.recoveries.len());
        let rec = run.recoveries[0];
        window += usize::from(rec.in_reconfiguration);
        offline += run.recovery_rescales;
        // Each rescale step either migrated live or a recovery redid it
        // offline.
        observations::pair(
            "steps",
            &(run.migrations.len() + run.recovery_rescales),
            &base.migrations.len(),
        );
        if rec.kind != FaultKind::Cluster {
            observations::sample("partial", &run.recovery_rescales);
        }
        *phases.entry(rec.phase).or_insert(0) += 1;
        epochs_once(&mut sink, &expected, &what);
    }
    observations::ordering("phases", &phases.len(), &(4));
    (window, offline)
}

#[test]
fn whole_cluster_crash_at_every_step_of_a_live_rescale() {
    observations::collect(
        "whole_cluster_crash_at_every_step_of_a_live_rescale",
        || {
            for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
                for (from, to) in [(2, 3), (3, 2)] {
                    let (window, offline) = sweep(from, &[(3, to)], mode, Fault::cluster);
                    observations::ordering("clusterWindow", &window, &(0));
                    observations::ordering("offline23", &offline, &(0));
                }
            }
        },
    );
}

#[test]
fn worker_crash_at_every_step_of_a_live_rescale() {
    observations::collect("worker_crash_at_every_step_of_a_live_rescale", || {
        for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
            for (from, to) in [(2, 3), (3, 2)] {
                let slots = from.max(to);
                let (window, offline) = sweep(from, &[(3, to)], mode, |step| {
                    Fault::worker(step, (step as usize) % slots)
                });
                observations::ordering("workerWindow", &window, &(0));
                observations::sample("offline24", &offline);
            }
            // Worker 1 retires after epoch 1 and comes back after epoch 5;
            // faults also hit idle and retired worker slots.
            let (window, offline) = sweep(2, &[(1, 1), (5, 3)], mode, |step| {
                Fault::worker(step, (step as usize) % 3)
            });
            observations::ordering("multipleWindow", &window, &(0));
            observations::sample("offline25", &offline);
        }
    });
}

#[test]
fn coordinator_failover_at_every_step_of_a_live_rescale() {
    observations::collect(
        "coordinator_failover_at_every_step_of_a_live_rescale",
        || {
            for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
                for (from, to) in [(2, 3), (3, 2)] {
                    let (window, offline) = sweep(from, &[(3, to)], mode, Fault::coordinator);
                    observations::ordering("coordinatorWindow", &window, &(0));
                    observations::sample("offline26", &offline);
                }
            }
        },
    );
}

/// A job stopped right after the commit at the rescale barrier (before the
/// new layout committed) resumes by rescaling offline from that commit.
#[test]
fn a_run_ending_inside_the_reconfiguration_resumes_offline() {
    observations::collect(
        "a_run_ending_inside_the_reconfiguration_resumes_offline",
        || {
            let inputs = workload(8);
            let expected = reference(&inputs);
            let (_d, store) = new_store();
            let mut sink = MemorySink::new();
            let cfg = config(2, CheckpointMode::Aligned, &[(3, 4)]);
            // The first run's source ends at the barrier: the rescale is inert there.
            let first = run_cluster_with(
                &circuit(),
                &inputs[..4].to_vec(),
                &mut sink,
                &store,
                &cfg,
                &[],
            )
            .unwrap();
            observations::sample("none", &first.migrations.is_empty());
            observations::sample("committed", &sink.last_commit().unwrap().unwrap().workers);
            let second =
                run_cluster_with(&circuit(), &inputs, &mut sink, &store, &cfg, &[]).unwrap();
            let r = second.rescale.as_ref().expect("offline rescale at start");
            observations::sample("rescale", &(r.from_workers, r.to_workers, r.after_epoch));
            observations::pair("outputs", &second.outputs, &expected[4..]);
            epochs_once(&mut sink, &expected, "resumed");
        },
    );
}

#[test]
fn invalid_live_rescale_schedules_are_rejected() {
    observations::collect("invalid_live_rescale_schedules_are_rejected", || {
        let inputs = workload(4);
        let (_d, store) = new_store();
        for (schedule, err) in [
            (vec![(2, 3)], Error::Cluster("live rescale schedule")), // not a barrier
            (vec![(1, 2)], Error::Cluster("live rescale schedule")), // no change
            (
                vec![(3, 3), (1, 4)],
                Error::Cluster("live rescale schedule"),
            ),
            (vec![(1, 0)], Error::Limit("workers")),
            (vec![(1, 65)], Error::Limit("workers")),
        ] {
            let cfg = config(2, CheckpointMode::Aligned, &schedule);
            let got = run_cluster_with(
                &circuit(),
                &inputs,
                &mut MemorySink::new(),
                &store,
                &cfg,
                &[],
            )
            .unwrap_err();
            observations::pair("scheduleError", &got, &err);
        }
        // A fault on a worker slot that does not exist.
        let cfg = config(2, CheckpointMode::Aligned, &[(1, 3)]);
        let got = run_cluster_with(
            &circuit(),
            &inputs,
            &mut MemorySink::new(),
            &store,
            &cfg,
            &[Fault::worker(5, 3)],
        )
        .unwrap_err();
        observations::sample("faultError", &got);
    });
}

/// Rendezvous bins: a rescale moves only the bins whose owner changes, so
/// going from 3 to 4 workers moves about a quarter of them.
#[test]
fn per_bin_migration_moves_only_reassigned_bins() {
    observations::collect("per_bin_migration_moves_only_reassigned_bins", || {
        let inputs = workload(8);
        let expected = reference(&inputs);
        let (_d, store) = new_store();
        for (from, to) in [(3, 4), (4, 3), (1, 2), (5, 6)] {
            let run = run_cluster_with(
                &circuit(),
                &inputs,
                &mut MemorySink::new(),
                &store,
                &config(from, CheckpointMode::Aligned, &[(3, to)]),
                &[],
            )
            .unwrap();
            observations::pair("outputs", &run.outputs, &expected);
            let m = run.migrations[0];
            let share = BINS / from.max(to);
            observations::ordering("minShare", &m.bins_moved, &(share / 2));
            observations::ordering("maxShare", &m.bins_moved, &(share * 2));
            observations::ordering("movement", &m.rows_moved, &m.rows_total);
        }
    });
}

fn gradual(
    from: usize,
    mode: CheckpointMode,
    rescales: &[(u64, usize)],
    per_step: usize,
) -> ClusterConfig {
    ClusterConfig {
        migration_bins_per_step: per_step,
        ..config(from, mode, rescales)
    }
}

/// A rescale split into steps of a few bins each, at consecutive barriers,
/// keeps every output equal to a fixed-parallelism run; workers whose bins
/// a step leaves alone keep running without a new checkpoint.
#[test]
fn gradual_per_bin_migration_matches_fixed_parallelism() {
    observations::collect(
        "gradual_per_bin_migration_matches_fixed_parallelism",
        || {
            let inputs = workload(16);
            let expected = reference(&inputs);
            for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
                for (from, to, per_step) in [(2, 4, 48), (4, 2, 32), (3, 4, 24), (1, 3, 100)] {
                    let what = format!("{mode:?} {from}->{to} by {per_step}");
                    let (_d, store) = new_store();
                    let mut sink = MemorySink::new();
                    let cfg = gradual(from, mode, &[(1, to)], per_step);
                    let run = run_cluster_with(&circuit(), &inputs, &mut sink, &store, &cfg, &[])
                        .unwrap_or_else(|e| panic!("{what}: {e}"));
                    observations::pair("outputs", &run.outputs, &expected);
                    let steps = run.migrations.len();
                    observations::ordering("steps", &steps, &(2));
                    for (k, m) in run.migrations.iter().enumerate() {
                        observations::pair(
                            "tuple",
                            &(m.rescale, m.step, m.steps_total),
                            &(0, k, steps),
                        );
                        observations::ordering("bound", &m.bins_moved, &per_step);
                        observations::ordering("stepProgress", &m.bins_moved, &(0));
                        observations::pair("epoch", &m.after_epoch, &(1 + 2 * k as u64));
                    }
                    observations::pair("workerCount", &(run.migrations[steps - 1].to_workers), &to);
                    if to == 4 || from == 4 {
                        observations::sample(
                            "untouched",
                            &run.migrations.iter().any(|m| m.untouched > 0),
                        );
                    }
                    epochs_once(&mut sink, &expected, &what);
                }
            }
        },
    );
}

/// Worker and coordinator faults at every step of a gradual migration
/// recover partially (no offline rescale), whatever step they hit.
#[test]
fn faults_at_every_step_of_a_gradual_migration_recover_partially() {
    // Keep each mode's fault sweep within one bounded transcript.
    for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
        observations::collect(
            "faults_at_every_step_of_a_gradual_migration_recover_partially",
            || {
                let cfg = gradual(2, mode, &[(1, 3)], 40);
                let (window, offline) =
                    sweep_with(cfg.clone(), |step| Fault::worker(step, (step as usize) % 3));
                observations::ordering("workerWindow", &window, &(0));
                observations::sample("offline43", &offline);
                let (window, offline) = sweep_with(cfg.clone(), Fault::coordinator);
                observations::ordering("coordinatorWindow", &window, &(0));
                observations::sample("offline44", &offline);
                let (_, offline) = sweep_with(cfg, Fault::cluster);
                observations::ordering("offline", &offline, &(0));
            },
        );
    }
}

/// A rescale requested while the job runs: the coordinator picks the first
/// barrier past the granted lease, records the decision in a commit, and
/// the output still equals a fixed-parallelism run.
#[test]
fn rescale_requested_at_run_time() {
    observations::collect("rescale_requested_at_run_time", || {
        let inputs = workload(16);
        let expected = reference(&inputs);
        for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
            for (from, to, at_step) in [(2, 3, 40), (3, 1, 120), (1, 4, 1)] {
                let what = format!("{mode:?} {from}->{to} at step {at_step}");
                let (_d, store) = new_store();
                let mut sink = MemorySink::new();
                let cfg = ClusterConfig {
                    rescale_requests: vec![
                        RescaleRequest {
                            at_step,
                            workers: to,
                        },
                        // Asks for the layout already requested: dropped.
                        RescaleRequest {
                            at_step: at_step + 1,
                            workers: to,
                        },
                    ],
                    ..config(from, mode, &[])
                };
                let run = run_cluster_with(&circuit(), &inputs, &mut sink, &store, &cfg, &[])
                    .unwrap_or_else(|e| panic!("{what}: {e}"));
                observations::pair("outputs", &run.outputs, &expected);
                observations::sample("decisions", &run.decided_rescales.len());
                observations::sample("dropped", &run.dropped_requests);
                let (b, workers) = run.decided_rescales[0];
                observations::pair("workers", &workers, &to);
                observations::sample("migrations", &run.migrations.len());
                observations::pair(
                    "tuple",
                    &(run.migrations[0].after_epoch, run.migrations[0].to_workers),
                    &(b, to),
                );
                // The decision is part of the committed state: a later run on
                // the same sink (with nothing left to do) keeps the new layout.
                observations::pair(
                    "committed",
                    &(sink.last_commit().unwrap().unwrap().workers as usize),
                    &to,
                );
                epochs_once(&mut sink, &expected, &what);
            }
        }
    });
}

/// Faults around a runtime-requested rescale: the request survives a
/// coordinator failover (it stays queued until a commit records the
/// decision), and in-window faults recover partially.
#[test]
fn faults_around_a_runtime_rescale_request() {
    observations::collect("faults_around_a_runtime_rescale_request", || {
        let (_d, store) = new_store();
        let inputs = workload(8);
        let expected = reference(&inputs);
        for mode in [CheckpointMode::Aligned, CheckpointMode::Unaligned] {
            let cfg = ClusterConfig {
                rescale_requests: vec![RescaleRequest {
                    at_step: 30,
                    workers: 3,
                }],
                ..config(2, mode, &[])
            };
            let base = run_cluster_with(
                &circuit(),
                &inputs,
                &mut MemorySink::new(),
                &store,
                &cfg,
                &[],
            )
            .unwrap();
            observations::pair("base", &base.outputs, &expected);
            observations::sample("baseMigrations", &base.migrations.len());
            let (mut window, mut offline) = (0, 0);
            for step in 1..=base.steps {
                for fault in [
                    Fault::worker(step, (step as usize) % 3),
                    Fault::coordinator(step),
                ] {
                    let what = format!("{mode:?} {:?} at step {step}", fault.kind);
                    let mut sink = MemorySink::new();
                    let run =
                        run_cluster_with(&circuit(), &inputs, &mut sink, &store, &cfg, &[fault])
                            .unwrap_or_else(|e| panic!("{what}: {e}"));
                    observations::pair("outputs", &run.outputs, &expected);
                    observations::sample("decisions", &run.decided_rescales.len());
                    observations::sample("migrations", &run.migrations.len());
                    window += usize::from(run.recoveries[0].in_reconfiguration);
                    offline += run.recovery_rescales;
                    epochs_once(&mut sink, &expected, &what);
                }
            }
            observations::ordering("window", &window, &(0));
            observations::sample("offline58", &offline);
        }
    });
}
