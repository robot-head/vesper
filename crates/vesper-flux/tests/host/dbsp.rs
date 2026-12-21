pub mod observations;
use vesper_flux::{CircuitBuilder, Error, Field, Frontier, Limits, Predicate, TickInput, ZSet};

fn set(width: usize, rows: &[(&[i64], i64)], limits: Limits) -> ZSet {
    let rows: Vec<_> = rows.iter().map(|(r, w)| (r.to_vec(), *w)).collect();
    ZSet::consolidate(width, &rows, limits).unwrap()
}
fn join(limits: Limits) -> vesper_flux::Circuit {
    let mut b = CircuitBuilder::new(limits).unwrap();
    let a = b.input(2).unwrap();
    let c = b.input(2).unwrap();
    let out = b.equijoin(a, c, 0, 0).unwrap();
    b.finish(out).unwrap()
}
#[test]
fn exact_consolidation_retractions_and_wide_cancellation() {
    observations::collect(
        "exact_consolidation_retractions_and_wide_cancellation",
        || {
            let l = Limits::default();
            let raw = vec![
                (vec![1], i64::MAX),
                (vec![1], 1),
                (vec![1], -1),
                (vec![2], -4),
                (vec![2], 4),
            ];
            let z = ZSet::consolidate(1, &raw, l).unwrap();
            observations::sample("rows", &(z.entries().collect::<Vec<_>>()));
            observations::sample("inputLength", &raw.len());
            observations::sample(
                "overflow",
                &(ZSet::consolidate(1, &[(vec![1], i64::MAX), (vec![1], 1)], l)),
            );
            observations::sample("badWidth", &(ZSet::consolidate(1, &[(vec![1, 2], 1)], l)));
        },
    );
}
#[test]
fn both_join_inputs_change_and_retract_in_same_tick() {
    observations::collect("both_join_inputs_change_and_retract_in_same_tick", || {
        let l = Limits::default();
        let c = join(l);
        let mut e = c.clone().executor();
        let mut integrals = vec![ZSet::empty(2, l).unwrap(); 2];
        let mut integrated = ZSet::empty(4, l).unwrap();
        let ticks = [
            vec![set(2, &[(&[1, 10], 2)], l), set(2, &[(&[1, 20], 3)], l)],
            vec![
                set(2, &[(&[1, 10], -1), (&[2, 11], 1)], l),
                set(2, &[(&[1, 20], -2), (&[2, 21], 2)], l),
            ],
            vec![
                set(2, &[(&[1, 10], -1), (&[2, 11], -1)], l),
                set(2, &[(&[1, 20], -1), (&[2, 21], -2)], l),
            ],
        ];
        for deltas in ticks {
            for i in 0..2 {
                integrals[i] = integrals[i].plus(&deltas[i], l).unwrap();
            }
            let delta = e.tick(&TickInput { deltas }).unwrap();
            integrated = integrated.plus(&delta, l).unwrap();
            observations::pair("batch", &integrated, &c.batch(&integrals).unwrap());
            observations::pair("materialized", &(&integrated), &e.materialized());
        }
        observations::sample("empty", &integrated.is_empty());
        observations::sample("ticks", &e.ticks());
    });
}
#[test]
fn differential_nested_shared_relations_128_ticks() {
    observations::collect("differential_nested_shared_relations_128_ticks", || {
        let l = Limits {
            max_work: 4_000_000,
            ..Limits::default()
        };
        let mut b = CircuitBuilder::new(l).unwrap();
        let a = b.input(2).unwrap();
        let other = b.input(2).unwrap();
        let f = b
            .filter(
                a,
                Predicate::AtLeast {
                    column: 1,
                    value: 0,
                },
            )
            .unwrap();
        let m = b
            .map(f, vec![Field::Column(0), Field::Constant(7)])
            .unwrap();
        let u = b.union(m, m).unwrap();
        let j = b.equijoin(u, other, 0, 0).unwrap();
        let nested = b.equijoin(j, a, 0, 0).unwrap();
        let root = b
            .map(nested, vec![Field::Column(0), Field::Column(3)])
            .unwrap();
        let c = b.finish(root).unwrap();
        let mut e = c.clone().executor();
        let mut inputs = vec![ZSet::empty(2, l).unwrap(); 2];
        let mut total = ZSet::empty(2, l).unwrap();
        let mut seed = 7183u64;
        for _ in 0..128 {
            let mut deltas = Vec::new();
            for integral in &mut inputs {
                let mut rows = Vec::new();
                for _ in 0..3 {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    rows.push((
                        vec![((seed >> 24) % 3) as i64, ((seed >> 32) % 3) as i64 - 1],
                        ((seed >> 40) % 5) as i64 - 2,
                    ));
                }
                let delta = ZSet::consolidate(2, &rows, l).unwrap();
                *integral = integral.plus(&delta, l).unwrap();
                deltas.push(delta);
            }
            let delta = e.tick(&TickInput { deltas }).unwrap();
            total = total.plus(&delta, l).unwrap();
            observations::pair("batch", &total, &c.batch(&inputs).unwrap());
            observations::pair("materialized", &(&total), &e.materialized());
        }
    });
}
#[test]
fn overflow_is_atomic_and_input_remains_reusable() {
    observations::collect("overflow_is_atomic_and_input_remains_reusable", || {
        let l = Limits::default();
        let c = join(l);
        let mut e = c.executor();
        let first = TickInput {
            deltas: vec![set(2, &[(&[1, 1], i64::MAX)], l), set(2, &[], l)],
        };
        e.tick(&first).unwrap();
        let previous = e.materialized().clone();
        let bad = TickInput {
            deltas: vec![set(2, &[], l), set(2, &[(&[1, 2], 2)], l)],
        };
        observations::sample("firstFailure", &e.tick(&bad));
        observations::pair("rollback", e.materialized(), &previous);
        observations::sample("ticks", &e.ticks());
        observations::sample("retry", &e.tick(&bad));
        observations::sample("input", &bad.deltas[1].len());
        let good = TickInput {
            deltas: vec![set(2, &[], l), set(2, &[(&[1, 2], 1)], l)],
        };
        e.tick(&good).unwrap();
        observations::sample(
            "retainedWeight",
            &e.materialized().entries().next().unwrap().1,
        );
    });
}
#[test]
fn schema_and_all_growth_limits_reject_without_commit() {
    observations::collect("schema_and_all_growth_limits_reject_without_commit", || {
        let base = Limits::default();
        observations::sample(
            "columns",
            &(ZSet::empty(
                2,
                Limits {
                    max_columns: 1,
                    ..base
                },
            )),
        );
        observations::sample(
            "inputEntries",
            &(ZSet::consolidate(
                1,
                &[(vec![1], 1)],
                Limits {
                    max_input_entries: 0,
                    ..base
                },
            )),
        );
        observations::sample(
            "rows",
            &(ZSet::consolidate(
                1,
                &[(vec![1], 1)],
                Limits {
                    max_rows: 0,
                    ..base
                },
            )),
        );
        let mut b = CircuitBuilder::new(Limits {
            max_depth: 1,
            ..base
        })
        .unwrap();
        let a = b.input(1).unwrap();
        observations::sample(
            "depth",
            &(b.filter(
                a,
                Predicate::Equal {
                    column: 0,
                    value: 0,
                },
            )),
        );
        observations::sample("invalidField", &(b.map(a, vec![Field::Column(1)])));
        let foreign = CircuitBuilder::new(base).unwrap().input(1).unwrap();
        observations::sample("foreignNode", &b.union(a, foreign));
        let mut small = CircuitBuilder::new(Limits {
            max_nodes: 3,
            ..base
        })
        .unwrap();
        let a = small.input(1).unwrap();
        let d = small.input(1).unwrap();
        let j = small.equijoin(a, d, 0, 0).unwrap();
        observations::sample("differentiatedNodes", &small.finish(j).err());
        observations::sample("nodes", &small.input(1));
        for (limits, expected) in [
            (
                Limits {
                    max_product: 0,
                    ..base
                },
                Error::Limit("join product"),
            ),
            (
                Limits {
                    max_output: 0,
                    ..base
                },
                Error::Limit("output"),
            ),
            (
                Limits {
                    max_work: 0,
                    ..base
                },
                Error::Limit("work"),
            ),
        ] {
            let mut e = join(limits).executor();
            let tick = TickInput {
                deltas: vec![set(2, &[(&[1, 1], 1)], base), set(2, &[(&[1, 2], 1)], base)],
            };
            observations::pair("growthLimit", &e.tick(&tick).err(), &Some(expected));
            observations::sample("ticks", &e.ticks());
            observations::sample("empty", &e.materialized().is_empty());
        }
        let mut e = join(base).executor();
        observations::sample("inputs", &e.tick(&TickInput { deltas: vec![] }));
        observations::sample(
            "schema",
            &(e.tick(&TickInput {
                deltas: vec![ZSet::empty(1, base).unwrap(); 2],
            })),
        );
    });
}
#[test]
fn repeated_shared_union_has_linear_program_size() {
    observations::collect("repeated_shared_union_has_linear_program_size", || {
        let l = Limits {
            max_nodes: 128,
            ..Limits::default()
        };
        let mut b = CircuitBuilder::new(l).unwrap();
        let mut a = b.input(1).unwrap();
        for _ in 0..80 {
            a = b.union(a, a).unwrap();
        }
        let c = b.finish(a).unwrap();
        observations::sample("nodes", &c.node_count());
        observations::sample("differentiatedNodes", &c.differentiated_node_count());
    });
}
#[test]
fn frontier_respects_every_hold_and_returns_error_owners() {
    observations::collect(
        "frontier_respects_every_hold_and_returns_error_owners",
        || {
            let mut f = Frontier::new(0, 2).unwrap();
            let t = f.acquire(1).unwrap();
            let (t, u) = f.fork(t).unwrap();
            let t = f.advance(t, 10).unwrap();
            observations::sample("watermark", &f.watermark());
            let err = f.fork(t).unwrap_err();
            observations::sample("holds", &err.error);
            let t = err.ticket;
            let err = f.advance(u, 0).unwrap_err();
            observations::sample("regression", &err.error);
            let u = err.ticket;
            let mut foreign = Frontier::new(0, 1).unwrap();
            let err = foreign.retire(u).unwrap_err();
            observations::sample("foreign", &err.error);
            let u = err.ticket;
            observations::sample("oldHolds", &f.live_holds());
            f.retire(u).unwrap();
            observations::sample("retired", &f.watermark());
            f.retire(t).unwrap();
            observations::sample("completed", &f.live_holds());
            observations::sample("finalWatermark", &f.watermark());
            observations::sample("lateAcquire", &f.acquire(9).err());
            let t = f.acquire(12).unwrap();
            drop(t);
            observations::sample("recovered", &f.live_holds());
        },
    );
}

#[test]
fn late_integral_overflow_rolls_back_other_integrals() {
    observations::collect("late_integral_overflow_rolls_back_other_integrals", || {
        let l = Limits::default();
        let mut e = join(l).executor();
        let first = TickInput {
            deltas: vec![set(2, &[(&[1, 1], i64::MAX)], l), set(2, &[], l)],
        };
        e.tick(&first).unwrap();
        // All delta operators succeed (empty right input), but integrating input A fails.
        let bad = TickInput {
            deltas: vec![set(2, &[(&[1, 1], 1)], l), set(2, &[], l)],
        };
        observations::sample("lateError", &e.tick(&bad));
        observations::sample("ticks", &e.ticks());
        observations::sample("empty", &e.materialized().is_empty());
        let correction = TickInput {
            deltas: vec![
                set(2, &[(&[1, 1], -i64::MAX)], l),
                set(2, &[(&[1, 2], 1)], l),
            ],
        };
        e.tick(&correction).unwrap();
        observations::sample("recovered", &e.materialized().is_empty());
        observations::sample("ticksAfterRecovery", &e.ticks());
    });
}

#[test]
fn filter_projection_union_have_concrete_row_semantics() {
    observations::collect(
        "filter_projection_union_have_concrete_row_semantics",
        || {
            let l = Limits::default();
            let mut b = CircuitBuilder::new(l).unwrap();
            let a = b.input(2).unwrap();
            let f = b
                .filter(
                    a,
                    Predicate::Equal {
                        column: 0,
                        value: 5,
                    },
                )
                .unwrap();
            let m = b.map(f, vec![Field::Constant(9)]).unwrap();
            let root = b.union(m, m).unwrap();
            let c = b.finish(root).unwrap();
            let a = set(2, &[(&[5, 1], 3), (&[5, 2], -1), (&[6, 3], 100)], l);
            observations::pair(
                "result",
                &c.batch(&[a]).unwrap(),
                &(set(1, &[(&[9], 4)], l)),
            );
        },
    );
}

#[test]
fn differentiated_depth_is_bounded_separately() {
    observations::collect("differentiated_depth_is_bounded_separately", || {
        let l = Limits {
            max_depth: 2,
            ..Limits::default()
        };
        let mut b = CircuitBuilder::new(l).unwrap();
        let a = b.input(1).unwrap();
        let c = b.input(1).unwrap();
        let root = b.equijoin(a, c, 0, 0).unwrap();
        observations::sample("depth", &b.finish(root).err());
        // Failed compilation leaves the original builder intact for more construction.
        observations::sample("builder", &b.union(a, a).is_ok());
    });
}
