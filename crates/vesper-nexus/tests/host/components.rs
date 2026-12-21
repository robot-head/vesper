//! Real Wasmtime component tests: the `blob` resource of `PLUGIN_WIT` is
//! backed by the Nexus table, and own/borrow/drop violations are rejected at
//! the boundary, either by Wasmtime's handle tables or by the Nexus table.

pub mod observations;

use vesper_nexus::guests::{BLOB_PLUGIN, scenario};
use vesper_nexus::{NexusConfig, NexusEngine, PluginError, WitHandle, WitTableError};

const A: u64 = 0xA;
const B: u64 = 0xB;
const FUEL: u64 = 10_000_000;

#[cfg(not(target_arch = "wasm32"))]
mod reusable {
    use super::*;
    use vesper_nexus::interpreter::{
        BATCH_ACTIVE, BORROWED, CONFIG, FINISHED, LINK_ERROR, OK, OUT_OF_FUEL, POISONED, PREEMPTED,
        PluginHost, PluginRejection, PluginRequest, REJECT_CONSUME, REJECT_DROP, REJECT_PEEK_RAW,
        REJECT_UNLEND, RESOURCE, TENANT_BUSY, UNREACHABLE, wasm_admit, wasm_call,
        wasm_component_text, wasm_destroy, wasm_dispatch, wasm_drain, wasm_host, wasm_instantiate,
        wasm_instantiate_component, wasm_progress, wasm_register_component, wasm_run_scoped,
        wasm_state, wasm_take_rejections,
    };
    use vesper_nexus::table::{
        TABLE_STATUS_ACTIVE_BORROWS, TABLE_STATUS_INVALID_HANDLE, TABLE_STATUS_UNAUTHORIZED,
    };
    use vesper_nexus::{CompiledComponent, PluginInstance};

    const RETURN_LEND: &str = "(return (call $lend (local.get $h)))";
    const SPIN_WITH_LEND: &str = "(drop (call $lend (local.get $h))) (loop $forever (br $forever))";

    struct Hosts {
        engine: NexusEngine,
        component: CompiledComponent,
        port: PluginHost,
    }

    impl Hosts {
        fn new(text: &str, capacity: u32) -> Self {
            let bytes = wat::parse_str(text).unwrap();
            let engine = NexusEngine::new(NexusConfig {
                table_capacity: capacity,
                ..Default::default()
            })
            .unwrap();
            let component = engine.compile(&bytes).unwrap();
            let port = wasm_host(&bytes, u64::from(capacity)).unwrap();
            Self {
                engine,
                component,
                port,
            }
        }

        fn instantiate(&mut self, tenant: u64, budget: u64) -> PluginInstance {
            let guest = self
                .engine
                .instantiate_with_fuel(&self.component, tenant, budget)
                .unwrap();
            let id = wasm_instantiate(&mut self.port, tenant, budget).unwrap();
            crate::observations::pair("instantiate.id", &id, &guest.instance_id());
            self.check(&guest);
            guest
        }

        fn check(&self, guest: &PluginInstance) {
            let state = wasm_state(&self.port, guest.instance_id()).unwrap();
            let shared = self.engine.shared();
            crate::observations::pair("check.state.id", &state.id, &guest.instance_id());
            crate::observations::pair("check.state.tenant", &state.tenant, &guest.tenant());
            crate::observations::pair(
                "check.state.consumed",
                &state.consumed,
                &guest.fuel_consumed(),
            );
            crate::observations::pair(
                "check.state.remaining",
                &state.remaining,
                &guest.remaining_fuel(),
            );
            crate::observations::pair(
                "check.state.poisoned",
                &state.poisoned.get(),
                &guest.is_poisoned(),
            );
            crate::observations::pair(
                "check.state.resources",
                &state.resources,
                &(shared.table.live_count_for(guest.tenant()) as u64),
            );
            crate::observations::pair(
                "check.state.lends",
                &state.lends,
                &(shared.open_lends(guest.tenant()) as u64),
            );
        }

        fn run(&mut self, guest: &mut PluginInstance, scenario: u32, arg: u64) -> u64 {
            let expected = self.engine.call_run(guest, scenario, arg);
            let actual = wasm_call(&mut self.port, guest.instance_id(), scenario, arg);
            let status = match expected {
                Ok(value) => {
                    crate::observations::pair("run.actual.value", &actual.value, &(value as u64));
                    OK
                }
                Err(PluginError::OutOfFuel) => OUT_OF_FUEL,
                Err(PluginError::Poisoned) => POISONED,
                Err(PluginError::Table(WitTableError::ResourceHasActiveBorrows { .. })) => BORROWED,
                Err(
                    PluginError::Table(WitTableError::TableFull { .. }) | PluginError::GuestTrap(_),
                ) => RESOURCE,
                other => panic!("scenario {scenario}: {other:?}"),
            };
            crate::observations::pair("run.actual.status", &actual.status, &status);
            crate::observations::pair(
                "run.actual.consumed",
                &actual.consumed,
                &guest.fuel_consumed(),
            );
            self.check(guest);
            actual.value
        }

        // These two fixtures have no startup failure except fuel exhaustion.
        fn spin_with_budget(
            &mut self,
            budget: u64,
            loops: u64,
        ) -> Option<vesper_nexus::interpreter::WasmRun> {
            let mut guest = match self
                .engine
                .instantiate_with_fuel(&self.component, A, budget)
            {
                Ok(guest) => guest,
                Err(PluginError::Instantiate(_)) => {
                    crate::observations::pair(
                        "spin_with_budget.wasm instantiate",
                        &wasm_instantiate(&mut self.port, A, budget),
                        &Err(OUT_OF_FUEL),
                    );
                    return None;
                }
                Err(e) => panic!("{e:?}"),
            };
            let id = wasm_instantiate(&mut self.port, A, budget).unwrap();
            crate::observations::pair("spin_with_budget.id", &id, &guest.instance_id());
            self.check(&guest);
            let expected = self.engine.call_run(&mut guest, scenario::SPIN, loops);
            let actual = wasm_call(&mut self.port, id, scenario::SPIN, loops);
            match expected {
                Ok(value) => crate::observations::pair(
                    "spin_with_budget.actual.status actual.value",
                    &(actual.status, actual.value),
                    &(OK, value as u64),
                ),
                Err(PluginError::OutOfFuel) => crate::observations::pair(
                    "spin_with_budget.actual.status",
                    &actual.status,
                    &OUT_OF_FUEL,
                ),
                other => panic!("{other:?}"),
            }
            crate::observations::pair(
                "spin_with_budget.actual.consumed",
                &actual.consumed,
                &guest.fuel_consumed(),
            );
            self.check(&guest);
            self.destroy(guest);
            Some(actual)
        }

        fn destroy(&mut self, guest: PluginInstance) {
            let id = guest.instance_id();
            let state = wasm_state(&self.port, id).unwrap();
            let expected = self.engine.destroy_instance(guest);
            let actual = wasm_destroy(&mut self.port, id).unwrap();
            crate::observations::pair("destroy.state", &state, &actual);
            crate::observations::pair("destroy.actual.id", &actual.id, &expected.instance_id);
            crate::observations::pair("destroy.actual.tenant", &actual.tenant, &expected.tenant);
            crate::observations::pair(
                "destroy.actual.consumed",
                &actual.consumed,
                &expected.fuel_consumed,
            );
            crate::observations::pair(
                "destroy.actual.resources",
                &actual.resources,
                &(expected.reclaimed_resources as u64),
            );
            crate::observations::pair(
                "destroy.actual.lends",
                &actual.lends,
                &(expected.reclaimed_lends as u64),
            );
            crate::observations::pair(
                "destroy.finished state",
                &wasm_state(&self.port, id),
                &Err(FINISHED),
            );
            crate::observations::pair(
                "destroy.double destroy",
                &wasm_destroy(&mut self.port, id),
                &Err(FINISHED),
            );
            crate::observations::pair(
                "destroy.call after destroy",
                &wasm_call(&mut self.port, id, scenario::HAPPY, 0).status,
                &FINISHED,
            );
        }
    }

    #[test]
    fn drain_matches_wasmtime_teardown_and_preserves_the_registry() {
        crate::observations::collect(
            "components/drain_matches_wasmtime_teardown_and_preserves_the_registry",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 2);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                hosts.run(&mut a, scenario::LEAK_LEND, 13);
                let raw = hosts.run(&mut b, scenario::LEAK_RAW, 15);
                hosts.run(&mut a, scenario::PEEK_RAW, raw);
                let ids = [a.instance_id(), b.instance_id()];
                let report = wasm_drain(&mut hosts.port);
                crate::observations::pair(
                    "drained",
                    &(report.status, report.slices, report.cancelled),
                    &(OK, 0, 0),
                );
                crate::observations::sample("instances", &(report.instances, report.poisoned));
                let mut resources = 0;
                let mut lends = 0;
                for guest in [a, b] {
                    let state = hosts.engine.destroy_instance(guest);
                    resources += state.reclaimed_resources as u64;
                    lends += state.reclaimed_lends as u64;
                }
                crate::observations::pair(
                    "reclaimed",
                    &(report.resources, report.lends),
                    &(resources, lends),
                );
                crate::observations::sample("resources lends", &(resources, lends));
                let mut records = [PluginRejection::vacant()];
                crate::observations::sample(
                    "wasm take rejections",
                    &wasm_take_rejections(&mut hosts.port, &mut records),
                );
                crate::observations::pair(
                    "records 0.operation",
                    &records[0].operation,
                    &REJECT_PEEK_RAW,
                );
                crate::observations::pair(
                    "records 0.status",
                    &records[0].status.get(),
                    &TABLE_STATUS_UNAUTHORIZED,
                );
                let again = wasm_drain(&mut hosts.port);
                crate::observations::sample(
                    "second drain",
                    &(again.instances, again.resources, again.lends),
                );
                let mut next = hosts.instantiate(A, FUEL);
                for id in ids {
                    crate::observations::pair("id", &id, &next.instance_id());
                    crate::observations::pair(
                        "wasm state",
                        &wasm_state(&hosts.port, id),
                        &Err(FINISHED),
                    );
                }
                hosts.run(&mut next, scenario::HAPPY, 17);
                hosts.destroy(next);
            },
        )
    }

    #[test]
    fn drain_reclaims_preempted_lends_and_cancels_unstarted_jobs() {
        crate::observations::collect(
            "components/drain_reclaims_preempted_lends_and_cancels_unstarted_jobs",
            || {
                use vesper_nexus::interpreter::{PluginCall, PluginEvent};
                const QUANTUM: u64 = 100;
                let text = BLOB_PLUGIN.replace(RETURN_LEND, SPIN_WITH_LEND);
                let calls = [A, B].map(|tenant| PluginCall {
                    tenant,
                    scenario: scenario::LEAK_LEND.into(),
                    arg: 0,
                    budget: FUEL,
                    quantum: QUANTUM,
                    deadline: u64::MAX,
                });
                let mut host = wasm_host(text.as_bytes(), 2).unwrap();
                let requests = calls.map(|job| PluginRequest {
                    id: wasm_instantiate(&mut host, job.tenant, job.budget).unwrap(),
                    scenario: job.scenario,
                    arg: job.arg,
                    quantum: job.quantum,
                    deadline: job.deadline,
                });
                wasm_admit(&mut host, &requests).unwrap();
                let first = wasm_dispatch(&mut host, 0).unwrap();
                crate::observations::pair("first.status", &first.status, &PREEMPTED);
                let report = wasm_drain(&mut host);
                crate::observations::sample(
                    "teardown",
                    &(report.instances, report.cancelled, report.poisoned),
                );
                crate::observations::sample("ownership", &(report.resources, report.lends));
                let progress = wasm_progress(&host);
                crate::observations::sample(
                    "empty scheduler",
                    &(progress.remaining, progress.admitted, progress.epoch),
                );
                crate::observations::pair(
                    "wasm admit",
                    &wasm_admit(&mut host, &requests),
                    &Err(FINISHED),
                );
                let mut trace = [PluginEvent {
                    status: OK,
                    ..first
                }];
                let scoped = wasm_run_scoped(text.as_bytes(), 2, &calls, &mut trace);
                crate::observations::pair("trace 0", &trace[0], &first);
                crate::observations::pair(
                    "scoped cancellation",
                    &(scoped.status, scoped.slices),
                    &(PREEMPTED, 1),
                );
                crate::observations::pair(
                    "scoped",
                    &scoped,
                    &vesper_nexus::interpreter::HostExit {
                        status: PREEMPTED,
                        slices: 1,
                        ..report
                    },
                );
                let fresh = wasm_instantiate(&mut host, A, FUEL).unwrap();
                crate::observations::pair(
                    "wasm call.status",
                    &wasm_call(&mut host, fresh, scenario::HAPPY, 9).status,
                    &OK,
                );
                wasm_destroy(&mut host, fresh).unwrap();
            },
        )
    }

    #[test]
    fn scoped_batch_reclaims_on_trap_and_partial_admission() {
        crate::observations::collect(
            "components/scoped_batch_reclaims_on_trap_and_partial_admission",
            || {
                use vesper_nexus::interpreter::{PluginCall, PluginEvent};
                let mut calls = [A, B].map(|tenant| PluginCall {
                    tenant,
                    scenario: scenario::LEAK_LEND.into(),
                    arg: 0,
                    budget: FUEL,
                    quantum: FUEL,
                    deadline: u64::MAX,
                });
                let untouched = PluginEvent {
                    job: 0,
                    tenant: 0,
                    slice: 0,
                    status: FINISHED,
                    consumed: 0,
                    value: 0,
                };
                let mut trace = [untouched; 3];
                let bytes = wat::parse_str(BLOB_PLUGIN).unwrap();
                for (guest, status) in [(CTOR_THEN_TRAP, UNREACHABLE), (CTOR_NO_RUN, LINK_ERROR)] {
                    let exit = wasm_run_scoped(guest.as_bytes(), 2, &calls, &mut trace);
                    crate::observations::pair(
                        "batch exit",
                        &(exit.status, exit.slices, exit.instances),
                        &(status, 0, 0),
                    );
                    crate::observations::sample(
                        "exit.resources exit.lends",
                        &(exit.resources, exit.lends),
                    );
                }
                let empty = wasm_run_scoped(&bytes, 2, &calls, &mut []);
                crate::observations::pair(
                    "empty budget",
                    &(empty.status, empty.slices),
                    &(PREEMPTED, 0),
                );
                crate::observations::sample(
                    "cancelled instances",
                    &(empty.instances, empty.cancelled, empty.poisoned),
                );
                let duplicate = wasm_run_scoped(&bytes, 2, &[calls[0]; 2], &mut trace);
                crate::observations::pair(
                    "duplicate",
                    &(duplicate.status, duplicate.instances),
                    &(TENANT_BUSY, 1),
                );
                calls[1].quantum = 0;
                let refused = wasm_run_scoped(&bytes, 2, &calls, &mut trace);
                crate::observations::pair(
                    "refused",
                    &(refused.status, refused.instances, refused.slices),
                    &(CONFIG, 2, 0),
                );
                crate::observations::pair("trace", &trace, &[untouched; 3]);
                calls[1].quantum = FUEL;
                calls[1].scenario = scenario::DROP_WHILE_LENT.into();
                let completed = wasm_run_scoped(&bytes, 2, &calls, &mut trace);
                crate::observations::pair(
                    "completion",
                    &(completed.status, completed.slices, completed.cancelled),
                    &(OK, 2, 0),
                );
                crate::observations::sample("teardown", &(completed.instances, completed.poisoned));
                crate::observations::pair(
                    "statuses",
                    &(trace[0].status, trace[1].status),
                    &(OK, BORROWED),
                );
                crate::observations::pair("trace 2", &trace[2], &untouched);
                let mut hosts = Hosts::new(BLOB_PLUGIN, 2);
                let mut resources = 0;
                let mut lends = 0;
                let mut guests = calls.map(|job| hosts.instantiate(job.tenant, job.budget));
                for ((guest, job), event) in guests.iter_mut().zip(calls).zip(trace) {
                    hosts.run(guest, job.scenario as u32, job.arg);
                    crate::observations::pair(
                        "event.consumed",
                        &event.consumed,
                        &guest.fuel_consumed(),
                    );
                    let state = wasm_state(&hosts.port, guest.instance_id()).unwrap();
                    resources += state.resources;
                    lends += state.lends;
                }
                for guest in guests {
                    hosts.destroy(guest);
                }
                crate::observations::pair(
                    "reclaimed",
                    &(completed.resources, completed.lends),
                    &(resources, lends),
                );
            },
        )
    }

    #[test]
    fn isolated_component_teardown_matches_the_live_host() {
        crate::observations::collect(
            "components/isolated_component_teardown_matches_the_live_host",
            || {
                use vesper_nexus::interpreter::{PluginCall, wasm_run_isolated};
                const ARG: u64 = 30;
                const QUANTUM: u64 = 7;
                let binary = wat::parse_str(BLOB_PLUGIN).unwrap();
                for (scenario, status) in [
                    (scenario::HAPPY, OK),
                    (scenario::SPIN, OK),
                    (scenario::LEAK_RAW, OK),
                    (scenario::LEAK_LEND, OK),
                    (scenario::DOUBLE_DROP, RESOURCE),
                    (scenario::DROP_WHILE_LENT, BORROWED),
                ] {
                    let mut hosts = Hosts::new(BLOB_PLUGIN, 2);
                    let mut guest = hosts.instantiate(A, FUEL);
                    let value = hosts.run(&mut guest, scenario, ARG);
                    let state = wasm_state(&hosts.port, guest.instance_id()).unwrap();
                    hosts.destroy(guest);
                    let call = PluginCall {
                        tenant: A,
                        scenario: scenario.into(),
                        arg: ARG,
                        budget: FUEL,
                        quantum: QUANTUM,
                        deadline: u64::MAX,
                    };
                    let result = wasm_run_isolated(&binary, 2, &call, u64::MAX);
                    crate::observations::pair(
                        "result",
                        &result,
                        &wasm_run_isolated(BLOB_PLUGIN.as_bytes(), 2, &call, u64::MAX),
                    );
                    crate::observations::pair(
                        "status and value",
                        &(result.status, result.value),
                        &(status, value),
                    );
                    crate::observations::pair("result.consumed", &result.consumed, &state.consumed);
                    crate::observations::pair("result.poisoned", &result.poisoned, &state.poisoned);
                    crate::observations::pair(
                        "result.resources",
                        &result.resources,
                        &state.resources,
                    );
                    crate::observations::pair("result.lends", &result.lends, &state.lends);
                    crate::observations::ordering("result.slices", &result.slices, &0);
                }
            },
        )
    }

    #[test]
    fn isolated_guest_reports_startup_and_fuel_failures() {
        crate::observations::collect(
            "components/isolated_guest_reports_startup_and_fuel_failures",
            || {
                use vesper_nexus::interpreter::{PluginCall, wasm_run_isolated};
                let call = PluginCall {
                    tenant: A,
                    scenario: scenario::FOREVER.into(),
                    arg: 0,
                    budget: 200,
                    quantum: 20,
                    deadline: u64::MAX,
                };
                for (guest, status) in [(CTOR_THEN_TRAP, UNREACHABLE), (CTOR_NO_RUN, LINK_ERROR)] {
                    let result = wasm_run_isolated(guest.as_bytes(), 1, &call, u64::MAX);
                    crate::observations::pair(
                        "startup failure",
                        &(result.status, result.slices),
                        &(status, 0),
                    );
                    crate::observations::sample(
                        "result.resources result.lends",
                        &(result.resources, result.lends),
                    );
                }
                let mut hosts = Hosts::new(BLOB_PLUGIN, 1);
                let mut guest = hosts.instantiate(A, call.budget);
                hosts.run(&mut guest, scenario::FOREVER, 0);
                let result = wasm_run_isolated(BLOB_PLUGIN.as_bytes(), 1, &call, u64::MAX);
                crate::observations::pair("result.status", &result.status, &OUT_OF_FUEL);
                crate::observations::pair(
                    "result.consumed",
                    &result.consumed,
                    &guest.fuel_consumed(),
                );
                crate::observations::sample(
                    "result.poisoned result.slices 1",
                    &(result.poisoned.get() && result.slices > 1),
                );
                hosts.destroy(guest);
            },
        )
    }

    #[test]
    fn isolated_cancellation_returns_partial_fuel_and_reclaims_live_lends() {
        crate::observations::collect(
            "components/isolated_cancellation_returns_partial_fuel_and_reclaims_live_lends",
            || {
                use vesper_nexus::interpreter::{EPOCH_DEADLINE, PluginCall, wasm_run_isolated};
                const QUANTUM: u64 = 100;
                let text = BLOB_PLUGIN.replace(RETURN_LEND, SPIN_WITH_LEND);
                let run = |quantum, deadline, limit| {
                    let call = PluginCall {
                        tenant: A,
                        scenario: scenario::LEAK_LEND.into(),
                        arg: 0,
                        budget: FUEL,
                        quantum,
                        deadline,
                    };
                    wasm_run_isolated(text.as_bytes(), 2, &call, limit)
                };
                let invalid = run(0, u64::MAX, 1);
                crate::observations::pair(
                    "invalid quantum",
                    &(invalid.status, invalid.consumed, invalid.slices),
                    &(CONFIG, 0, 0),
                );
                let idle = run(QUANTUM, u64::MAX, 0);
                crate::observations::pair(
                    "idle",
                    &(idle.status, idle.consumed, idle.slices),
                    &(PREEMPTED, 0, 0),
                );
                crate::observations::sample("idle.poisoned", &idle.poisoned.get());
                let cancelled = run(QUANTUM, u64::MAX, 1);
                crate::observations::pair(
                    "cancelled",
                    &(cancelled.status, cancelled.slices),
                    &(PREEMPTED, 1),
                );
                crate::observations::sample("reclamation", &(cancelled.resources, cancelled.lends));
                {
                    crate::observations::ordering("partial fuel", &cancelled.consumed, &0);
                    crate::observations::ordering("unspent fuel", &cancelled.consumed, &FUEL);
                };
                crate::observations::sample("cancelled.poisoned", &cancelled.poisoned.get());
                let expired = run(QUANTUM, 1, 2);
                crate::observations::pair(
                    "deadline",
                    &(expired.status, expired.slices),
                    &(EPOCH_DEADLINE, 2),
                );
                crate::observations::pair(
                    "expired.consumed",
                    &expired.consumed,
                    &cancelled.consumed,
                );
                crate::observations::sample(
                    "expired resources",
                    &(expired.resources, expired.lends),
                );
                crate::observations::sample("expired.poisoned", &expired.poisoned.get());
            },
        )
    }

    #[test]
    fn component_text_registers_and_executes_the_plugin_world() {
        crate::observations::collect(
            "components/component_text_registers_and_executes_the_plugin_world",
            || {
                for text in [BLOB_PLUGIN, &split_blob_adapters()] {
                    let mut hosts = Hosts::new(text, 4);
                    let encoded = wasm_component_text(text.as_bytes()).unwrap();
                    hosts.engine.compile(&encoded).unwrap();
                    hosts.port = wasm_host(text.as_bytes(), 4).unwrap();
                    let mut guest = hosts.instantiate(A, FUEL);
                    hosts.run(&mut guest, scenario::HAPPY, 0);
                    let first = hosts.run(&mut guest, scenario::LEAK_RAW, 42);
                    hosts.run(&mut guest, scenario::PEEK_RAW, first);
                    hosts.run(&mut guest, scenario::LEND_UNLEND_DROP, 0);
                    let ticket = hosts.run(&mut guest, scenario::LEAK_LEND, 0);
                    hosts.run(&mut guest, scenario::UNLEND, ticket);
                    hosts.run(&mut guest, scenario::SPIN, 128);
                    hosts.run(&mut guest, scenario::DROP_WHILE_LENT, 0);
                    hosts.destroy(guest);
                    for mode in [
                        scenario::DOUBLE_DROP,
                        scenario::USE_AFTER_MOVE,
                        scenario::BORROW_AFTER_DROP,
                        scenario::FOREVER,
                    ] {
                        let mut guest = hosts.instantiate(B, 5000);
                        hosts.run(&mut guest, mode, 0);
                        crate::observations::sample("guest.is poisoned", &guest.is_poisoned());
                        hosts.destroy(guest);
                    }
                }
            },
        )
    }

    #[test]
    fn component_text_start_failures_reclaim_the_only_slot() {
        crate::observations::collect(
            "components/component_text_start_failures_reclaim_the_only_slot",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 1);
                for (text, expected) in [(CTOR_THEN_TRAP, UNREACHABLE), (CTOR_NO_RUN, LINK_ERROR)] {
                    let encoded = wasm_component_text(text.as_bytes()).unwrap();
                    hosts.engine.compile(&encoded).unwrap();
                    let id = wasm_register_component(&mut hosts.port, text.as_bytes()).unwrap();
                    for tenant in [A, A, B] {
                        crate::observations::pair(
                            "start error",
                            &wasm_instantiate_component(&mut hosts.port, id, tenant, FUEL),
                            &Err(expected),
                        );
                        let mut guest = hosts.instantiate(tenant, FUEL);
                        hosts.run(&mut guest, scenario::HAPPY, 0);
                        hosts.destroy(guest);
                    }
                }
            },
        )
    }

    #[test]
    fn component_text_lifts_post_return_and_retains_private_state() {
        crate::observations::collect(
            "components/component_text_lifts_post_return_and_retains_private_state",
            || {
                let mut hosts = Hosts::new(CLEANUP, 1);
                let encoded = wasm_component_text(CLEANUP.as_bytes()).unwrap();
                hosts.engine.compile(&encoded).unwrap();
                hosts.port = wasm_host(CLEANUP.as_bytes(), 1).unwrap();
                let mut guest = hosts.instantiate(A, FUEL);
                for value in [0, 7, 12, 13] {
                    hosts.run(&mut guest, scenario::HAPPY, value);
                }
                hosts.destroy(guest);
            },
        )
    }

    #[test]
    fn component_text_rejections_leave_the_registry_unchanged() {
        crate::observations::collect(
            "components/component_text_rejections_leave_the_registry_unchanged",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 1);
                for (before, after) in [
                    ("(own $blob)", "(borrow $blob)"),
                    ("resource.drop $blob", "resource.drop $missing"),
                    (
                        r#"canon lower (func $host "unlend")"#,
                        r#"canon lower (func $other "unlend")"#,
                    ),
                    ("(func $ctor (param i32)", "(func $ctor (param i64)"),
                    ("(func $tag (param i32)", "(func $ctor (param i32)"),
                    ("(instance $hi)", "(instance $unknown)"),
                    ("(instantiate $m", "(instantiate $other"),
                    ("(result s64)", "(result s32)"),
                    ("(core func $i", "(core func $invalid"),
                    ("(core module $m", "(core module $m (table 2 1 funcref)"),
                ] {
                    let text = BLOB_PLUGIN.replacen(before, after, 1);
                    crate::observations::pair("malformed source", &text, &BLOB_PLUGIN);
                    crate::observations::sample(
                        "bad registration",
                        &wasm_register_component(&mut hosts.port, text.as_bytes()).is_err(),
                    );
                }
                for text in [
                    b"".as_slice(),
                    b"(component",
                    b"(component \xff)",
                    b"(component) ()",
                ] {
                    crate::observations::sample(
                        "unsupported",
                        &wasm_register_component(&mut hosts.port, text).is_err(),
                    );
                }
                crate::observations::sample(
                    "valid component",
                    &wasm_register_component(&mut hosts.port, BLOB_PLUGIN.as_bytes()),
                );
            },
        )
    }

    fn split_blob_adapters() -> String {
        let (prefix, rest) = BLOB_PLUGIN.split_once("(core instance $hi").unwrap();
        let (_, suffix) = rest.split_once("(func (export \"run\")").unwrap();
        let prefix = prefix
            .replace(r#"(import "h" "ctor""#, r#"(import "new" "item""#)
            .replace(r#"(import "h" "consume""#, r#"(import "take" "item""#)
            .replace(r#"(import "h" "unlend""#, r#"(import "other" "unlend""#);
        format!(
            r#"{prefix}
            (core instance $make (export "item" (func $ctor)))
            (core instance $take (export "item" (func $consume)))
            (core instance $rest
                (export "tag" (func $tag))
                (export "lend" (func $lend))
                (export "raw" (func $raw))
                (export "unlend" (func $unlend))
                (export "peek" (func $peek))
                (export "drop" (func $drop)))
            (core instance $i (instantiate $m
                (with "h" (instance $rest))
                (with "take" (instance $take))
                (with "other" (instance $rest))
                (with "new" (instance $make))))
            (func (export "run"){suffix}"#
        )
    }

    #[test]
    fn scoped_adapter_exports_resolve_by_argument_and_field() {
        crate::observations::collect(
            "components/scoped_adapter_exports_resolve_by_argument_and_field",
            || {
                let source = split_blob_adapters();
                let mut hosts = Hosts::new(&source, 8);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                crate::observations::sample("first return", &hosts.run(&mut a, scenario::HAPPY, 0));
                crate::observations::sample(
                    "second return",
                    &hosts.run(&mut a, scenario::LEND_UNLEND_DROP, 0),
                );
                let handle = hosts.run(&mut a, scenario::LEAK_RAW, 45);
                crate::observations::pair(
                    "other instance",
                    &hosts.run(&mut b, scenario::PEEK_RAW, handle),
                    &u64::MAX,
                );
                crate::observations::sample(
                    "post return",
                    &hosts.run(&mut a, scenario::PEEK_RAW, handle),
                );
                hosts.run(&mut b, scenario::DROP_WHILE_LENT, 0);
                hosts.destroy(a);
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn invalid_adapter_graphs_do_not_register() {
        crate::observations::collect("components/invalid_adapter_graphs_do_not_register", || {
            let source = split_blob_adapters();
            let mut hosts = Hosts::new(BLOB_PLUGIN, 4);
            for (before, after) in [
                (r#"(with "new" (instance $make))"#, ""),
                (
                    r#"(with "take" (instance $take))"#,
                    r#"(with "take" (instance $rest))"#,
                ),
                (r#"(with "new""#, r#"(with "other""#),
                (r#"(export "lend""#, r#"(export "tag""#),
                (r#"(import "new" "item""#, r#"(import "new" "tag""#),
                (
                    r#"(export "item" (func $ctor))"#,
                    r#"(export "item" (func $drop))"#,
                ),
                (
                    r#"(with "h" (instance $rest))"#,
                    r#"(with "h" (instance 55))"#,
                ),
            ] {
                let invalid = source.replacen(before, after, 1);
                let bytes = wat::parse_str(&invalid).unwrap();
                crate::observations::sample(
                    "wasmtime rejection",
                    &hosts.engine.compile(&bytes).is_err(),
                );
                crate::observations::sample(
                    "registration rejection",
                    &wasm_register_component(&mut hosts.port, &bytes).is_err(),
                );
            }
            // An unused adapter must not implicitly satisfy imports under
            // the empty module name when no arguments were supplied.
            let unbound = BLOB_PLUGIN
                .replace(r#"(with "h" (instance $hi))"#, "")
                .replace(r#"(import "h""#, r#"(import """#);
            let invalid = wat::parse_str(unbound).unwrap();
            crate::observations::sample(
                "wasmtime graph rejection",
                &hosts.engine.compile(&invalid).is_err(),
            );
            crate::observations::sample(
                "graph rejection",
                &wasm_register_component(&mut hosts.port, &invalid).is_err(),
            );
            let bytes = wat::parse_str(&source).unwrap();
            crate::observations::sample(
                "valid graph",
                &wasm_register_component(&mut hosts.port, &bytes),
            );
        })
    }

    const CLEANUP: &str = r#"(component
        (core module $m
            (global $last (mut i64) (i64.const 0))
            (func (export "step") (param i32 i64) (result i64)
                (i64.add (local.get 1) (global.get $last)))
            (func $bump (param i64)
                (global.set $last (i64.add (local.get 0) (i64.const 1))))
            (func (export "after") (param i64) (local $n i32)
                (local.set $n (i32.const 64))
                (loop
                    (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                    (br_if 0 (local.get $n)))
                (call $bump (local.get 0))))
        (core instance $i (instantiate $m))
        (func (export "run") (param "scenario" u32) (param "arg" u64) (result s64)
            (canon lift (core func $i "step") (post-return (core func $i "after")))))"#;

    #[test]
    fn post_return_preserves_the_lifted_result_across_preemption() {
        crate::observations::collect(
            "components/post_return_preserves_the_lifted_result_across_preemption",
            || {
                const QUANTUM: u64 = 10;
                let mut hosts = Hosts::new(CLEANUP, 1);
                let mut guest = hosts.instantiate(A, FUEL);
                crate::observations::sample(
                    "lifted result",
                    &hosts.run(&mut guest, scenario::HAPPY, 3),
                );
                let request = PluginRequest {
                    id: guest.instance_id(),
                    scenario: u64::from(scenario::HAPPY),
                    arg: 5,
                    quantum: QUANTUM,
                    deadline: u64::MAX,
                };
                wasm_admit(&mut hosts.port, &[request]).unwrap();
                let value = hosts
                    .engine
                    .call_run(&mut guest, scenario::HAPPY, 5)
                    .unwrap();
                crate::observations::sample("value", &value);
                loop {
                    let event = wasm_dispatch(&mut hosts.port, 0).unwrap();
                    if event.status == PREEMPTED {
                        continue;
                    }
                    crate::observations::pair("event.status", &event.status, &OK);
                    crate::observations::ordering("event.slice", &event.slice, &1);
                    crate::observations::pair("event.value", &event.value, &(value as u64));
                    break;
                }
                hosts.check(&guest);
                crate::observations::sample(
                    "cleaned up",
                    &hosts.run(&mut guest, scenario::HAPPY, 2),
                );
                hosts.destroy(guest);
            },
        )
    }

    #[test]
    fn cleanup_spends_the_call_budget_and_traps_poison_the_guest() {
        crate::observations::collect(
            "components/cleanup_spends_the_call_budget_and_traps_poison_the_guest",
            || {
                const SHORT_BUDGET: u64 = 50;
                for (budget, body, status) in [
                    (SHORT_BUDGET, "(call $bump (local.get 0))", OUT_OF_FUEL),
                    (FUEL, "unreachable", UNREACHABLE),
                ] {
                    let text = CLEANUP.replace("(call $bump (local.get 0))", body);
                    let mut hosts = Hosts::new(&text, 1);
                    let mut guest = hosts.instantiate(A, budget);
                    let id = guest.instance_id();
                    crate::observations::sample(
                        "call failed",
                        &hosts
                            .engine
                            .call_run(&mut guest, scenario::HAPPY, 5)
                            .is_err(),
                    );
                    let failure = wasm_call(&mut hosts.port, id, scenario::HAPPY, 5);
                    crate::observations::pair("failure.status", &failure.status, &status);
                    hosts.check(&guest);
                    hosts.run(&mut guest, scenario::HAPPY, 5);
                    hosts.destroy(guest);
                }
            },
        )
    }

    #[test]
    fn malformed_post_return_is_rejected_before_admission() {
        crate::observations::collect(
            "components/malformed_post_return_is_rejected_before_admission",
            || {
                const OPTION: &str = r#"(post-return (core func $i "after"))"#;
                let engine = NexusEngine::new(NexusConfig::default()).unwrap();
                for replacement in [
                    format!("{OPTION} {OPTION}"),
                    r#"(post-return (core func $i "step"))"#.to_owned(),
                    r#"(post-return (core func $i "missing"))"#.to_owned(),
                ] {
                    let bytes = wat::parse_str(CLEANUP.replace(OPTION, &replacement)).unwrap();
                    crate::observations::sample(
                        "invalid encoding",
                        &engine.compile(&bytes).is_err(),
                    );
                    crate::observations::sample("bad post return", &wasm_host(&bytes, 1).is_err());
                }
            },
        )
    }

    const MULTI_EXPORT: &str = r#"(component
        (core module $m
            (global $sum (mut i64) (i64.const 0))
            (func (export "step") (param i32 i64) (result i64)
                (global.set $sum (i64.add (global.get $sum) (local.get 1)))
                (global.get $sum))
            (func (export "other") (param i32 i64) (result i64)
                (i64.const 99))
            (func (export "ping"))
            (func (export "float") (param f32 f64) (result f64) (local.get 1))
            (func (export "check") (param i32) (result i32) (local.get 0)))
        (core instance $i (instantiate $m))
        (type $action (func (param "mode" u32) (param "value" u64) (result s64)))
        (alias core export $i "step" (core func $step))
        (alias core export $i "other" (core func $other))
        (func $a (type $action) (canon lift (core func $step)))
        (func $b (type $action) (canon lift (core func $other)))
        (export "backup" (func $b))
        (func (export "notify") (canon lift (core func $i "ping")))
        (func (export "sample") (param "in-a" f32) (param "in-b" f64) (result f64)
            (canon lift (core func $i "float")))
        (export "run" (func $a) (func (type $action)))
        (func (export "check") (param "value" u8) (result bool)
            (canon lift (core func $i "check"))))"#;

    #[test]
    fn run_is_selected_by_name_across_lifts_and_export_aliases() {
        crate::observations::collect(
            "components/run_is_selected_by_name_across_lifts_and_export_aliases",
            || {
                for (binding, values) in [("$a", [3, 8]), ("$b", [99, 99])] {
                    let source = MULTI_EXPORT.replace(
                        r#"(export "run" (func $a)"#,
                        &format!(r#"(export "run" (func {binding})"#),
                    );
                    let mut hosts = Hosts::new(&source, 4);
                    let mut instance = hosts.instantiate(A, FUEL);
                    crate::observations::pair(
                        "hosts.run",
                        &hosts.run(&mut instance, scenario::HAPPY, 3),
                        &values[0],
                    );
                    crate::observations::pair(
                        "hosts.run 2",
                        &hosts.run(&mut instance, scenario::HAPPY, 5),
                        &values[1],
                    );
                    hosts.destroy(instance);
                }
            },
        )
    }

    #[test]
    fn invalid_unused_lifts_and_duplicate_exports_are_rejected() {
        crate::observations::collect(
            "components/invalid_unused_lifts_and_duplicate_exports_are_rejected",
            || {
                let engine = NexusEngine::new(NexusConfig::default()).unwrap();
                for (before, after) in [
                    (r#"(export "notify")"#, r#"(export "backup")"#),
                    (r#"(param "in-b" f64)"#, r#"(param "in-a" f64)"#),
                    (r#"(param "in-a" f32)"#, r#"(param "in-a" f64)"#),
                    ("(result bool)", "(result u64)"),
                    (r#"(core func $i "float")"#, r#"(core func $i "missing")"#),
                    (r#"(core func $i "ping")"#, r#"(core func $i "other")"#),
                ] {
                    let source = MULTI_EXPORT.replacen(before, after, 1);
                    let bytes = wat::parse_str(&source).unwrap();
                    crate::observations::sample("invalid lift", &engine.compile(&bytes).is_err());
                    crate::observations::sample("invalid export", &wasm_host(&bytes, 4).is_err());
                }
            },
        )
    }

    #[test]
    fn freestanding_component_lifts_a_differently_named_core_export() {
        crate::observations::collect(
            "components/freestanding_component_lifts_a_differently_named_core_export",
            || {
                const GUEST: &str = r#"(component
            (core module $m
                (global $sum (mut i64) (i64.const 0))
                (func (export "step") (param i32 i64) (result i64)
                    (global.set $sum (i64.add (global.get $sum) (local.get 1)))
                    (global.get $sum)))
            (core instance $i (instantiate $m))
            (func (export "run") (param "scenario" u32) (param "arg" u64) (result s64)
                (canon lift (core func $i "step"))))"#;
                let mut hosts = Hosts::new(GUEST, 2);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                crate::observations::sample("first call", &hosts.run(&mut a, scenario::HAPPY, 3));
                crate::observations::sample("second call", &hosts.run(&mut a, scenario::HAPPY, 5));
                crate::observations::sample("other tenant", &hosts.run(&mut b, scenario::HAPPY, 5));
                hosts.destroy(a);
                hosts.destroy(b);
                let missing = GUEST.replace("(export \"step\")", "(export \"other\")");
                crate::observations::pair(
                    "missing run",
                    &wasm_host(&wat::parse_str(missing).unwrap(), 2).unwrap_err(),
                    &LINK_ERROR,
                );
            },
        )
    }

    #[test]
    fn component_images_survive_host_calls_and_preemption() {
        crate::observations::collect(
            "components/component_images_survive_host_calls_and_preemption",
            || {
                const LOOPS: u64 = 30;
                const QUANTUM: u64 = 20;
                let text = stateful_component();
                let mut hosts = Hosts::new(&text, 4);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                let first = hosts.run(&mut a, scenario::SPIN, LOOPS);
                let second = hosts.run(&mut a, scenario::SPIN, LOOPS);
                crate::observations::pair("first", &first, &second);
                crate::observations::pair(
                    "first 2",
                    &first,
                    &hosts.run(&mut b, scenario::SPIN, LOOPS),
                );
                let expected = [
                    hosts
                        .engine
                        .call_run(&mut a, scenario::SPIN, LOOPS)
                        .unwrap(),
                    hosts
                        .engine
                        .call_run(&mut b, scenario::SPIN, LOOPS)
                        .unwrap(),
                ];
                let calls = [a.instance_id(), b.instance_id()].map(|id| PluginRequest {
                    id,
                    scenario: scenario::SPIN.into(),
                    arg: LOOPS,
                    quantum: QUANTUM,
                    deadline: u64::MAX,
                });
                wasm_admit(&mut hosts.port, &calls).unwrap();
                let mut done = [false; 2];
                while wasm_progress(&hosts.port).remaining != 0 {
                    for (i, completed) in done.iter_mut().enumerate() {
                        if *completed {
                            continue;
                        }
                        let event = wasm_dispatch(&mut hosts.port, i as u64).unwrap();
                        if event.status != PREEMPTED {
                            crate::observations::pair(
                                "event",
                                &(event.status, event.value),
                                &(OK, expected[i] as u64),
                            );
                            crate::observations::ordering("event.slice", &event.slice, &1);
                            *completed = true;
                        }
                    }
                }
                crate::observations::sample("done", &done);
                hosts.check(&a);
                hosts.check(&b);
                hosts.destroy(a);
                // B now occupies A's former host position, with its own image.
                hosts.run(&mut b, scenario::SPIN, LOOPS);
                let mut restarted = hosts.instantiate(A, FUEL);
                crate::observations::pair(
                    "new instance",
                    &hosts.run(&mut restarted, scenario::SPIN, LOOPS),
                    &first,
                );
                hosts.destroy(restarted);
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn component_images_are_private_to_each_scheduled_task() {
        crate::observations::collect(
            "components/component_images_are_private_to_each_scheduled_task",
            || {
                use vesper_nexus::interpreter::{
                    PluginCall, PluginEvent, wasm_job, wasm_plugin, wasm_poll, wasm_schedule,
                };

                const LOOPS: u64 = 20;
                const QUANTUM: u64 = 10;
                const MAX_EVENTS: usize = 256;
                let text = stateful_component();
                let bytes = wat::parse_str(&text).unwrap();
                let mut hosts = Hosts::new(&text, 2);
                let mut guest = hosts.instantiate(A, FUEL);
                let expected = hosts.run(&mut guest, scenario::SPIN, LOOPS);
                let hosted_consumed = guest.fuel_consumed();
                hosts.destroy(guest);
                let args = [u64::from(scenario::SPIN), LOOPS];
                for budget in 0..=hosted_consumed {
                    let direct = wasm_plugin(&bytes, &args, budget, A, &mut [], &mut []);
                    match hosts.spin_with_budget(budget, LOOPS) {
                        Some(run) => crate::observations::pair("direct", &direct, &run),
                        None => crate::observations::pair(
                            "budget exhaustion",
                            &(direct.status, direct.consumed),
                            &(OUT_OF_FUEL, budget),
                        ),
                    }
                }
                let run = |input: &[u8]| {
                    crate::observations::sample(
                        "missing export length",
                        &vesper_nexus::wit_gen::wit_missing_export(
                            vesper_nexus::PLUGIN_WIT.as_bytes(),
                            "",
                            input,
                        )
                        .unwrap()
                        .len(),
                    );
                    let direct = wasm_plugin(input, &args, FUEL, A, &mut [], &mut []);
                    crate::observations::pair(
                        "completed call",
                        &(direct.status, direct.value),
                        &(OK, expected),
                    );
                    let mut job = wasm_job(input, &args, FUEL, A, QUANTUM).unwrap();
                    let mut slices = 0;
                    loop {
                        slices += 1;
                        let run = wasm_poll(&mut job, &mut [], &mut []);
                        if run.status != PREEMPTED {
                            crate::observations::pair("run", &run, &direct);
                            break;
                        }
                    }
                    crate::observations::ordering("slices", &slices, &1);
                    let calls = [A, B].map(|tenant| PluginCall {
                        tenant,
                        scenario: args[0],
                        arg: LOOPS,
                        budget: FUEL,
                        quantum: QUANTUM,
                        deadline: u64::MAX,
                    });
                    let mut events = [PluginEvent {
                        job: 0,
                        tenant: 0,
                        slice: 0,
                        consumed: 0,
                        value: 0,
                        status: 0,
                    }; MAX_EVENTS];
                    let result = wasm_schedule(input, &calls, 0, false, 0, &mut events);
                    crate::observations::pair("result.status", &result.status, &OK);
                    crate::observations::pair(
                        "dispatch count",
                        &result.count,
                        &(calls.len() as u64 * slices),
                    );
                    let mut scoped_trace = events;
                    scoped_trace.fill(PluginEvent {
                        status: FINISHED,
                        ..events[0]
                    });
                    let scoped = wasm_run_scoped(input, 0, &calls, &mut scoped_trace);
                    crate::observations::pair(
                        "scoped count",
                        &(scoped.status, scoped.slices),
                        &(OK, result.count),
                    );
                    crate::observations::sample(
                        "scoped release",
                        &(scoped.instances, scoped.cancelled, scoped.poisoned),
                    );
                    crate::observations::pair(
                        "direct.consumed",
                        &direct.consumed,
                        &hosted_consumed,
                    );
                    crate::observations::pair(
                        "scoped dispatch order",
                        &&scoped_trace[..result.count as usize],
                        &&events[..result.count as usize],
                    );
                    for (event, tenant) in events[..result.count as usize].iter().rev().zip([B, A])
                    {
                        crate::observations::pair("event.tenant", &event.tenant, &tenant);
                        crate::observations::pair(
                            "tenant completion",
                            &(event.status, event.value, event.consumed),
                            &(OK, expected, direct.consumed),
                        );
                    }
                    (direct, events)
                };
                let oracle = run(&bytes);
                crate::observations::pair("text", &run(text.as_bytes()), &oracle);
                let encoded = wasm_component_text(text.as_bytes()).unwrap();
                hosts.engine.compile(&encoded).unwrap();
                crate::observations::pair("binary", &run(&encoded), &oracle);
                let unbounded = text.replace("(table 1 3 funcref)", "(table 1 funcref)");
                let bytes = wat::parse_str(&unbounded).unwrap();
                crate::observations::pair("unbounded", &run(unbounded.as_bytes()), &run(&bytes));
            },
        )
    }

    #[test]
    fn blob_fuel_boundaries_match_through_calls_traps_and_returns() {
        crate::observations::collect(
            "components/blob_fuel_boundaries_match_through_calls_traps_and_returns",
            || {
                const MAX_BUDGET: u64 = 80;
                const ARG: u64 = 2;
                let mut hosts = Hosts::new(BLOB_PLUGIN, 2);
                for scenario in scenario::HAPPY..=scenario::BORROW_AFTER_DROP {
                    for budget in 0..=MAX_BUDGET {
                        let mut guest = hosts.instantiate(A, budget);
                        hosts.run(&mut guest, scenario, ARG);
                        hosts.destroy(guest);
                    }
                }
            },
        )
    }

    #[test]
    fn initializer_entry_is_charged_once_even_when_start_yields() {
        crate::observations::collect(
            "components/initializer_entry_is_charged_once_even_when_start_yields",
            || {
                use vesper_nexus::interpreter::{wasm_job, wasm_plugin, wasm_poll};
                const RUN: &str = r#"(func (export "run") (param $s i32)"#;
                const START: &str = r#"
            (func $start (local $i i32)
                (loop $more
                    (local.set $i (i32.add (local.get $i) (i32.const 1)))
                    (br_if $more (i32.lt_u (local.get $i) (i32.const 10)))))
            (start $start)
        "#;
                const QUANTUM: u64 = 1;
                const LOOPS: u64 = 2;
                let text = BLOB_PLUGIN.replace(RUN, &format!("{START}{RUN}"));
                let binary = wat::parse_str(&text).unwrap();
                let mut hosts = Hosts::new(&text, 0);
                let mut guest = hosts.instantiate(A, FUEL);
                let start = guest.fuel_consumed();
                let value = hosts.run(&mut guest, scenario::SPIN, LOOPS);
                let total = guest.fuel_consumed();
                hosts.destroy(guest);
                let args = [u64::from(scenario::SPIN), LOOPS];
                for budget in 0..=total {
                    let direct = wasm_plugin(&binary, &args, budget, A, &mut [], &mut []);
                    let mut job = wasm_job(&binary, &args, budget, A, QUANTUM).unwrap();
                    match hosts.spin_with_budget(budget, LOOPS) {
                        Some(run) => crate::observations::pair("direct", &direct, &run),
                        None => crate::observations::pair(
                            "exhausted",
                            &(direct.status, direct.consumed),
                            &(OUT_OF_FUEL, budget),
                        ),
                    }
                    let mut yielded_in_start = false;
                    loop {
                        let event = wasm_poll(&mut job, &mut [], &mut []);
                        if event.status != PREEMPTED {
                            crate::observations::pair("event", &event, &direct);
                            break;
                        }
                        yielded_in_start |= event.consumed < start;
                    }
                    if budget == total {
                        crate::observations::sample("yielded in start", &yielded_in_start);
                        crate::observations::pair(
                            "direct total",
                            &(direct.status, direct.value, direct.consumed),
                            &(OK, value, total),
                        );
                    }
                }
            },
        )
    }

    #[test]
    fn scheduling_text_errors_precede_resource_and_trace_changes() {
        crate::observations::collect(
            "components/scheduling_text_errors_precede_resource_and_trace_changes",
            || {
                use vesper_nexus::interpreter::{
                    BlobSlot, PluginCall, PluginEvent, wasm_job, wasm_plugin, wasm_schedule,
                };
                let calls = [PluginCall {
                    tenant: A,
                    scenario: scenario::LEAK_RAW.into(),
                    arg: 42,
                    budget: FUEL,
                    quantum: FUEL,
                    deadline: u64::MAX,
                }];
                let args = [calls[0].scenario, calls[0].arg];
                let sentinel = PluginEvent {
                    job: 7,
                    tenant: B,
                    slice: 3,
                    status: PREEMPTED,
                    consumed: 4,
                    value: 11,
                };
                let mut events = [sentinel];
                let mut slots = [BlobSlot::vacant()];
                let mut tickets = [BlobSlot::vacant()];
                for input in [
                    b"(component".as_slice(),
                    b"(component (bogus))",
                    b"(component \xff)",
                ] {
                    let expected = wasm_component_text(input).unwrap_err();
                    let run = wasm_plugin(input, &args, FUEL, A, &mut slots, &mut tickets);
                    crate::observations::pair(
                        "text error",
                        &(run.status, run.consumed),
                        &(expected, 0),
                    );
                    crate::observations::pair("slots", &slots, &[BlobSlot::vacant()]);
                    crate::observations::pair("tickets", &tickets, &[BlobSlot::vacant()]);
                    crate::observations::pair(
                        "job error",
                        &wasm_job(input, &args, FUEL, A, FUEL).unwrap_err(),
                        &expected,
                    );
                    let result = wasm_schedule(input, &calls, 1, false, 0, &mut events);
                    crate::observations::pair(
                        "scheduler error",
                        &(result.status, result.count),
                        &(expected, 0),
                    );
                    crate::observations::pair("events", &events, &[sentinel]);
                }
            },
        )
    }

    #[test]
    fn component_image_initialization_checks_bounds_before_admission() {
        crate::observations::collect(
            "components/component_image_initialization_checks_bounds_before_admission",
            || {
                use vesper_nexus::interpreter::{BOUNDS, wasm_job};
                const ACTIVE: &str = "(data (i32.const 0)";
                const OUTSIDE: &str = "(data (i32.const 65536)";
                let text = stateful_component().replace(ACTIVE, OUTSIDE);
                let bytes = wat::parse_str(&text).unwrap();
                let mut hosts = Hosts::new(&text, 2);
                for _ in 0..2 {
                    crate::observations::sample(
                        "initialization",
                        &hosts
                            .engine
                            .instantiate_with_fuel(&hosts.component, A, FUEL)
                            .err(),
                    );
                    crate::observations::pair(
                        "instantiate",
                        &wasm_instantiate(&mut hosts.port, A, FUEL),
                        &Err(BOUNDS),
                    );
                    crate::observations::pair(
                        "binary job",
                        &wasm_job(&bytes, &[0, 0], FUEL, A, FUEL).unwrap_err(),
                        &BOUNDS,
                    );
                    crate::observations::pair(
                        "text job",
                        &wasm_job(text.as_bytes(), &[0, 0], FUEL, A, FUEL).unwrap_err(),
                        &BOUNDS,
                    );
                }
                let over_limit = stateful_component().replace("(memory 1 2)", "(memory 5)");
                crate::observations::pair(
                    "link",
                    &wasm_host(&wat::parse_str(over_limit).unwrap(), 2).unwrap_err(),
                    &LINK_ERROR,
                );
            },
        )
    }

    fn stateful_component() -> String {
        const RUN: &str = r#"(func (export "run") (param $s i32)"#;
        const STATE: &str = r#"
            (memory 1 2)
            (data (i32.const 0) "\07")
            (table 1 3 funcref)
            (global $calls (mut i64) (i64.const 0))
            (func $start
              (global.set $calls (i64.const 10))
              (i32.store8 (i32.const 0) (i32.add (i32.load8_u (i32.const 0)) (i32.const 1))))
            (start $start)
        "#;
        const LOOP: &str = "(block $done";
        const UPDATE: &str = r#"
            (global.set $calls (i64.add (global.get $calls) (i64.const 1)))
            (drop (memory.grow (i32.const 1)))
            (drop (table.grow (ref.null func) (i32.const 1)))
            (i32.store8 (i32.const 0) (i32.add (i32.load8_u (i32.const 0)) (i32.const 1)))
        "#;
        const COUNTER: &str = "(return (local.get $i))";
        const SNAPSHOT: &str = r#"
            (return (i64.or (i64.shl (global.get $calls) (i64.const 32))
              (i64.extend_i32_u (i32.or (i32.shl (i32.load8_u (i32.const 0)) (i32.const 16))
                (i32.or (i32.shl (memory.size) (i32.const 8)) (table.size))))))
        "#;
        BLOB_PLUGIN
            .replace(RUN, &format!("{STATE}{RUN}"))
            .replace(LOOP, &format!("{UPDATE}{LOOP}"))
            .replace(COUNTER, SNAPSHOT)
    }

    #[test]
    fn shared_tables_match_across_calls_tenants_and_restarts() {
        crate::observations::collect(
            "components/shared_tables_match_across_calls_tenants_and_restarts",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 8);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                crate::observations::pair(
                    "busy tenant",
                    &hosts
                        .engine
                        .instantiate_with_fuel(&hosts.component, A, FUEL)
                        .err(),
                    &Some(PluginError::TenantBusy(A)),
                );
                crate::observations::pair(
                    "wasm instantiate",
                    &wasm_instantiate(&mut hosts.port, A, FUEL),
                    &Err(TENANT_BUSY),
                );
                let raw = hosts.run(&mut a, scenario::LEAK_RAW, 42);
                let ticket = hosts.run(&mut a, scenario::LEAK_LEND, 0);
                hosts.run(&mut a, scenario::LEAK_RAW, 17);
                let other = hosts.run(&mut b, scenario::LEAK_RAW, 7);
                hosts.run(&mut b, scenario::PEEK_RAW, raw);
                hosts.run(&mut a, scenario::PEEK_RAW, raw);
                hosts.run(&mut b, scenario::UNLEND, ticket);
                hosts.run(&mut a, scenario::UNLEND, ticket ^ 1);
                hosts.destroy(a);
                let mut a = hosts.instantiate(A, FUEL);
                // Multiple free slots must be reissued in the same order with
                // the next generation, even when the previous tenant is back.
                hosts.run(&mut a, scenario::LEAK_RAW, 32);
                let fresh = hosts.run(&mut a, scenario::LEAK_LEND, 0);
                hosts.run(&mut a, scenario::LEAK_RAW, 15);
                hosts.run(&mut a, scenario::PEEK_RAW, raw);
                hosts.run(&mut b, scenario::PEEK_RAW, other);
                hosts.run(&mut a, scenario::UNLEND, ticket);
                hosts.run(&mut a, scenario::UNLEND, fresh);
                hosts.run(&mut a, scenario::UNLEND, fresh);
                hosts.destroy(b);
                hosts.destroy(a);
            },
        )
    }

    #[test]
    fn poison_and_budget_are_per_instance_and_survive_rejected_calls() {
        crate::observations::collect(
            "components/poison_and_budget_are_per_instance_and_survive_rejected_calls",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 2);
                let mut b = hosts.instantiate(B, FUEL);
                for scenario in [
                    scenario::DROP_WHILE_LENT,
                    scenario::DOUBLE_DROP,
                    scenario::USE_AFTER_MOVE,
                    scenario::BORROW_AFTER_DROP,
                    scenario::SPIN,
                ] {
                    let mut a = hosts.instantiate(A, 5000);
                    hosts.run(&mut a, scenario::HAPPY, 0);
                    hosts.run(&mut a, scenario::LEND_UNLEND_DROP, 0);
                    hosts.run(&mut a, scenario, 1_000_000);
                    crate::observations::sample("a.is poisoned", &a.is_poisoned());
                    hosts.run(&mut a, scenario::HAPPY, 0);
                    hosts.run(&mut b, scenario::HAPPY, 0);
                    hosts.destroy(a);
                }
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn table_capacity_is_shared_and_released_on_teardown() {
        crate::observations::collect(
            "components/table_capacity_is_shared_and_released_on_teardown",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 1);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                hosts.run(&mut a, scenario::LEAK_LEND, 0);
                hosts.run(&mut b, scenario::HAPPY, 0);
                crate::observations::sample("b.is poisoned", &b.is_poisoned());
                hosts.destroy(a);
                hosts.destroy(b);
                let mut b = hosts.instantiate(B, FUEL);
                hosts.run(&mut b, scenario::HAPPY, 0);
                hosts.destroy(b);
                let bytes = wat::parse_str(BLOB_PLUGIN).unwrap();
                crate::observations::pair(
                    "wasm host.err",
                    &wasm_host(&bytes, u64::MAX).err(),
                    &Some(CONFIG),
                );
            },
        )
    }

    #[test]
    fn constructor_only_components_run_before_export_lookup_and_rollback() {
        crate::observations::collect(
            "components/constructor_only_components_run_before_export_lookup_and_rollback",
            || {
                for (text, expected) in [(CTOR_THEN_TRAP, UNREACHABLE), (CTOR_NO_RUN, LINK_ERROR)] {
                    let mut hosts = Hosts::new(text, 1);
                    crate::observations::pair(
                        "wasm instantiate",
                        &wasm_instantiate(&mut hosts.port, A, 0),
                        &Err(OUT_OF_FUEL),
                    );
                    // Both fixtures allocate the only slot. A leaked resource or
                    // tenant would change the next failure to RESOURCE or TENANT_BUSY.
                    for tenant in [A, A, B, A] {
                        crate::observations::sample(
                            "bad constructor",
                            &hosts
                                .engine
                                .instantiate_with_fuel(&hosts.component, tenant, FUEL)
                                .err(),
                        );
                        crate::observations::sample(
                            "hosts.engine.shared.table.live count",
                            &hosts.engine.shared().table.live_count(),
                        );
                        crate::observations::pair(
                            "wasm instantiate 2",
                            &wasm_instantiate(&mut hosts.port, tenant, FUEL),
                            &Err(expected),
                        );
                    }
                    let mut empty = wasm_host(&wat::parse_str(text).unwrap(), 0).unwrap();
                    crate::observations::pair(
                        "wasm instantiate 3",
                        &wasm_instantiate(&mut empty, A, FUEL),
                        &Err(RESOURCE),
                    );
                }
            },
        )
    }

    #[test]
    fn starts_run_once_and_roll_back_partial_resources() {
        crate::observations::collect(
            "components/starts_run_once_and_roll_back_partial_resources",
            || {
                const RUN: &str = "(func (export \"run\") (param $s i32)";
                for start in [
                    "",
                    "(drop (i32.const 1))",
                    "(drop (call $ctor (i32.const 1)))",
                    "(drop (call $ctor (i32.const 1))) (drop (call $ctor (i32.const 2)))",
                ] {
                    let text = BLOB_PLUGIN
                        .replace(RUN, &format!("(func $start {start}) (start $start) {RUN}"));
                    let mut hosts = Hosts::new(&text, 3);
                    let a = hosts.instantiate(A, FUEL);
                    hosts.destroy(a);
                }
                let text = BLOB_PLUGIN.replace(RUN, &format!(
            "(func $start (drop (call $ctor (i32.const 42))) (drop (call $ctor (i32.const 7)))) (start $start) {RUN}"
        ));
                let mut hosts = Hosts::new(&text, 3);
                crate::observations::sample(
                    "initial budget",
                    &hosts
                        .engine
                        .instantiate_with_fuel(&hosts.component, A, 0)
                        .err(),
                );
                crate::observations::pair(
                    "wasm instantiate",
                    &wasm_instantiate(&mut hosts.port, A, 0),
                    &Err(OUT_OF_FUEL),
                );
                let mut a = hosts.instantiate(A, FUEL);
                hosts.run(&mut a, scenario::HAPPY, 0);
                hosts.run(&mut a, scenario::HAPPY, 0);
                // B can allocate once. Its second constructor traps, and the
                // first one's slot is available to A immediately afterwards.
                for _ in 0..3 {
                    crate::observations::sample(
                        "rejected start",
                        &hosts
                            .engine
                            .instantiate_with_fuel(&hosts.component, B, FUEL)
                            .err(),
                    );
                    crate::observations::pair(
                        "wasm instantiate 2",
                        &wasm_instantiate(&mut hosts.port, B, FUEL),
                        &Err(RESOURCE),
                    );
                    hosts.run(&mut a, scenario::HAPPY, 0);
                }
                hosts.destroy(a);
                let b = hosts.instantiate(B, FUEL);
                hosts.destroy(b);

                let text = text.replace("(i32.const 42)))", "(i32.const 42))) unreachable");
                let mut hosts = Hosts::new(&text, 1);
                for _ in 0..3 {
                    crate::observations::sample(
                        "trapping start",
                        &hosts
                            .engine
                            .instantiate_with_fuel(&hosts.component, A, FUEL)
                            .err(),
                    );
                    crate::observations::pair(
                        "wasm instantiate 3",
                        &wasm_instantiate(&mut hosts.port, A, FUEL),
                        &Err(UNREACHABLE),
                    );
                }
            },
        )
    }

    #[test]
    fn multiple_components_share_tenant_admission_startup_and_resources() {
        crate::observations::collect(
            "components/multiple_components_share_tenant_admission_startup_and_resources",
            || {
                let mut hosts = Hosts::new(BLOB_PLUGIN, 1);
                let mut a = hosts.instantiate(A, FUEL);
                crate::observations::sample(
                    "wasm register component.is err",
                    &wasm_register_component(&mut hosts.port, &[]).is_err(),
                );
                let bytes = wat::parse_str(CTOR_THEN_TRAP).unwrap();
                let trap = hosts.engine.compile(&bytes).unwrap();
                let component = wasm_register_component(&mut hosts.port, &bytes).unwrap();
                crate::observations::sample("component", &component);
                crate::observations::pair(
                    "wasm instantiate component",
                    &wasm_instantiate_component(&mut hosts.port, u64::MAX, B, FUEL),
                    &Err(LINK_ERROR),
                );
                crate::observations::pair(
                    "occupied",
                    &hosts.engine.instantiate_with_fuel(&trap, A, FUEL).err(),
                    &Some(PluginError::TenantBusy(A)),
                );
                crate::observations::pair(
                    "wasm instantiate component 2",
                    &wasm_instantiate_component(&mut hosts.port, component, A, FUEL),
                    &Err(TENANT_BUSY),
                );
                crate::observations::sample(
                    "trap",
                    &hosts.engine.instantiate_with_fuel(&trap, B, FUEL).err(),
                );
                crate::observations::pair(
                    "wasm instantiate component 3",
                    &wasm_instantiate_component(&mut hosts.port, component, B, FUEL),
                    &Err(UNREACHABLE),
                );
                hosts.run(&mut a, scenario::LEAK_RAW, 17);
                crate::observations::sample(
                    "resource",
                    &hosts.engine.instantiate_with_fuel(&trap, B, FUEL).err(),
                );
                crate::observations::pair(
                    "wasm instantiate component 4",
                    &wasm_instantiate_component(&mut hosts.port, component, B, FUEL),
                    &Err(RESOURCE),
                );
                hosts.check(&a);
                hosts.destroy(a);
                let b = hosts.instantiate(B, FUEL);
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn rejection_log_matches_host_order_and_survives_instance_teardown() {
        crate::observations::collect(
            "components/rejection_log_matches_host_order_and_survives_instance_teardown",
            || {
                const PEEK_RAW: &str = "peek-raw";
                const UNLEND: &str = "unlend";
                const DROP: &str = "resource.drop";
                const CONSUME: &str = "consume";
                let mut hosts = Hosts::new(BLOB_PLUGIN, 8);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                let raw = hosts.run(&mut a, scenario::LEAK_RAW, 42);
                let ticket = hosts.run(&mut a, scenario::LEAK_LEND, 0);
                hosts.run(&mut b, scenario::PEEK_RAW, raw);
                hosts.run(&mut b, scenario::UNLEND, ticket);
                hosts.run(&mut a, scenario::PEEK_RAW, u64::MAX);
                hosts.run(&mut a, scenario::UNLEND, ticket);
                hosts.run(&mut a, scenario::UNLEND, ticket);
                hosts.run(&mut a, scenario::DROP_WHILE_LENT, 0);
                hosts.destroy(a);
                hosts.run(&mut b, scenario::PEEK_RAW, raw);
                let mut records = [PluginRejection::vacant(); 8];
                let observed = wasm_take_rejections(&mut hosts.port, &mut records);
                let expected = hosts.engine.shared().rejections.clone();
                crate::observations::pair(
                    "recorded entries",
                    &(observed as usize),
                    &expected.len(),
                );
                crate::observations::sample("reference size", &expected.len());
                for (record, reference) in records.iter().zip(expected) {
                    let record = record.to_value();
                    crate::observations::pair("record.tenant", &record.tenant, &reference.tenant);
                    let op = match reference.operation {
                        PEEK_RAW => REJECT_PEEK_RAW,
                        UNLEND => REJECT_UNLEND,
                        DROP => REJECT_DROP,
                        CONSUME => REJECT_CONSUME,
                        other => panic!("{other}"),
                    };
                    crate::observations::pair("record.operation", &record.operation, &op);
                    match reference.error {
                        WitTableError::InvalidOrStaleHandle(handle) => {
                            crate::observations::pair(
                                "invalid",
                                &record.status,
                                &TABLE_STATUS_INVALID_HANDLE,
                            );
                            crate::observations::pair(
                                "record.handle",
                                &record.handle,
                                &handle.to_bits(),
                            );
                        }
                        WitTableError::UnauthorizedTenant { actual } => {
                            crate::observations::pair(
                                "unauthorized",
                                &record.status,
                                &TABLE_STATUS_UNAUTHORIZED,
                            );
                            crate::observations::pair("record.tenant 2", &record.tenant, &actual);
                        }
                        WitTableError::ResourceHasActiveBorrows {
                            idx,
                            active_borrows,
                        } => {
                            crate::observations::pair(
                                "active",
                                &record.status,
                                &TABLE_STATUS_ACTIVE_BORROWS,
                            );
                            crate::observations::pair(
                                "borrowed index",
                                &WitHandle::from_bits(record.handle).idx,
                                &idx,
                            );
                            crate::observations::pair(
                                "record.active borrows",
                                &record.active_borrows,
                                &active_borrows,
                            );
                        }
                        other => panic!("{other:?}"),
                    }
                }
                crate::observations::sample(
                    "drained",
                    &wasm_take_rejections(&mut hosts.port, &mut records),
                );
                hosts.run(&mut b, scenario::PEEK_RAW, raw);
                hosts.run(&mut b, scenario::UNLEND, ticket);
                crate::observations::sample(
                    "second batch",
                    &wasm_take_rejections(&mut hosts.port, &mut records[..1]),
                );
                crate::observations::pair(
                    "records 0.operation",
                    &records[0].operation,
                    &REJECT_PEEK_RAW,
                );
                crate::observations::sample(
                    "empty",
                    &wasm_take_rejections(&mut hosts.port, &mut []),
                );
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn rejection_log_keeps_a_bounded_prefix_and_counts_overflow() {
        crate::observations::collect(
            "components/rejection_log_keeps_a_bounded_prefix_and_counts_overflow",
            || {
                const CAPACITY: usize = 4096;
                const ADVANCE: &str = "(local.set $i (i64.add";
                const REJECT: &str = "(drop (call $peek (local.get $i)))";
                let text = BLOB_PLUGIN.replace(ADVANCE, &format!("{REJECT} {ADVANCE}"));
                let mut hosts = Hosts::new(&text, 1);
                let mut a = hosts.instantiate(A, FUEL);
                let calls = CAPACITY + 1;
                hosts.run(&mut a, scenario::SPIN, calls as u64);
                crate::observations::pair(
                    "reference count",
                    &hosts.engine.shared().rejections.len(),
                    &calls,
                );
                let mut records = vec![PluginRejection::vacant(); calls];
                crate::observations::pair(
                    "wasm take rejections",
                    &wasm_take_rejections(&mut hosts.port, &mut records),
                    &(calls as u64),
                );
                for (index, entry) in records[..CAPACITY].iter().enumerate() {
                    crate::observations::pair(
                        "entry.operation",
                        &entry.operation,
                        &REJECT_PEEK_RAW,
                    );
                    crate::observations::pair("entry.handle", &entry.handle, &(index as u64));
                    crate::observations::pair(
                        "entry.status",
                        &entry.status.get(),
                        &TABLE_STATUS_INVALID_HANDLE,
                    );
                }
                crate::observations::pair(
                    "sentinel",
                    &records[CAPACITY],
                    &PluginRejection::vacant(),
                );
                hosts.destroy(a);
            },
        )
    }

    #[test]
    fn consuming_a_lent_resource_records_the_operation_before_the_trap() {
        crate::observations::collect(
            "components/consuming_a_lent_resource_records_the_operation_before_the_trap",
            || {
                const DROP_CALL: &str = "(call $drop (local.get $h))";
                const CONSUME_CALL: &str = "(drop (call $consume (local.get $h)))";
                let text = BLOB_PLUGIN.replace(DROP_CALL, CONSUME_CALL);
                let mut hosts = Hosts::new(&text, 1);
                let mut a = hosts.instantiate(A, FUEL);
                hosts.run(&mut a, scenario::DROP_WHILE_LENT, 0);
                crate::observations::sample("a.is poisoned", &a.is_poisoned());
                crate::observations::sample(
                    "hosts.engine.shared.rejections.len",
                    &hosts.engine.shared().rejections.len(),
                );
                let mut records = [PluginRejection::vacant()];
                crate::observations::sample(
                    "wasm take rejections",
                    &wasm_take_rejections(&mut hosts.port, &mut records),
                );
                crate::observations::pair(
                    "records 0.operation",
                    &records[0].operation,
                    &REJECT_CONSUME,
                );
                crate::observations::pair(
                    "records 0.status",
                    &records[0].status.get(),
                    &TABLE_STATUS_ACTIVE_BORROWS,
                );
                crate::observations::sample(
                    "records 0.active borrows",
                    &records[0].active_borrows.get(),
                );
                hosts.destroy(a);
            },
        )
    }

    #[test]
    fn guest_handles_are_local_to_each_compiled_instance() {
        crate::observations::collect(
            "components/guest_handles_are_local_to_each_compiled_instance",
            || {
                const RAW: &str = "(call $raw (local.get $h))";
                const HANDLE: &str = "(i64.extend_i32_u (local.get $h))";
                const PEEK: &str = "(call $peek (local.get $arg))";
                const TAG: &str = "(call $tag (i32.wrap_i64 (local.get $arg)))";
                let text = BLOB_PLUGIN.replace(RAW, HANDLE).replace(PEEK, TAG);
                let mut hosts = Hosts::new(&text, 4);
                let mut a = hosts.instantiate(A, FUEL);
                let mut b = hosts.instantiate(B, FUEL);
                let first = hosts.run(&mut a, scenario::LEAK_RAW, 7);
                crate::observations::pair(
                    "hosts.run",
                    &hosts.run(&mut b, scenario::LEAK_RAW, 9),
                    &first,
                );
                hosts.run(&mut a, scenario::HAPPY, 0);
                let second = hosts.run(&mut b, scenario::LEAK_RAW, 11);
                crate::observations::pair("first", &first, &second);
                crate::observations::pair(
                    "hosts.run 2",
                    &hosts.run(&mut a, scenario::LEAK_RAW, 13),
                    &second,
                );
                crate::observations::sample(
                    "hosts.run 3",
                    &hosts.run(&mut a, scenario::PEEK_RAW, second),
                );
                crate::observations::sample(
                    "hosts.run 4",
                    &hosts.run(&mut b, scenario::PEEK_RAW, second),
                );
                hosts.destroy(a);
                crate::observations::sample(
                    "hosts.run 5",
                    &hosts.run(&mut b, scenario::PEEK_RAW, first),
                );
                hosts.run(&mut b, scenario::PEEK_RAW, 0);
                crate::observations::sample("b.is poisoned", &b.is_poisoned());
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn full_registry_preserves_the_first_and_last_components() {
        crate::observations::collect(
            "components/full_registry_preserves_the_first_and_last_components",
            || {
                const CAPACITY: u64 = 16;
                let bytes = wat::parse_str(BLOB_PLUGIN).unwrap();
                let mut host = wasm_host(&bytes, 1).unwrap();
                for index in 1..CAPACITY {
                    crate::observations::pair(
                        "wasm register component",
                        &wasm_register_component(&mut host, &bytes),
                        &Ok(index),
                    );
                }
                crate::observations::pair(
                    "wasm register component 2",
                    &wasm_register_component(&mut host, &bytes),
                    &Err(CONFIG),
                );
                for component in [0, CAPACITY - 1] {
                    let id = wasm_instantiate_component(&mut host, component, A, FUEL).unwrap();
                    let result = wasm_call(&mut host, id, scenario::HAPPY, 0);
                    crate::observations::pair(
                        "result.status result.value",
                        &(result.status, result.value),
                        &(OK, 7007),
                    );
                    wasm_destroy(&mut host, id).unwrap();
                }
            },
        )
    }

    #[test]
    fn scheduled_slices_resume_their_own_component() {
        crate::observations::collect(
            "components/scheduled_slices_resume_their_own_component",
            || {
                const RETURN_COUNTER: &str = "(return (local.get $i))";
                const RETURN_NEXT: &str = "(return (i64.add (local.get $i) (i64.const 1)))";
                const ITERATIONS: u64 = 100;
                const QUANTUM: u64 = 20;
                let mut hosts = Hosts::new(BLOB_PLUGIN, 2);
                let mut a = hosts.instantiate(A, FUEL);
                let bytes =
                    wat::parse_str(BLOB_PLUGIN.replace(RETURN_COUNTER, RETURN_NEXT)).unwrap();
                let changed = hosts.engine.compile(&bytes).unwrap();
                let component = wasm_register_component(&mut hosts.port, &bytes).unwrap();
                let mut b = hosts
                    .engine
                    .instantiate_with_fuel(&changed, B, FUEL)
                    .unwrap();
                let id = wasm_instantiate_component(&mut hosts.port, component, B, FUEL).unwrap();
                crate::observations::pair("id", &id, &b.instance_id());
                crate::observations::pair(
                    "hosts.run",
                    &hosts.run(&mut b, scenario::SPIN, ITERATIONS),
                    &(ITERATIONS + 1),
                );
                let requests = [a.instance_id(), id].map(|id| PluginRequest {
                    id,
                    scenario: u64::from(scenario::SPIN),
                    arg: ITERATIONS,
                    quantum: QUANTUM,
                    deadline: u64::MAX,
                });
                wasm_admit(&mut hosts.port, &requests).unwrap();
                crate::observations::pair(
                    "register while active",
                    &wasm_register_component(&mut hosts.port, &bytes),
                    &Err(BATCH_ACTIVE),
                );
                crate::observations::pair(
                    "instantiate while active",
                    &wasm_instantiate_component(&mut hosts.port, component, A, FUEL),
                    &Err(BATCH_ACTIVE),
                );
                let first = hosts
                    .engine
                    .call_run(&mut a, scenario::SPIN, ITERATIONS)
                    .unwrap();
                let second = hosts
                    .engine
                    .call_run(&mut b, scenario::SPIN, ITERATIONS)
                    .unwrap();
                crate::observations::pair("first", &first, &second);
                let mut completed = [false; 2];
                while wasm_progress(&hosts.port).remaining > 0 {
                    for (index, done) in completed.iter_mut().enumerate() {
                        if *done {
                            continue;
                        }
                        let event = wasm_dispatch(&mut hosts.port, index as u64).unwrap();
                        crate::observations::pair("event.tenant", &event.tenant, &[A, B][index]);
                        if event.status == PREEMPTED {
                            continue;
                        }
                        crate::observations::pair("event.status", &event.status, &OK);
                        crate::observations::ordering("event.slice", &event.slice, &1);
                        crate::observations::pair(
                            "event.value",
                            &event.value,
                            &([first, second][index] as u64),
                        );
                        *done = true;
                    }
                }
                crate::observations::sample("completed", &completed);
                hosts.check(&a);
                hosts.check(&b);
                hosts.destroy(a);
                // Moving B into the vacant slot must preserve its component.
                hosts.run(&mut b, scenario::SPIN, ITERATIONS);
                hosts.destroy(b);
            },
        )
    }

    #[test]
    fn recycled_instance_slots_do_not_revalidate_old_ids() {
        crate::observations::collect(
            "components/recycled_instance_slots_do_not_revalidate_old_ids",
            || {
                const CAPACITY: u64 = 256;
                let bytes = wat::parse_str(BLOB_PLUGIN).unwrap();
                let mut host = wasm_host(&bytes, 1).unwrap();
                let mut ids = Vec::new();
                for tenant in 0..CAPACITY {
                    ids.push(wasm_instantiate(&mut host, tenant, FUEL).unwrap());
                }
                crate::observations::pair(
                    "exhausted capacity",
                    &wasm_instantiate(&mut host, CAPACITY, FUEL),
                    &Err(CONFIG),
                );
                for (tenant, id) in ids.into_iter().enumerate() {
                    let tenant = tenant as u64;
                    crate::observations::pair(
                        "prior tenant",
                        &wasm_destroy(&mut host, id).unwrap().tenant,
                        &tenant,
                    );
                    let next = wasm_instantiate(&mut host, tenant, FUEL).unwrap();
                    crate::observations::pair("id", &id, &next);
                    crate::observations::pair(
                        "destroy retired",
                        &wasm_destroy(&mut host, id),
                        &Err(FINISHED),
                    );
                    crate::observations::pair(
                        "new tenant",
                        &wasm_state(&host, next).unwrap().tenant,
                        &tenant,
                    );
                    crate::observations::sample(
                        "new result",
                        &wasm_call(&mut host, next, scenario::HAPPY, 0).value,
                    );
                    wasm_destroy(&mut host, next).unwrap();
                }
            },
        )
    }
}

fn engine() -> (NexusEngine, vesper_nexus::CompiledComponent) {
    let e = NexusEngine::new(NexusConfig::default()).expect("engine");
    let c = e
        .compile(BLOB_PLUGIN.as_bytes())
        .expect("component compiles");
    (e, c)
}

#[test]
fn wit_text_describes_the_guest_world() {
    crate::observations::collect("components/wit_text_describes_the_guest_world", || {
        // The hand-written component implements exactly this interface.
        for name in [
            "resource blob",
            "constructor(tag: u32)",
            "tag: func() -> u32",
            "lend: func() -> u64",
            "raw: func() -> u64",
            "unlend: func(ticket: u64) -> bool",
            "consume: func(b: blob) -> u32",
            "peek-raw: func(raw: u64) -> s32",
            "export run: func(scenario: u32, arg: u64) -> s64",
        ] {
            crate::observations::bytes(
                "world declaration",
                vesper_nexus::PLUGIN_WIT.as_bytes(),
                name.as_bytes(),
            );
        }
        for name in [
            "[constructor]blob",
            "[method]blob.tag",
            "[method]blob.lend",
            "[method]blob.raw",
            "\"unlend\"",
            "\"consume\"",
            "\"peek-raw\"",
        ] {
            crate::observations::bytes("blob export", BLOB_PLUGIN.as_bytes(), name.as_bytes());
        }
    })
}

#[test]
fn own_borrow_and_consume_round_trip() {
    crate::observations::collect("components/own_borrow_and_consume_round_trip", || {
        let (mut e, c) = engine();
        let mut inst = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
        crate::observations::sample(
            "borrow and consume",
            &e.call_run(&mut inst, scenario::HAPPY, 0),
        );
        crate::observations::sample("e.shared.table.live count", &e.shared().table.live_count());
        crate::observations::ordering("inst.fuel consumed", &inst.fuel_consumed(), &0);
        crate::observations::sample(
            "next call",
            &e.call_run(&mut inst, scenario::LEND_UNLEND_DROP, 0),
        );
        crate::observations::sample(
            "e.shared.table.live count 2",
            &e.shared().table.live_count(),
        );
        crate::observations::sample("e.shared.open lends A", &e.shared().open_lends(A));
        let report = e.destroy_instance(inst);
        crate::observations::sample("report.reclaimed resources", &report.reclaimed_resources);
        crate::observations::sample("e.leaked instances", &e.leaked_instances());
        crate::observations::sample(
            "e.shared.table.leaked obligations",
            &e.shared().table.leaked_obligations(),
        );
    })
}

#[test]
fn drop_while_lent_is_rejected_by_the_nexus_table() {
    crate::observations::collect(
        "components/drop_while_lent_is_rejected_by_the_nexus_table",
        || {
            let (mut e, c) = engine();
            let mut inst = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
            let err = e
                .call_run(&mut inst, scenario::DROP_WHILE_LENT, 0)
                .unwrap_err();
            let PluginError::Table(WitTableError::ResourceHasActiveBorrows {
                active_borrows, ..
            }) = err
            else {
                panic!("expected active-borrow rejection, got {err:?}");
            };
            crate::observations::sample("active borrows", &active_borrows);
            // The resource survives the rejected drop, and the trap poisons the instance.
            crate::observations::sample(
                "e.shared.table.live count for A",
                &e.shared().table.live_count_for(A),
            );
            crate::observations::sample("inst.is poisoned", &inst.is_poisoned());
            crate::observations::pair(
                "poison gate",
                &e.call_run(&mut inst, scenario::HAPPY, 0),
                &Err(PluginError::Poisoned),
            );
            let report = e.destroy_instance(inst);
            crate::observations::sample(
                "reclaimed",
                &(report.reclaimed_resources, report.reclaimed_lends),
            );
            crate::observations::sample(
                "e.shared.table.live count",
                &e.shared().table.live_count(),
            );
            crate::observations::sample(
                "e.shared.table.leaked obligations",
                &e.shared().table.leaked_obligations(),
            );
        },
    )
}

#[test]
fn wasmtime_rejects_double_drop_use_after_move_and_borrow_after_drop() {
    crate::observations::collect(
        "components/wasmtime_rejects_double_drop_use_after_move_and_borrow_after_drop",
        || {
            let (mut e, c) = engine();
            for s in [
                scenario::DOUBLE_DROP,
                scenario::USE_AFTER_MOVE,
                scenario::BORROW_AFTER_DROP,
            ] {
                let mut inst = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
                let err = e.call_run(&mut inst, s, 0).unwrap_err();
                {
                    crate::observations::sample("trap kind", &err);
                    crate::observations::sample("trap detail", &err);
                };
                // The first drop/consume released the slot; nothing is left behind.
                let report = e.destroy_instance(inst);
                crate::observations::sample(
                    "report.reclaimed resources",
                    &report.reclaimed_resources,
                );
            }
            crate::observations::sample(
                "e.shared.table.live count",
                &e.shared().table.live_count(),
            );
        },
    )
}

#[test]
fn forged_stale_and_cross_tenant_integers_resolve_to_nothing() {
    crate::observations::collect(
        "components/forged_stale_and_cross_tenant_integers_resolve_to_nothing",
        || {
            let (mut e, c) = engine();
            let mut a = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
            let mut b = e.instantiate_with_fuel(&c, B, FUEL).unwrap();
            let raw = e.call_run(&mut a, scenario::LEAK_RAW, 42).unwrap() as u64;
            let h = WitHandle::from_bits(raw);
            // Tenant A resolves its own integer.
            crate::observations::sample(
                "first owner",
                &e.call_run(&mut a, scenario::PEEK_RAW, raw),
            );
            // Tenant B presenting A's exact integer gets the generic invalid code.
            crate::observations::sample(
                "other tenant",
                &e.call_run(&mut b, scenario::PEEK_RAW, raw),
            );
            // Forged neighbours: wrong generation, wrong index, garbage.
            let wrong_gen = WitHandle {
                generation: h.generation + 1,
                ..h
            }
            .to_bits();
            let wrong_idx = WitHandle {
                idx: h.idx + 7,
                ..h
            }
            .to_bits();
            for forged in [wrong_gen, wrong_idx, 0, u64::MAX] {
                crate::observations::sample(
                    "invalid handle",
                    &e.call_run(&mut a, scenario::PEEK_RAW, forged),
                );
            }
            let rejected: Vec<_> = e
                .shared()
                .rejections
                .iter()
                .map(|r| r.error.clone())
                .collect();
            crate::observations::pair(
                "rejected 0",
                &rejected[0],
                &WitTableError::UnauthorizedTenant { actual: B },
            );
            for e in &rejected[1..] {
                crate::observations::sample("stale handles", e);
            }
            // Teardown of A reclaims the leaked own; the integer is now stale.
            let report = e.destroy_instance(a);
            crate::observations::sample("report.reclaimed resources", &report.reclaimed_resources);
            crate::observations::sample(
                "prior generation",
                &e.call_run(&mut b, scenario::PEEK_RAW, raw),
            );
            let mut a2 = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
            crate::observations::sample(
                "second owner",
                &e.call_run(&mut a2, scenario::PEEK_RAW, raw),
            );
            // A new resource reuses the slot under a new generation.
            let raw2 = e.call_run(&mut a2, scenario::LEAK_RAW, 9).unwrap() as u64;
            let h2 = WitHandle::from_bits(raw2);
            crate::observations::pair("h2.idx", &h2.idx, &h.idx);
            crate::observations::ordering("h2.generation", &h2.generation, &h.generation);
            e.destroy_instance(a2);
            e.destroy_instance(b);
            crate::observations::sample(
                "e.shared.table.live count",
                &e.shared().table.live_count(),
            );
        },
    )
}

#[test]
fn lend_tickets_are_tenant_scoped_and_reclaimed() {
    crate::observations::collect(
        "components/lend_tickets_are_tenant_scoped_and_reclaimed",
        || {
            let (mut e, c) = engine();
            let mut a = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
            let mut b = e.instantiate_with_fuel(&c, B, FUEL).unwrap();
            let ticket = e.call_run(&mut a, scenario::LEAK_LEND, 0).unwrap() as u64;
            crate::observations::sample("e.shared.open lends A", &e.shared().open_lends(A));
            // B cannot end A's lend (which would unblock a drop of A's resource).
            crate::observations::sample("foreign", &e.call_run(&mut b, scenario::UNLEND, ticket));
            crate::observations::sample(
                "unknown",
                &e.call_run(&mut a, scenario::UNLEND, ticket ^ 1),
            );
            crate::observations::sample("e.shared.open lends A 2", &e.shared().open_lends(A));
            crate::observations::sample("released", &e.call_run(&mut a, scenario::UNLEND, ticket));
            crate::observations::sample(
                "released twice",
                &e.call_run(&mut a, scenario::UNLEND, ticket),
            );
            let ticket = e.call_run(&mut a, scenario::LEAK_LEND, 0).unwrap();
            crate::observations::sample("ticket", &ticket);
            let report = e.destroy_instance(a);
            crate::observations::sample(
                "reclaimed",
                &(report.reclaimed_resources, report.reclaimed_lends),
            );
            e.destroy_instance(b);
            let sh = e.shared();
            crate::observations::sample(
                "after teardown",
                &(sh.table.live_count(), sh.open_lends(A)),
            );
            crate::observations::sample(
                "sh.table.leaked obligations",
                &sh.table.leaked_obligations(),
            );
        },
    )
}

#[test]
fn dropped_instance_is_a_counted_leak() {
    crate::observations::collect("components/dropped_instance_is_a_counted_leak", || {
        let (mut e, c) = engine();
        let inst = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
        drop(inst);
        crate::observations::sample("e.leaked instances", &e.leaked_instances());
    })
}

#[test]
fn out_of_fuel_traps_and_teardown_still_reclaims() {
    crate::observations::collect(
        "components/out_of_fuel_traps_and_teardown_still_reclaims",
        || {
            let (mut e, c) = engine();
            let mut inst = e.instantiate_with_fuel(&c, A, 5_000).unwrap();
            crate::observations::pair(
                "budget error",
                &e.call_run(&mut inst, scenario::SPIN, 1_000_000),
                &Err(PluginError::OutOfFuel),
            );
            crate::observations::sample("inst.remaining fuel", &inst.remaining_fuel());
            let report = e.destroy_instance(inst);
            crate::observations::sample("report.fuel consumed", &report.fuel_consumed);
        },
    )
}

#[test]
fn one_live_instance_per_tenant() {
    crate::observations::collect("components/one_live_instance_per_tenant", || {
        let (mut e, c) = engine();
        let a = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
        crate::observations::pair(
            "busy tenant",
            &e.instantiate_with_fuel(&c, A, FUEL).err(),
            &Some(PluginError::TenantBusy(A)),
        );
        e.destroy_instance(a);
        let a = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
        e.destroy_instance(a);
    })
}

/// Mints a blob in its start-up path, then traps.
const CTOR_THEN_TRAP: &str = r#"
(component
  (import "vesper:nexus/host@0.1.0" (instance $host
    (export "blob" (type $blob (sub resource)))
    (export "[constructor]blob" (func (param "tag" u32) (result (own $blob))))
  ))
  (core func $ctor (canon lower (func $host "[constructor]blob")))
  (core module $m
    (import "h" "ctor" (func $ctor (param i32) (result i32)))
    (func $start (drop (call $ctor (i32.const 1))) unreachable)
    (start $start))
  (core instance $hi (export "ctor" (func $ctor)))
  (core instance $i (instantiate $m (with "h" (instance $hi))))
)
"#;

/// Mints a blob during start-up but has no `run` export.
const CTOR_NO_RUN: &str = r#"
(component
  (import "vesper:nexus/host@0.1.0" (instance $host
    (export "blob" (type $blob (sub resource)))
    (export "[constructor]blob" (func (param "tag" u32) (result (own $blob))))
  ))
  (core func $ctor (canon lower (func $host "[constructor]blob")))
  (core module $m
    (import "h" "ctor" (func $ctor (param i32) (result i32)))
    (func $start (drop (call $ctor (i32.const 1))))
    (start $start))
  (core instance $hi (export "ctor" (func $ctor)))
  (core instance $i (instantiate $m (with "h" (instance $hi))))
)
"#;

#[test]
fn failed_instantiation_rolls_back_its_resources() {
    crate::observations::collect(
        "components/failed_instantiation_rolls_back_its_resources",
        || {
            let (mut e, _) = engine();
            for text in [CTOR_THEN_TRAP, CTOR_NO_RUN] {
                // One-shot calls reject missing exports before touching caller slots.
                // The reusable host exercises startup and rollback separately.
                #[cfg(not(target_arch = "wasm32"))]
                {
                    use vesper_nexus::interpreter::{BlobSlot, LINK_ERROR, wasm_plugin};
                    let bytes = wat::parse_str(text).unwrap();
                    let emitted =
                        vesper_nexus::interpreter::wasm_component_text(text.as_bytes()).unwrap();
                    for guest in [text.as_bytes(), &bytes, &emitted] {
                        let missing = vesper_nexus::wit_gen::wit_missing_export(
                            vesper_nexus::PLUGIN_WIT.as_bytes(),
                            "",
                            guest,
                        )
                        .unwrap();
                        crate::observations::pair("missing export", &missing, &b"run");
                    }
                    let mut slots = [BlobSlot::vacant(); 2];
                    let result = wasm_plugin(&bytes, &[0, 0], FUEL, A, &mut slots, &mut []);
                    crate::observations::pair("result.status", &result.status, &LINK_ERROR);
                    for slot in &slots {
                        crate::observations::sample("slot liveness", &slot.live.get());
                    }
                }
                let c = e.compile(text.as_bytes()).expect("component compiles");
                for _ in 0..3 {
                    crate::observations::sample(
                        "failed instantiation",
                        &e.instantiate_with_fuel(&c, A, FUEL).err(),
                    );
                    crate::observations::sample(
                        "e.shared.table.live count",
                        &e.shared().table.live_count(),
                    );
                }
            }
            // The tenant is free again after the failures.
            let c = e.compile(BLOB_PLUGIN.as_bytes()).unwrap();
            let a = e.instantiate_with_fuel(&c, A, FUEL).unwrap();
            e.destroy_instance(a);
            crate::observations::sample(
                "e.shared.table.leaked obligations",
                &e.shared().table.leaked_obligations(),
            );
        },
    )
}
