//! Malformed, oversized and failing guests: rejected by the real sandbox
//! or the runner, with nothing published and no expansion accepted.

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::*;
use vesper_forge::*;
use vesper_forge_runner::*;
use vesper_loom_sandbox::{SandboxError, transport::TransportViolation};

impl verdict::Trace {
    fn limit(&mut self, outcome: Option<RunnerError>) {
        self.push(&outcome);
        if let Some(RunnerError::Request(RequestError::LimitAboveCap { field, .. })) = outcome {
            self.bytes(field.as_bytes());
        }
    }
}
fn request(entry: &str) -> MacroRequest {
    MacroRequest::new(COMPONENT.to_vec(), MacroKind::ProcMacro, entry)
}

fn run(w: &World, req: &MacroRequest) -> Result<MacroOutcome, RunnerError> {
    let ctx = context(req, vec![], vec![]);
    let mut s = ctx.open_session(SessionId(1)).unwrap();
    expand(&mut s, &w.runner, req, "", "", ExecOptions::default())
}

fn transport(e: &RunnerError) -> &TransportViolation {
    match e {
        RunnerError::Sandbox(SandboxError::Transport { violation, .. }) => violation,
        other => panic!("expected a transport rejection, got {other}"),
    }
}

observe!(
    malformed_and_oversized_packed_results_are_rejected_unpublished,
    facts,
    {
        let w = World::new();
        let mut small = request("flood").with_args(["9"]);
        small.limits.transport.max_tokens = 8;
        facts.push(transport(&run(&w, &small).unwrap_err()));
        // At the limit it is fine (and the output is just unbound names).
        let mut at = request("flood").with_args(["8"]);
        at.limits.transport.max_tokens = 8;
        facts.flag(run(&w, &at).unwrap().rejection().is_some());
        let published = w.records();
        facts.count(published);

        for entry in [
            "alias-bomb",
            "bad-slice",
            "bad-utf8",
            "error-with-tokens",
            "unbalanced",
        ] {
            let err = run(&w, &request(entry)).unwrap_err();
            facts.push(transport(&err));
        }
        // Text amplification is rejected by bytes even under a token limit
        // that admits it.
        let mut caps = RunnerLimits::default();
        caps.transport.max_tokens = 100_000;
        let wide = w.reopen(engine()).with_caps(caps);
        let mut bomb = request("alias-bomb");
        bomb.limits.transport.max_tokens = 100_000;
        let ctx = context(&bomb, vec![], vec![]);
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        let err = expand(&mut s, &wide, &bomb, "", "", ExecOptions::default()).unwrap_err();
        facts.push(transport(&err));
        facts.count(w.records());
        facts.count(published);
    }
);

observe!(failed_guests_publish_nothing, facts, {
    let w = World::new();
    for entry in ["fail", "error-diagnostic"] {
        let err = run(&w, &request(entry)).unwrap_err();
        facts.push(&err);
        if let RunnerError::GuestFailed { diagnostics } = err {
            facts.count(diagnostics.len());
        }
    }
    facts.push(run(&w, &request("panic")).unwrap_err());
    let mut spin = request("spin");
    spin.limits.fuel = 5_000_000;
    facts.push(run(&w, &spin).unwrap_err());
    let mut write = request("write-out");
    write.limits.max_output_entries = 4;
    write.limits.max_output_bytes = 1024;
    let err = run(&w, &write).unwrap_err();
    facts.push(&err);
    if let RunnerError::OutputFilesWritten { files } = err {
        facts.bytes(files[0].path.as_bytes());
    }
    facts.push(run(&w, &request("no-such-entry")).unwrap_err());
    facts.count(w.records());
});

// A failed run consumes and closes the expansion it minted: it can never
// be finished later or serve as a parent site. Nesting under an accepted
// expansion works and intersects both macros' policies.
observe!(failed_runs_close_their_expansion, facts, {
    let w = World::new();
    let pure = w.template("t", "hash_into(1)");
    let ok_req = w.template_request(&pure);
    let fail_req = request("fail");
    let mut ctx = context(&ok_req, vec![], vec![]);
    // OTHER_MACRO runs the failing entry; DERIVE_MACRO the pure template.
    ctx.bindings.push(MacroBinding::for_component(
        OTHER_MACRO,
        &fail_req.component,
        fail_req.kind,
        &fail_req.entry,
    ));
    ctx.macro_policies.push(MacroPolicy {
        macro_def: OTHER_MACRO,
        version: 1,
        emits: vec![],
    });
    let mut s = ctx.open_session(SessionId(1)).unwrap();
    let call = |macro_def, site, request| MacroCall {
        macro_def,
        site,
        input: vec![],
        before: vec![],
        after: vec![],
        request,
    };
    let err = s
        .expand(
            &w.runner,
            call(OTHER_MACRO, InvocationSite::Source(APP), &fail_req),
            ExecOptions::default(),
        )
        .unwrap_err();
    facts.push(&err);
    let failed: ExpansionId =
        serde_json::from_value(serde_json::json!({"session": 1, "index": 0})).unwrap();
    facts.flag(s.host().expansion(failed).is_ok());

    let parent = s
        .expand(
            &w.runner,
            call(DERIVE_MACRO, InvocationSite::Source(APP), &ok_req),
            ExecOptions::default(),
        )
        .unwrap();
    facts.count(parent.expansion.unwrap().index());
    // The failed expansion cannot be a parent site.
    let under_failed = s
        .expand(
            &w.runner,
            call(DERIVE_MACRO, InvocationSite::Expansion(failed), &ok_req),
            ExecOptions::default(),
        )
        .unwrap();
    facts.push(under_failed.rejection());
    if let Some(Rejection::Hygiene(ForgeError::ExpansionNotFinished(id))) = under_failed.rejection()
    {
        facts.push(id);
        facts.push(failed);
    }
    // Nesting under the accepted expansion is supported.
    let nested = s
        .expand(
            &w.runner,
            call(
                DERIVE_MACRO,
                InvocationSite::Expansion(parent.expansion.unwrap()),
                &ok_req,
            ),
            ExecOptions::default(),
        )
        .unwrap();
    let audit = &nested
        .accepted()
        .expect("nested pure output")
        .accepted
        .audit;
    facts.count(audit.policies.len());
    facts.count(w.records());
});

observe!(
    only_approved_expansions_can_delegate_to_a_private_child,
    facts,
    {
        let w = World::new();
        let dir = w.template("outer", "connect()");
        std::fs::write(dir.join("inner.vsp"), "hash_into(1)").unwrap();
        let outer = w.template_request(&dir);
        let inner = outer.clone().with_args(["/in/tpl/inner.vsp"]);
        let private = d(DERIVE, 20);
        let mut ctx = context(&outer, vec![], vec![]);
        ctx.registry
            .add_definition(DefInfo {
                id: private,
                path: "@vesper-wire/derive::private".into(),
                kind: DefKind::Macro,
                visibility: Visibility::Package,
            })
            .unwrap();
        let mut child = ctx.bindings[0].clone();
        child.macro_def = private;
        ctx.bindings.push(child);
        ctx.macro_policies.push(MacroPolicy {
            macro_def: private,
            version: 1,
            emits: vec![],
        });
        let call = |site| MacroCall {
            macro_def: private,
            site,
            input: vec![],
            before: vec![],
            after: vec![],
            request: &inner,
        };
        let options = ExecOptions::default();
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        // Application code has no direct access to this macro.
        let direct = s
            .expand(&w.runner, call(InvocationSite::Source(APP)), options)
            .unwrap();
        facts.flag(direct.rejection().is_some());
        facts.flag(direct.execution.is_some());
        for _ in 0..2 {
            let parent = expand(&mut s, &w.runner, &outer, "", "", options).unwrap();
            facts.push(parent.execution.as_ref().unwrap().status);
            facts.push(parent.rejection());
            let id = parent.expansion.unwrap();
            let denied = s
                .expand(&w.runner, call(InvocationSite::Expansion(id)), options)
                .unwrap();
            facts.push(denied.rejection());
            if let Some(Rejection::Hygiene(ForgeError::ExpansionNotFinished(site))) =
                denied.rejection()
            {
                facts.push(site);
                facts.push(id);
            }
            facts.flag(denied.execution.is_some());
            facts.flag(denied.expansion.is_some());
            facts.count(w.executions());
            facts.count(w.records());
        }
        // With both policies permitting the parent, its raw cache hit can
        // delegate to the private macro and read the declared input.
        ctx.macro_policies[0].emits = vec![exact(net())];
        ctx.ceilings[0].grants = vec![exact(net())];
        let mut allowed = ctx.open_session(SessionId(2)).unwrap();
        let parent = expand(&mut allowed, &w.runner, &outer, "", "", options).unwrap();
        facts.flag(parent.accepted().is_some());
        facts.push(parent.execution.as_ref().unwrap().status);
        let nested = allowed
            .expand(
                &w.runner,
                call(InvocationSite::Expansion(parent.expansion.unwrap())),
                options,
            )
            .unwrap();
        facts.flag(nested.accepted().is_some());
        facts.count(w.executions());
        // Even a warm child cache cannot be consulted via a rejected parent.
        let bad = expand(&mut s, &w.runner, &outer, "", "", options).unwrap();
        let blocked = s
            .expand(
                &w.runner,
                call(InvocationSite::Expansion(bad.expansion.unwrap())),
                options,
            )
            .unwrap();
        facts.flag(blocked.rejection().is_some());
        facts.flag(blocked.execution.is_some());
        std::fs::write(dir.join("t.vsp"), "unresolved()").unwrap();
        let unresolved = expand(&mut allowed, &w.runner, &outer, "", "", options).unwrap();
        facts.push(unresolved.rejection());
        let blocked = allowed
            .expand(
                &w.runner,
                call(InvocationSite::Expansion(unresolved.expansion.unwrap())),
                options,
            )
            .unwrap();
        facts.flag(blocked.rejection().is_some());
        facts.flag(blocked.execution.is_some());
        facts.count(w.executions());
    }
);

observe!(
    argument_slots_and_bytes_are_bounded_before_expansion,
    facts,
    {
        let w = World::new();
        let mut req = request("template");
        let slots = req.entry.len();
        req.limits.transport.max_text_bytes = slots;
        req.args = vec![String::new(); slots];
        req.validate(w.runner.caps()).unwrap();
        req.args.push(String::new());
        facts.push((run(&w, &req)).err());
        req.args = vec!["a".into()];
        facts.push((run(&w, &req)).err());
        req.limits.transport.max_text_bytes += 1;
        req.validate(w.runner.caps()).unwrap();
        facts.count(w.executions());
        facts.count(w.records());
    }
);

observe!(
    requests_beyond_the_runner_caps_are_refused_before_running,
    facts,
    {
        let w = World::new();
        let mut big = request("template");
        big.limits.transport.max_tokens = w.runner.caps().transport.max_tokens + 1;
        facts.push(run(&w, &big).unwrap_err());
        let mut mem = request("template");
        mem.limits.max_memory_bytes = w.runner.caps().max_memory_bytes + 1;
        facts.push(run(&w, &mem).unwrap_err());
        let mut zero = request("template");
        zero.limits.fuel = 0;
        facts.push(run(&w, &zero).unwrap_err());
        for guest in ["/out", "/out/x", "in", "/in/../x", "/"] {
            let r = request("template").with_input(w.dir.path(), guest);
            facts.push(run(&w, &r).unwrap_err());
        }
        let nested = request("template")
            .with_input(w.template("a", ""), "/in/a")
            .with_input(w.template("b", ""), "/in/a/b");
        facts.push(run(&w, &nested).unwrap_err());
        // Inputs may not overlap the store or scratch area.
        let r = request("template").with_input(w.runner.store().root(), "/in/store");
        facts.push(run(&w, &r).unwrap_err());
        // A record bound larger than the cap is refused up front.
        let tight = RunnerLimits {
            max_record_bytes: 1024,
            ..RunnerLimits::default()
        };
        let runner = w.reopen(engine()).with_caps(tight);
        let req = request("template");
        let ctx = context(&req, vec![], vec![]);
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        facts.push(expand(&mut s, &runner, &req, "", "", ExecOptions::default()).unwrap_err());
        facts.count(w.records());
    }
);

observe!(input_token_stream_limits_apply_before_execution, facts, {
    let w = World::new();
    let dir = w.template("t", "$input");
    let mut req = w.template_request(&dir);
    req.limits.transport.max_tokens = 2;
    let ctx = context(&req, vec![], vec![]);
    let mut s = ctx.open_session(SessionId(1)).unwrap();
    let before = w.executions();
    let err = expand(&mut s, &w.runner, &req, "a b c", "", ExecOptions::default()).unwrap_err();
    facts.push(transport(&err));
    facts.count(w.executions());
    facts.count(before);
});

observe!(
    execute_revalidates_against_the_executing_runners_caps,
    facts,
    {
        let w = World::new();
        let dir = w.template("t", "hash_into(1)");
        let req = w.template_request(&dir);
        let prepared = w.runner.prepare(&req, vec![]).unwrap();
        let caps = RunnerLimits {
            max_memory_bytes: req.limits.max_memory_bytes - 1,
            ..RunnerLimits::default()
        };
        let strict = w.reopen(engine()).with_caps(caps);
        facts.push(
            strict
                .execute(&prepared, ExecOptions::default())
                .unwrap_err(),
        );
        facts.count(w.records());
    }
);

observe!(
    runner_bounds_each_runtime_resource_before_even_a_verified_hit,
    facts,
    {
        let w = World::new();
        let req = w.template_request(&w.template("t", "hash_into(1)"));
        let prepared = w.runner.prepare(&req, vec![]).unwrap();
        let outcome = w.runner.execute(&prepared, ExecOptions::default()).unwrap();
        facts.push(outcome.status);
        let limits = &req.limits;
        let caps = RunnerLimits::default();
        for tight in [
            RunnerLimits {
                max_fuel: limits.fuel - 1,
                ..caps
            },
            RunnerLimits {
                max_table_elements: limits.max_table_elements - 1,
                ..caps
            },
            RunnerLimits {
                max_instances: limits.max_instances - 1,
                ..caps
            },
            RunnerLimits {
                max_memories: limits.max_memories - 1,
                ..caps
            },
            RunnerLimits {
                max_tables: limits.max_tables - 1,
                ..caps
            },
            RunnerLimits {
                max_output_entries: limits.max_output_entries - 1,
                ..caps
            },
            RunnerLimits {
                max_wall_clock_backstop: limits.wall_clock_backstop
                    - std::time::Duration::from_nanos(1),
                ..caps
            },
        ] {
            let strict = w.reopen(engine()).with_caps(tight);
            facts.limit(strict.prepare(&req, vec![]).err());
            facts.limit(strict.execute(&prepared, ExecOptions::default()).err());
        }
        let mut too_large = req.clone();
        too_large.limits.max_output_bytes = caps.max_output_bytes + 1;
        facts.push((w.runner.prepare(&too_large, vec![])).err());
        facts.count(w.executions());
        facts.count(w.records());
    }
);
