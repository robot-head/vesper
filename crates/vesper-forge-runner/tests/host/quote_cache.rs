pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;
use common::{APP, CONNECT, DERIVE, DERIVE_MACRO, exact, globals, net, registry};
use std::sync::Arc;
use vesper_forge::typed_quote::*;
use vesper_forge::*;
use vesper_forge_runner::{
    CachePolicy, CorruptionPolicy, ExecOptions, MacroEngine, MacroKind, MacroRequest,
    quote_runner::QuoteRunner,
    quote_session::{self, ComponentBinding, QuoteCall},
};
use vesper_loom_sandbox::quote_transport as q;
const COMPONENT: &[u8] =
    include_bytes!("../../../vesper-loom-sandbox/fixtures/quotation/bin/quotation.component.wasm");
fn runner(dir: &std::path::Path) -> QuoteRunner {
    QuoteRunner::open(
        Arc::new(MacroEngine::new().unwrap()),
        dir.join("store"),
        dir.join("scratch"),
    )
    .unwrap()
}
fn request(entry: &str) -> MacroRequest {
    MacroRequest::new(COMPONENT.to_vec(), MacroKind::ProcMacro, entry)
}
fn invocation(req: &MacroRequest) -> q::Invocation {
    q::Invocation {
        protocol_version: 1,
        kind: q::MacroKind::ProcMacro,
        entry: req.entry.clone(),
        args: req.args.clone(),
        slots: vec![q::InputSlot {
            category: q::Category::Expr,
            tokens: vec![q::InputToken {
                kind: vesper_loom_sandbox::TokenKind::Ident,
                text: "x".into(),
                reported_span: None,
            }],
        }],
    }
}
fn host(id: u64) -> HygieneHost {
    let mut h = HygieneHost::new(SessionId(id), registry());
    for g in globals() {
        h.declare_global(g.package, &g.name, g.def).unwrap();
    }
    h
}
fn policies(allow: bool) -> PolicySet {
    PolicySet::new()
        .macro_policy(MacroPolicy {
            macro_def: DERIVE_MACRO,
            version: 1,
            emits: if allow { vec![exact(net())] } else { vec![] },
        })
        .ceiling(CallerCeiling {
            package: APP,
            version: 1,
            grants: vec![exact(net())],
        })
}
fn graph(effectful: bool) -> AuthorityGraph {
    let mut g = AuthorityGraph::new("same-user-label");
    let n = AuthorityNode::new(CONNECT);
    g.add_node(if effectful { n.direct(net()) } else { n })
        .unwrap();
    g
}
fn span(s: &str, part: &str) -> std::ops::Range<usize> {
    let start = s.find(part).unwrap();
    start..start + part.len()
}
fn expand(
    runner: &QuoteRunner,
    req: &MacroRequest,
    host: &mut HygieneHost,
    text: &str,
    allow: bool,
    effectful: bool,
) -> quote_session::FragmentOutcome {
    let mut budget = TypedBudget::new(TypedLimits::default()).unwrap();
    let source = host.import_expr_source(APP, text, &mut budget).unwrap();
    let arg = span(text, "x)").start;
    let input = host.expr_input(&source, arg..arg + 1, &mut budget).unwrap();
    let binding = ComponentBinding::new(DERIVE_MACRO, req).unwrap();
    let body = span(text, &text[text.find('{').unwrap()..]);
    let invocation = span(text, "keep!(x)");
    quote_session::expand_fragment(
        runner,
        host,
        QuoteCall {
            binding: &binding,
            request: req,
            site: InvocationSite::Source(APP),
            source: &source,
            body,
            invocation,
            inputs: vec![input],
            limits: q::Limits::default(),
        },
        &graph(effectful),
        &policies(allow),
        &mut budget,
        ExecOptions::default(),
    )
    .unwrap()
}
observe!(
    quotation_bindings_and_runtime_caps_limit_cached_and_fresh_runs,
    facts,
    {
        use vesper_forge_runner::RunnerLimits;

        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let base = request("capture");
        let binding = ComponentBinding::new(DERIVE_MACRO, &base).unwrap();
        let input_dir = tempfile::tempdir().unwrap();
        let req = base.with_input(input_dir.path(), "/input");
        let text = "fn main(){let x=1;keep!(x)}";
        let accepted = expand(&runner, &req, &mut host(1), text, false, false);
        facts.flag(accepted.accepted().is_some());
        let mut current = host(2);
        let mut budget = TypedBudget::new(TypedLimits::default()).unwrap();
        let source = current.import_expr_source(APP, text, &mut budget).unwrap();
        let arg = span(text, "x)").start;
        let input = current
            .expr_input(&source, arg..arg + 1, &mut budget)
            .unwrap();
        let result = quote_session::expand_fragment(
            &runner,
            &mut current,
            QuoteCall {
                binding: &binding,
                request: &req,
                site: InvocationSite::Source(APP),
                source: &source,
                body: span(text, "{let x=1;keep!(x)}"),
                invocation: span(text, "keep!(x)"),
                inputs: vec![input],
                limits: q::Limits::default(),
            },
            &graph(false),
            &policies(false),
            &mut budget,
            ExecOptions::default(),
        );
        facts.push((result).err());
        let prepared = runner
            .prepare(&req, &invocation(&req), q::Limits::default())
            .unwrap();
        let tight = runner.with_runtime_caps(RunnerLimits {
            max_fuel: req.limits.fuel - 1,
            ..RunnerLimits::default()
        });
        facts.push((tight.execute(&prepared, ExecOptions::default())).err());
        facts.count(tight.engine().executions());
    }
);

observe!(
    actual_raw_miss_hit_rebinds_current_caller_locals_and_source,
    facts,
    {
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let req = request("capture");
        let mut first = host(1);
        let a = expand(
            &runner,
            &req,
            &mut first,
            "fn main(){let x=1;keep!(x)}",
            false,
            false,
        );
        facts.push(a.execution().status);
        facts.flag(a.accepted().is_some());
        let mut second = host(2);
        let b = expand(
            &runner,
            &req,
            &mut second,
            "fn main(){let x=2;keep!(x)}",
            false,
            false,
        );
        facts.push(b.execution().status);
        facts.flag(b.execution().executed);
        let f = &b.accepted().unwrap().fragment;
        facts.count(f.tokens.len());
        for token in &f.tokens {
            facts.bytes(second.text(token.text()).as_bytes());
        }
        let caller = f
            .references
            .iter()
            .find(|r| matches!(r.origin, Origin::Source { .. }))
            .unwrap();
        let Resolution::Local(id) = caller.resolution else {
            panic!()
        };
        facts.count(f.binder(id).unwrap().token);
        facts.count(f.binders[0].token);
        facts.count(runner.engine().executions());
    }
);
observe!(
    cache_hit_rechecks_changed_policy_and_actual_graph_under_same_labels,
    facts,
    {
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let req = request("call-connect");
        let text = "fn main(){let x=1;keep!(x)}";
        let denied = expand(&runner, &req, &mut host(1), text, false, true);
        facts.push(denied.execution().status);
        facts.flag(denied.accepted().is_none());
        let accepted = expand(&runner, &req, &mut host(2), text, true, true);
        facts.push(accepted.execution().status);
        facts.flag(accepted.accepted().is_some());
        let pure = expand(&runner, &req, &mut host(3), text, false, false);
        facts.flag(pure.accepted().is_some());
        let changed = expand(&runner, &req, &mut host(4), text, false, true);
        facts.push(changed.execution().status);
        facts.flag(changed.accepted().is_none());
        facts.count(runner.engine().executions());
    }
);
observe!(only_authorized_quotations_can_parent_nested_calls, facts, {
    let dir = tempfile::tempdir().unwrap();
    let runner = runner(dir.path());
    let req = request("call-connect");
    let text = "fn main(){let x=1;keep!(x)}";
    let mut h = host(1);
    for _ in 0..2 {
        let denied = expand(&runner, &req, &mut h, text, false, true);
        facts.push(denied.execution().status);
        let Some(quote_session::Rejection::Authority(rejection)) = denied.rejection() else {
            panic!("expected an authority rejection");
        };
        let Violation::Exceeds { expansion, .. } = rejection.violations[0] else {
            panic!("expected an operation exceeding the ceiling");
        };
        facts.push(
            h.begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(expansion), vec![])
                .unwrap_err(),
        );
        facts.push(expansion);
    }
    let approved = expand(&runner, &req, &mut h, text, true, true);
    facts.push(approved.execution().status);
    let parent = approved.accepted().unwrap().audit.policies[0].expansion;
    let child = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(parent), vec![])
        .unwrap();
    h.abandon(child.id).unwrap();
    facts.count(runner.engine().executions());
});

observe!(
    quotation_checks_the_caller_and_exact_source_before_dispatch,
    facts,
    {
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let req = request("capture");
        let binding = ComponentBinding::new(DERIVE_MACRO, &req).unwrap();
        let text = "fn main(){let x=1;keep!(x)}";
        let mut h = host(1);
        let mut budget = TypedBudget::new(TypedLimits::default()).unwrap();
        let source = h.import_expr_source(APP, text, &mut budget).unwrap();
        let duplicate = h.import_expr_source(APP, text, &mut budget).unwrap();
        let arg = span(text, "x)").start;
        let input = h.expr_input(&duplicate, arg..arg + 1, &mut budget).unwrap();
        for (caller, inputs) in [(DERIVE, vec![]), (APP, vec![input])] {
            let result = quote_session::expand_fragment(
                &runner,
                &mut h,
                QuoteCall {
                    binding: &binding,
                    request: &req,
                    site: InvocationSite::Source(caller),
                    source: &source,
                    body: span(text, "{let x=1;keep!(x)}"),
                    invocation: span(text, "keep!(x)"),
                    inputs,
                    limits: q::Limits::default(),
                },
                &graph(false),
                &policies(false),
                &mut budget,
                ExecOptions::default(),
            );
            facts.push((result).err());
        }
        facts.count(runner.engine().executions());
    }
);

observe!(
    key_binds_structured_invocation_limits_determinism_and_declared_snapshot,
    facts,
    {
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let req = request("identity");
        let inv = invocation(&req);
        let a = runner.prepare(&req, &inv, q::Limits::default()).unwrap();
        facts.bytes(a.derivation_inputs().builder.as_bytes());
        facts.count(a.derivation_inputs().inputs.len());
        for key in a.derivation_inputs().inputs.keys() {
            facts.bytes(key.as_bytes());
        }

        let mut other = inv.clone();
        other.slots[0].tokens[0].text = "y".into();
        facts.push(a.key());
        facts.push(
            runner
                .prepare(&req, &other, q::Limits::default())
                .unwrap()
                .key(),
        );
        facts.push(a.key());
        facts.push(
            runner
                .prepare(
                    &req,
                    &inv,
                    q::Limits {
                        max_work: 15 << 20,
                        ..q::Limits::default()
                    },
                )
                .unwrap()
                .key(),
        );
        let mut req2 = req.clone();
        req2.determinism.random_seed = 7;
        facts.push(a.key());
        facts.push(
            runner
                .prepare(&req2, &inv, q::Limits::default())
                .unwrap()
                .key(),
        );
        let input = dir.path().join("input");
        std::fs::create_dir(&input).unwrap();
        std::fs::write(input.join("value.txt"), "1").unwrap();
        let mut file_req = request("read-input");
        file_req.args = vec!["/in/value.txt".into()];
        file_req = file_req.with_input(&input, "/in");
        let inv = invocation(&file_req);
        let first = runner
            .prepare(&file_req, &inv, q::Limits::default())
            .unwrap();
        let out = runner.execute(&first, ExecOptions::default()).unwrap();
        let item = &out.record.outcome.items[0];
        facts.push(item);
        if let q::Item::Generated(token) = item {
            facts.bytes(token.text.as_bytes());
        }
        std::fs::write(input.join("value.txt"), "2").unwrap();
        let next = runner
            .prepare(&file_req, &inv, q::Limits::default())
            .unwrap();
        facts.push(first.key());
        facts.push(next.key());
        let out = runner.execute(&next, ExecOptions::default()).unwrap();
        let item = &out.record.outcome.items[0];
        facts.push(item);
        if let q::Item::Generated(token) = item {
            facts.bytes(token.text.as_bytes());
        }
    }
);
observe!(
    corrupt_record_fails_or_repairs_and_verify_reexecutes_without_cached_approval,
    facts,
    {
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let req = request("identity");
        let p = runner
            .prepare(&req, &invocation(&req), q::Limits::default())
            .unwrap();
        let first = runner.execute(&p, ExecOptions::default()).unwrap();
        let path = runner.store().object_path(&first.record_id);
        verdict::overwrite(&path, b"corrupt");
        facts.flag(runner.execute(&p, ExecOptions::default()).is_err());
        let repaired = runner
            .execute(
                &p,
                ExecOptions {
                    on_corrupt: CorruptionPolicy::Rerun,
                    ..Default::default()
                },
            )
            .unwrap();
        facts.push(repaired.status);
        let verified = runner
            .execute(
                &p,
                ExecOptions {
                    cache: CachePolicy::Verify,
                    ..Default::default()
                },
            )
            .unwrap();
        facts.push(verified.status);
        facts.count(runner.engine().executions());
    }
);
observe!(
    output_files_guest_errors_mismatches_and_binding_profile_fail_closed,
    facts,
    {
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        for entry in ["write-out", "fail", "error-diagnostic"] {
            let req = request(entry);
            let p = runner
                .prepare(&req, &invocation(&req), q::Limits::default())
                .unwrap();
            facts.flag(runner.execute(&p, ExecOptions::default()).is_err());
            facts.flag(
                runner
                    .store()
                    .lookup_derivation(p.derivation_inputs())
                    .unwrap()
                    .is_none(),
            );
        }
        let req = request("identity");
        let mut inv = invocation(&req);
        inv.entry = "other".into();
        facts.flag(runner.prepare(&req, &inv, q::Limits::default()).is_err());
        let binding = ComponentBinding::new(DERIVE_MACRO, &req).unwrap();
        facts.push(binding.profile());
        facts.push(vesper_forge_runner::quote_key::PROFILE);
        facts.push(binding.macro_def().package);
    }
);

observe!(
    structured_adapter_checks_actual_host_liveness_and_closes_rejected_expansions,
    facts,
    {
        use vesper_forge::quote_transport as adapter;
        let mut current = host(7);
        // Numeric sessions match deliberately; only the private host identity counts.
        let mut foreign = host(7);
        let mut budget = TypedBudget::new(TypedLimits::default()).unwrap();
        let source = current.import_expr_source(APP, "x", &mut budget).unwrap();
        let input = current.expr_input(&source, 0..1, &mut budget).unwrap();
        let expansion = current
            .begin_expr_expansion(
                DERIVE_MACRO,
                InvocationSite::Source(APP),
                vec![input],
                &mut budget,
            )
            .unwrap();
        let id = expansion.id();
        facts.flag(
            adapter::invocation_for_expr(
                &foreign,
                &expansion,
                q::MacroKind::ProcMacro,
                "identity",
                &[],
                q::Limits::default(),
                &mut budget,
            )
            .is_err(),
        );
        expansion.validate_host(&current).unwrap();
        let outcome = q::Outcome {
            items: vec![q::Item::InputSlot(0)],
            diagnostics: vec![],
        };
        facts.flag(
            adapter::finish_expr_outcome(
                &mut foreign,
                expansion,
                &outcome,
                q::Limits::default(),
                &mut budget,
            )
            .is_err(),
        );
        facts.flag(current.finish_generated(id, vec![]).is_err());

        let input = current.expr_input(&source, 0..1, &mut budget).unwrap();
        let expansion = current
            .begin_expr_expansion(
                DERIVE_MACRO,
                InvocationSite::Source(APP),
                vec![input],
                &mut budget,
            )
            .unwrap();
        current.abandon(expansion.id()).unwrap();
        facts.flag(expansion.validate_host(&current).is_err());
        facts.flag(
            adapter::invocation_for_expr(
                &current,
                &expansion,
                q::MacroKind::ProcMacro,
                "identity",
                &[],
                q::Limits::default(),
                &mut budget,
            )
            .is_err(),
        );

        let input = current.expr_input(&source, 0..1, &mut budget).unwrap();
        let expansion = current
            .begin_expr_expansion(
                DERIVE_MACRO,
                InvocationSite::Source(APP),
                vec![input],
                &mut budget,
            )
            .unwrap();
        let id = expansion.id();
        let invalid = q::Outcome {
            items: vec![q::Item::InputSlot(1)],
            diagnostics: vec![],
        };
        facts.flag(
            adapter::finish_expr_outcome(
                &mut current,
                expansion,
                &invalid,
                q::Limits::default(),
                &mut budget,
            )
            .is_err(),
        );
        facts.flag(current.finish_generated(id, vec![]).is_err());

        let input = current.expr_input(&source, 0..1, &mut budget).unwrap();
        let expansion = current
            .begin_expr_expansion(
                DERIVE_MACRO,
                InvocationSite::Source(APP),
                vec![input],
                &mut budget,
            )
            .unwrap();
        let mut tiny_metadata = TypedBudget::new(TypedLimits {
            max_metadata_bytes: 1,
            ..TypedLimits::default()
        })
        .unwrap();
        facts.flag(
            adapter::invocation_for_expr(
                &current,
                &expansion,
                q::MacroKind::ProcMacro,
                "identity",
                &[],
                q::Limits::default(),
                &mut tiny_metadata,
            )
            .is_err(),
        );
        let id = expansion.id();
        let repeated = q::Outcome {
            items: vec![q::Item::InputSlot(0), q::Item::InputSlot(0)],
            diagnostics: vec![],
        };
        facts.flag(
            adapter::finish_expr_outcome(
                &mut current,
                expansion,
                &repeated,
                q::Limits {
                    max_expanded_tokens: 1,
                    ..q::Limits::default()
                },
                &mut budget,
            )
            .is_err(),
        );
        facts.flag(current.finish_generated(id, vec![]).is_err());
    }
);

#[cfg(unix)]
observe!(
    corrupt_cache_special_files_and_final_symlinks_are_rejected_without_execution,
    facts,
    {
        use std::os::unix::{ffi::OsStrExt, fs::symlink};
        let dir = tempfile::tempdir().unwrap();
        let runner = runner(dir.path());
        let req = request("identity");
        let prepared = runner
            .prepare(&req, &invocation(&req), q::Limits::default())
            .unwrap();
        let first = runner.execute(&prepared, ExecOptions::default()).unwrap();
        let path = runner.store().object_path(&first.record_id);
        let external = dir.path().join("external-record");
        std::fs::copy(&path, &external).unwrap();
        std::fs::remove_file(&path).unwrap();
        symlink(&external, &path).unwrap();
        facts.flag(runner.execute(&prepared, ExecOptions::default()).is_err());
        std::fs::remove_file(&path).unwrap();
        let name = std::ffi::CString::new(path.as_os_str().as_bytes()).unwrap();
        // SAFETY: a valid NUL-terminated owned path; no pointers are retained.
        const OWNER_ACCESS: libc::mode_t = 0o600;
        facts.push(unsafe { libc::mkfifo(name.as_ptr(), OWNER_ACCESS) });
        facts.flag(runner.execute(&prepared, ExecOptions::default()).is_err());
        facts.count(runner.engine().executions());
    }
);
