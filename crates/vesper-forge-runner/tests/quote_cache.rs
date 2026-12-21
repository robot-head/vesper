mod common;
use common::{APP, CONNECT, DERIVE, DERIVE_MACRO, exact, globals, net, registry};
use std::sync::Arc;
use vesper_forge::typed_quote::*;
use vesper_forge::*;
use vesper_forge_runner::{
    CacheStatus, ExecOptions, MacroEngine, MacroKind, MacroRequest,
    quote_runner::QuoteRunner,
    quote_session::{self, ComponentBinding, QuoteCall},
};
use vesper_loom_sandbox::quote_transport as q;
const COMPONENT: &[u8] =
    include_bytes!("../../vesper-loom-sandbox/fixtures/quotation/bin/quotation.component.wasm");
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
#[test]
fn quotation_bindings_and_runtime_caps_limit_cached_and_fresh_runs() {
    use vesper_forge_runner::{RequestError, RunnerError, RunnerLimits, quote_runner};

    let dir = tempfile::tempdir().unwrap();
    let runner = runner(dir.path());
    let base = request("capture");
    let binding = ComponentBinding::new(DERIVE_MACRO, &base).unwrap();
    let input_dir = tempfile::tempdir().unwrap();
    let req = base.with_input(input_dir.path(), "/input");
    let text = "fn main(){let x=1;keep!(x)}";
    let accepted = expand(&runner, &req, &mut host(1), text, false, false);
    assert!(accepted.accepted().is_some());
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
    assert!(matches!(
        result,
        Err(quote_session::Error::Runner(quote_runner::Error::Legacy(
            RunnerError::Request(RequestError::Mount { .. })
        )))
    ));
    let prepared = runner
        .prepare(&req, &invocation(&req), q::Limits::default())
        .unwrap();
    let tight = runner.with_runtime_caps(RunnerLimits {
        max_fuel: req.limits.fuel - 1,
        ..RunnerLimits::default()
    });
    assert!(matches!(
        tight.execute(&prepared, ExecOptions::default()),
        Err(quote_runner::Error::Legacy(RunnerError::Request(
            RequestError::LimitAboveCap { field: "fuel", .. }
        )))
    ));
    assert_eq!(tight.engine().executions(), 1);
}

#[test]
fn actual_raw_miss_hit_rebinds_current_caller_locals_and_source() {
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
    assert_eq!(a.execution().status, CacheStatus::Miss);
    assert!(a.accepted().is_some(), "{:?}", a.rejection());
    let mut second = host(2);
    let b = expand(
        &runner,
        &req,
        &mut second,
        "fn main(){let x=2;keep!(x)}",
        false,
        false,
    );
    assert_eq!(b.execution().status, CacheStatus::Hit);
    assert!(!b.execution().executed);
    let f = &b.accepted().unwrap().fragment;
    assert!(f.tokens.iter().any(|t| second.text(t.text()) == "2"));
    let caller = f
        .references
        .iter()
        .find(|r| matches!(r.origin, Origin::Source { .. }))
        .unwrap();
    let Resolution::Local(id) = caller.resolution else {
        panic!()
    };
    assert_eq!(f.binder(id).unwrap().token, f.binders[0].token);
    assert_eq!(runner.engine().executions(), 1);
}
#[test]
fn cache_hit_rechecks_changed_policy_and_actual_graph_under_same_labels() {
    let dir = tempfile::tempdir().unwrap();
    let runner = runner(dir.path());
    let req = request("call-connect");
    let text = "fn main(){let x=1;keep!(x)}";
    let denied = expand(&runner, &req, &mut host(1), text, false, true);
    assert_eq!(denied.execution().status, CacheStatus::Miss);
    assert!(denied.accepted().is_none());
    let accepted = expand(&runner, &req, &mut host(2), text, true, true);
    assert_eq!(accepted.execution().status, CacheStatus::Hit);
    assert!(accepted.accepted().is_some());
    let pure = expand(&runner, &req, &mut host(3), text, false, false);
    assert!(pure.accepted().is_some());
    let changed = expand(&runner, &req, &mut host(4), text, false, true);
    assert_eq!(changed.execution().status, CacheStatus::Hit);
    assert!(changed.accepted().is_none());
    assert_eq!(runner.engine().executions(), 1);
}
#[test]
fn only_authorized_quotations_can_parent_nested_calls() {
    let dir = tempfile::tempdir().unwrap();
    let runner = runner(dir.path());
    let req = request("call-connect");
    let text = "fn main(){let x=1;keep!(x)}";
    let mut h = host(1);
    for status in [CacheStatus::Miss, CacheStatus::Hit] {
        let denied = expand(&runner, &req, &mut h, text, false, true);
        assert_eq!(denied.execution().status, status);
        let Some(quote_session::Rejection::Authority(rejection)) = denied.rejection() else {
            panic!("expected an authority rejection");
        };
        let Violation::Exceeds { expansion, .. } = rejection.violations[0] else {
            panic!("expected an operation exceeding the ceiling");
        };
        assert_eq!(
            h.begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(expansion), vec![]),
            Err(ForgeError::ExpansionNotFinished(expansion))
        );
    }
    let approved = expand(&runner, &req, &mut h, text, true, true);
    assert_eq!(approved.execution().status, CacheStatus::Hit);
    let parent = approved.accepted().unwrap().audit.policies[0].expansion;
    let child = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(parent), vec![])
        .unwrap();
    h.abandon(child.id).unwrap();
    assert_eq!(runner.engine().executions(), 1);
}

#[test]
fn quotation_checks_the_caller_and_exact_source_before_dispatch() {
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
        assert!(matches!(result, Err(quote_session::Error::InputSource)));
    }
    assert_eq!(runner.engine().executions(), 0);
}

#[test]
fn output_files_guest_errors_mismatches_and_binding_profile_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    let runner = runner(dir.path());
    for entry in ["write-out", "fail", "error-diagnostic"] {
        let req = request(entry);
        let p = runner
            .prepare(&req, &invocation(&req), q::Limits::default())
            .unwrap();
        assert!(runner.execute(&p, ExecOptions::default()).is_err());
        assert!(
            runner
                .store()
                .lookup_derivation(p.derivation_inputs())
                .unwrap()
                .is_none()
        );
    }
    let req = request("identity");
    let mut inv = invocation(&req);
    inv.entry = "other".into();
    assert!(runner.prepare(&req, &inv, q::Limits::default()).is_err());
    let binding = ComponentBinding::new(DERIVE_MACRO, &req).unwrap();
    assert_eq!(binding.profile(), vesper_forge_runner::quote_key::PROFILE);
    assert_eq!(binding.macro_def().package, DERIVE);
}

#[test]
fn structured_adapter_checks_actual_host_liveness_and_closes_rejected_expansions() {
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
    assert!(
        adapter::invocation_for_expr(
            &foreign,
            &expansion,
            q::MacroKind::ProcMacro,
            "identity",
            &[],
            q::Limits::default(),
            &mut budget,
        )
        .is_err()
    );
    expansion.validate_host(&current).unwrap();
    let outcome = q::Outcome {
        items: vec![q::Item::InputSlot(0)],
        diagnostics: vec![],
    };
    assert!(
        adapter::finish_expr_outcome(
            &mut foreign,
            expansion,
            &outcome,
            q::Limits::default(),
            &mut budget,
        )
        .is_err()
    );
    assert!(current.finish_generated(id, vec![]).is_err());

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
    assert!(expansion.validate_host(&current).is_err());
    assert!(
        adapter::invocation_for_expr(
            &current,
            &expansion,
            q::MacroKind::ProcMacro,
            "identity",
            &[],
            q::Limits::default(),
            &mut budget,
        )
        .is_err()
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
    assert!(
        adapter::finish_expr_outcome(
            &mut current,
            expansion,
            &invalid,
            q::Limits::default(),
            &mut budget,
        )
        .is_err()
    );
    assert!(current.finish_generated(id, vec![]).is_err());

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
    assert!(
        adapter::invocation_for_expr(
            &current,
            &expansion,
            q::MacroKind::ProcMacro,
            "identity",
            &[],
            q::Limits::default(),
            &mut tiny_metadata,
        )
        .is_err()
    );
    let id = expansion.id();
    let repeated = q::Outcome {
        items: vec![q::Item::InputSlot(0), q::Item::InputSlot(0)],
        diagnostics: vec![],
    };
    assert!(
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
        .is_err()
    );
    assert!(current.finish_generated(id, vec![]).is_err());
}
