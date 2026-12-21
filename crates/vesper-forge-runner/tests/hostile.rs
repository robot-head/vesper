//! Sessions around failed and unapproved expansions: none is accepted or
//! serves as the site of a further expansion.

mod common;

use common::*;
use vesper_forge::*;
use vesper_forge_runner::*;

fn request(entry: &str) -> MacroRequest {
    MacroRequest::new(COMPONENT.to_vec(), MacroKind::ProcMacro, entry)
}

/// A failed run consumes and closes the expansion it minted: it can never
/// be finished later or serve as a parent site. Nesting under an accepted
/// expansion works and intersects both macros' policies.
#[test]
fn failed_runs_close_their_expansion() {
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
    assert!(matches!(err, RunnerError::GuestFailed { .. }));
    let failed: ExpansionId =
        serde_json::from_value(serde_json::json!({"session": 1, "index": 0})).unwrap();
    assert!(
        s.host().expansion(failed).is_ok(),
        "the failed run minted it"
    );

    let parent = s
        .expand(
            &w.runner,
            call(DERIVE_MACRO, InvocationSite::Source(APP), &ok_req),
            ExecOptions::default(),
        )
        .unwrap();
    assert_eq!(parent.expansion.unwrap().index(), 1);
    // The failed expansion cannot be a parent site.
    let under_failed = s
        .expand(
            &w.runner,
            call(DERIVE_MACRO, InvocationSite::Expansion(failed), &ok_req),
            ExecOptions::default(),
        )
        .unwrap();
    assert!(matches!(
        under_failed.rejection(),
        Some(Rejection::Hygiene(ForgeError::ExpansionNotFinished(x))) if *x == failed
    ));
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
    assert_eq!(audit.policies.len(), 2, "both expansions are stamped");
    assert_eq!(w.records(), 1, "only the successful execution is recorded");
}

#[test]
fn only_approved_expansions_can_delegate_to_a_private_child() {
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
    assert!(direct.rejection().is_some() && direct.execution.is_none());
    for status in [CacheStatus::Miss, CacheStatus::Hit] {
        let parent = expand(&mut s, &w.runner, &outer, "", "", options).unwrap();
        assert_eq!(parent.execution.as_ref().unwrap().status, status);
        assert!(matches!(parent.rejection(), Some(Rejection::Authority(_))));
        let id = parent.expansion.unwrap();
        let denied = s
            .expand(&w.runner, call(InvocationSite::Expansion(id)), options)
            .unwrap();
        assert!(
            matches!(
                denied.rejection(),
                Some(Rejection::Hygiene(ForgeError::ExpansionNotFinished(site))) if *site == id
            ),
            "nested verdict {:?}, execution {:?}",
            denied.verdict,
            denied.execution
        );
        assert!(denied.execution.is_none() && denied.expansion.is_none());
        assert_eq!(w.executions(), 1);
        assert_eq!(w.records(), 1);
    }
    // With both policies permitting the parent, its raw cache hit can
    // delegate to the private macro and read the declared input.
    ctx.macro_policies[0].emits = vec![exact(net())];
    ctx.ceilings[0].grants = vec![exact(net())];
    let mut allowed = ctx.open_session(SessionId(2)).unwrap();
    let parent = expand(&mut allowed, &w.runner, &outer, "", "", options).unwrap();
    assert!(parent.accepted().is_some());
    assert_eq!(parent.execution.as_ref().unwrap().status, CacheStatus::Hit);
    let nested = allowed
        .expand(
            &w.runner,
            call(InvocationSite::Expansion(parent.expansion.unwrap())),
            options,
        )
        .unwrap();
    assert!(nested.accepted().is_some());
    assert_eq!(w.executions(), 2);
    // Even a warm child cache cannot be consulted via a rejected parent.
    let bad = expand(&mut s, &w.runner, &outer, "", "", options).unwrap();
    let blocked = s
        .expand(
            &w.runner,
            call(InvocationSite::Expansion(bad.expansion.unwrap())),
            options,
        )
        .unwrap();
    assert!(blocked.rejection().is_some() && blocked.execution.is_none());
    std::fs::write(dir.join("t.vsp"), "unresolved()").unwrap();
    let unresolved = expand(&mut allowed, &w.runner, &outer, "", "", options).unwrap();
    assert!(matches!(
        unresolved.rejection(),
        Some(Rejection::Hygiene(_))
    ));
    let blocked = allowed
        .expand(
            &w.runner,
            call(InvocationSite::Expansion(unresolved.expansion.unwrap())),
            options,
        )
        .unwrap();
    assert!(blocked.rejection().is_some() && blocked.execution.is_none());
    assert_eq!(w.executions(), 3);
}
