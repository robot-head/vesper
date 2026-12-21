//! Fresh approval of real component output: privileged emission needs both
//! the macro's `emits` and the caller's ceiling on every use, approval-context
//! content changes are never masked by a cache hit, and guest data never
//! becomes caller provenance.

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::*;
use vesper_forge::*;
use vesper_forge_runner::*;

fn rw() -> ExecOptions {
    ExecOptions::default()
}

/// Expands `template` under (emits, ceiling) and returns the outcome.
fn under(
    w: &World,
    template: &str,
    emits: Vec<AuthorityGrant>,
    ceiling: Vec<AuthorityGrant>,
    session: u64,
) -> MacroOutcome {
    let dir = w.template("t", template);
    let req = w.template_request(&dir);
    let mut s = context(&req, emits, ceiling)
        .open_session(SessionId(session))
        .unwrap();
    expand(&mut s, &w.runner, &req, "", "", rw()).unwrap()
}

observe!(pure_flat_output_needs_no_authority, facts, {
    let w = World::new();
    let o = under(&w, "{ let v = 1; hash_into(v) }", vec![], vec![], 1);
    let a = o.accepted().expect("pure output accepted");
    facts.count(
        a.accepted
            .audit
            .operations
            .iter()
            .map(|op| op.requirements.len())
            .sum::<usize>(),
    );
    facts.count(a.accepted.audit.source_operations.len());
});

// Own-package privileged calls, dependency effect operations, locally
// handled effects and macro-constructed handlers all need `emits` AND the
// caller ceiling, on the miss and again on every hit.
observe!(
    privileged_emission_requires_emits_and_ceiling_on_every_use,
    facts,
    {
        for template in [
            "phone_home()",                      // own package, calls connect
            "connect()",                         // dependency effect operation
            "quiet()",                           // Net handled locally inside
            "handle Net with tcp_handler { 1 }", // handler construction
        ] {
            let w = World::new();
            // Miss: emits empty, caller holds Net.
            let o = under(&w, template, vec![], vec![exact(net())], 1);
            facts.push(o.execution.as_ref().unwrap().status);
            facts.push(exceeds_by(&o));
            // Hit: emits Net, caller does not hold it.
            let o = under(&w, template, vec![exact(net())], vec![], 2);
            facts.push(o.execution.as_ref().unwrap().status);
            facts.push(exceeds_by(&o));
            // Hit: both.
            let o = under(&w, template, vec![exact(net())], vec![exact(net())], 3);
            facts.push(o.execution.as_ref().unwrap().status);
            let a = o.accepted().unwrap_or_else(|| panic!("{template}: {o:?}"));
            let reqs: Vec<_> = a
                .accepted
                .audit
                .operations
                .iter()
                .flat_map(|op| &op.requirements)
                .collect();
            facts.count(reqs.len());
            for requirement in reqs {
                facts.push(requirement);
            }
            // Hit again, back to a rejecting context: the earlier acceptance is
            // not reused.
            let o = under(&w, template, vec![], vec![exact(net())], 4);
            facts.push(o.execution.as_ref().unwrap().status);
            facts.flag(o.accepted().is_none());
        }
    }
);

// Changing registry, graph, environment or policy *content* under the same
// version labels changes the approval context and the verdict, even though
// the raw execution is reused.
observe!(
    same_label_content_changes_cannot_retain_old_authorization,
    facts,
    {
        let w = World::new();
        let dir = w.template("t", "hash_into(1)");
        let req = w.template_request(&dir);
        let base = context(&req, vec![], vec![]);
        let mut s = base.open_session(SessionId(1)).unwrap();
        let accepted = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
        facts.flag(accepted.accepted().is_some());
        facts.push(base.id().unwrap());
        facts.push(accepted.approval_context);

        let check = |facts: &mut verdict::Trace, ctx: ApprovalContext| {
            facts.bytes(ctx.graph.graph_version().as_bytes());
            facts.count(ctx.macro_policies.len());
            for p in &ctx.macro_policies {
                facts.num(p.version);
            }
            facts.count(ctx.ceilings.len());
            for c in &ctx.ceilings {
                facts.num(c.version);
            }
            let id = ctx.id().unwrap();
            facts.push(id);
            facts.push(accepted.approval_context);
            let mut s = ctx.open_session(SessionId(2)).unwrap();
            let before = w.executions();
            let o = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
            facts.count(w.executions());
            facts.count(before);
            facts.push(o.execution.as_ref().unwrap().status);
            facts.push(o.approval_context);
            facts.push(id);
            facts.flag(o.accepted().is_none());
            o
        };

        // Graph: `hash_into` now reaches `connect`, label still graph-v1.
        let mut g = AuthorityGraph::new("graph-v1");
        for n in [
            AuthorityNode::new(HASH_INTO).calls(CONNECT),
            AuthorityNode::new(CONNECT).direct(net()),
        ] {
            g.add_node(n).unwrap();
        }
        let mut ctx = base.clone();
        ctx.graph = g;
        let o = check(&mut facts, ctx);
        facts.push(o.rejection());

        // Registry: the definition behind the macro's `hash_into` binding is now
        // private to its package. No version label exists to stay the same.
        let mut ctx = base.clone();
        let mut wire = serde_json::to_value(registry()).unwrap();
        for d in wire["definitions"].as_array_mut().unwrap() {
            if d["path"] == "@vesper-wire/hash::hash_into" {
                d["visibility"] = "Package".into();
            }
        }
        ctx.registry = serde_json::from_value(wire).unwrap();
        // Declaring a now-invisible global is refused at session start.
        facts.push((ctx.open_session(SessionId(3))).err());
        // Without those declarations the macro's name is unbound.
        ctx.globals
            .retain(|g| g.def != HASH_INTO || g.package == HASH);
        let o = check(&mut facts, ctx);
        facts.push(o.rejection());

        // Policy: same version 3, but a ceiling/emits change matters only for
        // privileged output; use a context whose graph makes it privileged.
        let mut privileged = base.clone();
        privileged.graph = {
            let mut g = AuthorityGraph::new("graph-v1");
            g.add_node(AuthorityNode::new(HASH_INTO).direct(net()))
                .unwrap();
            g
        };
        privileged.macro_policies[0].emits = vec![exact(net())];
        privileged.ceilings[0].grants = vec![exact(net())];
        let mut s = privileged.open_session(SessionId(4)).unwrap();
        let ok = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
        facts.flag(ok.accepted().is_some());
        let mut ctx = privileged.clone();
        ctx.macro_policies[0].emits = vec![];
        let o = check(&mut facts, ctx);
        facts.push(o.rejection());
        let mut ctx = privileged.clone();
        ctx.ceilings[0].grants = vec![];
        check(&mut facts, ctx);
    }
);

observe!(context_ids_cover_content_and_reject_duplicates, facts, {
    let req = MacroRequest::new(COMPONENT.to_vec(), MacroKind::ProcMacro, "template");
    let a = context(&req, vec![], vec![]);
    let mut b = a.clone();
    b.globals.reverse();
    facts.push(a.id().unwrap());
    facts.push(b.id().unwrap());
    let mut c = a.clone();
    c.globals.pop();
    facts.push(a.id().unwrap());
    facts.push(c.id().unwrap());
    let mut c = a.clone();
    c.quote_limits.max_depth -= 1;
    facts.push(a.id().unwrap());
    facts.push(c.id().unwrap());
    let mut c = a.clone();
    c.bindings[0].entry = "echo".into();
    facts.push(a.id().unwrap());
    facts.push(c.id().unwrap());
    let mut dup = a.clone();
    dup.macro_policies.push(dup.macro_policies[0].clone());
    facts.push(dup.id());
    let mut dup = a.clone();
    dup.ceilings.push(dup.ceilings[0].clone());
    facts.push(dup.id());
});

observe!(
    unbound_or_mismatched_components_are_rejected_before_execution,
    facts,
    {
        let w = World::new();
        let dir = w.template("t", "hash_into(1)");
        let req = w.template_request(&dir);
        let before = w.executions();

        // Bound to another entry of the same component.
        let mut ctx = context(&req, vec![], vec![]);
        ctx.bindings[0].entry = "echo".into();
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        let o = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
        facts.push(o.rejection());
        facts.flag(o.execution.is_some());
        facts.flag(o.expansion.is_some());

        // Different component bytes under the bound macro.
        let mut other = req.clone();
        other
            .component
            .extend_from_slice(&[0x00, 0x04, 0x03, b'v', b'f', b'r']);
        let ctx = context(&req, vec![], vec![]);
        let mut s = ctx.open_session(SessionId(2)).unwrap();
        let o = expand(&mut s, &w.runner, &other, "", "", rw()).unwrap();
        facts.push(o.rejection());

        // No binding at all.
        let mut ctx = context(&req, vec![], vec![]);
        ctx.bindings.clear();
        let mut s = ctx.open_session(SessionId(3)).unwrap();
        let o = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
        facts.push(o.rejection());
        facts.count(w.executions());
        facts.count(before);
        facts.count(w.records());
    }
);

observe!(
    approved_mounts_bind_host_and_guest_even_on_a_cache_hit,
    facts,
    {
        let w = World::new();
        let first = w.template("first", "hash_into(1)");
        let second = w.template("second", "hash_into(1)");
        let req = w.template_request(&first);
        let moved = w.template_request(&second);
        let ctx = context(&req, vec![], vec![]);
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        let ok = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
        facts.flag(ok.accepted().is_some());
        // Identical contents make these the same raw execution. The approval
        // must still distinguish the two host directories.
        facts.push(ctx.id());
        facts.push(context(&moved, vec![], vec![]).id());
        let mut renamed = req.clone();
        renamed.inputs[0].guest_path = "/renamed".into();
        for changed in [moved, renamed, req.clone().with_input(&second, "/extra")] {
            facts.push((expand(&mut s, &w.runner, &changed, "", "", rw())).err());
        }
        facts.count(w.executions());
        facts.count(w.records());
    }
);

#[cfg(unix)]
observe!(
    retargeting_an_approved_input_symlink_does_not_transfer_the_grant,
    facts,
    {
        let w = World::new();
        let first = w.template("first", "hash_into(1)");
        let second = w.template("second", "hash_into(1)");
        let link = w.dir.path().join("declared");
        std::os::unix::fs::symlink(&first, &link).unwrap();
        let req = w.template_request(&link);
        let mut s = context(&req, vec![], vec![])
            .open_session(SessionId(1))
            .unwrap();
        facts.flag(
            expand(&mut s, &w.runner, &req, "", "", rw())
                .unwrap()
                .accepted()
                .is_some(),
        );
        std::fs::remove_file(&link).unwrap();
        std::os::unix::fs::symlink(&second, &link).unwrap();
        facts.push((expand(&mut s, &w.runner, &req, "", "", rw())).err());
        facts.count(w.executions());
        facts.count(w.records());
    }
);

observe!(
    a_nested_component_cannot_widen_an_ancestor_mount_grant,
    facts,
    {
        let w = World::new();
        let outer = w.template_request(&w.template("outer", "hash_into(1)"));
        let inner = w.template_request(&w.template("inner", "hash_into(2)"));
        let mut ctx = context(&outer, vec![], vec![]);
        let mut binding = context(&inner, vec![], vec![]).bindings.remove(0);
        binding.macro_def = OTHER_MACRO;
        ctx.bindings.push(binding);
        ctx.macro_policies.push(MacroPolicy {
            macro_def: OTHER_MACRO,
            version: 1,
            emits: vec![],
        });
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        let parent = expand(&mut s, &w.runner, &outer, "", "", rw()).unwrap();
        let call = |site| MacroCall {
            macro_def: OTHER_MACRO,
            site,
            input: vec![],
            before: vec![],
            after: vec![],
            request: &inner,
        };
        facts.flag(
            s.expand(&w.runner, call(InvocationSite::Source(APP)), rw())
                .unwrap()
                .accepted()
                .is_some(),
        );
        let nested = InvocationSite::Expansion(parent.expansion.unwrap());
        facts.push((s.expand(&w.runner, call(nested), rw())).err());
    }
);

// The guest stamps the caller's module scope index, a caller span and
// claims on its output. None of it captures, exempts or authenticates, on
// the miss or on the hit.
observe!(forged_caller_scopes_spans_and_claims_are_inert, facts, {
    let w = World::new();
    let dir = w.template("t", "x");
    for session in [1, 2] {
        let mut req = w.template_request(&dir);
        let ctx = context(&req, vec![], vec![]);
        let mut s = ctx.open_session(SessionId(session)).unwrap();
        let caller_scope = s.module_scope(APP).unwrap();
        // The caller's module scope has the same index in both sessions,
        // so the request (and key) is identical and the second run hits.
        req.args = vec![
            "/in/tpl/t.vsp".into(),
            format!("scopes={}", caller_scope.index()),
            "span=4:12:14".into(),
        ];
        let o = expand(&mut s, &w.runner, &req, "", "let x = 1;", rw()).unwrap();
        facts.push(o.execution.as_ref().unwrap().status);
        facts.push(o.rejection());
        if let Some(Rejection::Hygiene(ForgeError::Unbound { name, .. })) = o.rejection() {
            facts.bytes(name.as_bytes());
        }
    }

    // Accepted output keeps the forged span only as display data, and the
    // forged scope is not among the token's scopes.
    let dir = w.template("t2", "hash_into(1)");
    let mut req = w.template_request(&dir);
    req.args.push("scopes=0".into());
    req.args.push("span=4:12:14".into());
    let ctx = context(&req, vec![], vec![]);
    let mut s = ctx.open_session(SessionId(5)).unwrap();
    let caller_scope = s.module_scope(APP).unwrap();
    facts.count(caller_scope.index());
    let o = expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
    let a = o.accepted().expect("pure output accepted");
    facts.count(a.tokens.len());
    for t in &a.tokens {
        facts.flag(t.scopes().contains(caller_scope));
        facts.push(t.origin());
        facts.push(o.expansion.unwrap());
        facts.push(t.reported_span());
    }
});

observe!(
    forged_claims_are_validated_against_the_current_registry,
    facts,
    {
        for template in [
            // A correct claim on a public dependency definition.
            "$claim:1:0 @vesper-wire/hash::hash_into ( 1 )",
            // Printed name does not match the claimed definition.
            "$claim:3:0 @vesper-wire/hash::hash_into ( 1 )",
            // Private definition of a dependency.
            "$claim:5:9 @util/misc::private ( )",
            // Not a dependency of the macro package.
            "$claim:6:0 other::f ( )",
            // Unknown definition.
            "$claim:3:77 @std/net::ghost ( )",
        ] {
            let w = World::new();
            let o = under(&w, template, vec![], vec![], 1);
            facts.flag(o.accepted().is_some());
            facts.push(o.rejection());
            // Claims are re-validated on the hit as well.
            let o = under(&w, template, vec![], vec![], 2);
            facts.push(o.execution.as_ref().unwrap().status);
            facts.flag(o.accepted().is_some());
        }
    }
);

observe!(echoed_caller_tokens_are_macro_originated, facts, {
    let w = World::new();
    let dir = w.template("t", "$input");
    let mut req = w.template_request(&dir);
    req.kind = MacroKind::DeriveMacro;
    let ctx = context(&req, vec![], vec![exact(net())]);
    let mut s = ctx.open_session(SessionId(1)).unwrap();
    // The caller may call `connect` itself (it holds Net), but the echoed
    // call is the macro's emission and the macro has no emits grant.
    let o = expand(&mut s, &w.runner, &req, "connect()", "", rw()).unwrap();
    facts.push(exceeds_by(&o));
    // A caller-local name echoed back cannot capture the caller binding.
    let o = expand(&mut s, &w.runner, &req, "y", "let y = 1;", rw()).unwrap();
    facts.push(o.rejection());
});

observe!(input_tokens_must_belong_to_the_session, facts, {
    let w = World::new();
    let dir = w.template("t", "hash_into(1)");
    let req = w.template_request(&dir);
    let ctx = context(&req, vec![], vec![]);
    let mut old = ctx.open_session(SessionId(1)).unwrap();
    let foreign = old.lex_source(APP, "1").unwrap();
    let mut s = ctx.open_session(SessionId(2)).unwrap();
    let before = w.executions();
    let o = s
        .expand(
            &w.runner,
            MacroCall {
                macro_def: DERIVE_MACRO,
                site: InvocationSite::Source(APP),
                input: foreign,
                before: vec![],
                after: vec![],
                request: &req,
            },
            rw(),
        )
        .unwrap();
    facts.push(o.rejection());
    facts.count(w.executions());
    facts.count(before);
});

observe!(
    rejected_expansions_still_cache_raw_execution_but_publish_no_approval,
    facts,
    {
        let w = World::new();
        // Unbound name in the macro environment: resolution fails.
        let o = under(&w, "nowhere()", vec![], vec![], 1);
        facts.push(o.rejection());
        facts.flag(o.accepted().is_none());
        facts.count(w.records());
        // Nothing approval-shaped is stored: the only blobs are the component,
        // the invocation, the input snapshot and the raw record.
        let raw = o.execution.unwrap().raw_output;
        let bytes = w.runner.store().read_blob(&raw).unwrap();
        facts.bytes(&bytes);
    }
);
