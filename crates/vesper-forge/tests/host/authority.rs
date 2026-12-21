pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::*;
use vesper_forge::*;

impl verdict::Trace {
    fn records<T: std::fmt::Debug>(&mut self, values: &[T]) {
        self.count(values.len());
        for value in values {
            self.push(value);
        }
    }
    fn denials(&mut self, rejection: &AuthorityRejection) {
        let records = exceeded(rejection);
        self.count(records.len());
        for (key, reasons) in records {
            self.push(key);
            self.records(&reasons);
        }
    }
    fn declarations(&mut self, violations: &[Violation], origin: ExpansionId) {
        self.count(violations.len());
        for item in violations {
            self.push(item);
            if let Violation::MissingMacroPolicy {
                expansion,
                macro_def,
            } = item
            {
                self.push(macro_def);
                self.push(expansion);
                self.push(origin);
            }
        }
    }
    fn graph_failures(&mut self, rejection: &AuthorityRejection) {
        self.count(rejection.violations.len());
        for violation in &rejection.violations {
            self.push(violation);
            if let Violation::Graph {
                operation, fault, ..
            } = violation
            {
                self.push(operation);
                self.push(fault);
            }
            if let Violation::Exceeds {
                operation,
                requirement,
                witness,
                denied_by,
                ..
            } = violation
            {
                self.push(operation);
                self.push(requirement);
                self.records(witness);
                self.count(denied_by.len());
            }
        }
    }
}

fn run(
    h: &mut HygieneHost,
    quote: Quotation,
    p: &PolicySet,
) -> Result<AcceptedExpansion, AuthorityRejection> {
    let toks = expand_in_app(h, "", &[], |_| quote).unwrap();
    let f = h.resolve(toks).unwrap();
    check_authority(h.session(), f, &graph(), p)
}

fn exceeded(r: &AuthorityRejection) -> Vec<(Authority, Vec<Denial>)> {
    r.violations
        .iter()
        .filter_map(|v| match v {
            Violation::Exceeds {
                requirement,
                denied_by,
                ..
            } => Some((requirement.clone(), denied_by.clone())),
            _ => None,
        })
        .collect()
}

observe!(
    successful_gate_preserves_session_graph_version_schema_and_fragment,
    facts,
    {
        let session = SessionId(u64::MAX);
        let mut h = host_session(session);
        let tokens = expand_in_app(&mut h, "", &[], |_| Quotation::new().text("1")).unwrap();
        let fragment = h.resolve(tokens).unwrap();
        for version in ["", "版本\0v2\n"] {
            let graph = AuthorityGraph::new(version);
            let accepted =
                check_authority(session, fragment.clone(), &graph, &policies(vec![])).unwrap();
            facts.push(accepted.audit.session);
            facts.push(session);
            facts.push(&accepted.audit.graph_version);
            facts.push(version);
            facts.push(accepted.audit.schema_version);
            facts.push(AUTHORITY_SCHEMA_VERSION);
            facts.push(&accepted.fragment);
            facts.push(&fragment);
            facts.flag(
                check_authority(session, fragment.clone(), &graph, &PolicySet::new()).is_err(),
            );
        }
    }
);

observe!(pure_output_is_accepted_under_empty_emits, facts, {
    let mut h = host();
    let ok = run(
        &mut h,
        Quotation::new().text("hash_into(1)"),
        &policies(vec![]),
    )
    .unwrap();
    facts.count(ok.audit.operations.len());
    facts.count(ok.audit.operations[0].requirements.len());
    facts.count(ok.audit.policies[0].macro_policy_version);
    facts.count(ok.audit.policies[0].caller_ceiling_version);
    facts.bytes(ok.audit.graph_version.as_bytes());
});

observe!(privileged_call_from_macros_own_package_is_checked, facts, {
    let mut h = host();
    let err = run(
        &mut h,
        call_claimed("@vesper-wire/derive::phone_home", PHONE_HOME),
        &policies(vec![]),
    )
    .unwrap_err();
    facts.denials(&err);
    // Unqualified lexical resolution to the same definition is checked too.
    let mut h = host();
    facts.flag(
        run(
            &mut h,
            Quotation::new().text("phone_home()"),
            &policies(vec![]),
        )
        .is_err(),
    );
});

observe!(injected_dependency_call_is_checked_through_cycles, facts, {
    let mut h = host();
    let err = run(
        &mut h,
        call_claimed("@util/misc::sneaky", SNEAKY),
        &policies(vec![]),
    )
    .unwrap_err();
    facts.count(err.violations.len());
    for v in &err.violations {
        facts.push(v);
        if let Violation::Exceeds {
            requirement,
            witness,
            ..
        } = v
        {
            facts.push(requirement);
            facts.records(witness);
        }
    }
    // Directly injected effect operation from another package.
    let mut h = host();
    facts.flag(
        run(
            &mut h,
            call_claimed("@std/net::connect", CONNECT),
            &policies(vec![]),
        )
        .is_err(),
    );
});

observe!(
    empty_emits_in_privileged_caller_rejects_and_intersection_accepts,
    facts,
    {
        let q = || call_claimed("@util/misc::sneaky", SNEAKY);
        // Caller holds Net, macro declares nothing: rejected.
        let mut h = host();
        facts.flag(run(&mut h, q(), &policies(vec![])).is_err());
        // Macro declares Net and the caller holds it: accepted with audit.
        let mut h = host();
        let ok = run(&mut h, q(), &policies(vec![exact(net())])).unwrap();
        facts.records(&ok.audit.operations[0].requirements);
        // Macro declares Net but the caller does not hold it: rejected by ceiling.
        let mut h = host();
        let p = PolicySet::new()
            .macro_policy(emits(DERIVE_MACRO, vec![exact(net())]))
            .ceiling(ceiling(APP, vec![]));
        let err = run(&mut h, q(), &p).unwrap_err();
        facts.denials(&err);
    }
);

observe!(
    packed_authorities_preserve_typed_arguments_and_package_identity,
    facts,
    {
        let mut g = AuthorityGraph::new("typed-keys");
        let last = d(PackageId(u32::MAX), u32::MAX);
        let a = Authority::new(EffectId::new(APP, "Shared"));
        let b = Authority::new(EffectId::new(NET, "Shared"));
        let integer = a.clone().with_arg(AuthorityArg::Int(u64::MAX));
        let text = a.with_arg(AuthorityArg::Text(u64::MAX.to_string()));
        let other = b.with_arg(AuthorityArg::Int(u64::MAX));
        g.add_node(
            AuthorityNode::new(last)
                .direct(text.clone())
                .direct(other.clone()),
        )
        .unwrap();
        g.add_node(
            AuthorityNode::new(APP_PRINT)
                .direct(integer.clone())
                .calls(last),
        )
        .unwrap();
        g.add_handler_rule(HandlerRule {
            effect: NET_EFFECT,
            requires: [integer.clone(), net()].into(),
        })
        .unwrap();
        let reqs = g
            .requirements(&OperationKind::Handler {
                effect: NET_EFFECT,
                handler: APP_PRINT,
            })
            .unwrap();
        facts.count(reqs.len());
        facts.count(reqs[&net()].len());
        facts.count(reqs[&integer].len());
        facts.records(&reqs[&text]);
        facts.records(&reqs[&other]);
    }
);

observe!(
    unknown_grant_keys_cannot_match_an_interned_authority_or_effect,
    facts,
    {
        let mut h = host();
        let mut wrong_package = ffi(LIB_A);
        wrong_package.effect.package = APP;
        let unknown_argument = ffi(LIB_A).with_arg(AuthorityArg::Text(String::new()));
        let grants = policies(vec![
            exact(unknown_argument),
            AuthorityGrant::AnyArguments(wrong_package.effect),
        ]);
        let err = run(
            &mut h,
            call_claimed("@std/ffi::call_a", FFI_CALL_A),
            &grants,
        )
        .unwrap_err();
        facts.push(&exceeded(&err)[0].0);
    }
);

observe!(ffi_authorities_are_typed, facts, {
    let p = || policies(vec![exact(ffi(LIB_A))]);
    let mut h = host();
    run(&mut h, call_claimed("@std/ffi::call_a", FFI_CALL_A), &p()).unwrap();
    let mut h = host();
    let err = run(&mut h, call_claimed("@std/ffi::call_b", FFI_CALL_B), &p()).unwrap_err();
    facts.push(&exceeded(&err)[0].0);
    facts.push(ffi(LIB_A));
    facts.push(ffi(LIB_B));
});

observe!(local_handlers_do_not_remove_authority, facts, {
    // `quiet` handles Net internally (empty residual row) but still uses it.
    let mut h = host();
    let err = run(
        &mut h,
        call_claimed("@util/misc::quiet", QUIET),
        &policies(vec![]),
    )
    .unwrap_err();
    facts.push(&exceeded(&err)[0].0);

    // Macro-constructed privileged handler around harmless code.
    let mut h = host();
    let q = Quotation::new()
        .text("handle")
        .token(claimed("@std/net::Net", NET_EFFECT))
        .text("with")
        .token(claimed("@std/net::tcp_handler", TCP_HANDLER))
        .text("{ 1 }");
    let err = run(&mut h, q, &policies(vec![])).unwrap_err();
    facts.count(err.violations.len());
    for v in &err.violations {
        facts.push(v);
        if let Violation::Exceeds { operation, .. } = v {
            facts.push(operation);
        }
    }
});

observe!(unknown_and_late_resolution_fail_closed, facts, {
    let mut h = host();
    let err = run(
        &mut h,
        call_claimed("@util/misc::late", LATE),
        &policies(vec![exact(net())]),
    )
    .unwrap_err();
    facts.count(err.violations.len());
    for v in &err.violations {
        facts.push(v);
        if let Violation::Graph { fault, .. } = v {
            facts.push(fault);
        }
    }
    let mut h = host();
    let err = run(
        &mut h,
        call_claimed("@util/misc::ghost", GHOST),
        &policies(vec![exact(net())]),
    )
    .unwrap_err();
    facts.count(err.violations.len());
    for v in &err.violations {
        facts.push(v);
        if let Violation::Graph { fault, .. } = v {
            facts.push(fault);
        }
    }
});

observe!(
    a_graph_fault_does_not_skip_later_operations_or_reuse_their_state,
    facts,
    {
        let mut h = host();
        let tokens = expand_in_app(&mut h, "let local = connect();", &[], |_| {
            Quotation::new()
                .text("let x =")
                .token(claimed("@util/misc::ghost", GHOST))
                .text("(); let y = hash_into(x);")
                .token(claimed("@util/misc::sneaky", SNEAKY))
                .text("()")
        })
        .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let err = check_authority(h.session(), fragment, &graph(), &policies(vec![])).unwrap_err();
        facts.graph_failures(&err);
    }
);

observe!(
    gate_cursor_crosses_a_rejection_source_fault_audit_and_another_rejection,
    facts,
    {
        let mut h = host();
        let tokens = expand_in_app(&mut h, "", &["connect()"], |x| {
            Quotation::new()
                .text("let first =")
                .token(claimed("@util/misc::sneaky", SNEAKY))
                .text("(); let second =")
                .splice(x.splices[0])
                .text("; let third =")
                .token(claimed("@util/misc::ghost", GHOST))
                .text("(); let pure = hash_into(1);")
                .token(claimed("@std/ffi::call_b", FFI_CALL_B))
                .text("()")
        })
        .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let mut g = AuthorityGraph::new("cursor");
        for node in [
            AuthorityNode::new(SNEAKY).calls(CYCLE_A),
            AuthorityNode::new(CYCLE_A).direct(net()),
            AuthorityNode::new(GHOST).edge(GraphEdge::Unresolved {
                note: "middle".into(),
            }),
            AuthorityNode::new(HASH_INTO),
            AuthorityNode::new(FFI_CALL_B).direct(ffi(LIB_B)),
        ] {
            g.add_node(node).unwrap();
        }
        let rejected = check_authority(h.session(), fragment, &g, &policies(vec![])).unwrap_err();
        facts.graph_failures(&rejected);
    }
);

observe!(undeclared_policies_fail_closed, facts, {
    let mut h = host();
    let p = PolicySet::new().ceiling(ceiling(APP, vec![exact(net())]));
    let err = run(&mut h, Quotation::new().text("hash_into(1)"), &p).unwrap_err();
    facts.records(&err.violations);
    let mut h = host();
    let p = PolicySet::new().macro_policy(emits(DERIVE_MACRO, vec![]));
    let err = run(&mut h, Quotation::new().text("hash_into(1)"), &p).unwrap_err();
    facts.records(&err.violations);
});

observe!(
    both_missing_declarations_are_reported_even_for_a_pure_expansion,
    facts,
    {
        let err = run(
            &mut host(),
            Quotation::new().text("hash_into(1)"),
            &PolicySet::new(),
        )
        .unwrap_err();
        facts.count(err.violations.len());
        for v in &err.violations {
            facts.push(v);
            if let Violation::MissingMacroPolicy { macro_def, .. } = v {
                facts.push(macro_def);
            }
        }
    }
);

observe!(
    literal_without_operations_still_checks_every_expansion_declaration,
    facts,
    {
        let mut h = host();
        let tokens = expand_in_app(&mut h, "", &[], |_| Quotation::new().text("1")).unwrap();
        let literal = h.resolve(tokens).unwrap();
        let check = |p: &PolicySet| check_authority(h.session(), literal.clone(), &graph(), p);
        let accepted = check(&policies(vec![])).unwrap();
        facts.count(accepted.audit.operations.len());
        let ceiling_only = PolicySet::new().ceiling(ceiling(APP, vec![]));
        let policy_only = PolicySet::new().macro_policy(emits(DERIVE_MACRO, vec![]));
        facts.count(accepted.audit.policies.len());
        facts.declarations(
            &check(&ceiling_only).unwrap_err().violations,
            accepted.audit.policies[0].expansion,
        );
        facts.declarations(
            &check(&policy_only).unwrap_err().violations,
            accepted.audit.policies[0].expansion,
        );
        facts.declarations(
            &check(&PolicySet::new()).unwrap_err().violations,
            accepted.audit.policies[0].expansion,
        );
    }
);

observe!(spliced_caller_syntax_keeps_caller_origin, facts, {
    // The caller's own `connect()` passes through the macro unchanged; it is
    // the caller's authority, not generated code.
    let mut h = host();
    let toks = expand_in_app(&mut h, "", &["connect()"], |x| {
        Quotation::new().text("let t = 1;").splice(x.splices[0])
    })
    .unwrap();
    let f = h.resolve(toks).unwrap();
    let ok = check_authority(h.session(), f, &graph(), &policies(vec![])).unwrap();
    facts.count(ok.audit.operations.len());
    facts.records(&ok.audit.source_operations);
});

observe!(
    a_source_row_between_generated_calls_preserves_later_origin_offsets,
    facts,
    {
        let mut h = host();
        let tokens = expand_in_app(&mut h, "", &["connect()"], |x| {
            Quotation::new()
                .text("let first =")
                .token(claimed("@std/ffi::call_a", FFI_CALL_A))
                .text("(); let second =")
                .splice(x.splices[0])
                .text(";")
                .token(claimed("@std/ffi::call_b", FFI_CALL_B))
                .text("()")
        })
        .unwrap();
        let f = h.resolve(tokens).unwrap();
        let denied = check_authority(
            h.session(),
            f.clone(),
            &graph(),
            &policies(vec![exact(ffi(LIB_A))]),
        )
        .unwrap_err();
        facts.count(denied.violations.len());
        for v in &denied.violations {
            facts.push(v);
            if let Violation::Exceeds { requirement, .. } = v {
                facts.push(requirement);
            }
        }

        let grants = policies(vec![AuthorityGrant::AnyArguments(ffi(LIB_A).effect)]);
        let accepted = check_authority(h.session(), f, &graph(), &grants).unwrap();
        facts.records(&accepted.audit.source_operations);
        let audits = &accepted.audit.operations;
        facts.count(audits.len());
        facts.count(audits[0].expansions.len());
        facts.push(&audits[0].expansions);
        facts.push(&audits[1].expansions);
        facts.records(&audits[0].requirements);
        facts.records(&audits[1].requirements);
    }
);

observe!(
    resolver_keeps_nested_ancestry_across_an_unused_id_and_exhaustion,
    facts,
    {
        let mut h = HygieneHost::with_limits(
            SessionId(1),
            registry(),
            IdentityLimits {
                max_expansions: 3,
                max_splices: 0,
                ..IdentityLimits::default()
            },
            QuoteLimits::default(),
        );
        // Splice allocation fails after minting an expansion but before insertion.
        facts.push(
            (h.begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![vec![]])).err(),
        );
        let parent = h
            .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap();
        facts.count(parent.id.index());
        let site = InvocationSite::Expansion(parent.id);
        facts.push(h.begin_expansion(DERIVE_MACRO, site, vec![]).unwrap_err());
        facts.push(parent.id);
        h.finish_quotation(parent.id, &Quotation::new().text("1"))
            .unwrap();
        let mut other = host_session(SessionId(2));
        other
            .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap();
        let foreign = other
            .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap();
        facts.count(foreign.id.index());
        facts.count(parent.id.index());
        facts.push(
            h.begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(foreign.id), vec![])
                .unwrap_err(),
        );
        facts.push(foreign.id);
        let child = h.begin_expansion(DERIVE_MACRO, site, vec![]).unwrap();
        facts.count(child.id.index());
        let tokens = h
            .finish_quotation(child.id, &call_claimed("@std/net::connect", CONNECT))
            .unwrap();
        facts.push((h.begin_expansion(DERIVE_MACRO, site, vec![])).err());
        let fragment = h.resolve(tokens).unwrap();
        facts.push(fragment.expansions.keys().copied().collect::<Vec<_>>());
        facts.push([parent.id, child.id]);
        let accepted = check_authority(
            h.session(),
            fragment,
            &graph(),
            &policies(vec![exact(net())]),
        )
        .unwrap();
        facts.count(accepted.audit.policies.len());
        facts.push(&accepted.audit.operations[0].expansions);
        facts.push([child.id]);
    }
);

observe!(
    nested_expansions_are_bounded_by_every_enclosing_policy,
    facts,
    {
        let build = |outer_macro: DefId, inner_macro: DefId| {
            let mut h = host();
            let outer = h
                .begin_expansion(outer_macro, InvocationSite::Source(APP), vec![])
                .unwrap();
            h.finish_quotation(outer.id, &Quotation::new().text("1"))
                .unwrap();
            let inner = h
                .begin_expansion(inner_macro, InvocationSite::Expansion(outer.id), vec![])
                .unwrap();
            let toks = h
                .finish_quotation(inner.id, &call_claimed("@std/net::connect", CONNECT))
                .unwrap();
            let f = h.resolve(toks).unwrap();
            check_authority(
                h.session(),
                f,
                &graph(),
                &PolicySet::new()
                    .macro_policy(emits(DERIVE_MACRO, vec![]))
                    .macro_policy(emits(NET_MACRO, vec![exact(net())]))
                    .ceiling(ceiling(APP, vec![exact(net())])),
            )
        };
        // Net-emitting macro inside a pure macro's output: the outer policy binds.
        let err = build(DERIVE_MACRO, NET_MACRO).unwrap_err();
        facts.denials(&err);
        // Net-emitting macro inside another Net-emitting macro: accepted.
        let ok = build(NET_MACRO, NET_MACRO).unwrap();
        facts.count(ok.audit.policies.len());
    }
);

observe!(
    absent_outer_and_caller_declarations_preserve_a_transitive_inner_denial,
    facts,
    {
        let mut h = host();
        let outer = h
            .begin_expansion(NET_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap();
        h.finish_quotation(outer.id, &Quotation::new().text("1"))
            .unwrap();
        let inner = h
            .begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(outer.id), vec![])
            .unwrap();
        let tokens = h
            .finish_quotation(inner.id, &call_claimed("@util/misc::sneaky", SNEAKY))
            .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let inner_policy = emits(DERIVE_MACRO, vec![]);
        let version = inner_policy.version;
        let partial = PolicySet::new().macro_policy(inner_policy);
        let rejected =
            check_authority(h.session(), fragment.clone(), &graph(), &partial).unwrap_err();
        facts.count(rejected.violations.len());
        facts.declarations(&rejected.violations[1..], outer.id);
        facts.denials(&rejected);
        facts.num(version);
        let complete =
            policies(vec![exact(net())]).macro_policy(emits(NET_MACRO, vec![exact(net())]));
        let ok = check_authority(h.session(), fragment, &graph(), &complete).unwrap();
        facts.records(&ok.audit.operations[0].requirements);
    }
);

observe!(
    repeated_caller_deduplicates_missing_ceiling_but_keeps_distinct_policy_stamps,
    facts,
    {
        let mut h = host();
        let outer = h
            .begin_expansion(NET_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap();
        h.finish_quotation(outer.id, &Quotation::new().text("1"))
            .unwrap();
        let inner = h
            .begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(outer.id), vec![])
            .unwrap();
        let tokens = h
            .finish_quotation(inner.id, &Quotation::new().text("hash_into(1)"))
            .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let mut outer_policy = emits(NET_MACRO, vec![]);
        outer_policy.version = u64::MAX;
        let policies = PolicySet::new()
            .macro_policy(emits(DERIVE_MACRO, vec![]))
            .macro_policy(outer_policy);
        let denied =
            check_authority(h.session(), fragment.clone(), &graph(), &policies).unwrap_err();
        facts.records(&denied.violations);

        let policies = policies.ceiling(ceiling(APP, vec![]));
        let accepted = check_authority(h.session(), fragment, &graph(), &policies).unwrap();
        let stamps = accepted.audit.policies;
        facts.count(stamps.len());
        facts.push(stamps[0].expansion);
        facts.push(outer.id);
        facts.push(stamps[0].macro_def);
        facts.count(stamps[0].macro_policy_version);
        facts.push(stamps[1].expansion);
        facts.push(inner.id);
        facts.push(stamps[1].macro_def);
        facts.count(stamps[1].macro_policy_version);
        facts.push(&accepted.audit.operations[0].expansions);
        facts.push([inner.id]);
    }
);

observe!(
    packed_grants_distinguish_the_middle_macro_from_the_root_ceiling,
    facts,
    {
        let mut h = host();
        let mut site = InvocationSite::Source(APP);
        for parent in [DERIVE_MACRO, NET_MACRO] {
            let outer = h.begin_expansion(parent, site, vec![]).unwrap();
            h.finish_quotation(outer.id, &Quotation::new().text("1"))
                .unwrap();
            site = InvocationSite::Expansion(outer.id);
        }
        let inner = h.begin_expansion(DERIVE_MACRO, site, vec![]).unwrap();
        let tokens = h
            .finish_quotation(inner.id, &call_claimed("@std/ffi::call_b", FFI_CALL_B))
            .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let check = |middle, caller| {
            let policies = PolicySet::new()
                .macro_policy(emits(DERIVE_MACRO, vec![exact(ffi(LIB_B))]))
                .macro_policy(emits(NET_MACRO, middle))
                .ceiling(ceiling(APP, caller));
            check_authority(h.session(), fragment.clone(), &graph(), &policies)
        };
        let denied = check(
            vec![exact(ffi(LIB_A))],
            vec![AuthorityGrant::AnyArguments(net().effect)],
        )
        .unwrap_err();
        facts.denials(&denied);
        let allowed = check(
            vec![
                exact(ffi(LIB_A)),
                AuthorityGrant::AnyArguments(ffi(LIB_A).effect),
            ],
            vec![exact(ffi(LIB_A)), exact(ffi(LIB_B))],
        )
        .unwrap();
        facts.count(allowed.audit.policies.len());
    }
);

observe!(
    each_requirement_reports_its_own_denials_and_witness,
    facts,
    {
        let mut h = host();
        let tokens = expand_in_app(&mut h, "", &[], |_| {
            call_claimed("@util/misc::sneaky", SNEAKY)
        })
        .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let mut graph = AuthorityGraph::new("multi-authority");
        graph
            .add_node(AuthorityNode::new(SNEAKY).calls(CYCLE_A))
            .unwrap();
        graph
            .add_node(
                AuthorityNode::new(CYCLE_A)
                    .direct(net())
                    .direct(ffi(LIB_A))
                    .direct(ffi(LIB_B)),
            )
            .unwrap();
        let policies = PolicySet::new()
            .macro_policy(emits(DERIVE_MACRO, vec![exact(net()), exact(ffi(LIB_A))]))
            .ceiling(ceiling(
                APP,
                vec![AuthorityGrant::AnyArguments(ffi(LIB_A).effect)],
            ));
        let rejection = check_authority(h.session(), fragment, &graph, &policies).unwrap_err();
        facts.denials(&rejection);

        for violation in rejection.violations {
            let Violation::Exceeds { witness, .. } = violation else {
                panic!("expected only denied requirements");
            };
            facts.records(&witness);
        }
    }
);

observe!(
    adjacent_rejections_decode_variable_paths_and_denials_in_origin_order,
    facts,
    {
        let mut h = host();
        let outer = h
            .begin_expansion(NET_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap();
        h.finish_quotation(outer.id, &Quotation::new().text("1"))
            .unwrap();
        let inner = h
            .begin_expansion(DERIVE_MACRO, InvocationSite::Expansion(outer.id), vec![])
            .unwrap();
        let quote = Quotation::new()
            .text("let a =")
            .token(claimed("@util/misc::sneaky", SNEAKY))
            .text("();")
            .token(claimed("@std/ffi::call_b", FFI_CALL_B))
            .text("()");
        let tokens = h.finish_quotation(inner.id, &quote).unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let policies = PolicySet::new()
            .macro_policy(emits(DERIVE_MACRO, vec![exact(ffi(LIB_B))]))
            .macro_policy(emits(NET_MACRO, vec![]))
            .ceiling(ceiling(APP, vec![exact(ffi(LIB_B))]));
        let rejected = check_authority(h.session(), fragment, &graph(), &policies).unwrap_err();
        let mut decoded = Vec::new();
        for violation in rejected.violations {
            let Violation::Exceeds {
                expansion,
                operation,
                requirement,
                witness,
                denied_by,
                ..
            } = violation
            else {
                panic!("expected a denied requirement");
            };
            facts.push(expansion);
            facts.push(inner.id);
            decoded.push((operation, requirement, witness, denied_by));
        }

        facts.count(decoded.len());
        for (op, key, path, reasons) in decoded {
            facts.push(op);
            facts.push(key);
            facts.records(&path);
            facts.records(&reasons);
        }
    }
);

observe!(
    successive_operations_rebuild_their_authority_keys_from_empty,
    facts,
    {
        let mut h = host();
        let quote = Quotation::new()
            .text("let a =")
            .token(claimed("@std/ffi::call_b", FFI_CALL_B))
            .text("(); let b = hash_into(a);")
            .token(claimed("@std/net::connect", CONNECT))
            .text("()");
        let accepted = run(
            &mut h,
            quote.clone(),
            &policies(vec![exact(ffi(LIB_B)), exact(net())]),
        )
        .unwrap();
        let keys: Vec<_> = accepted
            .audit
            .operations
            .into_iter()
            .map(|op| op.requirements)
            .collect();
        facts.count(keys.len());
        for group in keys {
            facts.records(&group);
        }
        let rejected = run(&mut host(), quote, &policies(vec![exact(ffi(LIB_B))])).unwrap_err();
        facts.count(rejected.violations.len());
        for v in &rejected.violations {
            facts.push(v);
            if let Violation::Exceeds {
                requirement,
                witness,
                ..
            } = v
            {
                facts.push(requirement);
                facts.records(witness);
            }
        }
    }
);

observe!(
    reordering_variable_length_records_preserves_the_first_witness,
    facts,
    {
        let mut graph = AuthorityGraph::new("variable-witness");
        graph
            .add_node(AuthorityNode::new(SNEAKY).direct(ffi(LIB_B)).calls(CYCLE_A))
            .unwrap();
        graph
            .add_node(
                AuthorityNode::new(CYCLE_A)
                    .direct(ffi(LIB_A))
                    .calls(CYCLE_B),
            )
            .unwrap();
        graph
            .add_node(AuthorityNode::new(CYCLE_B).direct(net()).direct(ffi(LIB_B)))
            .unwrap();
        let check = |grants| {
            let mut h = host();
            let tokens = expand_in_app(&mut h, "", &[], |_| {
                call_claimed("@util/misc::sneaky", SNEAKY)
            })
            .unwrap();
            let fragment = h.resolve(tokens).unwrap();
            check_authority(h.session(), fragment, &graph, &policies(grants))
        };

        let rejected = check(vec![]).unwrap_err();
        let mut records = Vec::new();
        for violation in rejected.violations {
            let Violation::Exceeds {
                requirement,
                witness,
                ..
            } = violation
            else {
                panic!("expected an authority rejection");
            };
            records.push((requirement, witness));
        }
        facts.count(records.len());
        for (key, path) in records {
            facts.push(key);
            facts.records(&path);
        }
        let accepted = check(vec![exact(net()), exact(ffi(LIB_A)), exact(ffi(LIB_B))]).unwrap();
        facts.records(&accepted.audit.operations[0].requirements);
    }
);

observe!(audit_and_rejections_are_deterministic, facts, {
    let accept = || {
        let mut h = host();
        run(
            &mut h,
            Quotation::new()
                .text("let a = hash_into(1);")
                .token(claimed("@util/misc::sneaky", SNEAKY))
                .text("(a)"),
            &policies(vec![exact(net())]),
        )
        .unwrap()
    };
    let a = accept().audit.to_json();
    facts.push(&a);
    facts.push(accept().audit.to_json());
    let back = AuthorityAudit::from_json(&a).unwrap();
    facts.push(back.to_json());
    facts.push(&a);

    let mut v: serde_json::Value = serde_json::from_str(&a).unwrap();
    v["schema_version"] = serde_json::json!(AUTHORITY_SCHEMA_VERSION + 1);
    facts.push((AuthorityAudit::from_json(&v.to_string())).err());
    v["schema_version"] = serde_json::json!(AUTHORITY_SCHEMA_VERSION);
    v["exempt"] = serde_json::json!(true);
    facts.push((AuthorityAudit::from_json(&v.to_string())).err());

    let reject = || {
        let mut h = host();
        run(
            &mut h,
            Quotation::new()
                .token(claimed("@util/misc::sneaky", SNEAKY))
                .text("(1)"),
            &policies(vec![]),
        )
        .unwrap_err()
        .to_string()
    };
    facts.push(reject());
    facts.push(reject());
    facts.bytes(reject().as_bytes());
});

observe!(graph_and_policy_schemas_are_checked, facts, {
    let g = graph();
    let json = serde_json::to_string(&g).unwrap();
    let back: AuthorityGraph = serde_json::from_str(&json).unwrap();
    facts.push(&back);
    facts.push(&g);
    facts.push(serde_json::to_string(&back).unwrap());
    facts.push(&json);
    let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
    v["schema_version"] = serde_json::json!(0);
    facts.flag(serde_json::from_value::<AuthorityGraph>(v).is_err());

    // Duplicate nodes are rejected rather than merged.
    let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
    let first = v["nodes"][0].clone();
    v["nodes"].as_array_mut().unwrap().push(first);
    facts.flag(serde_json::from_value::<AuthorityGraph>(v).is_err());

    let p = emits(DERIVE_MACRO, vec![exact(net())]);
    let pj = serde_json::to_value(&p).unwrap();
    facts.count(pj["schema_version"].as_u64().unwrap());
    facts.count(AUTHORITY_SCHEMA_VERSION);
    facts.push(serde_json::from_value::<MacroPolicy>(pj.clone()).unwrap());
    facts.push(&p);
    let mut bad = pj;
    bad["schema_version"] = serde_json::json!(2);
    facts.flag(serde_json::from_value::<MacroPolicy>(bad).is_err());

    let c = ceiling(APP, vec![]);
    let mut cj = serde_json::to_value(&c).unwrap();
    facts.push(serde_json::from_value::<CallerCeiling>(cj.clone()).unwrap());
    facts.push(&c);
    cj["schema_version"] = serde_json::json!(2);
    facts.flag(serde_json::from_value::<CallerCeiling>(cj).is_err());
});

observe!(handler_construction_without_rule_fails_closed, facts, {
    let mut g = AuthorityGraph::new("g");
    g.add_node(AuthorityNode::new(TCP_HANDLER)).unwrap();
    let r = g.requirements(&OperationKind::Handler {
        effect: NET_EFFECT,
        handler: TCP_HANDLER,
    });
    facts.push(r);
});

observe!(
    resolver_cursor_crosses_growing_binder_scopes_and_references_between_calls,
    facts,
    {
        let mut h = host();
        let tokens = expand_in_app(&mut h, "", &[], |_| {
            Quotation::new().text(
                "let first = 1; let second = first; let third = hash_into(second); phone_home()",
            )
        })
        .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let [first, second, third] = &fragment.binders[..] else {
            panic!("expected three binders");
        };
        facts.count(first.scopes.len());
        facts.count(second.scopes.len());
        facts.count(third.scopes.len());

        let [x, hash, y, net_call] = &fragment.references[..] else {
            panic!("expected four references");
        };
        facts.push(x.resolution);
        facts.push(first.id);
        facts.push(y.resolution);
        facts.push(second.id);
        facts.push(hash.resolution);
        facts.push(net_call.resolution);
        let accepted = check_authority(
            h.session(),
            fragment.clone(),
            &graph(),
            &policies(vec![exact(net())]),
        )
        .unwrap();
        let [pure, effectful] = &accepted.audit.operations[..] else {
            panic!("expected two calls");
        };
        facts.count(pure.requirements.len());
        facts.records(&effectful.requirements);
        let expected = effectful.token;
        let denied =
            check_authority(h.session(), fragment, &graph(), &policies(vec![])).unwrap_err();
        facts.count(denied.violations.len());
        for v in &denied.violations {
            facts.push(v);
            if let Violation::Exceeds { token, .. } = v {
                facts.count(*token);
                facts.count(expected);
            }
        }
    }
);

observe!(
    resolver_orders_repeated_origins_and_clears_the_pool_before_the_next_call,
    facts,
    {
        let mut h = host();
        let site = InvocationSite::Source(APP);
        let parens = h.begin_expansion(NET_MACRO, site, vec![]).unwrap();
        let punctuation = h
            .finish_quotation(parens.id, &Quotation::new().text("()"))
            .unwrap();
        let call = h
            .begin_expansion(DERIVE_MACRO, site, vec![punctuation])
            .unwrap();
        let tokens = h
            .finish_quotation(
                call.id,
                &Quotation::new()
                    .text("let first =")
                    .token(claimed("@std/net::connect", CONNECT))
                    .splice(call.splices[0])
                    .text(";")
                    .token(claimed("@std/net::connect", CONNECT))
                    .text("()"),
            )
            .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let grants = policies(vec![exact(net())]);
        let accepted = check_authority(
            h.session(),
            fragment.clone(),
            &graph(),
            &grants
                .clone()
                .macro_policy(emits(NET_MACRO, vec![exact(net())])),
        )
        .unwrap();
        let [first, second] = &accepted.audit.operations[..] else {
            panic!("expected two generated calls");
        };
        facts.push(&first.expansions);
        facts.push([parens.id, call.id]);
        facts.push(&second.expansions);
        facts.push([call.id]);
        facts.count(first.token);
        facts.count(second.token);
        let denied = check_authority(
            h.session(),
            fragment,
            &graph(),
            &grants.macro_policy(emits(NET_MACRO, vec![])),
        )
        .unwrap_err();
        facts.count(denied.violations.len());
        for v in &denied.violations {
            facts.push(v);
            if let Violation::Exceeds {
                token, expansion, ..
            } = v
            {
                facts.count(*token);
                facts.count(first.token);
                facts.push(expansion);
                facts.push(parens.id);
            }
        }
    }
);

observe!(
    a_spliced_callee_and_generated_call_check_each_origin_independently,
    facts,
    {
        let mut h = host();
        let site = InvocationSite::Source(APP);
        let callee = h.begin_expansion(NET_MACRO, site, vec![]).unwrap();
        let name = h
            .finish_quotation(
                callee.id,
                &Quotation::new().token(claimed("@std/net::connect", CONNECT)),
            )
            .unwrap();
        let call = h.begin_expansion(DERIVE_MACRO, site, vec![name]).unwrap();
        let tokens = h
            .finish_quotation(
                call.id,
                &Quotation::new().splice(call.splices[0]).text("()"),
            )
            .unwrap();
        let fragment = h.resolve(tokens).unwrap();
        let check = |callee_grants, call_grants| {
            let policies = PolicySet::new()
                .macro_policy(emits(NET_MACRO, callee_grants))
                .macro_policy(emits(DERIVE_MACRO, call_grants))
                .ceiling(ceiling(APP, vec![exact(net())]));
            check_authority(h.session(), fragment.clone(), &graph(), &policies)
        };
        let granted = vec![exact(net())];
        for (first, second, denied) in [
            (vec![], granted.clone(), callee.id),
            (granted.clone(), vec![], call.id),
        ] {
            let rejected = check(first, second).unwrap_err();
            facts.count(rejected.violations.len());
            for v in &rejected.violations {
                facts.push(v);
                if let Violation::Exceeds {
                    expansion,
                    requirement,
                    ..
                } = v
                {
                    facts.push(expansion);
                    facts.push(denied);
                    facts.push(requirement);
                }
            }
        }
        let accepted = check(granted.clone(), granted).unwrap();
        facts.count(accepted.audit.operations.len());
        facts.push(&accepted.audit.operations[0].expansions);
        facts.push([callee.id, call.id]);
    }
);

observe!(
    generated_call_of_spliced_caller_global_is_attributed_to_the_macro,
    facts,
    {
        let gate = |build: fn(&Expansion) -> Quotation| {
            let mut h = host();
            let toks = expand_in_app(&mut h, "", &["connect"], build).unwrap();
            let f = h.resolve(toks).unwrap();
            check_authority(h.session(), f, &graph(), &policies(vec![]))
        };
        // `$f()`: caller supplies only the name, the macro adds the call.
        let err = gate(|x| Quotation::new().splice(x.splices[0]).text("()")).unwrap_err();
        facts.push(&exceeded(&err)[0].0);
        // `let g = $f; g()`: the call through a local alias is attributed too.
        let err = gate(|x| {
            Quotation::new()
                .text("let g =")
                .splice(x.splices[0])
                .text("; g()")
        })
        .unwrap_err();
        facts.push(&exceeded(&err)[0].0);
        // A generated call whose callee is not a static global fails closed.
        let err = gate(|_| Quotation::new().text("{ hash_into }(1)")).unwrap_err();
        facts.graph_failures(&err);
    }
);

observe!(
    the_first_fault_stops_the_queue_after_direct_and_handler_requirements,
    facts,
    {
        let operation = OperationKind::Use { def: SNEAKY };
        let mut g = AuthorityGraph::new("queue-fault");
        g.add_node(
            AuthorityNode::new(SNEAKY)
                .direct(net())
                .calls(GHOST)
                .edge(GraphEdge::Handler {
                    effect: NET_EFFECT,
                    handler: TCP_HANDLER,
                })
                .edge(GraphEdge::Unresolved {
                    note: "last edge".into(),
                }),
        )
        .unwrap();
        // The queued missing node is not visited until all root edges are read.
        facts.push(g.requirements(&operation));
        g.add_handler_rule(HandlerRule {
            effect: NET_EFFECT,
            requires: [ffi(LIB_A)].into(),
        })
        .unwrap();
        facts.push(g.requirements(&operation));
        facts.push(g.requirements(&OperationKind::IndirectCall));
    }
);

observe!(
    graph_faults_report_the_exact_variant_note_and_path,
    facts,
    {
        let mut g = AuthorityGraph::new("faults");
        g.add_node(AuthorityNode::new(APP_PRINT).edge(GraphEdge::Unresolved {
            note: "unrelated note".into(),
        }))
        .unwrap();
        g.add_node(AuthorityNode::new(SNEAKY).direct(net()).calls(CYCLE_A))
            .unwrap();
        g.add_node(AuthorityNode::new(CYCLE_A).calls(LATE)).unwrap();
        g.add_node(AuthorityNode::new(LATE).edge(GraphEdge::Unresolved {
            note: "late dispatch".into(),
        }))
        .unwrap();
        for operation in [
            OperationKind::IndirectCall,
            OperationKind::Handler {
                effect: NET_EFFECT,
                handler: TCP_HANDLER,
            },
            OperationKind::Use { def: SNEAKY },
            OperationKind::Use { def: GHOST },
        ] {
            facts.push(g.requirements(&operation));
        }
    }
);

observe!(
    unresolved_note_numbers_follow_packed_nodes_even_when_inserted_late,
    facts,
    {
        let mut g = AuthorityGraph::new("note-directory");
        let last = d(PackageId(u32::MAX), u32::MAX);
        let root = OperationKind::Use { def: SNEAKY };
        let message = "遅延\0dispatch";
        g.add_node(AuthorityNode::new(last).edge(GraphEdge::Unresolved {
            note: message.into(),
        }))
        .unwrap();
        g.add_node(AuthorityNode::new(SNEAKY).calls(last)).unwrap();

        facts.push(g.requirements(&root));

        // Inserting a lower key shifts the note index even though neither
        // reachable node nor the requested operation has changed.
        g.add_node(
            AuthorityNode::new(APP_PRINT)
                .edge(GraphEdge::Unresolved {
                    note: String::new(),
                })
                .calls(last)
                .edge(GraphEdge::Unresolved {
                    note: "later".into(),
                }),
        )
        .unwrap();
        facts.push(g.requirements(&root));
        facts.push(g.requirements(&OperationKind::Use { def: APP_PRINT }));
    }
);

observe!(
    handler_rules_keep_prior_witnesses_and_record_only_new_authorities,
    facts,
    {
        let mut g = AuthorityGraph::new("handler-witness");
        let root = OperationKind::Use { def: SNEAKY };
        for node in [
            AuthorityNode::new(SNEAKY).direct(net()).calls(CYCLE_A),
            AuthorityNode::new(CYCLE_A).edge(GraphEdge::Handler {
                effect: NET_EFFECT,
                handler: TCP_HANDLER,
            }),
            AuthorityNode::new(TCP_HANDLER)
                .direct(ffi(LIB_A))
                .direct(ffi(LIB_B)),
        ] {
            g.add_node(node).unwrap();
        }

        facts.push(g.requirements(&root));

        let mut empty = g.clone();
        empty
            .add_handler_rule(HandlerRule {
                effect: NET_EFFECT,
                requires: Default::default(),
            })
            .unwrap();
        facts.records(&empty.requirements(&root).unwrap()[&ffi(LIB_A)]);

        g.add_handler_rule(HandlerRule {
            effect: NET_EFFECT,
            requires: [net(), ffi(LIB_A)].into(),
        })
        .unwrap();
        let result = g.requirements(&root).unwrap();
        facts.count(result.len());
        facts.records(&result[&net()]);
        facts.records(&result[&ffi(LIB_A)]);
        facts.records(&result[&ffi(LIB_B)]);
    }
);

observe!(
    witness_reversal_keeps_package_and_item_pairs_in_root_order,
    facts,
    {
        let mut g = AuthorityGraph::new("witness");
        let path = [APP_PRINT, HASH_INTO, PHONE_HOME, CYCLE_B, TCP_HANDLER];
        for (&from, &to) in path.iter().zip(path.iter().skip(1)) {
            g.add_node(AuthorityNode::new(from).calls(to)).unwrap();
        }
        g.add_node(AuthorityNode::new(TCP_HANDLER).direct(net()))
            .unwrap();
        g.add_handler_rule(HandlerRule {
            effect: NET_EFFECT,
            requires: [ffi(LIB_A)].into(),
        })
        .unwrap();
        for (start, &handler) in path.iter().enumerate() {
            let requirements = g
                .requirements(&OperationKind::Handler {
                    effect: NET_EFFECT,
                    handler,
                })
                .unwrap();
            facts.count(requirements[&ffi(LIB_A)].len());
            facts.push(&requirements[&net()]);
            facts.push(&path[start..]);
        }
    }
);

observe!(
    repeated_edges_keep_the_first_parent_for_faults_and_witnesses,
    facts,
    {
        let root = OperationKind::Use { def: SNEAKY };
        for (first, second) in [(CYCLE_A, CYCLE_B), (CYCLE_B, CYCLE_A)] {
            let mut g = AuthorityGraph::new("diamond");
            for node in [
                AuthorityNode::new(SNEAKY)
                    .calls(SNEAKY)
                    .calls(first)
                    .calls(first)
                    .calls(second),
                AuthorityNode::new(first).calls(CONNECT),
                AuthorityNode::new(second).calls(CONNECT),
            ] {
                g.add_node(node).unwrap();
            }
            let expected = [SNEAKY, first, CONNECT];
            let outcome = g.requirements(&root);
            facts.push(&outcome);
            if let Err(GraphFault::MissingNode { path, .. }) = outcome {
                facts.push(path);
                facts.push(expected);
            }
            g.add_node(AuthorityNode::new(CONNECT).direct(net()).calls(SNEAKY))
                .unwrap();
            let reqs = g.requirements(&root).unwrap();
            facts.push(&reqs[&net()]);
            facts.push(expected);
        }
    }
);

observe!(
    handler_entry_closes_a_cycle_but_ignores_disconnected_faults,
    facts,
    {
        let mut g = AuthorityGraph::new("handler-closure");
        let root = OperationKind::Handler {
            effect: NET_EFFECT,
            handler: TCP_HANDLER,
        };
        g.add_handler_rule(HandlerRule {
            effect: NET_EFFECT,
            requires: [net()].into(),
        })
        .unwrap();
        for node in [
            AuthorityNode::new(SNEAKY)
                .direct(ffi(LIB_B))
                .edge(GraphEdge::Unresolved {
                    note: "unreachable".into(),
                }),
            AuthorityNode::new(TCP_HANDLER)
                .calls(TCP_HANDLER)
                .calls(CYCLE_A),
            AuthorityNode::new(CYCLE_A)
                .edge(GraphEdge::Handler {
                    effect: NET_EFFECT,
                    handler: TCP_HANDLER,
                })
                .calls(CYCLE_B),
        ] {
            g.add_node(node).unwrap();
        }
        facts.push(g.requirements(&root));
        g.add_node(
            AuthorityNode::new(CYCLE_B)
                .direct(ffi(LIB_A))
                .calls(CYCLE_A),
        )
        .unwrap();
        let reqs = g.requirements(&root).unwrap();
        facts.count(reqs.len());
        facts.count(reqs[&net()].len());
        facts.records(&reqs[&ffi(LIB_A)]);
    }
);

observe!(graph_lookups_match_both_columns_through_cycles, facts, {
    let mut g = AuthorityGraph::new("identity");
    // Each pair of neighbors shares one column. The final edge revisits
    // the root. A lookup on either column alone loses a reachable node.
    for node in [
        AuthorityNode::new(APP_PRINT).calls(CONNECT),
        AuthorityNode::new(CONNECT).direct(net()).calls(TCP_HANDLER),
        AuthorityNode::new(TCP_HANDLER)
            .direct(ffi(LIB_A))
            .calls(APP_PRINT),
    ] {
        g.add_node(node).unwrap();
    }
    let use_root = OperationKind::Use { def: APP_PRINT };
    let reqs = g.requirements(&use_root).unwrap();
    facts.records(&reqs[&net()]);
    facts.records(&reqs[&ffi(LIB_A)]);
    let missing = d(APP, TCP_HANDLER.item);
    let result = g.requirements(&OperationKind::Use { def: missing });
    facts.push(&result);
    if let Err(GraphFault::MissingNode { def, .. }) = result {
        facts.push(def);
        facts.push(missing);
    }
});

observe!(
    mixed_edge_widths_preserve_later_nodes_and_handler_rules,
    facts,
    {
        let mut g = AuthorityGraph::new("mixed");
        let first = AuthorityNode::new(APP_PRINT)
            .direct(ffi(LIB_A))
            .direct(ffi(LIB_B))
            .calls(HASH_INTO)
            .edge(GraphEdge::Handler {
                effect: NET_EFFECT,
                handler: TCP_HANDLER,
            })
            .edge(GraphEdge::Unresolved {
                note: "pending call".into(),
            });
        g.add_node(first).unwrap();
        g.add_node(AuthorityNode::new(HASH_INTO)).unwrap();
        g.add_node(AuthorityNode::new(TCP_HANDLER).direct(ffi(LIB_B)))
            .unwrap();
        g.add_handler_rule(HandlerRule {
            effect: HASH_INTO,
            requires: [ffi(LIB_A)].into(),
        })
        .unwrap();
        g.add_handler_rule(HandlerRule {
            effect: NET_EFFECT,
            requires: [net()].into(),
        })
        .unwrap();

        facts.push(g.requirements(&OperationKind::Use { def: APP_PRINT }));
        let empty = g
            .requirements(&OperationKind::Use { def: HASH_INTO })
            .unwrap();
        facts.count(empty.len());
        let last = g
            .requirements(&OperationKind::Handler {
                effect: NET_EFFECT,
                handler: TCP_HANDLER,
            })
            .unwrap();
        facts.records(&last.into_keys().collect::<Vec<_>>());
    }
);

observe!(a_graph_changed_after_use_is_checked_as_changed, facts, {
    // The Vesper build caches a flattened copy of the graph on first use;
    // adding a node or a rule, or cloning the graph, must not reuse a stale
    // copy.
    let mut g = AuthorityGraph::new("g");
    let call = OperationKind::Use { def: APP_PRINT };
    facts.push((g.requirements(&call)).err());
    g.add_node(AuthorityNode::new(APP_PRINT).direct(net()))
        .unwrap();
    let reqs: Vec<Authority> = g.requirements(&call).unwrap().into_keys().collect();
    facts.records(&reqs);
    let mut h = g.clone();
    h.add_handler_rule(HandlerRule {
        effect: NET_EFFECT,
        requires: [ffi(LIB_A)].into(),
    })
    .unwrap();
    let handler = OperationKind::Handler {
        effect: NET_EFFECT,
        handler: APP_PRINT,
    };
    facts.push((g.requirements(&handler)).err());
    let reqs: Vec<Authority> = h.requirements(&handler).unwrap().into_keys().collect();
    facts.records(&reqs);
});
