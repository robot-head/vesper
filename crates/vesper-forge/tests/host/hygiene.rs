pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::*;
use vesper_forge::*;

fn local_binder_token(f: &ResolvedFragment, at: usize) -> usize {
    match f.resolution_at(at) {
        Some(Resolution::Local(b)) => f.binder(b).unwrap().token,
        other => panic!("token {at} resolved to {other:?}"),
    }
}

observe!(introduced_binder_cannot_capture_caller_identifier, facts, {
    let mut h = host();
    // let x = 1;  MACRO!(x)  ==>  let x = 2; x(caller)
    let toks = expand_in_app(&mut h, "let x = 1;", &["x"], |x| {
        Quotation::new().text("let x = 2;").splice(x.splices[0])
    })
    .unwrap();
    facts.count(toks.len());
    let f = h.resolve(toks).unwrap();
    facts.count(local_binder_token(&f, 10));
    // The macro binder exists but captured nothing.
    facts.count(f.binders.len());
    facts.push(f.binders[1].origin);
});

observe!(macro_reference_binds_its_own_binder_not_callers, facts, {
    let mut h = host();
    // let tmp = 1; MACRO!() ==> let tmp = 2; hash_into(tmp)
    let toks = expand_in_app(&mut h, "let tmp = 1;", &[], |_| {
        Quotation::new().text("let tmp = 2; hash_into(tmp)")
    })
    .unwrap();
    let f = h.resolve(toks).unwrap();
    // tokens: 0..4 caller, 5..9 macro let, 10 hash_into, 11 (, 12 tmp, 13 )
    facts.count(local_binder_token(&f, 12));
    facts.push(f.resolution_at(10));
});

observe!(caller_locals_cannot_hijack_quoted_globals, facts, {
    let mut h = host();
    // Caller shadows `hash_into` and `phone_home` locally; the macro's
    // unqualified references still resolve in the macro's definition site.
    let toks = expand_in_app(
        &mut h,
        "let hash_into = 5; let phone_home = 6;",
        &[],
        |_| Quotation::new().text("hash_into(phone_home)"),
    )
    .unwrap();
    let f = h.resolve(toks).unwrap();
    facts.push(f.resolution_at(10));
    facts.push(f.resolution_at(12));

    // Pre-resolved quoted globals ignore lexical bindings entirely.
    let mut h = host();
    let toks = expand_in_app(&mut h, "let hash_into = 5;", &[], |_| {
        Quotation::new()
            .token(claimed("@vesper-wire/hash::hash_into", HASH_INTO))
            .text("(1)")
    })
    .unwrap();
    let f = h.resolve(toks).unwrap();
    facts.push(f.resolution_at(5));
    facts.count(f.references.len());
    for reference in &f.references {
        facts.count(reference.token);
        facts.flag(reference.pre_resolved);
    }
});

observe!(macro_text_cannot_reach_caller_only_globals, facts, {
    // `print` is only in the caller's environment.
    let mut h = host();
    let toks = expand_in_app(&mut h, "", &[], |_| Quotation::new().text("print(1)")).unwrap();
    facts.push(h.resolve(toks).unwrap_err());
    // The caller itself can.
    let mut h = host();
    let toks = h.lex_source(APP, "print(1)").unwrap();
    let f = h.resolve(toks).unwrap();
    facts.push(f.resolution_at(0));
});

observe!(caller_shadowing_resolves_innermost, facts, {
    let mut h = host();
    let toks = h.lex_source(APP, "let x = 1; let x = x; x").unwrap();
    let f = h.resolve(toks).unwrap();
    // The initializer `x` (token 8) sees the outer binder only.
    facts.count(local_binder_token(&f, 8));
    facts.count(local_binder_token(&f, 10));
});

observe!(nested_expansions_resolve_consistently, facts, {
    let mut h = host();
    let outer = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
        .unwrap();
    // Outer expansion: let y = 1; INNER!(y)
    let out1 = h
        .finish_quotation(outer.id, &Quotation::new().text("let y = 1; y"))
        .unwrap();
    let arg = vec![out1[5].clone()];
    let inner = h
        .begin_expansion(NET_MACRO, InvocationSite::Expansion(outer.id), vec![arg])
        .unwrap();
    // Inner expansion: let y = 2; hash_into($arg, y)
    let out2 = h
        .finish_quotation(
            inner.id,
            &Quotation::new()
                .text("let y = 2; hash_into(")
                .splice(inner.splices[0])
                .text(", y)"),
        )
        .unwrap();
    let mut program = out1[..5].to_vec();
    program.extend(out2);
    let f = h.resolve(program).unwrap();
    // 0..4 outer let, 5..9 inner let, 10 hash_into, 11 (, 12 spliced y, 13 ',', 14 y
    facts.count(local_binder_token(&f, 12));
    facts.count(local_binder_token(&f, 14));
    let rec = &f.expansions[&inner.id];
    facts.push(rec.site);
    facts.push(outer.id);
    facts.push(rec.root_caller);
    facts.count(f.expansions.len());
});

observe!(incomparable_bindings_are_ambiguous, facts, {
    let mut h = host();
    let s1 = h.fresh_scope().unwrap();
    let s2 = h.fresh_scope().unwrap();
    let mut a = h.lex_source(APP, "let x = 1;").unwrap();
    let mut b = h.lex_source(APP, "let x = 2;").unwrap();
    let mut r = h.lex_source(APP, "x").unwrap();
    h.add_scope(&mut a, s1).unwrap();
    h.add_scope(&mut b, s2).unwrap();
    h.add_scope(&mut r, s1).unwrap();
    h.add_scope(&mut r, s2).unwrap();
    let mut program = a;
    program.extend(b);
    program.extend(r);
    let error = h.resolve(program).unwrap_err();
    facts.push(&error);
    if let ForgeError::Ambiguous {
        token, candidates, ..
    } = error
    {
        facts.count(token);
        facts.count(candidates.len());
    }
});

observe!(forged_stale_and_foreign_splice_handles_fail, facts, {
    // Stale: a handle from a finished expansion used in a later one.
    let mut h = host();
    let arg = h.lex_source(APP, "x").unwrap();
    let first = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![arg.clone()])
        .unwrap();
    h.finish_quotation(first.id, &Quotation::new().text("1"))
        .unwrap();
    let second = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![arg.clone()])
        .unwrap();
    let err = h
        .finish_quotation(second.id, &Quotation::new().splice(first.splices[0]))
        .unwrap_err();
    facts.push(err);
    // The failed expansion is closed: it cannot be retried with a good handle.
    facts.push(
        h.finish_quotation(second.id, &Quotation::new().splice(second.splices[0]))
            .unwrap_err(),
    );
    facts.push(second.id);

    // Forged: a nonce never minted for this expansion.
    let third = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![arg.clone()])
        .unwrap();
    let mut json = serde_json::to_value(third.splices[0]).unwrap();
    json["nonce"] = serde_json::json!(4242);
    let forged: SpliceHandle = serde_json::from_value(json).unwrap();
    facts.push(
        h.finish_quotation(third.id, &Quotation::new().splice(forged))
            .unwrap_err(),
    );

    // Foreign: a handle minted by another session.
    let mut other = host_session(SessionId(8));
    let oarg = other.lex_source(APP, "x").unwrap();
    let ox = other
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![oarg])
        .unwrap();
    let fourth = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![arg])
        .unwrap();
    facts.push(
        h.finish_quotation(fourth.id, &Quotation::new().splice(ox.splices[0]))
            .unwrap_err(),
    );
});

observe!(forged_and_foreign_scope_marks_fail, facts, {
    let mut h = host();
    let toks = h.lex_source(APP, "print(1)").unwrap();
    let mut json = serde_json::to_value(&toks[0]).unwrap();
    json["scopes"] = serde_json::json!([{ "session": 7, "index": 9999 }]);
    let forged: HostToken = serde_json::from_value(json).unwrap();
    let mut program = vec![forged];
    program.extend(toks[1..].iter().cloned());
    facts.push(h.resolve(program).unwrap_err());

    let mut other = host_session(SessionId(8));
    let foreign = other.lex_source(APP, "print(1)").unwrap();
    facts.push(h.resolve(foreign).unwrap_err());

    // Tokens of an unfinished expansion cannot be resolved or spliced.
    let mut json = serde_json::to_value(&toks[0]).unwrap();
    let x = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
        .unwrap();
    json["origin"] = serde_json::to_value(Origin::Expansion(x.id)).unwrap();
    let pending: HostToken = serde_json::from_value(json).unwrap();
    facts.push(h.resolve(vec![pending]).unwrap_err());
    facts.push(x.id);
});

observe!(identity_exhaustion_is_an_error_not_reuse, facts, {
    let limits = IdentityLimits {
        max_scopes: 2,
        ..IdentityLimits::default()
    };
    let mut h = HygieneHost::with_limits(SessionId(1), registry(), limits, QuoteLimits::default());
    let a = h.module_scope(APP).unwrap();
    let b = h.module_scope(DERIVE).unwrap();
    facts.push(a);
    facts.push(b);
    let err = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
        .unwrap_err();

    facts.push(err);
    facts.push(h.fresh_scope().unwrap_err());
    facts.push(h.fresh_scope().unwrap_err());

    let limits = IdentityLimits {
        max_expansions: 1,
        max_binders: 1,
        ..IdentityLimits::default()
    };
    let mut h = HygieneHost::with_limits(SessionId(1), registry(), limits, QuoteLimits::default());
    let x = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
        .unwrap();
    facts.push(
        h.begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
            .unwrap_err(),
    );
    let toks = h
        .finish_quotation(x.id, &Quotation::new().text("let a = 1; let b = 2; a"))
        .unwrap();
    facts.push(h.resolve(toks).unwrap_err());
});

observe!(forged_def_id_claims_are_rejected, facts, {
    for tok in [
        claimed("@nowhere::f", d(PackageId(9), 9)),
        claimed("@vesper-wire/derive::backdoor", d(DERIVE, 77)),
        claimed("other::f", OTHER_FN),
        claimed("@util/misc::private", UTIL_PRIVATE),
        claimed("innocent_hash", CONNECT),
    ] {
        let mut h = host();
        let toks = expand_in_app(&mut h, "", &[], |_| Quotation::new().token(tok)).unwrap();
        facts.push(h.resolve(toks).unwrap_err());
    }

    let mut h = host();
    let toks = expand_in_app(&mut h, "", &[], |_| {
        Quotation::new()
            .text("let")
            .token(claimed("@vesper-wire/hash::hash_into", HASH_INTO))
            .text("= 1; 2")
    })
    .unwrap();
    facts.push(h.resolve(toks).unwrap_err());
});

observe!(macro_must_be_registered_and_visible, facts, {
    let mut h = host();
    facts.push(
        h.begin_expansion(HASH_INTO, InvocationSite::Source(APP), vec![])
            .unwrap_err(),
    );
    // `other` does not depend on the macro package.
    facts.push(
        h.begin_expansion(DERIVE_MACRO, InvocationSite::Source(OTHER), vec![])
            .unwrap_err(),
    );
});

observe!(quotation_bounds_and_syntax_errors, facts, {
    let limits = QuoteLimits {
        max_output_tokens: 3,
        ..QuoteLimits::default()
    };
    let mut h =
        HygieneHost::with_limits(SessionId(1), registry(), IdentityLimits::default(), limits);
    let x = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
        .unwrap();
    facts.push(
        h.finish_quotation(x.id, &Quotation::new().text("a b c d"))
            .unwrap_err(),
    );

    let limits = QuoteLimits {
        max_depth: 4,
        ..QuoteLimits::default()
    };
    let mut h =
        HygieneHost::with_limits(SessionId(1), registry(), IdentityLimits::default(), limits);
    let deep = format!("{}1{}", "(".repeat(5), ")".repeat(5));
    let toks = h.lex_source(APP, &deep).unwrap();
    facts.push(h.resolve(toks).unwrap_err());

    let mut h = host();
    let x = h
        .begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![])
        .unwrap();
    facts.push(
        h.finish_quotation(x.id, &Quotation::new().text("f(1"))
            .unwrap_err(),
    );
    let toks = h.lex_source(APP, "let = 1; 2").unwrap();
    facts.push(h.resolve(toks).unwrap_err());
});

observe!(diagnostics_are_deterministic, facts, {
    let e = ForgeError::Splice {
        fault: SpliceFault::Stale,
        handle: {
            let mut h = host();
            let a = h.lex_source(APP, "x").unwrap();
            h.begin_expansion(DERIVE_MACRO, InvocationSite::Source(APP), vec![a])
                .unwrap()
                .splices[0]
        },
    };
    facts.bytes(e.to_string().as_bytes());
    facts.bytes(
        ForgeError::NotADependency {
            from: DERIVE,
            def: OTHER_FN,
        }
        .to_string()
        .as_bytes(),
    );
});

observe!(registry_schema_is_checked, facts, {
    let r = registry();
    let json = serde_json::to_string(&r).unwrap();
    let back: DefinitionRegistry = serde_json::from_str(&json).unwrap();
    facts.push(&back);
    facts.push(r);
    facts.bytes(serde_json::to_string(&back).unwrap().as_bytes());
    facts.bytes(json.as_bytes());

    let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
    v["schema_version"] = serde_json::json!(REGISTRY_SCHEMA_VERSION + 1);
    facts.flag(serde_json::from_value::<DefinitionRegistry>(v.clone()).is_err());
    v["schema_version"] = serde_json::json!(REGISTRY_SCHEMA_VERSION);
    v["trusted_by_guest"] = serde_json::json!(true);
    facts.flag(serde_json::from_value::<DefinitionRegistry>(v).is_err());
});

observe!(
    same_package_caller_locals_cannot_capture_macro_globals,
    facts,
    {
        // The macro is invoked from its own package, so caller and generated
        // tokens share a module scope; the caller's `let` must still not cover
        // tokens generated by an expansion inside its body.
        let mut h = host();
        let mut program = h.lex_source(DERIVE, "let hash_into = phone_home;").unwrap();
        let x = h
            .begin_expansion(DERIVE_MACRO, InvocationSite::Source(DERIVE), vec![])
            .unwrap();
        program.extend(
            h.finish_quotation(x.id, &Quotation::new().text("hash_into(1)"))
                .unwrap(),
        );
        let f = h.resolve(program).unwrap();
        facts.push(f.resolution_at(5));
    }
);

observe!(long_postfix_call_chains_are_depth_bounded, facts, {
    let mut h = host();
    let toks = expand_in_app(&mut h, "", &[], |_| {
        Quotation::new().text(&format!("hash_into{}", "()".repeat(10_000)))
    })
    .unwrap();
    let err = h.resolve(toks).unwrap_err();
    facts.push(&err);
    if let ForgeError::QuoteLimit { limit, .. } = err {
        facts.count(limit);
        facts.count(QuoteLimits::default().max_depth);
    }
});
