pub mod verdict;
use std::collections::BTreeSet;
use verdict::observe;
use vesper_forge::typed_quote::*;
use vesper_forge::*;
const PKG: PackageId = PackageId(1);
const MAC: DefId = DefId {
    package: PKG,
    item: 0,
};
const HELP: DefId = DefId {
    package: PKG,
    item: 1,
};
fn host() -> HygieneHost {
    let mut r = DefinitionRegistry::new();
    r.add_package(PackageInfo {
        id: PKG,
        name: "app".into(),
        dependencies: BTreeSet::new(),
    })
    .unwrap();
    for (id, name, kind) in [
        (MAC, "keep", DefKind::Macro),
        (HELP, "helper", DefKind::Function),
    ] {
        r.add_definition(DefInfo {
            id,
            path: name.into(),
            kind,
            visibility: Visibility::Public,
        })
        .unwrap();
    }
    let mut h = HygieneHost::new(SessionId(9), r);
    h.declare_global(PKG, "helper", HELP).unwrap();
    h
}
fn budget() -> TypedBudget {
    TypedBudget::new(TypedLimits::default()).unwrap()
}
fn items(src: &str) -> Vec<ExprQuoteItem> {
    lex_fragment(src)
        .into_iter()
        .map(ExprQuoteItem::Generated)
        .collect()
}
fn span(source: &str, part: &str) -> std::ops::Range<usize> {
    let i = source.find(part).unwrap();
    i..i + part.len()
}
fn local(fragment: &ResolvedFragment, token: usize) -> usize {
    let Resolution::Local(id) = fragment.resolution_at(token).unwrap() else {
        panic!()
    };
    fragment.binder(id).unwrap().token
}
observe!(
    whole_body_preserves_caller_local_through_generated_binder_and_actual_spans,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let text = "// 🦀\r\nfn main()->u64{let x=42;keep!(x)}";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        let input = h
            .expr_input(
                &s,
                span(text, "x)").start..span(text, "x)").start + 1,
                &mut b,
            )
            .unwrap();
        let provenance = &input.provenance()[0];
        facts.push(provenance);
        if let TokenProvenance::Source { span } = provenance {
            facts.bytes(text[span.clone()].as_bytes());
        }
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let mut q = items("{let x=1;");
        q.push(ExprQuoteItem::InputSlot(0));
        q.extend(items("}"));
        let out = h.finish_expr(e, &q, &mut b).unwrap();
        let body = span(text, "{let x=42;keep!(x)}");
        let r = h
            .resolve_expr_body(&s, body, vec![(span(text, "keep!(x)"), out)], &mut b)
            .unwrap();
        r.validate_host(&h).unwrap();
        let f = r.fragment();
        facts.count(f.binders.len());
        let caller = f
            .references
            .iter()
            .find(|r| matches!(r.origin, Origin::Source { .. }))
            .unwrap();
        facts.count(local(f, caller.token));
        facts.count(f.binders[0].token);
        facts.push(f.binders[1].origin);
        let mut other = host();
        facts.flag(r.validate_host(&other).is_err()); // Numeric SessionId intentionally identical.
        let s2 = other.import_expr_source(PKG, "1", &mut budget()).unwrap();
        facts.flag(h.expr_input(&s2, 0..1, &mut b).is_err());
    }
);
observe!(
    template_atom_grouping_prevents_callee_boundary_drift_and_preserves_unit,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let text = "{let a=1;a}";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        let input = h.expr_input(&s, 0..text.len(), &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let mut q = vec![ExprQuoteItem::InputSlot(0)];
        q.extend(items("(2)"));
        let out = h.finish_expr(e, &q, &mut b).unwrap();
        facts.push(out.shape());
        if let ExprShape::Call { callee, .. } = out.shape() {
            facts.push(callee);
        }
        for text in ["{1}", "{1;}", "{let x=1;}", "{}"] {
            let s = h.import_expr_source(PKG, text, &mut b).unwrap();
            let r = h
                .resolve_expr_body(&s, 0..text.len(), vec![], &mut b)
                .unwrap();
            facts.push(r.shape());
            if let ExprShape::Block { tail, .. } = r.shape() {
                facts.flag(tail.is_some());
            }
        }
    }
);
observe!(
    source_template_pre_resolves_globals_and_excludes_own_initializer,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let text = "macro keep($value:expr)->expr{quote{{let helper=helper;helper($value)}}} fn main()->i64{let helper=9;keep!(42)}";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        let p = span(text, "value");
        let quote = span(text, "{let helper=helper;helper($value)}");
        let q = h.expr_quotation(&s, MAC, quote, &[p], &mut b).unwrap();
        let claims = q
            .items()
            .iter()
            .filter_map(|i| match i {
                ExprQuoteItem::Generated(g) => g.claimed_def,
                _ => None,
            })
            .collect::<Vec<_>>();
        facts.push(claims);
        let input = h.expr_input(&s, span(text, "42"), &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let out = h.finish_expr(e, q.items(), &mut b).unwrap();
        let r = h
            .resolve_expr_body(
                &s,
                span(text, "{let helper=9;keep!(42)}"),
                vec![(span(text, "keep!(42)"), out)],
                &mut b,
            )
            .unwrap();
        let claims: Vec<_> = r
            .fragment()
            .references
            .iter()
            .filter(|reference| reference.pre_resolved)
            .collect();
        facts.count(claims.len());
        for claim in claims {
            facts.push(claim.resolution);
        }
    }
);
observe!(
    rejected_slot_positions_and_generated_token_lies_close_expansions,
    facts,
    {
        for q in [
            vec![ExprQuoteItem::InputSlot(1)],
            vec![ExprQuoteItem::Generated(GeneratedToken::ident("x y"))],
            vec![ExprQuoteItem::Generated(GeneratedToken::new(
                TokenKind::Int,
                "99999999999999999999999",
            ))],
            {
                let mut q = items("{let ");
                q.push(ExprQuoteItem::InputSlot(0));
                q.extend(items("=1;1}"));
                q
            },
            {
                let mut q = items("helper::");
                q.push(ExprQuoteItem::InputSlot(0));
                q
            },
        ] {
            let mut h = host();
            let mut b = budget();
            let s = h.import_expr_source(PKG, "1", &mut b).unwrap();
            let input = h.expr_input(&s, 0..1, &mut b).unwrap();
            let e = h
                .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
                .unwrap();
            let id = e.id();
            facts.flag(h.finish_expr(e, &q, &mut b).is_err());
            facts.push((h.finish_quotation(id, &Quotation::new().text("1"))).err());
        }
    }
);
observe!(
    repetition_is_charged_before_materialization_and_failures_exhaust_shared_work,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let s = h.import_expr_source(PKG, "12345", &mut b).unwrap();
        let input = h.expr_input(&s, 0..5, &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let id = e.id();
        let limits = TypedLimits {
            max_output_tokens: 5,
            ..TypedLimits::default()
        };
        let mut tight = TypedBudget::new(limits).unwrap();
        let mut q = items("helper(");
        q.push(ExprQuoteItem::InputSlot(0));
        q.extend(items(","));
        q.push(ExprQuoteItem::InputSlot(0));
        q.extend(items(")"));
        facts.push((h.finish_expr(e, &q, &mut tight)).err());
        facts.push((h.abandon(id)).err());
        let mut b = budget();
        facts.flag(b.charge_work(usize::MAX).is_err());
        facts.count(b.remaining_work());
    }
);

observe!(
    dropped_and_foreign_expansions_close_and_cached_slot_indexes_bind_current_inputs,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let s = h.import_expr_source(PKG, "1 2", &mut b).unwrap();
        let one = h.expr_input(&s, 0..1, &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![one], &mut b)
            .unwrap();
        let id = e.id();
        drop(e);
        facts.push((h.finish_quotation(id, &Quotation::new().text("1"))).err());
        let one = h.expr_input(&s, 0..1, &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![one], &mut b)
            .unwrap();
        let id = e.id();
        facts.push((host().finish_expr(e, &[ExprQuoteItem::InputSlot(0)], &mut budget())).err());
        facts.push((h.abandon(id)).err());
        let raw = [ExprQuoteItem::InputSlot(0)];
        for span in [0..1, 2..3] {
            let input = h.expr_input(&s, span, &mut b).unwrap();
            let e = h
                .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
                .unwrap();
            let out = h.finish_expr(e, &raw, &mut b).unwrap();
            facts.push(
                out.tokens()
                    .iter()
                    .filter(|t| t.kind() == TokenKind::Int)
                    .map(|t| h.text(t.text()))
                    .collect::<Vec<_>>(),
            );
        }
    }
);

observe!(
    caller_initializer_and_generated_own_reference_resolve_to_distinct_actual_binders,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let text = "{let x=1;let x=x;keep!(x)}";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        let argument = text.rfind("x)").unwrap();
        let input = h.expr_input(&s, argument..argument + 1, &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let mut q = items("{let x=7;helper(x,");
        q.push(ExprQuoteItem::InputSlot(0));
        q.extend(items(")}"));
        let out = h.finish_expr(e, &q, &mut b).unwrap();
        let r = h
            .resolve_expr_body(
                &s,
                0..text.len(),
                vec![(span(text, "keep!(x)"), out)],
                &mut b,
            )
            .unwrap();
        let f = r.fragment();
        facts.count(f.binders.len());
        let initial = f
            .references
            .iter()
            .find(|r| matches!(&r.resolution,Resolution::Local(id) if *id==f.binders[0].id))
            .unwrap();
        facts.push(initial.origin);
        let generated = f
            .references
            .iter()
            .find(|r| r.name == "x" && matches!(r.origin, Origin::Expansion(_)))
            .unwrap();
        facts.push(generated.resolution);
        facts.push(f.binders[2].id);
        let spliced = f
            .references
            .iter()
            .rfind(|r| r.name == "x" && matches!(r.origin, Origin::Source { .. }))
            .unwrap();
        facts.push(spliced.resolution);
        facts.push(f.binders[1].id);
    }
);

observe!(
    repeated_inputs_retain_one_original_span_but_distinct_final_token_indices,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let text = "fn main(){keep!(42)}";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        let arg = span(text, "42");
        let input = h.expr_input(&s, arg.clone(), &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let mut q = items("helper(");
        q.push(ExprQuoteItem::InputSlot(0));
        q.extend(items(","));
        q.push(ExprQuoteItem::InputSlot(0));
        q.extend(items(")"));
        let out = h.finish_expr(e, &q, &mut b).unwrap();
        facts.count(
            out.provenance()
                .iter()
                .filter(|p| matches!(p,TokenProvenance::Source{span} if *span==arg))
                .count(),
        );
        let ExprShape::Call { args, .. } = out.shape() else {
            panic!()
        };
        let (ExprShape::Literal { token: a }, ExprShape::Literal { token: b }) =
            (&args[0], &args[1])
        else {
            panic!()
        };
        facts.push(a);
        facts.push(b);
    }
);

observe!(
    unsupported_forms_invalid_utf8_ranges_and_direct_limit_overflow_are_explicit,
    facts,
    {
        for limits in [
            TypedLimits {
                max_slots: 0,
                ..TypedLimits::default()
            },
            TypedLimits {
                max_work: usize::MAX,
                ..TypedLimits::default()
            },
            TypedLimits {
                max_depth: 129,
                ..TypedLimits::default()
            },
        ] {
            facts.push((limits.validate()).err());
        }
        let mut h = host();
        for text in ["1.0", "-1", "{handle x with h{}}", "{let x=1;x+2}"] {
            let mut b = budget();
            let s = h.import_expr_source(PKG, text, &mut b).unwrap();
            facts.flag(h.expr_input(&s, 0..text.len(), &mut b).is_err());
        }
        let mut b = budget();
        let text = "\"🦀\"";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        facts.push((h.expr_input(&s, 2..4, &mut b)).err());
        let input = h.expr_input(&s, 0..text.len(), &mut b).unwrap();
        facts.push(h.text(input.tokens()[0].text()));
        facts.push(text);
        let mut tiny = TypedBudget::new(TypedLimits {
            max_metadata_bytes: 1,
            ..TypedLimits::default()
        })
        .unwrap();
        facts.push((h.import_expr_source(PKG, "1", &mut tiny)).err());
    }
);

observe!(
    repeated_scope_copy_and_foreign_global_claim_cannot_publish_resolved_body,
    facts,
    {
        let mut h = host();
        let mut b = budget();
        let text = "{keep!(1)}";
        let s = h.import_expr_source(PKG, text, &mut b).unwrap();
        let input = h.expr_input(&s, span(text, "1"), &mut b).unwrap();
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![input], &mut b)
            .unwrap();
        let id = e.id();
        let mut tiny = TypedBudget::new(TypedLimits {
            max_scope_entries: 2,
            ..TypedLimits::default()
        })
        .unwrap();
        facts.push((h.finish_expr(e, &[ExprQuoteItem::InputSlot(0)], &mut tiny)).err());
        facts.push((h.abandon(id)).err());
        let e = h
            .begin_expr_expansion(MAC, InvocationSite::Source(PKG), vec![], &mut b)
            .unwrap();
        let out = h
            .finish_expr(
                e,
                &[ExprQuoteItem::Generated(
                    GeneratedToken::ident("helper").with_def(MAC),
                )],
                &mut b,
            )
            .unwrap();
        facts.push(
            (h.resolve_expr_body(
                &s,
                0..text.len(),
                vec![(span(text, "keep!(1)"), out)],
                &mut b,
            ))
            .err(),
        );
    }
);
