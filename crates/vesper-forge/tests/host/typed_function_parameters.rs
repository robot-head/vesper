pub mod verdict;
use std::{collections::BTreeSet, ops::Range};
use verdict::observe;
use vesper_forge::{typed_quote::*, *};
#[path = "../common/macro_facts.rs"]
mod macro_facts;
use macro_facts::{Facts, range};

const PACKAGE: PackageId = PackageId(1);
const MACRO: DefId = DefId {
    package: PACKAGE,
    item: 0,
};
const HELPER: DefId = DefId {
    package: PACKAGE,
    item: 1,
};

fn host() -> HygieneHost {
    let mut registry = DefinitionRegistry::new();
    registry
        .add_package(PackageInfo {
            id: PACKAGE,
            name: "app".into(),
            dependencies: BTreeSet::new(),
        })
        .unwrap();
    for (id, path, kind) in [
        (MACRO, "keep", DefKind::Macro),
        (HELPER, "helper", DefKind::Function),
    ] {
        registry
            .add_definition(DefInfo {
                id,
                path: path.into(),
                kind,
                visibility: Visibility::Public,
            })
            .unwrap();
    }
    let mut host = HygieneHost::new(SessionId(41), registry);
    host.declare_global(PACKAGE, "helper", HELPER).unwrap();
    host
}

struct Prepared {
    host: HygieneHost,
    syntax: FunctionSyntax,
    source: ExprSource,
    budget: TypedBudget,
    function: FunctionId,
    replacements: Vec<(Range<usize>, ExpandedExpr)>,
}
impl Prepared {
    fn new(text: &str) -> Self {
        let facts = Facts::load(text);
        let (index, target) = facts.function_named("target");
        let syntax = facts.function_syntax(text, index);
        let function = syntax.function;
        let mut host = host();
        let mut budget = TypedBudget::new(TypedLimits::default()).unwrap();
        let source = host.import_expr_source(PACKAGE, text, &mut budget).unwrap();
        let mut replacements = Vec::new();
        for id in &target.invocations {
            let invocation = &facts.invocations[*id];
            let definition = &facts.definitions[invocation.definition];
            let names = definition
                .parameter_names
                .iter()
                .map(|span| range(*span))
                .collect::<Vec<_>>();
            let quote = host
                .expr_quotation(
                    &source,
                    MACRO,
                    range(definition.quote_span),
                    &names,
                    &mut budget,
                )
                .unwrap();
            let mut inputs = Vec::new();
            for argument in &invocation.arguments {
                inputs.push(
                    host.expr_input(&source, range(*argument), &mut budget)
                        .unwrap(),
                );
            }
            let expansion = host
                .begin_expr_expansion(MACRO, InvocationSite::Source(PACKAGE), inputs, &mut budget)
                .unwrap();
            let output = host
                .finish_expr(expansion, quote.items(), &mut budget)
                .unwrap();
            replacements.push((range(invocation.span), output));
        }
        Self {
            host,
            syntax,
            source,
            budget,
            function,
            replacements,
        }
    }
    fn resolve(&mut self) -> Result<ResolvedBody, TypedError> {
        self.host.resolve_expr_function_body(
            &self.source,
            &self.syntax,
            std::mem::take(&mut self.replacements),
            &mut self.budget,
        )
    }
}

observe!(
    actual_header_tokens_are_suffix_bindings_and_plain_passes_are_preserved,
    facts,
    {
        let text = "// 🦀\r\nfn target(in first:i64,inout second:i64,sink self:i64)->i64{first}";
        let mut prepared = Prepared::new(text);
        let resolved = prepared.resolve().unwrap();
        resolved.validate_host(&prepared.host).unwrap();
        facts.push(resolved.function_id());
        facts.push(prepared.function);
        facts.push(resolved.original_source());
        facts.push(text);
        facts.count(resolved.parameters().len());
        let fragment = resolved.fragment();
        let ExprShape::Block { close, .. } = resolved.shape() else {
            panic!("whole body expected")
        };
        for (ordinal, parameter) in resolved.parameters().iter().enumerate() {
            facts.count(parameter.ordinal());
            facts.push(parameter.name_span());
            facts.push(&prepared.syntax.parameters[ordinal].name_span);
            facts.count(parameter.token());
            facts.count(fragment.tokens.len());
            facts.count(*close);
            let binder = fragment.binder(parameter.binder()).unwrap();
            facts.count(binder.token);
            facts.bytes(binder.name.as_bytes());
            facts.bytes(text[parameter.name_span().clone()].as_bytes());
            facts.push(binder.origin);
            let provenance = &resolved.provenance()[parameter.token()];
            facts.push(provenance);
            if let TokenProvenance::Source { span } = provenance {
                facts.push(span);
                facts.push(parameter.name_span());
            }
        }
        facts.push(fragment.references[0].resolution);
        facts.push(resolved.parameters()[0].binder());
        facts.push(
            Facts::load(text).functions[0]
                .params
                .iter()
                .map(|p| p.pass.as_str())
                .collect::<Vec<_>>(),
        );
    }
);

observe!(
    caller_parameter_and_generated_binding_cannot_capture_each_other,
    facts,
    {
        let text = "macro keep($x:expr)->expr{quote{{let value=0;$x;value}}} fn target(in value:i64)->i64{keep!(value)}";
        let mut prepared = Prepared::new(text);
        let resolved = prepared.resolve().unwrap();
        let fragment = resolved.fragment();
        let parameter = resolved.parameters()[0].binder();
        let generated = fragment
            .binders
            .iter()
            .find(|binder| matches!(binder.origin, Origin::Expansion(_)))
            .unwrap();
        facts.push(parameter);
        facts.push(generated.id);
        let caller = fragment
            .references
            .iter()
            .find(|reference| matches!(reference.origin, Origin::Source { .. }))
            .unwrap();
        facts.push(caller.resolution);
        facts.push(parameter);
        let template = fragment
            .references
            .iter()
            .find(|reference| matches!(reference.origin, Origin::Expansion(_)))
            .unwrap();
        facts.push(template.resolution);
        facts.push(generated.id);
    }
);

observe!(
    definition_site_global_claim_survives_same_named_parameter,
    facts,
    {
        let text = "macro keep()->expr{quote{helper()}} fn target(in helper:i64)->i64{keep!()} fn helper()->i64{42}";
        let mut prepared = Prepared::new(text);
        let resolved = prepared.resolve().unwrap();
        facts.count(resolved.parameters().len());
        facts.count(resolved.fragment().references.len());
        let reference = &resolved.fragment().references[0];
        facts.flag(reference.pre_resolved);
        facts.push(reference.resolution);
        facts.count(resolved.fragment().operations.len());
        for operation in &resolved.fragment().operations {
            facts.push(operation.kind);
        }
    }
);

observe!(
    initializer_sees_parameter_and_following_reference_sees_new_local,
    facts,
    {
        let text = "macro keep($x:expr)->expr{quote{$x}} fn target(in value:i64)->i64{let value=keep!(value);value}";
        let mut prepared = Prepared::new(text);
        let resolved = prepared.resolve().unwrap();
        let fragment = resolved.fragment();
        facts.count(fragment.binders.len());
        facts.count(fragment.references.len());
        facts.push(fragment.references[0].resolution);
        facts.push(resolved.parameters()[0].binder());
        facts.push(fragment.references[1].resolution);
        facts.push(fragment.binders[1].id);
    }
);

observe!(
    foreign_host_exact_source_and_function_identity_refuse_before_resolution,
    facts,
    {
        let text = "fn target(in value:i64)->i64{value}";
        let mut prepared = Prepared::new(text);
        let mut foreign = host(); // Same public numeric session, different real owner.
        let foreign_source = foreign
            .import_expr_source(
                PACKAGE,
                text,
                &mut TypedBudget::new(TypedLimits::default()).unwrap(),
            )
            .unwrap();
        facts.push(
            (prepared.host.resolve_expr_function_body(
                &foreign_source,
                &prepared.syntax,
                vec![],
                &mut prepared.budget,
            ))
            .err(),
        );
        let other = "fn target(in other:i64)->i64{other}";
        let changed = Facts::load(other).function_syntax(other, 0);
        facts.count(changed.source.len());
        facts.count(text.len());
        facts.push(
            (prepared.host.resolve_expr_function_body(
                &prepared.source,
                &changed,
                vec![],
                &mut prepared.budget,
            ))
            .err(),
        );
        let mut copied = prepared.syntax.clone();
        copied.source = other.to_owned();
        facts.push(
            (prepared.host.resolve_expr_function_body(
                &prepared.source,
                &copied,
                vec![],
                &mut prepared.budget,
            ))
            .err(),
        );
        // A forged parameter name no longer matches the source token.
        let mut forged = prepared.syntax.clone();
        forged.parameters[0].name = "forged".into();
        facts.push(
            (prepared.host.resolve_expr_function_body(
                &prepared.source,
                &forged,
                vec![],
                &mut prepared.budget,
            ))
            .err(),
        );
        facts.bytes(
            prepared.resolve().unwrap().fragment().binders[0]
                .name
                .as_bytes(),
        );
    }
);

observe!(
    legacy_and_zero_parameter_function_results_keep_distinct_association,
    facts,
    {
        let mut prepared = Prepared::new("fn target()->i64{42}");
        let body = prepared.syntax.body_span.clone();
        let legacy = prepared
            .host
            .resolve_expr_body(&prepared.source, body, vec![], &mut prepared.budget)
            .unwrap();
        facts.push(legacy.function_id());
        facts.count(legacy.parameters().len());
        let function = prepared.resolve().unwrap();
        facts.push(function.function_id());
        facts.push(prepared.function);
        facts.count(function.parameters().len());
        facts.count(legacy.fragment().tokens.len());
        facts.count(function.fragment().tokens.len());
        facts.push(legacy.shape());
        facts.push(function.shape());
    }
);

observe!(
    additional_parameter_scopes_are_refused_before_binder_minting,
    facts,
    {
        let text = "fn target(in a:i64,in b:i64,in c:i64,in d:i64,in e:i64,in f:i64,in g:i64,in h:i64)->i64{a}";
        let mut prepared = Prepared::new(text);
        let parameters = prepared.syntax.parameters.len();
        // Body is `{a}`: 3 tokens plus real appended parameter identifiers.
        let tokens = parameters + 3;
        let legacy_envelope = tokens * (TypedLimits::default().max_depth + 2) + tokens;
        prepared.budget = TypedBudget::new(TypedLimits {
            max_scope_entries: legacy_envelope,
            ..Default::default()
        })
        .unwrap();
        let before = prepared.host.fresh_scope().unwrap().index();
        facts.push((prepared.resolve()).err());
        facts.count(before);
        facts.count(prepared.host.fresh_scope().unwrap().index());
        for limits in [
            TypedLimits {
                max_work: 1,
                ..Default::default()
            },
            TypedLimits {
                max_metadata_bytes: 1,
                ..Default::default()
            },
            TypedLimits {
                max_slots: 1,
                ..Default::default()
            },
        ] {
            prepared.budget = TypedBudget::new(limits).unwrap();
            facts.push((prepared.resolve()).err());
        }
    }
);

observe!(
    direct_function_api_rejects_unsupported_headers_and_indirect_parameter_calls,
    facts,
    {
        for text in [
            "fn target[T](in value:T)->T{value}",
            "copy struct Pair{x:i64,y:i64} fn target(in value.{x}:Pair)->i64{42}",
            "fn target(in callback:fn(in i64)->i64)->i64{callback(42)}",
        ] {
            let mut prepared = Prepared::new(text);
            facts.push((prepared.resolve()).err());
        }
        let mut duplicate = Prepared::new("fn target(in value:i64,in value:i64)->i64{value}");
        facts.push((duplicate.resolve()).err());
    }
);
