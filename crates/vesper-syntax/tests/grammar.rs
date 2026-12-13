mod call_type_arguments;
mod effect_aliases;
mod expression_paths;
mod pattern_paths;
mod type_aliases;
mod type_projections;

#[test]
fn constants_retain_their_source_names_and_visibility() {
    let parsed = vesper_syntax::parser::parse(
        "fn before() {}\npub const ANSWER: u64 = 42;\n\
         enum Code: u64 { First = 1, Second }\nfn after() {}",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let names: Vec<_> = parsed
        .constants
        .iter()
        .map(|decl| (decl.name.as_str(), decl.item, decl.public))
        .collect();
    assert_eq!(
        names,
        [
            ("ANSWER", 1, true),
            ("Code::First", 2, false),
            ("Code::Second", 3, false),
        ],
    );
    assert_eq!(
        parsed.constants,
        vesper_syntax::parser::ConstantDecl::from_adapters(&parsed.module)
    );
}

#[test]
fn package_constant_reads_keep_their_names_until_resolution() {
    use vesper_syntax::ast::{ExprKind, Item};

    let parsed = vesper_syntax::parser::parse_for_package(
        "const VALUE: u64 = 42; fn read() -> u64 { VALUE }",
        false,
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let Item::Function(read) = &parsed.module.items[1] else {
        panic!("expected the read function");
    };
    let Some(ExprKind::Block {
        tail: Some(tail), ..
    }) = read.body.as_ref().map(|body| &body.kind)
    else {
        panic!("expected the read function's tail");
    };
    assert_eq!(tail.kind, ExprKind::Name("VALUE".into()));
}

#[test]
fn verify_std_set_and_map_parse_with_ghost_decls_and_axioms() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap().parent().unwrap();
    for rel in [
        "packages/vesper-std/verify/src/set.ves",
        "packages/vesper-std/verify/src/map.ves",
    ] {
        let source = std::fs::read_to_string(repo_root.join(rel))
            .unwrap_or_else(|err| panic!("failed to read {rel}: {err}"));
        let parsed = vesper_syntax::parser::parse(&source);
        assert!(
            parsed.diagnostics.is_empty(),
            "{rel} parse diagnostics: {:?}",
            parsed.diagnostics
        );
    }
}
