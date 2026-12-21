//! The lexical fragment's reserved words and delimiter rules, on host
//! source tokens (src/syntax.rs, `check_delimiters` in src/host.rs).

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::*;
use vesper_forge::*;

fn resolve(src: &str) -> Result<ResolvedFragment, ForgeError> {
    let mut h = host();
    let toks = h.lex_source(APP, src)?;
    h.resolve(toks)
}

observe!(reserved_words_are_not_identifiers, facts, {
    for src in [
        "let with = 1; with",
        "let handle = 1; handle",
        "let let = 1; print",
        "print(with)",
        "handle with with print { 1 }",
    ] {
        facts.push(resolve(src).err());
    }
});

observe!(delimiters_must_match_and_nest, facts, {
    for src in ["print(1]", "{ print )", "print(1", "print)"] {
        facts.push(resolve(src).err());
    }
    let deep = format!("{}1{}", "(".repeat(200), ")".repeat(200));
    facts.push(resolve(&deep).err());
});

observe!(well_formed_fragments_resolve, facts, {
    let f = resolve("let x = print; { x(1, \"s\"); (hash_into)(x) }").unwrap();
    facts.count(f.binders.len());
    facts.push(f.resolution_at(3));
    // `print`, the aliased call `x(..)` and the parenthesized callee.
    let kinds: Vec<_> = f.operations.iter().map(|o| o.kind).collect();
    facts.push(kinds);
});
