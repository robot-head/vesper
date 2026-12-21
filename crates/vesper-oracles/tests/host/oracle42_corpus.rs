//! Raw observations from the arithmetic generator and compiler. Serialize
//! each postfix node separately so the consumer can validate stack depth,
//! input ranges and local scope without relying on Program::validate.
#[path = "../common/mod.rs"]
mod common;
#[path = "../../src/bin/arithmetic_oracle42/mod.rs"]
pub mod oracle;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use oracle::compiler::{self, Compiler, Front, Scratch};
use oracle::{Callee, Case, Input, Intent, Kind, Node, Op, Program, Scope, Suite, corpus::*};
use serde_json::Value;
use trace::Trace;

const BINARY: &str = "VESPER_ORACLES_TEST";
const SUITE: &str = "oracles";
const FULL: u64 = 100_000;
const CI: u64 = 128;
const KINDS: u64 = 4;
const BATCH: u64 = 4096;
const BOUNDARIES: u64 = 256;
const PREFIX: u64 = 16;
const LITERAL: u64 = 0;
const INPUT: u64 = 1;
const LOCAL: u64 = 2;
const CHECKED: u64 = 3;
const INTRINSIC: u64 = 4;
const OTHER: u64 = 5;
const FULL_TEST: &str =
    "full_generator_has_exactly_100000_distinct_fitting_argument_pairs_and_fingerprints";
const SHRINK_TEST: &str = "shrinking_is_bounded_deterministic_and_rebinds_real_smaller_source";

fn kind(k: Kind) -> u64 {
    match k {
        Kind::U8 => 0,
        Kind::U32 => 1,
        Kind::U64 => 2,
        Kind::I64 => 3,
    }
}

fn status<T, E>(trace: &mut Trace, result: Result<T, E>) {
    trace.words(&[u64::from(result.is_ok())]);
}

fn json(trace: &mut Trace, value: &impl serde::Serialize) {
    trace.bytes(&serde_json::to_vec(value).unwrap());
}

fn measure(t: &mut Trace, p: &Program) {
    t.words(&[kind(p.kind), p.inputs.len() as u64, p.locals.len() as u64]);
    for input in &p.inputs {
        t.words(&[kind(input.kind)]);
        t.bytes(&input.value.to_le_bytes());
    }
    for code in p.locals.iter().chain(std::iter::once(&p.result)) {
        t.words(&[code.len() as u64]);
        for n in code {
            match n {
                Node::Int(value) => {
                    t.words(&[LITERAL]);
                    t.bytes(&value.to_le_bytes());
                }
                Node::Variable(Scope::Input, index) => t.words(&[INPUT, u64::from(*index)]),
                Node::Variable(Scope::Local, index) => t.words(&[LOCAL, u64::from(*index)]),
                Node::Checked(_) => t.words(&[CHECKED]),
                Node::Call(Callee::Intrinsic(_), count) => t.words(&[INTRINSIC, u64::from(*count)]),
                _ => t.words(&[OTHER]),
            }
        }
    }
}

#[test]
fn full_generator_has_exactly_100000_distinct_fitting_argument_pairs_and_fingerprints() {
    // Keep individual traces below the host reader's limit. The final
    // comparison spans the entire corpus, including boundaries between batches.
    let mut pairs = Vec::with_capacity(FULL as usize);
    let mut fingerprints = Vec::with_capacity(FULL as usize);
    let mut summary = Trace::default();
    for start in (0..FULL).step_by(BATCH as usize) {
        let end = (start + BATCH).min(FULL);
        let mut t = Trace::default();
        t.words(&[start, end]);
        for id in start..end {
            let c = case_at(Suite::Full100000, 0, id).unwrap();
            t.words(&[c.id]);
            json(&mut t, &c.intent);
            measure(&mut t, &c.program);
            let mut pair = vec![kind(c.program.kind) as u8];
            for input in &c.program.inputs {
                pair.extend_from_slice(&input.value.to_le_bytes());
            }
            pairs.push(pair);
            fingerprints.push(semantic_fingerprint(&c).unwrap());
        }
        t.verdict("generator_batch");
        summary.words(&[start, end]);
    }
    let mut t = summary;
    pairs.sort_unstable();
    fingerprints.sort_unstable();
    for pair in pairs {
        t.bytes(&pair);
    }
    for fingerprint in fingerprints {
        t.bytes(&fingerprint);
    }
    status(&mut t, case_at(Suite::Full100000, 0, FULL));
    t.verdict(FULL_TEST);
}

#[test]
fn ci_rank_order_is_an_exact_seeded_full_subset_and_tables_follow_boundary_order() {
    let mut t = Trace::default();
    for seed in [0, 1, u64::MAX] {
        for id in 0..CI {
            let q = id / KINDS;
            let rank = if q < PREFIX {
                q
            } else {
                let j = q - PREFIX + 1;
                BOUNDARIES * j + j % PREFIX
            };
            let full_id = KINDS * rank + id % KINDS;
            let ci = case_at(Suite::Ci128, seed, id).unwrap();
            let full = case_at(Suite::Full100000, seed, full_id).unwrap();
            t.words(&[id, seed, full_id, kind(ci.program.kind)]);
            json(&mut t, &ci.program);
            json(&mut t, &full.program);
            let source = render_case(&ci).unwrap();
            t.words(&[source.len() as u64]);
            status(&mut t, validate_rendered(&ci, &source, &hir(&source)));
        }
    }
    for k in [Kind::U8, Kind::U32, Kind::U64, Kind::I64] {
        for rank in 0..BOUNDARIES {
            let c = case_at(Suite::Full100000, 17, KINDS * rank + kind(k)).unwrap();
            t.bytes(&c.program.inputs[0].value.to_le_bytes());
        }
    }
    status(&mut t, case_at(Suite::Ci128, 0, CI));
    t.verdict("ci_rank_order_is_an_exact_seeded_full_subset_and_tables_follow_boundary_order");
}

#[test]
fn frozen_tape_draw_order_has_a_fixed_nonmandatory_postfix_fixture() {
    let c = case_at(Suite::Full100000, 0, KINDS * 17).unwrap();
    let mut t = Trace::default();
    json(&mut t, &c.program.inputs);
    json(&mut t, &c.program.locals);
    json(&mut t, &c.program.result);
    t.verdict("frozen_tape_draw_order_has_a_fixed_nonmandatory_postfix_fixture");
}

#[test]
fn isolated_negative_matrix_matches_actual_parser_or_checker_single_codes() {
    let mut t = Trace::default();
    let cases = negative_cases(CI).unwrap();
    t.words(&[cases.len() as u64]);
    for c in &cases {
        t.words(&[c.id]);
        json(&mut t, &c.intent);
        let source = render_case(c).unwrap();
        match front(&source) {
            Front::Rejected { parse, codes } => {
                t.words(&[u64::from(parse), codes.len() as u64]);
                for code in codes {
                    t.bytes(code.as_bytes());
                }
            }
            Front::Module(_) => t.words(&[u64::MAX]),
        }
    }
    status(&mut t, negative_cases(u64::MAX - 13));
    t.verdict("isolated_negative_matrix_matches_actual_parser_or_checker_single_codes");
}

#[test]
fn semantic_hash_has_independent_canonical_bytes_and_excludes_case_identity() {
    let mut t = Trace::default();
    let mut c = case_at(Suite::Ci128, 0, 0).unwrap();
    t.bytes(&semantic_fingerprint(&c).unwrap());
    c.id = 999;
    c.intent = Intent::StaticNegative;
    t.bytes(&semantic_fingerprint(&c).unwrap());
    c.program.inputs[1].value = 1;
    t.bytes(&semantic_fingerprint(&c).unwrap());
    t.verdict("semantic_hash_has_independent_canonical_bytes_and_excludes_case_identity");
}

fn front(source: &str) -> Front {
    let scratch = Scratch::new("corpus-test").unwrap();
    compiler::front(
        &Compiler::new(common::vesper()),
        &scratch.0,
        "case.ves",
        source,
    )
    .unwrap()
}

fn hir(source: &str) -> Value {
    match front(source) {
        Front::Module(module) => module,
        Front::Rejected { parse, codes } => panic!("{source}: rejected (parse={parse}): {codes:?}"),
    }
}

fn function(module: &mut Value, i: usize) -> &mut Value {
    &mut module["items"][i]["Function"]
}

#[test]
fn source_binding_rejects_wrapper_arguments_types_extra_functions_and_operator_drift() {
    let mut t = Trace::default();
    let c = case_at(Suite::Ci128, 0, KINDS * 13).unwrap();
    let source = render_case(&c).unwrap();
    t.bytes(source.as_bytes());
    for modified in [
        source.replacen("(false, f(", "(true, f(", 1),
        source.replacen("(true, 0)", "(true, 1)", 1),
        source.replacen("x0: u8", "x0: u32", 1),
        source.replacen("wrapping_add(x0, 0)", "wrapping_sub(x0, 0)", 1),
        source.replacen("return v => v", "return v => 0", 1),
        format!("{source} fn extra() -> u8 {{ 0 }}"),
    ] {
        t.bytes(modified.as_bytes());
        match front(&modified) {
            Front::Module(module) => status(&mut t, validate_rendered(&c, &modified, &module)),
            Front::Rejected { .. } => t.words(&[0]),
        }
    }
    let mut parsed = hir(&source);
    status(&mut t, validate_rendered(&c, &source, &parsed));
    let handle = &mut function(&mut parsed, 1)["body"]["kind"]["Block"]["tail"]["kind"]["Handle"];
    handle["body"]["kind"]["Block"]["tail"]["kind"]["Tuple"][1]["kind"]["Call"]["args"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    status(&mut t, validate_rendered(&c, &source, &parsed));
    t.verdict("source_binding_rejects_wrapper_arguments_types_extra_functions_and_operator_drift");
}

#[test]
fn unused_strict_local_and_its_order_are_bound_and_cannot_disappear() {
    let mut t = Trace::default();
    let c = case_at(Suite::Ci128, 0, KINDS * 14 + 2).unwrap();
    let source = render_case(&c).unwrap();
    let mut parsed = hir(&source);
    status(&mut t, validate_rendered(&c, &source, &parsed));
    let statements = function(&mut parsed, 0)["body"]["kind"]["Block"]["statements"]
        .as_array_mut()
        .unwrap();
    t.words(&[u64::from(statements[0].get("Let").is_some())]);
    statements.clear();
    status(&mut t, validate_rendered(&c, &source, &parsed));
    let c = case_at(Suite::Ci128, 0, KINDS * 15).unwrap();
    let source = render_case(&c).unwrap();
    let mut parsed = hir(&source);
    status(&mut t, validate_rendered(&c, &source, &parsed));
    function(&mut parsed, 0)["body"]["kind"]["Block"]["statements"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    status(&mut t, validate_rendered(&c, &source, &parsed));
    t.verdict("unused_strict_local_and_its_order_are_bound_and_cannot_disappear");
}

fn minimal() -> Case {
    Case {
        id: 7,
        intent: Intent::Valid,
        program: Program {
            kind: Kind::U8,
            inputs: vec![Input {
                kind: Kind::U8,
                value: 42,
            }],
            locals: vec![],
            result: vec![Node::Variable(Scope::Input, 0)],
            allow_fail: true,
        },
    }
}

#[test]
fn malformed_postfix_or_caps_are_refused_before_source_or_hashing() {
    let mut t = Trace::default();
    let mut variants = vec![];
    for code in [
        vec![],
        vec![Node::Checked(Op::Add)],
        vec![Node::Int(0), Node::Int(1)],
        vec![Node::Int(0); 64],
        vec![Node::Call(Callee::Intrinsic(Op::Add), 4)],
    ] {
        let mut c = minimal();
        c.program.result = code;
        variants.push(c);
    }
    let mut c = minimal();
    c.program.inputs[0].value = 256;
    variants.push(c);
    let mut c = minimal();
    c.program.locals = vec![vec![Node::Int(0)]; 4];
    variants.push(c);
    let mut c = minimal();
    c.program.inputs = vec![
        Input {
            kind: Kind::U8,
            value: 0
        };
        4
    ];
    variants.push(c);
    let mut c = minimal();
    c.program.result = vec![Node::Int(0)];
    for _ in 0..8 {
        c.program
            .result
            .extend([Node::Int(1), Node::Checked(Op::Add)]);
    }
    variants.push(c);
    for c in variants {
        status(&mut t, render_case(&c));
        status(&mut t, semantic_fingerprint(&c));
        status(&mut t, shrink_candidates(&c));
    }
    t.verdict("malformed_postfix_or_caps_are_refused_before_source_or_hashing");
}

#[test]
fn shrinking_is_bounded_deterministic_and_rebinds_real_smaller_source() {
    let mut t = Trace::default();
    for id in [KINDS * 13, KINDS * 14, KINDS * 15, CI - 1] {
        let c = case_at(Suite::Ci128, 42, id).unwrap();
        let candidates = shrink_candidates(&c).unwrap();
        json(&mut t, &c.program);
        json(&mut t, &c.intent);
        t.words(&[c.id, candidates.len() as u64]);
        json(&mut t, &candidates);
        json(&mut t, &shrink_candidates(&c).unwrap());
        for candidate in candidates {
            t.words(&[candidate.id]);
            json(&mut t, &candidate.intent);
            json(&mut t, &candidate.program);
            measure(&mut t, &candidate.program);
            t.bytes(&semantic_fingerprint(&candidate).unwrap());
            let source = render_case(&candidate).unwrap();
            status(
                &mut t,
                validate_rendered(&candidate, &source, &hir(&source)),
            );
        }
    }
    t.verdict(SHRINK_TEST);
}

#[test]
fn source_binding_does_not_accept_a_modified_parsed_literal_as_the_intended_case() {
    let mut t = Trace::default();
    let c = case_at(Suite::Ci128, 0, 0).unwrap();
    let source = render_case(&c).unwrap();
    let mut parsed = hir(&source);
    status(&mut t, validate_rendered(&c, &source, &parsed));
    function(&mut parsed, 0)["body"]["kind"]["Block"]["tail"]["kind"] =
        serde_json::json!({"Literal":{"Int":43}});
    status(&mut t, validate_rendered(&c, &source, &parsed));
    t.verdict("source_binding_does_not_accept_a_modified_parsed_literal_as_the_intended_case");
}
