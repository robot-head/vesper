//! The verifier corpus: accepted programs are accepted, and every other
//! program is rejected with the expected rule. Every rule the verifier
//! can report on real input is covered at least once.

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::corpus::corpus;
use std::collections::BTreeSet;
use vesper_ebpf::{VerifierPolicy, findings, verify};

fn policy() -> VerifierPolicy {
    // the kernel's limit is 1M; a lower one keeps the complexity case fast
    VerifierPolicy {
        max_insns_processed: 200_000,
        ..VerifierPolicy::default()
    }
}

observe!(corpus_verdicts, facts, {
    let cases = corpus();
    facts.count(cases.len());
    for case in cases {
        let got = verify(&case.prog, &policy());
        facts.push(got.err().map(|e| e.rule));
        facts.push(case.rule);
    }
});

observe!(every_rule_is_covered, facts, {
    let covered: BTreeSet<&str> = corpus().iter().filter_map(|c| c.rule).collect();
    // The rule names live in the shared API and in the Vesper verifier.
    let src = concat!(
        include_str!("../../src/verifier.rs"),
        include_str!("../../vesper/src/verifier.ves")
    );
    let mut rules = BTreeSet::new();
    for (i, _) in src.match_indices('"') {
        let rest = &src[i + 1..];
        let Some(end) = rest.find('"') else { continue };
        let lit = &rest[..end];
        let shaped = lit.contains('.')
            && lit
                .chars()
                .all(|c| c.is_ascii_lowercase() || c == '.' || c == '_' || c.is_ascii_digit())
            && !lit.starts_with('.')
            && !lit.ends_with('.');
        if shaped {
            rules.insert(lit);
        }
    }
    facts.count(covered.len());
    for rule in covered {
        facts.bytes(rule.as_bytes());
    }
    facts.count(rules.len());
    for rule in rules {
        facts.bytes(rule.as_bytes());
    }
});

observe!(findings_use_the_contract_shape, facts, {
    for case in corpus() {
        if case.rule.is_none() || case.name == "reject/too_large" {
            continue;
        }
        let f = findings(&case.prog, &policy());
        facts.count(f.len());
        facts.push(f.first().map(|row| row.rule));
        facts.push(case.rule);
        facts.push(f.first().map(|row| &row.function));
        facts.push(Some(&case.prog.name));
    }
});

observe!(mitigator_stack_and_report, facts, {
    let p = vesper_ebpf::mitigator::build(&Default::default()).unwrap();
    let r = verify(&p, &VerifierPolicy::default()).unwrap();
    facts.count(r.worst_stack);
    facts.count(vesper_ebpf::BPF_MAX_STACK_BYTES);
    facts.count(r.call_graph.functions.len());
    facts.count(r.subprog_stack.len());
    for (offset, depth) in r.subprog_stack {
        facts.count(offset);
        facts.count(depth);
    }
});
