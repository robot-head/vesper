//! #1179 Stage 2 slice 4f, part 1: `@vesper/check-diagnostics` reports
//! `check::check`'s diagnostics from source alone (collect, check-world,
//! core typing), or declines the input with the reason
//! (packages/vesper-check-diagnostics).
//!
//! - `small_sources_match_rust` pins a few errors by code and span.
//! - `diagnostics_match_rust` compares the code and span of every
//!   diagnostic, in order, with Rust's `check::check(...).diagnostics` over
//!   the clean corpus files, the fixture and example files that fail to
//!   check, and each clean corpus file with one erroneous function
//!   appended. It prints how many match, how many each reason declines,
//!   and asserts that none differ.

#[path = "common/check_harness.rs"]
mod check_harness;

use check_harness::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

fn package() -> &'static Package {
    static PACKAGE: OnceLock<Package> = OnceLock::new();
    PACKAGE.get_or_init(|| Package::load("packages/vesper-check-diagnostics"))
}

fn entry() -> &'static Entry {
    static ENTRY: OnceLock<Entry> = OnceLock::new();
    ENTRY.get_or_init(|| package().entry("checked_diagnostics", true))
}

/// The answer's first line when the chain computed the diagnostics.
const ANSWER_OK: &str = "ok";
/// The prefix of the answer's first line when it declined.
const ANSWER_DECLINED: &str = "declined ";

/// Sources past this size are left out, as the harness corpus does.
const MAX_SOURCE_BYTES: usize = 1 << 20;

/// What the Vesper chain answered for a source.
#[derive(Debug, PartialEq)]
enum Answer {
    Rows(Vec<String>),
    Declined(String),
}

fn vesper(source: &str) -> Answer {
    let text = entry().text(source.as_bytes());
    let mut lines = text.lines();
    let head = lines.next().unwrap_or_default();
    if let Some(reason) = head.strip_prefix(ANSWER_DECLINED) {
        return Answer::Declined(reason.to_string());
    }
    assert_eq!(head, ANSWER_OK, "{text}");
    Answer::Rows(lines.map(str::to_string).collect())
}

/// Rust's diagnostics of the parsed `source` as `code start end` rows, or
/// `None` when it does not parse cleanly.
fn rust(source: &str) -> Option<Vec<String>> {
    let parsed = vesper::parser::parse(source);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let checked = vesper::check::check(&parsed.module);
    Some(
        checked
            .diagnostics
            .iter()
            .map(|d| format!("{} {} {}", d.code, d.span.start, d.span.end))
            .collect(),
    )
}

/// The single-file corpus: every `.ves` file under the harness's corpus
/// roots outside a package, in path order, with its text.
fn single_files() -> Vec<(String, String)> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<_> = entries.flatten().map(|e| e.path()).collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                if !p.join("Loom.toml").exists() {
                    walk(&p, out);
                }
            } else if p.extension().is_some_and(|e| e == "ves") {
                out.push(p);
            }
        }
    }
    let mut paths = vec![];
    for d in ["tests/fixtures", "examples"] {
        walk(&repo().join(d), &mut paths);
    }
    let stride = std::env::var("CHECK_HARNESS_STRIDE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1usize)
        .max(1);
    paths
        .into_iter()
        .step_by(stride)
        .filter_map(|p| {
            let source = std::fs::read_to_string(&p).ok()?;
            let name = p.strip_prefix(repo()).unwrap_or(&p).display().to_string();
            (source.len() <= MAX_SOURCE_BYTES).then_some((name, source))
        })
        .collect()
}

/// Erroneous functions appended to clean corpus files, one per file in
/// turn: each makes `check::check` report at least one error.
const MUTANTS: &[&str] = &[
    "fn mutant_bool() -> u64 { true }",
    "fn mutant_name() -> u64 { mutant_missing }",
    "fn mutant_arity(x: u64) -> u64 { mutant_arity(x, x) }",
    "enum MutantE { A, B } fn mutant_match(e: MutantE) -> u64 { match e { MutantE::A => 1 } }",
    "struct MutantS { a: u64 } fn mutant_field(s: MutantS) -> u64 { s.b }",
    "struct MutantL { a: u64 } fn mutant_move(v: MutantL) -> u64 { let a = v; let b = v; 0 }",
    "fn mutant_dup() -> u64 { 1 } fn mutant_dup() -> u64 { 2 }",
    "fn mutant_widths() -> u64 { 1u32 + 2u64 }",
    "fn mutant_if(c: bool) -> u64 { if c { 1 } else { false } }",
    "fn mutant_call() -> u64 { mutant_absent(1) }",
];

#[derive(Default)]
struct Tally {
    matched: usize,
    rows: usize,
    declined: BTreeMap<String, usize>,
    differ: Vec<String>,
    unparsed: usize,
}

impl Tally {
    fn compare(&mut self, name: &str, source: &str) {
        let r = std::panic::catch_unwind(|| rust(source));
        let Ok(Some(r)) = r else {
            self.unparsed += 1;
            return;
        };
        let v = std::panic::catch_unwind(|| vesper(source));
        match v {
            Ok(Answer::Declined(reason)) => *self.declined.entry(reason).or_default() += 1,
            Ok(Answer::Rows(v)) if v == r => {
                self.matched += 1;
                self.rows += v.len();
            }
            Ok(Answer::Rows(v)) => self
                .differ
                .push(format!("{name}: rust {r:?}, vesper {v:?}")),
            Err(_) => self.differ.push(format!("{name}: the Vesper chain failed")),
        }
    }

    fn report(&self, label: &str) {
        let declined: usize = self.declined.values().sum();
        eprintln!(
            "{label}: {} match ({} diagnostics), {declined} declined, {} differ, {} left out \
             (no clean parse or Rust panics)",
            self.matched,
            self.rows,
            self.differ.len(),
            self.unparsed
        );
        let mut reasons: Vec<_> = self.declined.iter().collect();
        reasons.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        for (reason, n) in reasons {
            eprintln!("  declined {reason}: {n}");
        }
        for d in self.differ.iter().take(16) {
            eprintln!("  {d}");
        }
    }
}

#[test]
fn small_sources_match_rust() {
    let sources = [
        "fn f() -> u64 { true }",
        "enum E { A, B } fn h(e: E) -> u64 { match e { E::A => 1 } }",
        "fn d() -> u64 { 1 } fn d() -> u64 { 2 }",
        "fn k(c: bool) -> u64 { if c { 1 } else { false } }",
    ];
    for source in sources {
        let r = rust(source).expect("parses");
        assert!(!r.is_empty(), "{source}");
        assert_eq!(vesper(source), Answer::Rows(r), "{source}");
    }
    // A clean world needs the checks the chain does not run yet.
    assert_eq!(
        vesper("fn f(x: u64) -> u64 { x + 1 }"),
        Answer::Declined("post-checks".into())
    );
}

#[test]
fn diagnostics_match_rust() {
    let _quiet = quiet_panics();
    let files = single_files();
    let mut fixtures = Tally::default();
    let mut clean = vec![];
    for (name, source) in &files {
        let failing = std::panic::catch_unwind(|| rust(source))
            .ok()
            .flatten()
            .is_some_and(|r| !r.is_empty());
        if failing {
            fixtures.compare(name, source);
        } else {
            clean.push((name, source));
        }
    }
    fixtures.report("failing files");
    let mut corpus = Tally::default();
    for (name, source) in &clean {
        corpus.compare(name, source);
    }
    corpus.report("clean files");
    let mut mutants = Tally::default();
    for (i, (name, source)) in clean.iter().enumerate() {
        let mutant = MUTANTS[i % MUTANTS.len()];
        let source = format!("{source}\n{mutant}\n");
        mutants.compare(&format!("{name} + {mutant}"), &source);
    }
    mutants.report("clean files with an erroneous function");
    let differ = fixtures.differ.len() + corpus.differ.len() + mutants.differ.len();
    assert_eq!(differ, 0);
    assert!(fixtures.matched + mutants.matched > 0);
}
