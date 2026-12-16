//! Scalar source contracts (`{ v: T | phi }` and `inout T ~> U`), proved by the
//! Vesper checker's solver (#7550). They replace the scalar solver cases of
//! `tests/source_contracts.rs`, which needed Bitwuzla and the Rust compiler:
//! `vesper check` accepts a program whose obligations all hold and reports
//! E1599 for one that has a counterexample, as the Rust checker did.
mod support;
use serde_json::Value;
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

/// The refinement diagnostic of a failed or malformed contract.
const REFINEMENT: &str = "E1599";

/// A scratch file holding `source`, removed on drop.
struct Source {
    dir: PathBuf,
    path: PathBuf,
}

impl Source {
    fn new(source: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "vesper-source-contracts-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("main.ves");
        fs::write(&path, source).unwrap();
        Self { dir, path }
    }

    /// `vesper check --json`: whether it accepted, and the diagnostic codes.
    fn codes(&self) -> (bool, Vec<String>) {
        let out = support::vesper()
            .arg("check")
            .arg(&self.path)
            .arg("--json")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let rows: Vec<Value> = if stdout.trim().is_empty() {
            vec![]
        } else {
            serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
                panic!(
                    "{e}\nstdout: {stdout}\nstderr: {}",
                    String::from_utf8_lossy(&out.stderr)
                )
            })
        };
        let codes = rows
            .iter()
            .map(|row| row["code"].as_str().unwrap_or_default().to_owned())
            .collect();
        (out.status.success(), codes)
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn accept(source: &str) {
    let (ok, codes) = Source::new(source).codes();
    assert!(ok && codes.is_empty(), "{source}\n{codes:?}");
}

fn reject(source: &str) {
    let (ok, codes) = Source::new(source).codes();
    assert!(
        !ok && codes.iter().any(|code| code == REFINEMENT),
        "{source}\n{codes:?}"
    );
}

/// A program the contract pass cannot settle: no counterexample is reported.
fn decline(source: &str) {
    let (ok, codes) = Source::new(source).codes();
    assert!(
        !ok && !codes.iter().any(|code| code == REFINEMENT),
        "{source}\n{codes:?}"
    );
}

const BUMP: &str = "type Small = { v: u8 | v < 10 };
    fn bump(inout x: Small ~> { v: u8 | v == x + 1 }) { x = x + 1; }
    fn consume(x: { n: u8 | n == 5 }) -> u8 { x }
    fn main() -> u8 { let mut x: u8 = 4; bump(inout x); consume(x) }";

#[test]
fn scalar_subtyping_and_checked_postconditions() {
    accept(BUMP);
    // The body does not establish the postcondition.
    reject(&BUMP.replace("x = x + 1", "x = 1"));
    // The call's argument does not satisfy the precondition.
    reject(&BUMP.replace("u8 = 4", "u8 = 10"));
    // The value after the call is no longer the one the next call needs.
    reject(&BUMP.replace("consume(x)", "x = 4; consume(x)"));
    reject("fn f(x: {v: u8 | v == 255}) -> {n: u8 | n == x + 1} { 0 }");
    accept("fn f(x: {v: u8 | v == 255}) -> {n: u8 | n == x +% 1} { 0 }");
    accept("fn f(x: u8) -> { n: u8 | n == x +% 1 } { wrapping_add(x, 1) }");
}

#[test]
fn predicates_over_words_and_conditionals() {
    accept(
        "type Aligned = { n: u64 | (n & 63) == 0 && n > 0 };
        fn get(x: Aligned) -> { y: u64 | y != 0 } { x }
        fn main() -> u64 { let size: Aligned = 128; get(size) }",
    );
    accept("fn f(x: i8) -> { v: i8 | v >= 0 } { if x < 0 { 0 } else { x } }");
    reject("fn f(x: i8) -> { v: i8 | v >= 0 } { x }");
    accept("fn flip(x: u8) -> { n: u8 | n == ~x } { ~x }");
    accept(
        "fn safe(x: i8) -> { n: i8 | x == -128 || n == -x } {
        if x == -128 { 0 } else { wrapping_sub(0i8, x) }
    }",
    );
    reject("fn neg(x: i8) -> { n: i8 | n == -x } { wrapping_sub(0i8, x) }");
    accept("fn total(x: u8) -> { n: u8 | x == 0 || n == x / x } { 1 }");
    reject("fn partial(x: u8) -> { n: u8 | n == x / x } { 1 }");
}

const STATE: &str = "struct Cell { n: u8, tag: u16 }
    struct State { cell: Cell, sibling: u8 }
    fn advance(inout x: u8 ~> { n: u8 | n == x +% 1 }) { x = wrapping_add(x, 1); }
    fn update(inout s: State ~> { t: State |
        t.cell.n == s.cell.n +% 1 && t.sibling == s.sibling && t.cell.tag == s.cell.tag }) {
        advance(inout s.cell.n);
    }
    fn main() -> { n: u8 | n == 9 } {
        let mut s = State { cell: Cell { n: 4, tag: 7 }, sibling: 4 };
        let saved = s.cell.n;
        update(inout s);
        wrapping_add(s.cell.n, saved)
    }";

#[test]
fn strong_updates_replace_only_the_borrowed_subtree() {
    accept(STATE);
    // A write to a sibling field breaks the postcondition.
    reject(&STATE.replace(
        "advance(inout s.cell.n);",
        "advance(inout s.cell.n); s.cell.tag = 0;",
    ));
    reject(&STATE.replace(
        "advance(inout s.cell.n);",
        "advance(inout s.cell.n); s.sibling = s.cell.n;",
    ));
    // Replacing the whole cell after the call changes the result.
    reject(&STATE.replace(
        "update(inout s);",
        "update(inout s); s.cell = Cell { n: 4, tag: 7 };",
    ));
}

const ARRAY: &str = "fn set(inout xs: [u8; 2] ~> { v: [u8; 2] | v[0] == xs[0] && v[1] == 7 }) {
        xs[1] = 7;
    }
    fn main() -> { n: u8 | n == 11 } {
        let mut xs: [u8; 2] = [4, 5];
        set(inout xs);
        wrapping_add(xs[0], xs[1])
    }";

#[test]
fn array_strong_updates_preserve_siblings_and_snapshots() {
    accept(ARRAY);
    reject(&ARRAY.replace("xs[1] = 7;", "xs[0] = 7;"));
    reject(&ARRAY.replace("== 7", "== 8"));
}

const COUNTING: &str = "fn count(c: { c: u64 | c <= 4 }) -> { r: u64 | r <= 4 } {
        let mut a: u64 = 0;
        for i in 0..c {
            a = a +% 1;
        }
        a
    }
    fn main() -> u64 { count(3) }";

#[test]
fn counting_loops_prove_from_an_inferred_invariant() {
    accept(COUNTING);
    accept(&COUNTING.replace("u64", "u8"));
    // Two locals that move together keep their own relation to the index.
    accept(
        "fn tally(n: { n: u64 | n <= 10 }) -> { r: u64 | r <= 10 } {
            let mut count: u64 = 0;
            let mut total: u64 = 0;
            for i in 0..n {
                count = count +% 1;
                total = total +% 1;
            }
            count
        }
        fn main() -> u64 { tally(7) }",
    );
    // Loops with a small trip count run exactly, so a claim they do not
    // support gets a real counterexample.
    reject(&COUNTING.replace("r <= 4", "r <= 3"));
    reject(&COUNTING.replace("c <= 4", "c <= 5"));
    reject(&COUNTING.replace("a +% 1", "a +% 2"));
    // Without a bound on the count the loop cannot be summarised.
    decline(&COUNTING.replace("{ c: u64 | c <= 4 }", "u64"));
}

#[test]
fn loops_with_other_steps_ranges_and_nesting() {
    accept(
        "fn g(c: { c: u64 | c <= 4 }) -> { r: u64 | r <= 400 } {
            let mut a: u64 = 0;
            for i in 0..c {
                a = a +% 100;
            }
            a
        }
        fn main() -> u64 { g(4) }",
    );
    accept(
        "fn f(c: { c: u64 | c <= 4 }) -> { r: u64 | r <= 4 } {
            let mut a: u64 = 0;
            for i in 2..c {
                a = a +% 2;
            }
            a
        }
        fn main() -> u64 { f(4) }",
    );
    let nested =
        "fn nested(n: { n: u64 | n <= 3 }, m: { m: u64 | m <= 3 }) -> { r: u64 | r <= 9 } {
            let mut a: u64 = 0;
            for i in 0..n {
                for j in 0..m {
                    a = a +% 1;
                }
            }
            a
        }
        fn main() -> u64 { nested(3, 3) }";
    accept(nested);
    reject(&nested.replace("r <= 9", "r <= 8"));
}

const INDEXED: &str = "fn need(v: { v: u64 | v < 4 }) -> { r: u64 | r < 4 } { v }
    fn walk(c: { c: u64 | c <= 4 }) -> u64 {
        let mut a: u64 = 0;
        for i in 0..c {
            a = need(i);
        }
        a
    }
    fn main() -> u64 { walk(2) }";

#[test]
fn loop_bodies_keep_their_own_obligations() {
    // The index stays below a bound of four, so the precondition holds.
    accept(INDEXED);
    reject(&INDEXED.replace("c <= 4", "c <= 5"));
    accept(
        "fn bump(x: { v: u64 | v <= 100 }) -> { r: u64 | r == x + 1 } { x +% 1 }
        fn climb(c: { c: u64 | c <= 4 }) -> { r: u64 | r <= 4 } {
            let mut a: u64 = 0;
            for i in 0..c {
                a = bump(a);
            }
            a
        }
        fn main() -> u64 { climb(4) }",
    );
}

const DESTINATION: &str = "fn bump(x: { v: u8 | v < 10 }) -> { r: u8 | r < 11 } { x +% 1 }
    fn fill(out slot: u8) { slot = 5; }
    fn main() -> u8 {
        let mut s: u8;
        fill(out s);
        bump(3) +% s
    }";

#[test]
fn local_destinations_beside_contract_calls() {
    accept(DESTINATION);
    // The destination holds whatever `fill` wrote, which the contract of
    // `bump` does not admit.
    reject(&DESTINATION.replace("bump(3)", "bump(s)"));
}
