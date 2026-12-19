//! Rust exit gap wave 1 lane 9 (#1506): slices, `Str`/`String` bytes,
//! `ChunkSeq`, narrow and wide integers, constant tables and compiler
//! packages in `@vesper/wasm-backend`, built by stage A (today's
//! `@vesper/stage2`, built by the committed seed) and run under Wasmtime.
//! Moved from the root package (#2904), where the Rust front end fed the
//! backend and the Rust evaluator was the oracle: each answer below is the
//! evaluator's, recorded at the move.
mod support;

use support::packages::write_probe;
use support::programs::{answer, build, build_dir, manifest};
use support::{Ctx, fresh, with_large_stack};

/// Builds each program with stage A and checks `main`'s answer, except
/// for the known Stage 2 gaps `(program, issue)`, which must still answer
/// differently (refused, or a wrong answer) until their issue is fixed.
fn check_answers(label: &str, programs: &[&str], answers: &[&str], gaps: &[(usize, u32)]) {
    assert_eq!(
        programs.len(),
        answers.len(),
        "{label}: one answer per program"
    );
    let mut failures = vec![];
    for (i, (src, want)) in programs.iter().zip(answers).enumerate() {
        let stem = format!("{label}-{i}");
        let got = match build(&stem, &manifest(&stem, &[], &[]), src) {
            Ok(component) => answer(&component, &Ctx::default()),
            Err(e) => format!("refused: {e}"),
        };
        match gaps.iter().find(|(gap, _)| *gap == i) {
            Some((_, issue)) if got == *want => failures.push(format!(
                "{label} #{i} now answers like the evaluator: remove it from the gaps (#{issue})"
            )),
            Some(_) => {}
            None if got != *want => {
                failures.push(format!("{label} #{i}: wasm {got}, evaluator {want}\n{src}"))
            }
            None => {}
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// Programs that each use an operation the Rust wasm backend refused
/// (`Op::Seq` or an integer conversion). Indexing that can fail needs a
/// `Fail` handler in `main`, so these use the total forms.
const SEED_PROGRAMS: &[&str] = &[
    // ChunkSeq push in a loop, a slice parameter, try_get.
    r#"fn sum(in s: Slice[u64]) -> u64 { let mut t: u64 = 0; for i in 0..s.len() { match s.try_get(i) { Option::Some(x) => { t = wrapping_add(t, x); }, Option::None => {} } } t }
fn main() -> u64 { let mut s = ChunkSeq::new[u64](); for i in 0..100 { s.push(wrapping_mul(i, i)); } wrapping_add(sum(s.as_slice()), s.len()) }"#,
    // String push_str growth, String passed as Str, try_byte_at.
    r#"fn count(in s: Str, b: u8) -> u64 { let mut n: u64 = 0; for i in 0..s.len() { match s.try_byte_at(i) { Option::Some(x) => { if x == b { n = wrapping_add(n, 1); } }, Option::None => {} } } n }
fn main() -> u64 { let mut s = String::new(); for i in 0..20 { s.push_str("ab"); s.push_str("a"); } let t = "banana"; wrapping_add(wrapping_mul(count(s, 97), 1000), count(t, 97)) }"#,
    // with_capacity growth, pop, last, truncate, clear.
    r#"fn main() -> u64 { let mut s = ChunkSeq::with_capacity[u64](2); for i in 0..10 { s.push(wrapping_add(i, 1)); }
  let mut t: u64 = 0;
  match s.pop() { Option::Some(x) => { t = wrapping_add(t, x); }, Option::None => {} }
  match s.last() { Option::Some(x) => { t = wrapping_add(t, wrapping_mul(x, 100)); }, Option::None => {} }
  s.truncate(3); t = wrapping_add(t, wrapping_mul(s.len(), 10000));
  s.clear(); match s.pop() { Option::Some(x) => { t = wrapping_add(t, 7); }, Option::None => { t = wrapping_add(t, 1000000); } }
  t }"#,
    // ChunkSeq[u8] (one-byte elements), try_set in and out of bounds, widen_u64.
    r#"fn main() -> u64 { let mut s = ChunkSeq::new[u8](); for i in 0..10 { s.push(3); }
  let ok = s.try_set(4, 9); let bad = s.try_set(40, 9);
  let mut t: u64 = 0; for i in 0..s.len() { match s.try_get(i) { Option::Some(x) => { t = wrapping_add(wrapping_mul(t, 10), widen_u64(x)); }, Option::None => {} } }
  if ok && !bad { t } else { 0 } }"#,
    // Sub-strings of a literal, Str parameters, as_bytes and byte-slice eq.
    r#"fn same(in a: Str, in b: Str) -> bool { a.as_bytes().eq(b.as_bytes()) }
fn kind(in s: Str) -> u64 { if same(s, "let") { 1 } else if same(s, "fn") { 2 } else { 3 } }
fn main() -> u64 { let src = "fn let x"; wrapping_add(wrapping_add(kind(src[0..2]), wrapping_mul(kind(src[3..6]), 10)), wrapping_mul(kind(src[7..8]), 100)) }"#,
    // push_char of 1- to 4-byte scalars and a surrogate, String ==.
    r#"fn main() -> u64 { let mut s = String::new(); let a = s.push_char(104); let b = s.push_char(233); let c = s.push_char(8364); let d = s.push_char(128512); let e = s.push_char(55296);
  let mut t = String::new(); t.push_str("h"); t.push_str("é€😀");
  let n = s.len(); if a && b && c && d && !e && s == t { n } else { 0 } }"#,
    // try_read_u64_le and try_read_u32_be on a ChunkSeq and a slice.
    r#"fn main() -> u64 { let mut s = ChunkSeq::new[u8](); for i in 0..12 { s.push(wrapping_u8(wrapping_add(i, 1))); }
  let a = match s.try_read_u64_le(1) { Option::Some(x) => x, Option::None => 0 };
  let b = match s.try_read_u64_le(5) { Option::Some(x) => x, Option::None => 77 };
  let c = match s.as_slice().try_read_u32_be(0) { Option::Some(x) => widen_u64(x), Option::None => 0 };
  wrapping_add(wrapping_add(a, b), c) }"#,
    // An inout ChunkSeq parameter that grows in the callee, wrapping_u8.
    r#"fn fill(inout s: ChunkSeq[u8], n: u64) { for i in 0..n { s.push(wrapping_u8(i)); } }
fn total(in s: Slice[u8]) -> u64 { let mut t: u64 = 0; for i in 0..s.len() { match s.try_get(i) { Option::Some(x) => { t = wrapping_add(t, widen_u64(x)); }, Option::None => {} } } t }
fn main() -> u64 { let mut s = ChunkSeq::new[u8](); fill(inout s, 30); fill(inout s, 40); wrapping_add(total(s.as_slice()), wrapping_mul(s.len(), 100000)) }"#,
    // A ChunkSeq field of a struct pushed through its place.
    r#"struct B { xs: ChunkSeq[u64], n: u64 }
fn main() -> u64 { let mut b = B { xs: ChunkSeq::new[u64](), n: 5 }; for i in 0..50 { b.xs.push(i); b.n = wrapping_add(b.n, 1); }
  let mut t: u64 = 0; for i in 0..b.xs.len() { match b.xs.try_get(i) { Option::Some(x) => { t = wrapping_add(t, x); }, Option::None => {} } } wrapping_add(t, wrapping_mul(b.n, 1000)) }"#,
    // replace of a ChunkSeq, swap of two locals.
    r#"fn main() -> u64 { let mut s = ChunkSeq::new[u64](); s.push(1); s.push(2); let old = replace(inout s, ChunkSeq::new[u64]()); s.push(10);
  let mut a: u64 = 3; let mut b: u64 = 4; swap(inout a, inout b);
  wrapping_add(wrapping_add(wrapping_mul(old.len(), 100), s.len()), wrapping_add(wrapping_mul(a, 1000), wrapping_mul(b, 10000))) }"#,
    // A ChunkSeq of structs.
    r#"struct P { x: u64, y: u64 }
fn main() -> u64 { let mut s = ChunkSeq::new[P](); for i in 0..20 { s.push(P { x: i, y: wrapping_mul(i, 2) }); }
  let mut t: u64 = 0; for i in 0..s.len() { match s.try_get(i) { Option::Some(p) => { t = wrapping_add(t, wrapping_add(p.x, p.y)); }, Option::None => {} } } t }"#,
    // A literal pushed to in a loop (copied, not written), clear, push_str.
    r#"fn main() -> u64 { let mut total: u64 = 0; for i in 0..3 { let mut t = "ab"; t.push_str("c"); total = wrapping_add(total, t.len()); }
  let a = "xy"; let mut b = String::new(); b.push_str(a); b.push_str("cd"); b.clear(); b.push_str("q");
  wrapping_add(wrapping_add(total, wrapping_mul(a.len(), 10)), wrapping_mul(b.len(), 100)) }"#,
    // Atomic operations, which the port intercepts (one thread).
    r#"struct Job { chunk: u64, total: Atomic[u64] }
fn add(in job: Job, i: u64) { job.total.fetch_add(i, MemoryOrder::Relaxed); }
fn main() -> u64 { let job = Job { chunk: 1000, total: Atomic::new(0) }; for i in 0..4 { add(job, i); } job.total.load(MemoryOrder::SeqCst) }"#,
    // A `Str` view sliced off a char boundary faults, as the evaluator does.
    r#"fn n(in s: Str) -> u64 { s.len() }
fn cut(in s: Str) -> u64 { n(s[1..2]) }
fn main() -> u64 { cut("aéb") }"#,
    // A `Str` view sliced on char boundaries.
    r#"fn n(in s: Str) -> u64 { s.len() }
fn cut(in s: Str) -> u64 { n(s[1..3]) }
fn main() -> u64 { cut("aéb") }"#,
    // An atomic update in tail position.
    r#"fn main() -> u64 { let a: Atomic[u64] = Atomic::new(5); a.fetch_add(1, MemoryOrder::Relaxed) }"#,
    // A temporary mutable view passed `inout`.
    r#"fn bump(inout v: Slice[u64]) { for i in 0..v.len() { let ok = v.try_set(i, wrapping_add(i, 7)); } }
fn main() -> u64 { let mut s = ChunkSeq::new[u64](); s.push(1); s.push(2); s.push(3); bump(inout s.as_slice_mut());
  let mut t: u64 = 0; for i in 0..s.len() { match s.try_get(i) { Option::Some(x) => { t = wrapping_add(wrapping_mul(t, 10), x); }, Option::None => {} } } t }"#,
    // Ranged fill on bytes and a subslice of words, including both invalid
    // interval shapes, an empty interval and the checked form's handler.
    r#"fn words(inout s: Slice[u64]) -> bool {
  let a = s.try_fill(1, 3, 42); let b = s.try_fill(2, 1, 99);
  let c = s.try_fill(1, 4, 99); let d = s.try_fill(3, 3, 99);
  a && !b && !c && d
}
fn main() -> u64 {
  let mut s = ChunkSeq::new[u64](); s.resize(5, 1);
  let mut b = ChunkSeq::new[u8](); b.resize(5, 2);
  let ok = words(inout s[1..4]);
  let fault = handle Fail[RuntimeError] in { b.fill(1, 4, 3); b.fill(4, 6, 9); 0 } with { return v => v, raise(e, k) => 1, };
  let mut d: u64 = fault;
  for i in 0..5 { match s.try_get(i) { Option::Some(x) => { d = wrapping_add(wrapping_mul(d, 31), x); }, Option::None => {} }
                  match b.try_get(i) { Option::Some(x) => { d = wrapping_add(wrapping_mul(d, 31), widen_u64(x)); }, Option::None => {} } }
  if ok { d } else { 0 }
}"#,
];
/// The evaluator's answers to [`SEED_PROGRAMS`].
const SEED_ANSWERS: &[&str] = &[
    "328450",
    "40003",
    "1030910",
    "3333933333",
    "312",
    "10",
    "650777868607293011",
    "7001215",
    "56225",
    "34201",
    "570",
    "129",
    "6",
    "trap",
    "2",
    "5",
    "789",
    "847805072790551",
];
/// Programs of [`SEED_PROGRAMS`] Stage 2 does not build or run like the
/// evaluator yet, with their issues: none now.
const SEED_GAPS: &[(usize, u32)] = &[];

#[test]
fn sequences_and_strings_run_like_the_evaluator() {
    with_large_stack(|| check_answers("seq", SEED_PROGRAMS, SEED_ANSWERS, SEED_GAPS));
}

#[test]
fn unused_wide_literal_does_not_block_wasm_build() {
    with_large_stack(|| {
        check_answers(
            "unused-wide-literal",
            &["fn unused() -> i64 { let wide = 18446744073709551616; 0 }
               fn main() -> u64 { 42 }"],
            &["42"],
            &[],
        );
    });
}

/// The evaluator's answer to `STR_LITERALS`.
const STR_LITERALS_ANSWER: &str = "4369";

#[test]
fn str_literals_return_packed_views() {
    with_large_stack(|| {
        let source = r#"
fn word(flag: bool) -> Str {
    if flag { "open" } else { "é" }
}
fn main() -> u64 {
    let ascii = word(true);
    let unicode = word(false);
    let byte = match unicode.try_byte_at(1) {
        Option::Some(b) => widen_u64(b),
        Option::None => 0,
    };
    wrapping_add(wrapping_mul(ascii.as_bytes().len(), 1000),
                 wrapping_add(wrapping_mul(unicode.len(), 100), byte))
}
"#;
        check_answers("str-literals", &[source], &[STR_LITERALS_ANSWER], &[]);
    });
}

/// What `views-reached` answers: `by_index` writes the one element in
/// place, so the sequence keeps its length.
const VIEW_REACHED_ANSWER: &str = "1";

#[test]
fn mutable_element_views_build_when_reached() {
    with_large_stack(|| {
        let prefix = r#"fn set(inout x: u64) { x = 3; }
fn by_index(inout s: ChunkSeq[u64]) eff [Fail[RuntimeError]] { set(inout s[0]); }
"#;
        let unused = format!("{prefix}fn main() -> u64 {{ 7 }}");
        check_answers("views-unused", &[&unused], &["7"], &[]);
        let source = format!(
            "{prefix}fn main() -> u64 {{ let mut s = ChunkSeq::new[u64](); s.push(1); handle Fail[RuntimeError] in {{ by_index(inout s); }} with {{ return v => v, raise(e, k) => (), }}; s.len() }}"
        );
        check_answers("views-reached", &[&source], &[VIEW_REACHED_ANSWER], &[]);
    });
}

#[test]
fn try_get_mut_runs_like_the_evaluator() {
    with_large_stack(|| {
        let source = r#"
struct Pair { a: u64, b: u64 }
fn set(inout x: u64) { x = 3; }
fn main() -> u64 {
    let mut s = ChunkSeq::new[u64]();
    s.push(1);
    s.push(10);
    match s.try_get_mut(0) {
        Option::Some(x) => set(inout x),
        Option::None => {},
    }
    let mut ps = ChunkSeq::new[Pair]();
    ps.push(Pair { a: 4, b: 5 });
    match ps.try_get_mut(0) {
        Option::Some(p) => { p.b = 9; },
        Option::None => {},
    }
    let old = match ps.try_get_mut(0) {
        Option::Some(p) => replace(inout p, Pair { a: 20, b: 30 }),
        Option::None => Pair { a: 0, b: 0 },
    };
    let oob = match ps.try_get_mut(5) {
        Option::Some(p) => p.a,
        Option::None => 7,
    };
    let s0 = match s.try_get(0) { Option::Some(v) => v, Option::None => 0 };
    let p0_sum = match ps.try_get(0) {
        Option::Some(v) => wrapping_add(wrapping_mul(v.a, 10), v.b),
        Option::None => 0,
    };
    wrapping_add(
        wrapping_add(wrapping_mul(s0, 10000), wrapping_mul(old.b, 1000)),
        wrapping_add(p0_sum, oob)
    )
}
"#;
        check_answers("try-get-mut", &[source], &["39237"], &[]);
    });
}

/// A field path through a sequence element (`xs[i].f = v`, `xs[i].f.push(t)`,
/// `g(inout xs[i].f)`) is a view of that element (#7224): each form writes in
/// place, the value operands that read the sequence run first, and an index
/// past the end raises `IndexOutOfBounds`. The answer is the sum of the four
/// calls: 123 + 125 + the handler's 4000 + 236.
#[test]
fn element_paths_run_like_the_evaluator() {
    with_large_stack(|| {
        let source = r#"
pub struct Stats {
    hits: u64,
}
pub struct W {
    ticks: u64,
    own: ChunkSeq[u64],
    stats: Stats,
}
pub struct P {
    ws: ChunkSeq[W],
    base: u64,
}
fn bump(inout s: Stats, by: u64) {
    s.hits = wrapping_add(s.hits, by);
}
fn drain(inout v: ChunkSeq[u64]) -> u64 {
    let mut t: u64 = 0;
    loop {
        match v.pop() {
            Option::Some(x) => t = wrapping_add(t, x),
            Option::None => break,
        }
    }
    t
}
fn work(inout p: P, i: u64) -> u64 eff [Fail[RuntimeError]] {
    p.ws[i].ticks = wrapping_add(p.ws[i].ticks, 5);
    p.ws[i].own.push(7);
    p.ws[i].own.push(wrapping_add(p.ws[i].ticks, 1));
    bump(inout p.ws[i].stats, 3);
    p.ws[i].stats.hits = wrapping_add(p.ws[i].stats.hits, p.base);
    let r = drain(inout p.ws[i].own);
    wrapping_add(wrapping_add(r, p.ws[i].ticks), p.ws[i].stats.hits)
}
fn main() -> u64 {
    let mut p = P { ws: ChunkSeq::new(), base: 100 };
    let mut k: u64 = 0;
    loop {
        if k >= 3 { break; }
        p.ws.push(W { ticks: k, own: ChunkSeq::new(), stats: Stats { hits: 0 } });
        k = wrapping_add(k, 1);
    }
    let a = handle Fail[RuntimeError] in { work(inout p, 1) } with { return x => x, raise(e, k) => 1000 };
    let b = handle Fail[RuntimeError] in { work(inout p, 2) } with { return x => x, raise(e, k) => 2000 };
    let c = handle Fail[RuntimeError] in { work(inout p, 9) } with { return x => x, raise(e, k) => 4000 };
    let d = handle Fail[RuntimeError] in { work(inout p, 1) } with { return x => x, raise(e, k) => 8000 };
    wrapping_add(wrapping_add(a, b), wrapping_add(c, d))
}
"#;
        check_answers("element-paths", &[source], &["4484"], &[]);
    });
}

/// A value operand that mentions the viewed sequence runs before the view
/// lends it, as in Rust's `element_paths`: `xs[0].ticks = add_first(inout xs)`
/// on an empty `xs` adds the element first. 41 + (5 + 2).
#[test]
fn element_path_operands_that_mention_the_sequence_run_first() {
    with_large_stack(|| {
        let source = r#"
pub struct W {
    ticks: u64,
}
fn add_first(inout v: ChunkSeq[W]) -> u64 {
    v.push(W { ticks: 0 });
    41
}
fn put_one(inout v: ChunkSeq[W], t: u64) -> u64 {
    v.push(W { ticks: t });
    t
}
fn hoist(inout xs: ChunkSeq[W]) -> u64 eff [Fail[RuntimeError]] {
    xs[0].ticks = add_first(inout xs);
    xs[0].ticks
}
fn hoist_call(inout xs: ChunkSeq[W]) -> u64 eff [Fail[RuntimeError]] {
    xs[1].ticks = wrapping_add(put_one(inout xs, 5), xs[0].ticks);
    xs[1].ticks
}
fn main() -> u64 {
    let mut xs: ChunkSeq[W] = ChunkSeq::new();
    let a = handle Fail[RuntimeError] in { hoist(inout xs) } with { return x => x, raise(e, k) => 1000 };
    let mut ys: ChunkSeq[W] = ChunkSeq::new();
    ys.push(W { ticks: 2 });
    let b = handle Fail[RuntimeError] in { hoist_call(inout ys) } with { return x => x, raise(e, k) => 2000 };
    wrapping_add(a, b)
}
"#;
        check_answers("element-path-operands", &[source], &["48"], &[]);
    });
}

/// Every index a call borrows through is evaluated before its other operands,
/// as in Rust's `element_paths`: `ys[j]` names element 0 though `bump` then
/// sets `j` to 1. The element writes are 9 and 10, so the answer is 10.
#[test]
fn element_path_indices_are_evaluated_before_the_operands() {
    with_large_stack(|| {
        let source = r#"
pub struct W {
    ticks: u64,
}
fn bump(inout j: u64) -> u64 {
    j = 1;
    9
}
fn set_both(inout a: W, inout b: W, v: u64) {
    a.ticks = v;
    b.ticks = wrapping_add(v, 1);
}
fn two(inout xs: ChunkSeq[W], inout ys: ChunkSeq[W], inout j: u64) -> u64 eff [Fail[RuntimeError]] {
    set_both(inout xs[0], inout ys[j], bump(inout j));
    wrapping_add(ys[0].ticks, wrapping_mul(ys[1].ticks, 100))
}
fn main() -> u64 {
    let mut xs: ChunkSeq[W] = ChunkSeq::new();
    xs.push(W { ticks: 0 });
    let mut ys: ChunkSeq[W] = ChunkSeq::new();
    ys.push(W { ticks: 0 });
    ys.push(W { ticks: 0 });
    let mut j: u64 = 0;
    handle Fail[RuntimeError] in { two(inout xs, inout ys, inout j) } with { return x => x, raise(e, k) => 5000 }
}
"#;
        check_answers("element-path-indices", &[source], &["10"], &[]);
    });
}

/// Narrow integers: wrapping, bit, rotate and checked arithmetic.
const NARROW_PROGRAMS: &[&str] = &[
    r#"fn main() -> u64 {
    let a: i8 = -100;
    let b: i8 = 30;
    let c: i8 = wrapping_add(a, b);
    let d: i8 = wrapping_mul(a, 2);
    let e: i8 = ~a;
    let f: i8 = -(-12);
    let g: i16 = -20000;
    let h: i16 = wrapping_sub(g, 15000);
    let i: u16 = 50000;
    let j: u16 = wrapping_add(i, 20000);
    let k: i32 = -1000000000;
    let l: i32 = wrapping_mul(k, 3);
    let m: i32 = rotate_left(k, 5);
    let n: i32 = rotate_right(k, 5);
    let mut acc: u64 = 0;
    acc = wrapping_add(acc, wrapping_u64(widen_i64(c)));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(d)));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(e)));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(f)));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(h)));
    acc = wrapping_add(wrapping_mul(acc, 31), widen_u64(j));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(l)));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(m)));
    acc = wrapping_add(wrapping_mul(acc, 31), wrapping_u64(widen_i64(n)));
    acc
}"#,
    r#"fn div_i32(x: i32, y: i32) -> i32 eff [Fail[ArithOverflow], Fail[RuntimeError]] { x / y }
fn rem_i32(x: i32, y: i32) -> i32 eff [Fail[ArithOverflow], Fail[RuntimeError]] { x % y }
fn neg_i8(x: i8) -> i8 eff [Fail[ArithOverflow]] { -x }
fn main() -> u64 {
    let q = handle Fail[ArithOverflow] in {
        handle Fail[RuntimeError] in { div_i32(-7, 2) } with { return v => v, raise(e, k) => 99, }
    } with { return v => v, raise(e, k) => 88, };
    let r = handle Fail[ArithOverflow] in {
        handle Fail[RuntimeError] in { rem_i32(-7, 2) } with { return v => v, raise(e, k) => 99, }
    } with { return v => v, raise(e, k) => 88, };
    let ov = handle Fail[ArithOverflow] in { neg_i8(-128) } with { return v => widen_i64(v), raise(e, k) => 777, };
    let x32: i32 = -5;
    let y32: i32 = 2;
    let u16a: u16 = 50000;
    let u16b: u16 = 100;
    let cmp: u64 = if x32 < y32 && u16a > u16b { 1 } else { 0 };
    wrapping_add(wrapping_mul(wrapping_u64(widen_i64(q)), 10000),
                 wrapping_add(wrapping_mul(wrapping_u64(widen_i64(r)), 100),
                              wrapping_add(wrapping_u64(ov), cmp)))
}"#,
];
/// The evaluator's answers to [`NARROW_PROGRAMS`].
const NARROW_ANSWERS: &[&str] = &["18446687213157802633", "18446744073709522294"];

#[test]
fn narrow_integers_run_like_the_evaluator() {
    with_large_stack(|| check_answers("narrow", NARROW_PROGRAMS, NARROW_ANSWERS, &[]));
}

/// `i128` arithmetic, shifts, rotations, comparisons and checked division.
const I128_PROGRAMS: &[&str] = &[
    r#"fn main() -> u64 {
    let a: i128 = -170141183460469231731687303715884105728;
    let b: i128 = 123456789012345678901234567890;
    let c: i128 = -98765432109876543210;
    let mut h: u64 = 0;
    let s1 = wrapping_add(b, c);
    let s2 = wrapping_sub(c, b);
    let p = wrapping_mul(b, c);
    let neg_a = wrapping_neg_i128(a);
    let neg_c = wrapping_neg_i128(c);
    let shl1 = wrapping_shl_i128(c, 65);
    let shr1 = wrapping_shr_i128(c, 5);
    let rotl = rotate_left(b, 64);
    let rotr = rotate_right(b, 19);
    let bit = (b & c) | (b ^ ~c);
    let mut cmp: u64 = 0;
    if a < c { cmp = wrapping_add(cmp, 1); }
    if c > a { cmp = wrapping_add(cmp, 2); }
    if c <= c { cmp = wrapping_add(cmp, 4); }
    if b >= c { cmp = wrapping_add(cmp, 8); }
    if !(c < a) { cmp = wrapping_add(cmp, 16); }
    h = wrapping_add(h, wrapping_u64(s1));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(s2));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(p));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(neg_a));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(neg_c));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(shl1));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(shr1));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(rotl));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(rotr));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(bit));
    wrapping_add(wrapping_mul(h, 31), cmp)
}"#,
    r#"fn div_i(x: i128, y: i128) -> i128 eff [Fail[ArithOverflow], Fail[RuntimeError]] { x / y }
fn rem_i(x: i128, y: i128) -> i128 eff [Fail[ArithOverflow], Fail[RuntimeError]] { x % y }
fn go() -> u64 eff [Fail[ArithOverflow], Fail[RuntimeError]] {
    let x: i128 = -100000000000000000000000007;
    let y: i128 = 1000000000000000003;
    let q1 = div_i(x, y);
    let r1 = rem_i(x, y);
    let q2 = div_i(x, -y);
    let r2 = rem_i(x, -y);
    let s = match checked_add_i128(q1, q2) { Option::Some(v) => v, Option::None => 0 };
    let d = match checked_sub_i128(r1, r2) { Option::Some(v) => v, Option::None => 0 };
    let m1: i64 = 1000000000000;
    let m2: i64 = -700000000000;
    let m = match checked_mul_i128(widen_i128(m1), widen_i128(m2)) { Option::Some(v) => v, Option::None => 0 };
    let c1 = (q1 + q2) - (r1 * r2);
    let mut h: u64 = wrapping_u64(s);
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(d));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(m));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(c1));
    h = wrapping_add(wrapping_mul(h, 31), wrapping_u64(x >> 67));
    h
}
fn main() -> u64 {
    let ok = handle Fail[ArithOverflow] in {
        handle Fail[RuntimeError] in { go() } with { return v => v, raise(e, k) => 555, }
    } with { return v => v, raise(e, k) => 444, };
    let ov_min = handle Fail[ArithOverflow] in {
        handle Fail[RuntimeError] in {
            let m: i128 = -170141183460469231731687303715884105728;
            let _q = div_i(m, -1);
            0
        } with { return v => v, raise(e, k) => 222, }
    } with { return v => v, raise(e, k) => 333, };
    wrapping_add(ok, ov_min)
}"#,
];
/// The evaluator's answers to [`I128_PROGRAMS`].
const I128_ANSWERS: &[&str] = &["12336353539322195767", "15991552546403869238"];

#[test]
fn i128_runs_like_the_evaluator() {
    with_large_stack(|| check_answers("i128", I128_PROGRAMS, I128_ANSWERS, &[]));
}

/// `u128` as the backend lowers it (a 16-byte block, #1508). The Rust wasm
/// backend refused every one (`IntegerWidth`).
const WIDE_PROGRAMS: &[&str] = &[
    // `<<` below, at and past 64 bits, including 0.
    r#"fn hi(x: u128) -> u64 eff [Fail[ArithOverflow]] { wrapping_u64(x / 18446744073709551616) }
fn mix(a: u64, x: u128) -> u64 eff [Fail[ArithOverflow]] { wrapping_add(wrapping_mul(a, 1000003), wrapping_add(wrapping_u64(x), wrapping_mul(hi(x), 7919))) }
fn sh(x: u128, k: u128) -> u128 eff [Fail[ArithOverflow]] { x << k }
fn go() -> u64 eff [Fail[ArithOverflow]] { let one = widen_u128(1); let x = widen_u128(12345678901234567); let mut a: u64 = 0;
  a = mix(a, sh(x, widen_u128(0))); a = mix(a, sh(x, widen_u128(1))); a = mix(a, sh(sh(one, widen_u128(63)), widen_u128(1)));
  a = mix(a, sh(x, widen_u128(63))); a = mix(a, sh(x, widen_u128(64))); a = mix(a, sh(x, widen_u128(100))); a }
fn main() -> u64 { handle Fail[ArithOverflow] in { go() } with { return v => v, raise(e, k) => 999, } }"#,
    // OR in both words, logical right shifts across their boundary, and
    // checked shift counts at and above the width.
    r#"fn mix(a: u64, v: u128) -> u64 eff [Fail[ArithOverflow]] {
  let hi = wrapping_u64(v / 18446744073709551616);
  wrapping_add(wrapping_mul(a, 31), wrapping_add(wrapping_mul(hi, 17), wrapping_u64(v)))
}
fn shr(v: u128, k: u128) -> u128 eff [Fail[ArithOverflow]] { v >> k }
fn handled(v: u128, k: u128) -> u128 {
  handle Fail[ArithOverflow] in { shr(v, k) } with { return v => v, raise(e, k) => 7, }
}
fn go() -> u64 eff [Fail[ArithOverflow]] {
  let a = widen_u128(9223372036854775809);
  let b = widen_u128(4611686018427388418);
  let u = ((a << 64) | b) | ((b << 64) | a);
  let mut d = mix(1, shr(u, 0)); d = mix(d, shr(u, 1)); d = mix(d, shr(u, 63));
  d = mix(d, shr(u, 64)); d = mix(d, shr(u, 65)); d = mix(d, shr(u, 127));
  d = mix(d, handled(u, 128)); d = mix(d, handled(u, 18446744073709551616));
  wrapping_add(d, widen_u64(wrapping_u8(shr(u, 8))))
}
fn main() -> u64 { handle Fail[ArithOverflow] in { go() } with { return v => v, raise(e, k) => 999, } }"#,
    // A literal pattern on a runtime `u128`, add with carry, mul, div, rem, compare.
    r#"fn class(x: u128) -> u64 { match x { 0 => 1, 1 => 7, 18446744073709551616 => 11, _ => 9 } }
fn f(a: u128, b: u128) -> u64 eff [Fail[ArithOverflow]] { let s = wrapping_add(a, b); let m = wrapping_mul(a, b);
  let q = m / 1000000007; let r = m % 1000000007;
  let c: u64 = if a < b { 1 } else if a > b { 2 } else { 3 };
  wrapping_add(wrapping_add(wrapping_u64(s), wrapping_u64(q)), wrapping_add(wrapping_mul(wrapping_u64(r), 3), c)) }
fn go() -> u64 eff [Fail[ArithOverflow]] { let big = widen_u128(18446744073709551615);
  wrapping_add(wrapping_add(class(widen_u128(1)), class(widen_u128(0))), wrapping_add(class(wrapping_add(big, widen_u128(1))),
  wrapping_add(class(widen_u128(5)), wrapping_mul(f(big, big), 13)))) }
fn main() -> u64 { handle Fail[ArithOverflow] in { go() } with { return v => v, raise(e, k) => 999, } }"#,
];
/// The evaluator's answers to [`WIDE_PROGRAMS`].
const WIDE_ANSWERS: &[&str] = &[
    "15068197682734752280",
    "11529475076970965514",
    "10523351450992179872",
];

#[test]
fn u128_runs_like_the_evaluator() {
    with_large_stack(|| check_answers("u128", WIDE_PROGRAMS, WIDE_ANSWERS, &[]));
}

/// Builds `source` over the compiler package `@vesper/<name>` and checks
/// `main`'s answer.
fn check_package(name: &str, source: &str, want: &str) {
    let stem = format!("{name}-main");
    let component = build(&stem, &manifest(&stem, &[], &[name]), source)
        .unwrap_or_else(|e| panic!("stage A on {stem}: {e}"));
    assert_eq!(
        answer(&component, &Ctx::default()),
        want,
        "{name}: wasm vs evaluator"
    );
}

/// A compiler package built to wasm (lane 9 acceptance): a program over
/// `@vesper/place-ir` (the place-IR reader and writer, and
/// `@vesper/check-data` under it), handlers and bit operators included.
#[test]
fn place_ir_package_builds_and_runs() {
    // Even the empty program encodes the checker's interned names. In
    // addition to the former 75 words, each of RegionRef, RegionSlice
    // and SlotArena adds a length and two words of bytes, NodeId two words.
    // Five more since: the interned NonZeroU64 (#8190) and the quarantine
    // grade names (#8161).
    const EMPTY_PLACE_IR_WORDS: &str = "91";
    with_large_stack(|| {
        check_package(
            "place-ir",
            "use @vesper/place-ir::{ place_ir_round_trip };\n\
             fn main() -> u64 {\n\
             \x20   let s = \"\";\n\
             \x20   let words = place_ir_round_trip(in s.as_bytes());\n\
             \x20   words.len()\n\
             }\n",
            EMPTY_PLACE_IR_WORDS,
        )
    });
}

/// The compiler's dynamic-dispatch checker, run on real source: every
/// output word is hashed, so the answer covers its diagnostics and the
/// whole lowered AST.
#[test]
fn dyn_checker_package_builds_and_runs() {
    with_large_stack(|| {
        check_package(
            "check-dyn",
            r#"use @vesper/check-dyn::{ check_dyn };
fn main() -> u64 {
    let words = check_dyn(in "trait T { fn f(in self) -> i64; } fn g(in x: dyn T) -> i64 { x.f() }", 1000000, 1);
    let mut digest: u64 = 1;
    for i in 0..words.len() {
        match words.try_get(i) {
            Option::Some(v) => { digest = wrapping_add(wrapping_mul(digest, 31), v); },
            Option::None => {}
        }
    }
    digest
}"#,
            "11880861783313577379",
        )
    });
}

#[test]
fn const_tables_run_like_the_evaluator() {
    with_large_stack(|| {
        let source = r#"
const NONE32: u32 = 4294967295;
struct Row { tag: u8, active: bool, id: u32, val: u64 }
enum Kind { Empty, One(u64) }
const NO_ROW: Row = Row { tag: 7, active: true, id: NONE32, val: 42 };
const KIND_ONE: Kind = Kind::One(99);
const PAIR: (u64, u64) = (13, 29);
fn main() -> u64 {
    let r = NO_ROW;
    let kv = match KIND_ONE {
        Kind::Empty => 0,
        Kind::One(v) => v,
    };
    let (pa, pb) = PAIR;
    let act: u64 = if r.active { 1 } else { 0 };
    wrapping_add(
        wrapping_add(widen_u64(r.tag), wrapping_add(act, widen_u64(r.id))),
        wrapping_add(r.val, wrapping_add(kv, wrapping_add(pa, pb)))
    )
}
"#;
        check_answers("const-tables", &[source], &["4294967486"], &[]);
    });
}

#[test]
fn fip_and_ir_check_packages_build_and_run() {
    with_large_stack(|| {
        check_package(
            "check-fip",
            "use @vesper/check-fip::{ check_fip };\n\
             fn main() -> u64 {\n\
             \x20   let r = check_fip(in \"\");\n\
             \x20   r.len()\n\
             }\n",
            "1",
        );
        check_package(
            "ir-check",
            "use @vesper/ir-check::{ check_ir_words };\n\
             fn main() -> u64 {\n\
             \x20   let r = check_ir_words(in \"\");\n\
             \x20   r.len()\n\
             }\n",
            "1",
        );
    });
}

/// The dependency the override test builds against: `host::value` answers
/// [`DEP_ANSWER`] from the package's own source.
const OVERRIDE_DEP: &str = "@vesper-test/override-dep";
/// The package only the override's `Loom.toml` depends on.
const OVERRIDE_EXTRA: &str = "@vesper-test/override-extra";
/// What the dependency's own `host` module answers.
const DEP_ANSWER: u64 = 1;
/// What the root package's replacement `host` module answers.
const OVERRIDE_ANSWER: u64 = 42;

/// A root package's `stage2-override/<package>/<module>.ves` replaces that
/// dependency's top-level module in a Stage 2 build, a `Loom.toml` beside
/// it adds the dependencies it uses, and the package's other modules still
/// load from its own sources (the Rust-free vesper
/// swaps the hybrid driver's host module this way, #2922).
#[test]
fn root_package_overrides_a_dependency_module() {
    with_large_stack(|| {
        let dir = fresh("override");
        let dep = dir.join("dep");
        std::fs::create_dir_all(dep.join("src")).unwrap();
        std::fs::write(
            dep.join("Loom.toml"),
            format!(
                "[package]\nname = \"{OVERRIDE_DEP}\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"
            ),
        )
        .unwrap();
        std::fs::write(
            dep.join("src/lib.ves"),
            "use self::host::value;\nuse self::sibling::zero;\npub fn answer() -> u64 { wrapping_add(value(), zero()) }\n",
        )
        .unwrap();
        std::fs::write(
            dep.join("src/host.ves"),
            format!("pub fn value() -> u64 {{ {DEP_ANSWER} }}\n"),
        )
        .unwrap();
        std::fs::write(dep.join("src/sibling.ves"), "pub fn zero() -> u64 { 0 }\n").unwrap();
        let mut root = manifest("override-root", &[], &[]);
        root.push_str(&format!(
            "\n[dependencies]\n\"{OVERRIDE_DEP}\" = {{ version = \"^0.1\", path = \"../dep\" }}\n"
        ));
        let wrap = dir.join("wrap");
        write_probe(
            &wrap,
            &root,
            &format!("use {OVERRIDE_DEP}::answer;\npub fn main() -> u64 {{ answer() }}\n"),
        );
        let built = build_dir(&dir).unwrap_or_else(|e| panic!("stage A without override: {e}"));
        assert_eq!(answer(&built, &Ctx::default()), DEP_ANSWER.to_string());
        let over = wrap.join("stage2-override").join(OVERRIDE_DEP);
        std::fs::create_dir_all(&over).unwrap();
        std::fs::write(
            over.join("host.ves"),
            format!("use {OVERRIDE_EXTRA}::forty_two;\npub fn value() -> u64 {{ forty_two() }}\n"),
        )
        .unwrap();
        // The override's own dependency, which the package itself lacks.
        let extra = dir.join("extra");
        std::fs::create_dir_all(extra.join("src")).unwrap();
        std::fs::write(
            extra.join("Loom.toml"),
            format!(
                "[package]\nname = \"{OVERRIDE_EXTRA}\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"
            ),
        )
        .unwrap();
        std::fs::write(
            extra.join("src/lib.ves"),
            format!("pub fn forty_two() -> u64 {{ {OVERRIDE_ANSWER} }}\n"),
        )
        .unwrap();
        std::fs::write(
            over.join("Loom.toml"),
            format!(
                "[dependencies]\n\"{OVERRIDE_EXTRA}\" = {{ version = \"^0.1\", path = \"../../../../extra\" }}\n"
            ),
        )
        .unwrap();
        let built = build_dir(&dir).unwrap_or_else(|e| panic!("stage A with override: {e}"));
        assert_eq!(answer(&built, &Ctx::default()), OVERRIDE_ANSWER.to_string());
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// A call with an `inout` argument whose place is a field path (`rows(inout
/// out.views, ..)`) wrote the argument back after the call even when the
/// call left it as it was, and the write copies every record on the path
/// past the heap mark. The reset to the mark that follows then freed the
/// owner's `out` record, and the next instance's allocation overwrote it
/// (#4612: `instance_plans` trapped in `__alloc` after `graph_views`).
/// The buffer is reserved before the mark, so no push grows it.
#[test]
fn inout_field_push_survives_a_heap_reset() {
    with_large_stack(|| {
        check_package(
            "check-data",
            r#"use @vesper/check-data::util::{stage2_heap_mark, stage2_heap_reset};
struct Out { words: ChunkSeq[u64], views: ChunkSeq[u64] }
fn rows(inout dst: ChunkSeq[u64], n: u64) {
    for i in 0..n { dst.push(i); }
}
fn scratch(n: u64) -> u64 {
    let mut s: ChunkSeq[u64] = ChunkSeq::new[u64]();
    for i in 0..n { s.push(wrapping_add(i, 7)); }
    s.len()
}
fn main() -> u64 {
    let mut r#out = Out { words: ChunkSeq::new[u64](), views: ChunkSeq::new[u64]() };
    r#out.views.reserve(4096);
    let mut total: u64 = 0;
    for instance in 0..6 {
        let mark = stage2_heap_mark();
        total = wrapping_add(total, scratch(300));
        r#out.views.push(0);
        rows(inout r#out.views, 40);
        stage2_heap_reset(mark);
    }
    wrapping_add(total, r#out.views.len())
}"#,
            "2046",
        )
    });
}

/// The cell of an `inout` call argument lives on the cell stack, which no
/// heap reset frees. The callee resets the heap to a mark older than the
/// call, allocates over the region the cell used to occupy, and returns: the
/// caller's write-back must still read its own cell (#4633, the library
/// front end's `err` cell of #4647).
#[test]
fn inout_cell_survives_a_reset_to_an_older_mark() {
    with_large_stack(|| {
        check_package(
            "check-data",
            r#"use @vesper/check-data::util::{stage2_heap_mark, stage2_heap_reset};
fn reset_older(inout dst: ChunkSeq[u64], mark: u64) -> u64 {
    dst.push(5);
    stage2_heap_reset(mark);
    let mut s: ChunkSeq[u64] = ChunkSeq::new[u64]();
    for i in 0..200 { s.push(wrapping_add(i, 1)); }
    s.len()
}
fn main() -> u64 {
    let mut v: ChunkSeq[u64] = ChunkSeq::new[u64]();
    v.reserve(64);
    let mark = stage2_heap_mark();
    let n = reset_older(inout v, mark);
    wrapping_add(n, v.len())
}"#,
            "201",
        )
    });
}

#[test]
fn colorless_modal_and_effect_polymorphic_source_fold() {
    const CH7_2_SEED_PROGRAMS: &[&str] = &[
        r#"pub trait Source[r: eff = []] {
    type Item: mod linear;
    fn next(inout self) -> Option[Self::Item] eff [r];
}
pub fn fold_source[S, T, Acc, r1: eff, r2: eff](
    inout src: S,
    sink init: Acc,
    f: fn(sink Acc, sink T) -> Acc eff [r2],
) -> Acc eff [r1 | r2]
where
    S: Source[r1, Item = T],
{
    let mut acc = init;
    loop {
        match src.next() {
            Option::Some(item) => { acc = f(sink acc, sink item); },
            Option::None => break acc,
        }
    }
}
copy struct Counter { cur: u64, end: u64 }
impl Source for Counter {
    type Item = u64;
    fn next(inout self) -> Option[u64] {
        if self.cur < self.end {
            let v = self.cur;
            self.cur = wrapping_add(v, 1);
            Option::Some(v)
        } else {
            Option::None
        }
    }
}
fn add_u64(sink a: u64, sink b: u64) -> u64 { wrapping_add(a, b) }
fn main() -> u64 {
    let mut c = Counter { cur: 1, end: 7 };
    fold_source(inout c, 21, add_u64)
}"#,
        r#"pub trait Source[r: eff = []] {
    type Item: mod linear;
    fn next(inout self) -> Option[Self::Item] eff [r];
}
pub fn fold_source[S, T, Acc, r1: eff, r2: eff](
    inout src: S,
    sink init: Acc,
    f: fn(sink Acc, sink T) -> Acc eff [r2],
) -> Acc eff [r1 | r2]
where
    S: Source[r1, Item = T],
{
    let mut acc = init;
    loop {
        match src.next() {
            Option::Some(item) => { acc = f(sink acc, sink item); },
            Option::None => break acc,
        }
    }
}
linear struct Token { weight: u64 }
linear struct Ledger { total: u64 }
copy struct Mint { left: u64 }
impl Source for Mint {
    type Item = Token;
    fn next(inout self) -> Option[Token] {
        if self.left == 0 {
            Option::None
        } else {
            let w = wrapping_mul(self.left, 7);
            self.left = wrapping_sub(self.left, 1);
            Option::Some(Token { weight: w })
        }
    }
}
fn settle(sink l: Ledger, sink t: Token) -> Ledger {
    let Ledger { total } = l;
    let Token { weight } = t;
    Ledger { total: wrapping_add(total, weight) }
}
fn main() -> u64 {
    let mut m = Mint { left: 3 };
    let settled = fold_source(inout m, sink Ledger { total: 0 }, settle);
    let Ledger { total } = settled;
    total
}"#,
        r#"effect Pull { fn delta() -> u64; }
effect Metric { fn bonus() -> u64; }
pub trait Source[r: eff = []] {
    type Item: mod linear;
    fn next(inout self) -> Option[Self::Item] eff [r];
}
pub fn fold_source[S, T, Acc, r1: eff, r2: eff](
    inout src: S,
    sink init: Acc,
    f: fn(sink Acc, sink T) -> Acc eff [r2],
) -> Acc eff [r1 | r2]
where
    S: Source[r1, Item = T],
{
    let mut acc = init;
    loop {
        match src.next() {
            Option::Some(item) => { acc = f(sink acc, sink item); },
            Option::None => break acc,
        }
    }
}
copy struct PullSrc { left: u64 }
impl Source[[Pull]] for PullSrc {
    type Item = u64;
    fn next(inout self) -> Option[u64] eff [Pull] {
        if self.left == 0 {
            Option::None
        } else {
            self.left = wrapping_sub(self.left, 1);
            Option::Some(Pull::delta())
        }
    }
}
fn step_metric(sink a: u64, sink b: u64) -> u64 eff [Metric] {
    wrapping_add(wrapping_add(a, b), Metric::bonus())
}
fn main() -> u64 {
    let mut s = PullSrc { left: 3 };
    handle Metric in {
        handle Pull in {
            fold_source(inout s, 0, step_metric)
        } with {
            return v => v,
            delta(k) => k(12),
        }
    } with {
        return sum => sum,
        bonus(k) => k(2),
    }
}"#,
    ];
    const CH7_2_SEED_ANSWERS: &[&str] = &["42", "42", "42"];
    with_large_stack(|| {
        check_answers("ch7-2-pact", CH7_2_SEED_PROGRAMS, CH7_2_SEED_ANSWERS, &[]);
    });
}

#[test]
fn colorless_modal_and_effect_polymorphic_checker_and_formatter() {
    with_large_stack(|| {
        check_package(
            "fmt",
            r#"use @vesper/fmt::{ FmtFail, format };
const MAX_B: u64 = 65536;
const MAX_T: u64 = 4096;
const MAX_N: u64 = 65536;
const MAX_D: u64 = 24;
const MAX_W: u64 = 4194304;
fn same_fmt(in messy: Str, in canonical: Str) -> bool {
    handle Fail[FmtFail] in {
        let a = format(in messy, MAX_B, MAX_B, MAX_T, MAX_N, MAX_D, MAX_W);
        let b = format(in canonical, MAX_B, MAX_B, MAX_T, MAX_N, MAX_D, MAX_W);
        a.as_slice().eq(in b.as_slice())
    } with {
        return ok => ok,
        raise(_e, _) => false,
    }
}
fn main() -> u64 {
    let ok1 = same_fmt(
        in "pub trait Source[r:eff=[]]{type Item:mod linear;fn next(inout self)->Option[Self::Item] eff[r];}",
        in "pub trait Source[r: eff = []] {\n    type Item: mod linear;\n    fn next(inout self) -> Option[Self::Item] eff [r];\n}\n"
    );
    let ok2 = same_fmt(
        in "pub fn fold_source[S,T,Acc,r1:eff,r2:eff](inout src:S,sink init:Acc,f:fn(sink Acc,sink T)->Acc eff[r2])->Acc eff[r1|r2] where S:Source[r1,Item=T]{init}",
        in "pub fn fold_source[S, T, Acc, r1: eff, r2: eff](\n    inout src: S,\n    sink init: Acc,\n    f: fn(sink Acc, sink T) -> Acc eff [r2]\n) -> Acc eff [r1 | r2]\nwhere\n    S: Source[r1, Item = T]\n{\n    init\n}\n"
    );
    let mut mask: u64 = 0;
    if ok1 { mask = mask | 1; }
    if ok2 { mask = mask | 2; }
    mask
}"#,
            "3",
        );

        const EXPECTED_CHECKER_MASK: u64 = 255;
        let stem = "check-diagnostics-ch7-2";
        let component = build(
            stem,
            &manifest(stem, &[], &["check-data", "check-diagnostics"]),
            r#"use @vesper/check-data::util::{ stage2_heap_mark, stage2_heap_reset };
use @vesper/check-diagnostics::{ CheckedFields, DeferredFields, checked_fields, checked_fields_deferred };
const CODE_OFFSET: u64 = 16;
const CODE_LEN: u64 = 5;
const CODE_END: u64 = 21;
fn is_clean(in src: Str) -> bool {
    let mark = stage2_heap_mark();
    let ok = match checked_fields_deferred(in src) {
        DeferredFields::CleanModule(_) => true,
        DeferredFields::Complete(CheckedFields::Fields(count, _)) => count == 0,
        _ => false,
    };
    stage2_heap_reset(mark);
    ok
}
fn has_code(in src: Str, in code: Str) -> bool {
    let mark = stage2_heap_mark();
    let ok = match checked_fields(in src) {
        CheckedFields::Fields(count, bytes) => {
            let mut matched = count == 1 && bytes.len() >= CODE_END;
            if matched {
                let want = code.as_bytes();
                for i in 0..CODE_LEN {
                    if bytes.try_get(wrapping_add(CODE_OFFSET, i)) != want.try_get(i) {
                        matched = false;
                    }
                }
            }
            matched
        },
        _ => false,
    };
    stage2_heap_reset(mark);
    ok
}
fn main() -> u64 {
    let p_copy = is_clean(
        in "pub trait Source[r: eff = []] { type Item: mod linear; fn next(inout self) -> Option[Self::Item] eff [r]; } pub fn fold_source[S, T, Acc, r1: eff, r2: eff](inout src: S, sink init: Acc, f: fn(sink Acc, sink T) -> Acc eff [r2]) -> Acc eff [r1 | r2] where S: Source[r1, Item = T] { let mut acc = init; loop { match src.next() { Option::Some(item) => { acc = f(sink acc, sink item); }, Option::None => break acc, } } } copy struct Counter { cur: u64, end: u64 } impl Source for Counter { type Item = u64; fn next(inout self) -> Option[u64] { if self.cur < self.end { let v = self.cur; self.cur = wrapping_add(v, 1); Option::Some(v) } else { Option::None } } } fn add_u64(sink a: u64, sink b: u64) -> u64 { wrapping_add(a, b) } fn main() -> u64 { let mut c = Counter { cur: 1, end: 4 }; fold_source(inout c, 36, add_u64) }"
    );
    let p_linear = is_clean(
        in "pub trait Source[r: eff = []] { type Item: mod linear; fn next(inout self) -> Option[Self::Item] eff [r]; } pub fn fold_source[S, T, Acc, r1: eff, r2: eff](inout src: S, sink init: Acc, f: fn(sink Acc, sink T) -> Acc eff [r2]) -> Acc eff [r1 | r2] where S: Source[r1, Item = T] { let mut acc = init; loop { match src.next() { Option::Some(item) => { acc = f(sink acc, sink item); }, Option::None => break acc, } } } linear struct Token { val: u64 } linear struct Ledger { sum: u64 } copy struct OneToken { done: bool } impl Source for OneToken { type Item = Token; fn next(inout self) -> Option[Token] { if self.done { Option::None } else { self.done = true; Option::Some(Token { val: 42 }) } } } fn absorb(sink l: Ledger, sink t: Token) -> Ledger { let Ledger { sum } = l; let Token { val } = t; Ledger { sum: wrapping_add(sum, val) } } fn main() -> u64 { let mut s = OneToken { done: false }; let settled = fold_source(inout s, sink Ledger { sum: 0 }, absorb); let Ledger { sum } = settled; sum }"
    );
    let p_eff = is_clean(
        in "effect Tick { fn tick() -> u64; } effect Audit { fn note(x: u64); } pub trait Source[r: eff = []] { type Item: mod linear; fn next(inout self) -> Option[Self::Item] eff [r]; } pub fn fold_source[S, T, Acc, r1: eff, r2: eff](inout src: S, sink init: Acc, f: fn(sink Acc, sink T) -> Acc eff [r2]) -> Acc eff [r1 | r2] where S: Source[r1, Item = T] { let mut acc = init; loop { match src.next() { Option::Some(item) => { acc = f(sink acc, sink item); }, Option::None => break acc, } } } copy struct TickSrc { left: u64 } impl Source[[Tick]] for TickSrc { type Item = u64; fn next(inout self) -> Option[u64] eff [Tick] { if self.left == 0 { Option::None } else { self.left = wrapping_sub(self.left, 1); Option::Some(Tick::tick()) } } } fn audit_add(sink acc: u64, sink item: u64) -> u64 eff [Audit] { Audit::note(item); wrapping_add(acc, item) } fn run() -> u64 eff [Tick, Audit] { let mut s = TickSrc { left: 2 }; fold_source(inout s, 0, audit_add) }"
    );
    let n_601 = has_code(
        in "pub trait Source[r: eff = []] { type Item: mod linear; fn next(inout self) -> Option[Self::Item] eff [r]; } fn bad[S](inout src: S) where S: Source[Missing = u64] {}",
        in "E0601"
    );
    let n_606_bnd = has_code(
        in "pub trait CopySource[r: eff = []] { type Item: mod copy; fn next(inout self) -> Option[Self::Item] eff [r]; } linear struct Token { id: u64 } fn bad[S](inout src: S) where S: CopySource[Item = Token] {}",
        in "E0606"
    );
    let n_606_impl = has_code(
        in "pub trait CopySource[r: eff = []] { type Item: mod copy; fn next(inout self) -> Option[Self::Item] eff [r]; } linear struct Token { id: u64 } copy struct BadSrc {} impl CopySource for BadSrc { type Item = Token; fn next(inout self) -> Option[Token] { Option::None } }",
        in "E0606"
    );
    let n_608 = has_code(
        in "pub trait Source[r: eff = []] { type Item: mod linear; fn next(inout self) -> Option[Self::Item] eff [r]; } copy struct BoolSrc {} impl Source for BoolSrc { type Item = bool; fn next(inout self) -> Option[bool] { Option::None } } fn need_u64[S](inout src: S) -> Option[u64] where S: Source[Item = u64] { src.next() } fn main() -> u64 { let mut s = BoolSrc {}; let _ = need_u64(inout s); 0 }",
        in "E0608"
    );
    let n_402 = has_code(
        in "linear struct Guard { id: u64 } fn release(sink g: Guard) -> u64 { let Guard { id } = g; id } fn run_open[r1: eff, r2: eff](both: fn() eff [r1 | r2]) -> u64 eff [r1 | r2] { let g = Guard { id: 7 }; both(); release(sink g) }",
        in "E0402"
    );
    let mut mask: u64 = 0;
    if p_copy { mask = mask | 1; }
    if p_linear { mask = mask | 2; }
    if p_eff { mask = mask | 4; }
    if n_601 { mask = mask | 8; }
    if n_606_bnd { mask = mask | 16; }
    if n_606_impl { mask = mask | 32; }
    if n_608 { mask = mask | 64; }
    if n_402 { mask = mask | 128; }
    mask
}"#,
        )
        .unwrap_or_else(|e| panic!("stage A on {stem}: {e}"));
        let got = support::run(
            &component,
            &Ctx {
                fuel: Some(u64::MAX),
                ..Ctx::default()
            },
        )
        .unwrap_or_else(|e| panic!("run {stem}: {e}"));
        assert_eq!(got, EXPECTED_CHECKER_MASK);
    });
}

#[test]
fn chapter7_2_stream_source_and_manuscript_matrix() {
    const EXPECTED_MATRIX_ANSWER: u64 = 42;
    with_large_stack(|| {
        let stem = "ch7-2-stream-matrix";
        let component = build(
            stem,
            &manifest(stem, &["stream"], &[]),
            r#"use @vesper-std/stream::{
    LinearOnceSource, Source, counter, fold_source, linear_once_source, range_source, seq_source, stream_source, take
};

effect Net {
    fn recv_frame() -> u64;
}

effect Cancel {
    fn is_cancelled() -> bool;
}

effect Storage {
    fn append_wal(bytes: u64);
}

copy struct IoError {
    code: u64,
}

linear struct Token {
    weight: u64,
}

linear struct Ledger {
    sum: u64,
}

copy struct TileSample {
    value: u64,
}

struct TiledSource {
    seq: ChunkSeq[TileSample],
    idx: u64,
}

impl Source for TiledSource {
    type Item = u64;

    fn next(inout self) -> Option[u64] {
        if self.idx < self.seq.len() {
            let i = self.idx;
            self.idx = wrapping_add(i, 1);
            match self.seq.try_get(i) {
                Option::Some(row) => Option::Some(row.value),
                Option::None => Option::None,
            }
        } else {
            Option::None
        }
    }
}

linear struct TcpFrame {
    payload: u64,
}

struct WriteTxn {
    committed: u64,
}

copy struct TcpFrameSource {
    remaining: u64,
}

impl Source[[Net, Cancel]] for TcpFrameSource {
    type Item = TcpFrame;

    fn next(inout self) -> Option[TcpFrame] eff [Net, Cancel] {
        if Cancel::is_cancelled() || self.remaining == 0 {
            Option::None
        } else {
            self.remaining = wrapping_sub(self.remaining, 1);
            Option::Some(TcpFrame { payload: Net::recv_frame() })
        }
    }
}

fn add_u64(sink acc: u64, sink item: u64) -> u64 {
    wrapping_add(acc, item)
}

fn add_i64_to_u64(sink acc: u64, sink item: i64) -> u64 {
    wrapping_add(acc, wrapping_u64(item))
}

fn absorb_token(sink ledger: Ledger, sink tok: Token) -> Ledger {
    let Ledger { sum } = ledger;
    let Token { weight } = tok;
    Ledger { sum: wrapping_add(sum, weight) }
}

fn commit_frame(
    sink txn: WriteTxn,
    sink frame: TcpFrame
) -> WriteTxn eff [Storage, Fail[IoError]] {
    let WriteTxn { committed } = txn;
    let TcpFrame { payload } = frame;
    if payload == 0 {
        Fail::raise(IoError { code: 1 })
    } else {
        Storage::append_wal(payload);
        WriteTxn { committed: wrapping_add(committed, payload) }
    }
}

fn sum_any_u64_source[S](inout src: S) -> u64
where
    S: Source[Item = u64]
{
    fold_source(inout src, 0, add_u64)
}

fn main() -> u64 {
    let mut r = range_source(1, 4);
    let s1 = sum_any_u64_source(inout r);

    let mut once_tok = linear_once_source(sink Token { weight: 6 });
    let settled = fold_source(inout once_tok, sink Ledger { sum: 0 }, absorb_token);
    let LinearOnceSource { item: rem_tok } = once_tok;
    let _drained: bool = match rem_tok {
        Option::Some(Token { weight: _w }) => false,
        Option::None => true,
    };
    let Ledger { sum: s2 } = settled;

    let mut xs = ChunkSeq::new[u64]();
    xs.push(4);
    xs.push(5);
    let mut seq_src = seq_source(sink xs);
    let s3 = sum_any_u64_source(inout seq_src);

    let mut st_src = stream_source(sink take(counter(2), 2));
    let s4 = fold_source(inout st_src, 0, add_i64_to_u64);

    let mut tiles = ChunkSeq::new[TileSample]();
    tiles.push(TileSample { value: 3 });
    tiles.push(TileSample { value: 3 });
    let mut tile_src = TiledSource { seq: tiles, idx: 0 };
    let s5 = sum_any_u64_source(inout tile_src);

    let mut tcp = TcpFrameSource { remaining: 2 };
    let s6 = handle Storage in {
        handle Cancel in {
            handle Net in {
                handle Fail[IoError] in {
                    let txn = fold_source(inout tcp, sink WriteTxn { committed: 0 }, commit_frame);
                    let WriteTxn { committed } = txn;
                    committed
                } with {
                    return ok => ok,
                    raise(_err, _k) => 0,
                }
            } with {
                return v => v,
                recv_frame(k) => k(5),
            }
        } with {
            return v => v,
            is_cancelled(k) => k(false),
        }
    } with {
        return v => v,
        append_wal(_b, k) => k(()),
    };

    wrapping_add(
        wrapping_add(wrapping_add(s1, s2), wrapping_add(s3, s4)),
        wrapping_add(s5, s6)
    )
}"#,
        )
        .unwrap_or_else(|e| panic!("stage A on {stem}: {e}"));
        let got = support::run(
            &component,
            &Ctx {
                fuel: Some(u64::MAX),
                ..Ctx::default()
            },
        )
        .unwrap_or_else(|e| panic!("run {stem}: {e}"));
        assert_eq!(got, EXPECTED_MATRIX_ANSWER);
    });
}

#[test]
fn chapter7_3_model_brands_coherence_and_lean_extraction() {
    const EXPECTED_BRAND_AND_DYN_ANSWER: u64 = 42;
    const EXPECTED_DOWNSTREAM_MODEL_ANSWER: u64 = 42;
    const EXPECTED_DIAG_AND_LEAN_MASK: u64 = 2047;
    const EXPECTED_STATIC_TRAIT_ANSWER: u64 = 194;

    with_large_stack(|| {
        // 1. Cross-package model brand import, [T-ModelBrand] equivalence on user ADTs
        //    and @vesper-std/collections::{CacheBTree, FlatTable}, lexical `use model`,
        //    and existential `in`/`inout`/`sink dyn`, `Box[dyn Trait]`, and `dyn Fn`.
        let brand_dir = fresh("ch7-3-brands");
        write_probe(
            &brand_dir.join("brands"),
            "[package]\nname = \"@test/brands\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            r#"pub model ReverseOrd: Ord for u64 {
    fn cmp(in self, in other: u64) -> Ordering {
        other.cmp(in self)
    }
}
"#,
        );
        write_probe(
            &brand_dir.join("wrap"),
            concat!(
                "[package]\nname = \"@vesper-test/ch7-3-brands\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
                "[dependencies]\n",
                "\"@test/brands\" = { version = \"^0.1\", path = \"/out/brands\" }\n",
                "\"@vesper-std/collections\" = { version = \"^0.1\", path = \"/repo/packages/vesper-std/collections\" }\n",
            ),
            r#"use @test/brands::{ReverseOrd};
use @vesper-std/collections::btree::{CacheBTree, btree_new};
use @vesper-std/collections::flat_table::{FlatTable, flat_table_new};

pub struct MiniTree[K, V, M = Canonical[Ord, K]] {
    key: K,
    val: V,
}

fn read_mini_canonical(in t: MiniTree[u64, u64, Canonical[Ord, u64]]) -> u64 {
    t.val
}

fn read_mini_default(in t: MiniTree[u64, u64]) -> u64 {
    read_mini_canonical(in t)
}

fn read_mini_reverse(in t: MiniTree[u64, u64, ReverseOrd]) -> u64 {
    t.val
}

fn btree_len_canonical(in t: CacheBTree[u64, u64, Canonical[Ord, u64]]) -> u64 {
    t.len()
}

fn table_len_canonical(in t: FlatTable[u64, u64, Canonical[Hash, u64]]) -> u64 {
    t.len()
}

fn is_ordered[T: Ord](in a: T, in b: T) -> bool {
    a.cmp(in b) == Ordering::Less
}

pub trait Meter {
    fn read(in self) -> u64;
    fn bump(inout self, d: u64);
    fn take_val(sink self) -> u64;
}

copy struct Dial {
    n: u64,
}

impl Meter for Dial {
    fn read(in self) -> u64 { self.n }
    fn bump(inout self, d: u64) { self.n = wrapping_add(self.n, d); }
    fn take_val(sink self) -> u64 { self.n }
}

fn meter_peek[M: Meter](in m: M) -> u64 { m.read() }
fn meter_bump[M: Meter](inout m: M, d: u64) { m.bump(d); }
fn meter_sink[M: Meter](sink m: M) -> u64 { m.take_val() }
gen fn single_val(v: u64) -> u64 { yield v; }
fn consume_boxed_stream(sink b: Box[dyn Stream[u64]]) -> u64 {
    let mut sum: u64 = 0;
    for v in b {
        sum = wrapping_add(sum, v);
    }
    sum
}
fn run_cb(in f: dyn Fn(u64) -> u64, x: u64) -> u64 { f(x) }

fn main() -> u64 {
    let m_def: MiniTree[u64, u64] = MiniTree { key: 1, val: 10 };
    let m_rev: MiniTree[u64, u64, ReverseOrd] = MiniTree { key: 1, val: 11 };

    let mut bt = btree_new[u64, u64]();
    let _ = bt.insert(1, 100);
    let bt_n = btree_len_canonical(in bt);

    let mut ft = flat_table_new[u64, u64]();
    let _ = ft.insert(1, 200);
    let ft_n = table_len_canonical(in ft);

    let asc = is_ordered(in 1u64, in 2u64);
    let desc = {
        use model ReverseOrd;
        is_ordered(in 2u64, in 1u64)
    };
    let ord_score: u64 = if asc && desc { 2 } else { 0 };

    let mut dial = Dial { n: 4 };
    meter_bump(inout dial, 3);
    let d1 = meter_peek(in dial);
    let d2 = meter_sink(sink dial);
    let boxed: Box[dyn Stream[u64]] = Box::new(single_val(2));
    let d3 = consume_boxed_stream(sink boxed);
    let offset: u64 = 1;
    let d4 = run_cb(|v: u64| wrapping_add(v, offset), 0);

    let brands_sum = wrapping_add(
        wrapping_add(read_mini_default(in m_def), read_mini_reverse(in m_rev)),
        wrapping_add(wrapping_add(bt_n, ft_n), ord_score)
    );
    let dyn_sum = wrapping_add(wrapping_add(d1, d2), wrapping_add(d3, d4));
    wrapping_add(brands_sum, dyn_sum)
}"#,
        );
        let brand_wasm =
            build_dir(&brand_dir).unwrap_or_else(|e| panic!("stage A on ch7-3-brands failed: {e}"));
        let _ = std::fs::remove_dir_all(&brand_dir);
        let brand_got = support::run(
            &brand_wasm,
            &Ctx {
                fuel: Some(u64::MAX),
                ..Ctx::default()
            },
        )
        .unwrap_or_else(|e| panic!("run ch7-3-brands: {e}"));
        assert_eq!(brand_got, EXPECTED_BRAND_AND_DYN_ANSWER);

        // 2. Stage 2 brand mismatch rejection (`E0200`) and canonical overlap rejection (`E0605: PACT0102`).
        let mismatch_err = build(
            "ch7-3-brand-mismatch",
            &manifest("ch7-3-brand-mismatch", &["collections"], &[]),
            r#"use @vesper-std/collections::btree::{CacheBTree};
pub model ReverseOrd: Ord for u64 {
    fn cmp(in self, in other: u64) -> Ordering { other.cmp(in self) }
}
fn want_canonical(in t: CacheBTree[u64, u64]) -> u64 { t.len() }
fn bad(in rev: CacheBTree[u64, u64, ReverseOrd]) -> u64 { want_canonical(in rev) }
fn main() -> u64 { 0 }"#,
        )
        .expect_err("expected brand mismatch to be rejected by Stage A");
        assert!(
            mismatch_err.contains("E0200"),
            "expected E0200 on brand mismatch, got: {mismatch_err}"
        );

        let overlap_err = build(
            "ch7-3-overlap",
            &manifest("ch7-3-overlap", &[], &[]),
            r#"pub trait Tag { fn tag(in self) -> u64; }
copy struct Wrap[T] { v: T }
impl[T] Tag for Wrap[T] { fn tag(in self) -> u64 { 1 } }
impl Tag for Wrap[u64] { fn tag(in self) -> u64 { 2 } }
fn main() -> u64 { 0 }"#,
        )
        .expect_err("expected overlapping canonical impls to be rejected by Stage A");
        assert!(
            overlap_err.contains("E0605") && overlap_err.contains("PACT0102"),
            "expected E0605 / PACT0102 on overlapping canonical impls, got: {overlap_err}"
        );

        // 3. Multi-package Covered-First Orphan Rule in Stage 2 (`E0605: PACT0101` on canonical
        //    `impl`, accepted on named `model`).
        let orphan_dir = fresh("ch7-3-orphan");
        write_probe(
            &orphan_dir.join("pkg_trait"),
            "[package]\nname = \"@test/pkg-trait\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            "pub trait ForeignMetric {\n    fn score(in self) -> u64;\n}\n",
        );
        write_probe(
            &orphan_dir.join("pkg_type"),
            "[package]\nname = \"@test/pkg-type\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
            "pub copy struct ForeignPoint {\n    pub x: u64,\n}\n",
        );
        let orphan_manifest = concat!(
            "[package]\nname = \"@vesper-test/ch7-3-orphan\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[dependencies]\n",
            "\"@test/pkg-trait\" = { version = \"^0.1\", path = \"/out/pkg_trait\" }\n",
            "\"@test/pkg-type\" = { version = \"^0.1\", path = \"/out/pkg_type\" }\n",
        );
        write_probe(
            &orphan_dir.join("wrap"),
            orphan_manifest,
            r#"use @test/pkg-trait::{ForeignMetric};
use @test/pkg-type::{ForeignPoint};
impl ForeignMetric for ForeignPoint {
    fn score(in self) -> u64 { self.x }
}
fn main() -> u64 { 0 }"#,
        );
        let orphan_err = build_dir(&orphan_dir)
            .expect_err("expected orphan canonical impl to be rejected by Stage A");
        assert!(
            orphan_err.contains("E0605") && orphan_err.contains("PACT0101"),
            "expected E0605 / PACT0101 on orphan canonical impl, got: {orphan_err}"
        );

        write_probe(
            &orphan_dir.join("wrap"),
            orphan_manifest,
            r#"use @test/pkg-trait::{ForeignMetric};
use @test/pkg-type::{ForeignPoint};
pub model LocalPointMetric: ForeignMetric for ForeignPoint {
    fn score(in self) -> u64 { self.x }
}
fn eval_metric[T: ForeignMetric](in p: T) -> u64 { p.score() }
fn main() -> u64 {
    use model LocalPointMetric;
    eval_metric(in ForeignPoint { x: 42 })
}"#,
        );
        let model_wasm = build_dir(&orphan_dir)
            .unwrap_or_else(|e| panic!("expected downstream named model to succeed: {e}"));
        let _ = std::fs::remove_dir_all(&orphan_dir);
        let model_got = support::run(
            &model_wasm,
            &Ctx {
                fuel: Some(u64::MAX),
                ..Ctx::default()
            },
        )
        .unwrap_or_else(|e| panic!("run downstream named model: {e}"));
        assert_eq!(model_got, EXPECTED_DOWNSTREAM_MODEL_ANSWER);

        // 4. @vesper/check-diagnostics [T-ModelBrand] & ADT bounds + @vesper/lean-extract
        //    `trait` -> `class` and `impl`/`model` -> `instance` verification.
        let diag_lean_stem = "ch7-3-diag-and-lean";
        let diag_lean_wasm = build(
            diag_lean_stem,
            &manifest(
                diag_lean_stem,
                &[],
                &["check-data", "check-diagnostics", "check-lower-input", "lean-extract"],
            ),
            r#"use @vesper/check-data::util::{ stage2_heap_mark, stage2_heap_reset };
use @vesper/check-diagnostics::{ CheckedFields, DeferredFields, checked_fields, checked_fields_deferred };
use @vesper/check-lower-input::{ lean_lower_input_bytes_with_pact };
use @vesper/lean-extract::{ extract_text_bytes_from_lowering };

const CODE_OFFSET: u64 = 16;
const CODE_LEN: u64 = 5;
const CODE_END: u64 = 21;

fn is_clean(in src: Str) -> bool {
    let mark = stage2_heap_mark();
    let ok = match checked_fields_deferred(in src) {
        DeferredFields::CleanModule(_) => true,
        DeferredFields::Complete(CheckedFields::Fields(count, _)) => count == 0,
        _ => false,
    };
    stage2_heap_reset(mark);
    ok
}

fn has_code(in src: Str, in code: Str) -> bool {
    let mark = stage2_heap_mark();
    let ok = match checked_fields(in src) {
        CheckedFields::Fields(count, bytes) => {
            let mut matched = count >= 1 && bytes.len() >= CODE_END;
            if matched {
                let want = code.as_bytes();
                for i in 0..CODE_LEN {
                    if bytes.try_get(wrapping_add(CODE_OFFSET, i)) != want.try_get(i) {
                        matched = false;
                    }
                }
            }
            matched
        },
        _ => false,
    };
    stage2_heap_reset(mark);
    ok
}

fn bytes_contains(in hay: Slice[u8], in needle_str: Str) -> bool {
    let needle = needle_str.as_bytes();
    if needle.len() == 0 {
        return true;
    }
    if hay.len() < needle.len() {
        return false;
    }
    let limit = wrapping_add(wrapping_sub(hay.len(), needle.len()), 1);
    for start in 0..limit {
        let mut eq = true;
        for j in 0..needle.len() {
            if hay.try_get(wrapping_add(start, j)) != needle.try_get(j) {
                eq = false;
                break;
            }
        }
        if eq {
            return true;
        }
    }
    false
}

fn main() -> u64 {
    let ok_brand_eq = is_clean(
        in "pub struct Tree[K, V, M = Canonical[Ord, K]] { k: K, v: V } fn f(in t: Tree[u64, u64, Canonical[Ord, u64]]) -> u64 { t.v } fn g(in t: Tree[u64, u64]) -> u64 { f(in t) }"
    );
    let ok_brand_mismatch = has_code(
        in "pub struct Tree[K, V, M = Canonical[Ord, K]] { k: K, v: V } pub model Rev: Ord for u64 { fn cmp(in self, in other: u64) -> Ordering { other.cmp(in self) } } fn f(in t: Tree[u64, u64]) -> u64 { t.v } fn g(in t: Tree[u64, u64, Rev]) -> u64 { f(in t) }",
        in "E0200"
    );
    let ok_adt_bound = is_clean(
        in "pub trait Key { fn id(in self) -> u64; } copy struct K1 { x: u64 } impl Key for K1 { fn id(in self) -> u64 { self.x } } struct Holder[K: Key] { key: K } fn read(in h: Holder[K1]) -> u64 { h.key.id() }"
    );
    let bad_adt_bound = has_code(
        in "pub trait Key { fn id(in self) -> u64; } copy struct Bad { x: u64 } struct Holder[K: Key] { key: K } fn make(b: Bad) -> Holder[Bad] { Holder { key: b } }",
        in "E0608"
    );

    let lean_src = "copy struct Uuid { bits: u64 }\npub trait WireCodec {\n    type Wire: mod copy;\n    fn encode(in self) -> Self::Wire;\n    fn decode(w: Self::Wire) -> Self;\n    fn magic() -> u64;\n}\nimpl WireCodec for Uuid {\n    type Wire = u64;\n    fn encode(in self) -> u64 { self.bits }\n    fn decode(w: u64) -> Self { Uuid { bits: w +% Self::magic() } }\n    fn magic() -> u64 { 1 }\n}\npub model BigEndianUuidCodec: WireCodec for Uuid {\n    type Wire = u64;\n    fn encode(in self) -> u64 { self.bits }\n    fn decode(w: u64) -> Self { Uuid { bits: w +% Self::magic() } }\n    fn magic() -> u64 { 2 }\n}\nfn main() -> u64 {\n    let a = Uuid::decode(7);\n    let b = BigEndianUuidCodec::decode(4);\n    let c = WireCodec::decode[Uuid](9);\n    let d: Uuid = WireCodec::decode(5);\n    a.bits +% b.bits +% c.bits +% d.bits\n}\n";
    let static_calls_src = "copy struct Uuid { bits: u64 }\npub trait WireCodec {\n    type Wire: mod copy;\n    fn encode(in self) -> Self::Wire;\n    fn decode(w: Self::Wire) -> Self;\n    fn magic() -> u64;\n}\nimpl WireCodec for Uuid {\n    type Wire = u64;\n    fn encode(in self) -> u64 { self.bits }\n    fn decode(w: u64) -> Self { Uuid { bits: w +% Self::magic() } }\n    fn magic() -> u64 { 1 }\n}\npub model BigEndianUuidCodec: WireCodec for Uuid {\n    type Wire = u64;\n    fn encode(in self) -> u64 { self.bits }\n    fn decode(w: u64) -> Self { Uuid { bits: w +% Self::magic() } }\n    fn magic() -> u64 { 2 }\n}\nfn round_trip[T: WireCodec](in x: T) -> T {\n    let _ = T::magic();\n    T::decode(x.encode())\n}\nfn decode_via_trait[T: WireCodec](w: T::Wire) -> T {\n    WireCodec::decode[T](w)\n}\nfn main() -> u64 {\n    let a = Uuid::decode(7);\n    let b = { use model BigEndianUuidCodec; Uuid::decode(3) };\n    let c = BigEndianUuidCodec::decode(4);\n    let d = WireCodec::decode[Uuid](9);\n    let e: Uuid = WireCodec::decode(5);\n    let f = round_trip(in a);\n    let g = decode_via_trait[Uuid](6);\n    b.bits +% c.bits +% d.bits +% e.bits +% f.bits +% g.bits\n}\n";
    let ok_static_calls = is_clean(in lean_src) && is_clean(in static_calls_src);
    let bad_static_dot = has_code(
        in "pub trait WireCodec { fn decode(w: u64) -> Self; } copy struct Uuid { bits: u64 } impl WireCodec for Uuid { fn decode(w: u64) -> Self { Uuid { bits: w } } } fn f(in u: Uuid) -> Uuid { u.decode(1) }",
        in "E0608"
    );
    let bad_static_dyn = has_code(
        in "pub trait WireCodec { fn encode(in self) -> u64; fn decode(w: u64) -> Self; } fn f(in b: dyn WireCodec) -> u64 { 0 }",
        in "E0630"
    );
    let bad_static_self_mismatch = has_code(
        in "pub trait Zero { fn zero() -> Self; } copy struct S { x: u64 } impl Zero for S { fn zero(in self) -> S { self } }",
        in "E0602"
    );
    let bad_static_unconstrained_self = has_code(
        in "pub trait Tag { fn tag() -> u64; } copy struct S { x: u64 } impl Tag for S { fn tag() -> u64 { 1 } } fn f() -> u64 { Tag::tag() }",
        in "E0607"
    );

    let mut lean_class_ok = false;
    let mut lean_inst_ok = false;
    if let Option::Some(input_bytes) = lean_lower_input_bytes_with_pact(in lean_src) {
        let (ok, lean_bytes) = extract_text_bytes_from_lowering(in input_bytes.as_slice());
        if ok {
            let slice = lean_bytes.as_slice();
            lean_class_ok = bytes_contains(in slice, in "class «WireCodec» («Self» : Type) where")
                && bytes_contains(in slice, in "«Wire» : Type")
                && bytes_contains(in slice, in "«decode» : («Wire» → «Self»)")
                && bytes_contains(in slice, in "«magic» : _root_.«UInt64»");
            lean_inst_ok = bytes_contains(in slice, in "instance   : («WireCodec» «Uuid») :=")
                && bytes_contains(in slice, in "instance «BigEndianUuidCodec»  : («WireCodec» «Uuid») :=");
        }
    }

    let mut mask: u64 = 0;
    if ok_brand_eq { mask = mask | 1; }
    if ok_brand_mismatch { mask = mask | 2; }
    if ok_adt_bound { mask = mask | 4; }
    if bad_adt_bound { mask = mask | 8; }
    if lean_class_ok { mask = mask | 16; }
    if lean_inst_ok { mask = mask | 32; }
    if ok_static_calls { mask = mask | 64; }
    if bad_static_dot { mask = mask | 128; }
    if bad_static_dyn { mask = mask | 256; }
    if bad_static_self_mismatch { mask = mask | 512; }
    if bad_static_unconstrained_self { mask = mask | 1024; }
    mask
}"#,
        )
        .unwrap_or_else(|e| panic!("stage A on {diag_lean_stem}: {e}"));
        let diag_lean_got = support::run(
            &diag_lean_wasm,
            &Ctx {
                fuel: Some(u64::MAX),
                ..Ctx::default()
            },
        )
        .unwrap_or_else(|e| panic!("run {diag_lean_stem}: {e}"));
        assert_eq!(diag_lean_got, EXPECTED_DIAG_AND_LEAN_MASK);

        // 5. Stage 2 static trait functions (`Type::method`, `use model` + `Type::method`,
        //    `Model::method`, `Self::method`, generic `T::method`, `Trait::method[Type]`,
        //    return-type-inferred `Trait::method`, generic conformances, and E0620 / dot rejection).
        let static_wasm = build(
            "ch7-3-static-trait-fns",
            &manifest("ch7-3-static-trait-fns", &[], &[]),
            r#"pub trait WireCodec {
    type Wire: mod copy;
    fn encode(in self) -> Self::Wire;
    fn decode(w: Self::Wire) -> Self;
    fn magic() -> u64;
}

pub trait Zero {
    fn zero() -> Self;
    fn tag() -> u64;
}

copy struct Uuid {
    bits: u64,
}

impl WireCodec for Uuid {
    type Wire = u64;
    fn encode(in self) -> u64 { self.bits }
    fn decode(w: u64) -> Self { Uuid { bits: wrapping_add(w, Self::magic()) } }
    fn magic() -> u64 { 10 }
}

pub model BigEndianUuidCodec: WireCodec for Uuid {
    type Wire = u64;
    fn encode(in self) -> u64 { self.bits }
    fn decode(w: u64) -> Self { Uuid { bits: wrapping_add(w, Self::magic()) } }
    fn magic() -> u64 { 20 }
}

impl Zero for Uuid {
    fn zero() -> Self { Uuid { bits: 3 } }
    fn tag() -> u64 { 5 }
}

copy struct Wrap[T] {
    inner: T,
}

impl[T: Zero] Zero for Wrap[T] {
    fn zero() -> Self { Wrap { inner: T::zero() } }
    fn tag() -> u64 { wrapping_add(T::tag(), 1) }
}

fn round_trip[T: WireCodec](in x: T) -> T {
    T::decode(x.encode())
}

fn decode_via_trait[T: WireCodec](w: T::Wire) -> T {
    WireCodec::decode[T](w)
}

fn decode_u64_wire[T: WireCodec[Wire = u64]](w: u64) -> T {
    T::decode(w)
}

fn main() -> u64 {
    let u1 = Uuid::decode(1);
    let u2 = {
        use model BigEndianUuidCodec;
        Uuid::decode(2)
    };
    let u3 = BigEndianUuidCodec::decode(3);
    let m1 = BigEndianUuidCodec::magic();
    let u4 = round_trip(in Uuid { bits: 4 });
    let u5 = {
        use model BigEndianUuidCodec;
        round_trip(in Uuid { bits: 5 })
    };
    let u6 = WireCodec::decode[Uuid](6);
    let u7: Uuid = WireCodec::decode(7);
    let u8 = decode_via_trait[Uuid](8);
    let u9 = decode_u64_wire[Uuid](9);
    let w_zero = Zero::zero[Wrap[Uuid]]();
    let w_tag = Zero::tag[Wrap[Uuid]]();

    let s1 = wrapping_add(wrapping_add(u1.bits, u2.bits), wrapping_add(u3.bits, m1));
    let s2 = wrapping_add(wrapping_add(u4.bits, u5.bits), wrapping_add(u6.bits, u7.bits));
    let s3 = wrapping_add(wrapping_add(u8.bits, u9.bits), wrapping_add(w_zero.inner.bits, w_tag));
    wrapping_add(wrapping_add(s1, s2), s3)
}"#,
        )
        .unwrap_or_else(|e| panic!("stage A on ch7-3-static-trait-fns failed: {e}"));
        let static_got = support::run(
            &static_wasm,
            &Ctx {
                fuel: Some(u64::MAX),
                ..Ctx::default()
            },
        )
        .unwrap_or_else(|e| panic!("run ch7-3-static-trait-fns: {e}"));
        assert_eq!(static_got, EXPECTED_STATIC_TRAIT_ANSWER);

        let dyn_static_err = build(
            "ch7-3-static-dyn-reject",
            &manifest("ch7-3-static-dyn-reject", &[], &[]),
            r#"pub trait WireCodec {
    fn encode(in self) -> u64;
    fn decode(w: u64) -> Self;
}
fn bad(in x: Box[dyn WireCodec]) -> u64 { 0 }
fn main() -> u64 { 0 }"#,
        )
        .expect_err("expected Box[dyn WireCodec] with static method to be rejected by Stage A");
        assert!(
            dyn_static_err.contains("E0630"),
            "expected E0630 on Box[dyn WireCodec], got: {dyn_static_err}"
        );

        let dot_static_err = build(
            "ch7-3-static-dot-reject",
            &manifest("ch7-3-static-dot-reject", &[], &[]),
            r#"pub trait WireCodec {
    fn decode(w: u64) -> Self;
}
copy struct Uuid { bits: u64 }
impl WireCodec for Uuid {
    fn decode(w: u64) -> Self { Uuid { bits: w } }
}
fn main() -> u64 {
    let u = Uuid { bits: 1 };
    let v = u.decode(2);
    v.bits
}"#,
        )
        .expect_err("expected dot-call on static trait function to be rejected by Stage A");
        assert!(
            !dot_static_err.is_empty(),
            "expected non-empty error on dot-call of static trait function"
        );
    });
}
