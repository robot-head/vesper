# Actual place and loan-path normalization

This proof connects the Stage 2 [cut-transfer source](../src/cut_transfer.ves)
for normalizing loan paths to its actual emitted Lean decisions. The
path collector follows parent links from the selected expression toward
the root. It retains the links in leaf-to-root order and stops on a root
or when its source-array-length budget is exhausted. Applying that chain
walks back from the root toward the leaf and uses the supplied index
positions rather than deriving their validity.

A literal interval followed by an element or literal interval may be
composed only when both intervals are nonempty and the relative endpoint
fits within the original view. The exact composed endpoints preserve
the selected relative extent and lie in the original half-open interval
without word addition wrapping. A noncomposable step is appended instead
of replacing a previous projection. Missing index positions stay unknown.
The stored loan records the starting offset and path length of the
actually appended normalized path.

## Scope and premises

* The AST and positions supplied by the caller are finite arrays,
  including malformed or cyclic links that are handled by the source
  budget. The source-step traces witness completed finite loops with
  sufficient extraction fuel. The proof does not establish a trace for
  every arbitrary fuel or input; it does not assume malformed
  links resolve to a real root.
* For valid literal composition, the view and step are correctly
  classified, half-open, nonempty, word-sized endpoints with the relative
  endpoint no greater than the view extent. For literal decoding, the
  absent sentinel is the maximum word, reserved from a literal usable
  as an index. A named or unknown endpoint is not a proved constant.
* The Vesper caller supplies index/range recognition and resolved names
  and operands. This proof does not prove the whole `argument_place`
  walker, the write-summary analysis, complete borrow checking, or the
  equivalence of arbitrary projected memory accesses. An actual
  uncomposed projection does not certify disjointness.
* The stored path and loan table lengths fit the word representation.
  The exact append/offset theorem does not prove that a later caller
  uses the storage correctly.

## Exact source closure

Copy the following unchanged production declarations in order into a
standalone Vesper source module.

1. Define the production absent sentinel under the fixture's local name:
   `const ABSENT: u64 = 18446744073709551615;`.
2. `X_FOREIGN`, `X_LITERAL`, `X_NAME`, `X_FIELD`, `X_INDEX`,
   `X_BINARY` and `Ex` from
   [ast.ves](../../vesper-place-ir-lower/src/ast.ves).
3. `Lit` from [codes.ves](../../vesper-place-ir/src/codes.ves).
4. `LoanStepKind`, `LoanStep`, `PlaceLink`, `ArgumentLoan`
   from cut_transfer.ves.
5. `literal_index`, `loan_field`, `compose_projection`,
   `push_projection`, `loan_position`, `place_link`,
   `loan_chain`, `read_link`, `apply_chain`, `index_link`,
   `store_loan` from cut_transfer.ves.

These are the exact production declarations and row types, not a
replacement algorithm. The source blob identities are:

| Source | Blob SHA |
| --- | --- |
| cut_transfer.ves | 2420d713e721b5c72972be30aab76200289b7f2a |
| ast.ves | 8bb521bbaf2440318e7a616deef7563c80b5ee61 |
| codes.ves | 03af8da6cb8447d87e71614c7be5ad04132e18d9 |

Append the following executable observations. The fixture includes
literal/sentinel/negative and noninteger cases, named and unknown ranges,
valid and invalid composition including maximum-word boundaries, bounded
cycle, missing parent, reverse application, field preservation, missing
position fallback and existing loan-table prefix preservation.
The fixture's explicit range selection is not a transcription of
argument_place's AST recognition.

```vesper
const OBS_LITERAL_CASES: u64 = 12;
const OBS_COMPOSE_CASES: u64 = 10;
const OBS_CHAIN_CASES: u64 = 8;

fn row(kind: u8, a: u64, b: u64, c: u64) -> Ex {
    Ex { kind, s0: 0, s1: 0, a, b, c, n: 0, m: 0, x: 0 }
}
fn rows() -> ChunkSeq[Ex] {
    let mut r = ChunkSeq::new[Ex]();
    r.push(row(X_NAME, 42, 0, 0));
    r.push(row(X_FIELD, 0, 77, 0));
    r.push(row(X_INDEX, 1, 8, 0));
    r.push(row(X_INDEX, 2, 9, 0));
    r.push(row(X_FIELD, 3, 78, 0));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), 3, 0));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), 9, 0));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), 1, 0));
    r.push(row(X_BINARY, 0, 5, 6));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), 2, 0));
    r.push(row(X_INDEX, 10, 9, 0));
    r.push(row(X_FIELD, 99, 79, 0));
    r.push(row(X_FOREIGN, 0, 0, 0));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), 4, 1));
    r.push(row(X_LITERAL, widen_u64(Lit::Float), 5, 0));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), ABSENT, 0));
    r.push(row(X_LITERAL, widen_u64(Lit::Int), ABSENT -% 1, 0));
    r.push(row(X_BINARY, 0, 5, 5));
    r.push(row(X_BINARY, 0, 6, 5));
    r.push(row(X_BINARY, 0, 5, 13));
    r.push(row(X_FIELD, ABSENT, 80, 0));
    r
}

fn step(kind: u8, s: u64, e: u64) -> LoanStep {
    LoanStep { kind, start: s, end: e, start_name: ABSENT, end_name: ABSENT }
}

fn matches(p: LoanStep, kind: u8, s: u64, e: u64) -> bool {
    p.kind == kind && p.start == s && p.end == e && p.start_name == ABSENT && p.end_name == ABSENT
}

fn literal_observe(c: u64) -> bool {
    let r = rows();
    if c == 0 { return literal_index(in r.as_slice(), 5, ABSENT) == 3; }
    if c == 1 { return literal_index(in r.as_slice(), 13, ABSENT) == ABSENT; }
    if c == 2 { return literal_index(in r.as_slice(), 14, ABSENT) == ABSENT; }
    let id: u64 = if c == 3 { 9 } else if c == 4 || c == 5 { 8 } else if c == 6 { 15 }
        else if c == 7 { 16 } else if c == 8 { 17 } else if c == 9 { 18 }
        else if c == 10 { 19 } else { 99 };
    let p = index_link(in r, c != 5, if c == 10 { 7 } else { ABSENT }, ABSENT, id, ABSENT);
    if c == 3 { return matches(p, LoanStepKind::Element, 2, 3); }
    if c == 4 { return matches(p, LoanStepKind::Interval, 3, 9); }
    if c == 7 { return matches(p, LoanStepKind::Element, ABSENT -% 1, ABSENT); }
    if c == 10 { return p.kind == LoanStepKind::NamedInterval && p.start == 3 && p.end == ABSENT && p.start_name == 7 && p.end_name == ABSENT; }
    matches(p, LoanStepKind::UnknownIndex, 0, 0)
}

fn compose_observe(c: u64) -> bool {
    let v = if c == 3 { step(LoanStepKind::Interval, ABSENT -% 10, ABSENT) }
        else if c == 5 { step(LoanStepKind::Interval, 20, 10) }
        else if c == 8 { step(LoanStepKind::NamedInterval, 10, 20) }
        else { step(LoanStepKind::Interval, 10, 20) };
    let q = if c == 0 { step(LoanStepKind::Element, 2, 3) }
        else if c == 1 { step(LoanStepKind::Interval, 2, 7) }
        else if c == 2 { step(LoanStepKind::Interval, 0, 10) }
        else if c == 3 { step(LoanStepKind::Element, 9, 10) }
        else if c == 4 { step(LoanStepKind::Interval, 2, 11) }
        else if c == 6 { step(LoanStepKind::Element, 3, 3) }
        else if c == 7 { step(LoanStepKind::Field, 2, 3) }
        else if c == 9 { step(LoanStepKind::UnknownIndex, 0, 0) }
        else { step(LoanStepKind::Element, 2, 3) };
    let actual = compose_projection(v, q);
    let mut path = ChunkSeq::new[LoanStep]();
    path.push(v);
    push_projection(inout path, q);
    if c >= 4 {
        if actual.is_some() || path.len() != 2 { return false; }
        let Some(x) = path.try_get(0) else { return false; };
        let Some(y) = path.try_get(1) else { return false; };
        return matches(x, v.kind, v.start, v.end) && matches(y, q.kind, q.start, q.end);
    }
    let lo: u64 = if c == 2 { 10 } else if c == 3 { ABSENT -% 1 } else { 12 };
    let hi: u64 = if c == 0 { 13 } else if c == 1 { 17 } else if c == 2 { 20 } else { ABSENT };
    let Some(x) = actual else { return false; };
    let Some(y) = path.try_get(0) else { return false; };
    path.len() == 1 && matches(x, q.kind, lo, hi) && matches(y, q.kind, lo, hi)
}

fn chain_observe(c: u64) -> bool {
    let r = rows();
    let mut links = ChunkSeq::new[PlaceLink]();
    let id: u64 = if c == 0 || c == 4 || c == 5 { 4 }
        else if c == 1 { 10 } else if c == 2 { 11 } else if c == 3 { 12 }
        else if c == 6 { 20 } else { 99 };
    let root = loan_chain(in r, id, ABSENT, inout links);
    if c == 1 { return root == wrapping_u32(ABSENT) && links.len() == r.len(); }
    if c == 2 { return root == wrapping_u32(ABSENT) && links.len() == 1; }
    if c == 3 || c == 6 || c == 7 { return root == wrapping_u32(ABSENT) && links.is_empty(); }
    if root != 42 || links.len() != 4 { return false; }
    let Some(first) = links.try_get(0) else { return false; };
    let Some(last) = links.try_get(3) else { return false; };
    if !first.field || first.operand != 78 || last.operand != 77 || !last.field { return false; }
    // Supply positions in link order. Only this fixture knows which
    // index operand is syntactically a range; argument_place's real
    // name/write checks are not reimplemented here.
    let mut positions = ChunkSeq::new[LoanStep]();
    if c != 4 {
        for link in links {
            let p = if link.field {
                step(LoanStepKind::UnknownIndex, 0, 0)
            } else {
                index_link(in r, link.operand == 8, ABSENT, ABSENT, link.operand, ABSENT)
            };
            positions.push(p);
        }
    }
    let mut path = ChunkSeq::new[LoanStep]();
    apply_chain(in links, in positions, ABSENT, inout path);
    if c == 4 {
        if path.len() != 4 { return false; }
        let Some(x) = path.try_get(1) else { return false; };
        let Some(y) = path.try_get(2) else { return false; };
        return matches(x, LoanStepKind::UnknownIndex, 0, 0) && matches(y, LoanStepKind::UnknownIndex, 0, 0);
    }
    if path.len() != 3 { return false; }
    let Some(a) = path.try_get(0) else { return false; };
    let Some(b) = path.try_get(1) else { return false; };
    let Some(d) = path.try_get(2) else { return false; };
    if !matches(a, LoanStepKind::Field, 77, 0) || !matches(b, LoanStepKind::Element, 5, 6) || !matches(d, LoanStepKind::Field, 78, 0) { return false; }
    if c == 5 {
        let mut stored = ChunkSeq::new[LoanStep]();
        let mut loans = ChunkSeq::new[ArgumentLoan]();
        stored.push(step(LoanStepKind::Field, 99, 0));
        loans.push(ArgumentLoan { binding: 1, start: 0, count: 1, exclusive: false, kind: 1 });
        store_loan(inout stored, inout loans, 42, in path, true, 2);
        if stored.len() != 4 || loans.len() != 2 { return false; }
        let Some(prior) = stored.try_get(0) else { return false; };
        let Some(mid) = stored.try_get(2) else { return false; };
        let Some(new) = loans.try_get(1) else { return false; };
        return matches(prior, LoanStepKind::Field, 99, 0) && matches(mid, LoanStepKind::Element, 5, 6)
            && new.binding == 42 && new.start == 1 && new.count == 3 && new.exclusive && new.kind == 2;
    }
    true
}

fn main() -> i32 {
    for c in 0..OBS_LITERAL_CASES { if !literal_observe(c) { return wrapping_i32(c +% 1); } }
    for c in 0..OBS_COMPOSE_CASES { if !compose_observe(c) { return wrapping_i32(c +% 13); } }
    for c in 0..OBS_CHAIN_CASES { if !chain_observe(c) { return wrapping_i32(c +% 23); } }
    42
}
```

The standalone source must pass check and return 42 in evaluator, JIT
and native execution. Emit the source as `ProjectionNormExtract.lean`
with `vesper emit --emit lean`, compile the module to
`ProjectionNormExtract.olean`, then check
[ProjectionNormProof.lean](ProjectionNormProof.lean) with the emitted
module on Lean's search path. The named `replayFuel` is used only for the
concrete recursive observations; the finite source traces use their
exact fuel indices. The proof module includes axiom inspections.

## Mutation controls

Apply one change to its actual source declaration in the closure,
without changing the fixture or the remaining production source.
The targeted observation should return false instead of true.

| Production mutation | Target observation | Native exit |
| --- | --- | --- |
| Accept nonzero literal sign instead of zero | literal_observe 0 | 1 |
| Accept non-integer tag instead of integer tag | literal_observe 0 | 1 |
| Do not increment element interval end | literal_observe 3 | 4 |
| Omit view offset from composed start | compose_observe 0 | 13 |
| Exclude relative end equal to view extent | compose_observe 2 | 15 |
| Compare relative end with absolute view end | compose_observe 4 | 17 |
| Accept an empty relative interval | compose_observe 6 | 19 |
| Append a composed step instead of replacing last | compose_observe 0 | 13 |
| Follow operand instead of parent | chain_observe 0 | 23 |
| Treat absent index position as field | chain_observe 4 | 27 |
| Store new loan offset as zero | chain_observe 5 | 28 |

## Source caller boundary

The following flat disjoint caller should check and produce 42 in
evaluator, JIT and native execution; the distinct flat overlapping
caller must be refused with E0301. The disjoint caller also admits Lean
emission.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20);
    let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    put_two(inout v[1..2], inout v[2..4])
}
```

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20);
    let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    put_two(inout v[1..2], inout v[1..3])
}
```

The pinned bootstrap's public checker does not yet support the nested
slice syntax in the following examples. The expected disjoint/overlap
distinction motivates the source normalization proof but is not a
verified public nested-slice caller outcome.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20);
    let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    put_two(inout v[0..3][1..2], inout v[2..4])
}
```

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20);
    let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    put_two(inout v[0..3][1..2], inout v[1..2])
}
```

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20);
    let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    put_two(inout v[1..4][1..2], inout v[0..1])
}
```
