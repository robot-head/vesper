# Actual loan-path overlap and conflict admission

This proof connects the Stage 2 [cut-transfer source](../src/cut_transfer.ves)
to emitted Lean decisions after loan-path normalization. A pair of fields
continues on identical symbols and separates on different symbols. For
range steps, literal half-open endpoints take precedence over supplied
named ordering; a missing named endpoint cannot use that ordering.
A proved literal separation excludes a common index. Unknown and
incompatible step kinds do not certify disjointness.

The bounded path scan stops on a non-continuing decision, overflow in
the stored offset, or a missing row. Only a Separate decision makes the
overlap result false. The source-step trace relates each such finite scan
to its actual emitted result. Given a supplied overlap decision, normal
conflict admission requires the same binding and an exclusive side;
the probe flag excludes ordinary argument loans only. Match reads have
a separate exclusive element-match rule.

The first-conflict search starts at the supplied suffix offset and
advances on false hits, stopping on true or missing hits. A missing hit
therefore selects its loan rather than certifying the suffix conflict-free.
Sequence prefix scanning uses the same search with an initial index of
zero. The exact diagnostic selector preserves the iteration, element-match,
push-generator, and ordinary argument distinctions.

## Scope and premises

* The caller supplies normalized loan paths, resolved binding identities,
  correct projection kinds, and true named-order facts for the compared
  bounds. See the separate normalization and ordering proofs for those
  boundaries. This proof neither derives the full AST projection nor
  certifies stability of arbitrary source names.
* The literal usable endpoint is distinct from the absent sentinel.
  Half-open range interpretation assumes valid word-sized bounds.
  Path/loan lengths and actual finite index progression fit the word
  representation; the stored-offset overflow and missing-row cases
  are treated explicitly by the actual source. The scan trace assumes
  completion of its finite source-step relation, not arbitrary AST
  evaluation.
* An aligned hit array must contain the result of the relevant row
  predicate for each searched loan before a least-conflict interpretation
  is justified. The proof establishes the emitted first-conflict wrapper,
  exact recursion transitions and missing-row behavior, not a general
  theorem that arbitrary hit arrays encode the complete checker.
* Concrete observations cover equal known intervals and unknown intervals;
  no independent universal equivalence theorem for same_named_interval
  is required. The proof establishes the exact branch using that function,
  not full alias-checker completeness, arbitrary memory-access safety, or
  a total source-to-machine semantics.

## Exact source closure

In a standalone Vesper module define
`const ABSENT: u64 = 18446744073709551615;`.
Copy the following unchanged production declarations in order:

1. From [cut_transfer.ves](../src/cut_transfer.ves):
   `LoanStepKind`, `LoanStep`, `Project`, `LoanOrder`, `LoanKind`,
   `ArgumentLoan`, `LoanCursor`.
2. `LinearCode` from [linear.ves](../src/linear.ves).
3. From cut_transfer.ves: `named_ends_before`,
   `same_named_interval`, `is_range_step`, `project`, `order_at`,
   `loan_step`, `loan_scan`, `loan_overlap`, `loan_conflict`,
   `match_read_conflict`, `next_loan`, `find_loan`,
   `first_conflict`, `sequence_prefix`.
4. `loan_fault_code` from linear.ves.

| Source | Blob SHA |
| --- | --- |
| cut_transfer.ves | 2420d713e721b5c72972be30aab76200289b7f2a |
| linear.ves | dcf4a44ff3a11017c41a5269554b1f66cc59a763 |

Append the executable observations below to the exact closure. Expected
result: 42 on evaluator, JIT, and Linux native execution. Emit Lean as
`LoanAdmissionExtract.lean`, compile it with the pinned Lean version,
and check [LoanAdmissionProof.lean](LoanAdmissionProof.lean) with the
compiled extraction module on Lean's import path. The proof's theorem
axiom reports must contain only standard Lean axioms, never sorryAx.
The proof uses the emitted module unchanged.

```vesper
const PROJECT_CASES: u64 = 15;
const PATH_CASES: u64 = 12;
const CONFLICT_CASES: u64 = 12;
const PREFIX_CASES: u64 = 9;

fn pstep(kind: u8, s: u64, e: u64, sn: u64, en: u64) -> LoanStep {
    LoanStep { kind, start: s, end: e, start_name: sn, end_name: en }
}
fn field(symbol: u64) -> LoanStep { pstep(LoanStepKind::Field, symbol, 0, ABSENT, ABSENT) }
fn interval(s: u64, e: u64) -> LoanStep { pstep(LoanStepKind::Interval, s, e, ABSENT, ABSENT) }
fn element(s: u64) -> LoanStep { pstep(LoanStepKind::Element, s, s +% 1, ABSENT, ABSENT) }
fn named(s: u64, e: u64) -> LoanStep { pstep(LoanStepKind::NamedInterval, ABSENT, ABSENT, s, e) }
fn unknown() -> LoanStep { pstep(LoanStepKind::UnknownIndex, 0, 0, ABSENT, ABSENT) }

fn project_observe(c: u64) -> bool {
    let no_order = LoanOrder { forward: false, backward: false };
    let fwd = LoanOrder { forward: true, backward: false };
    let bwd = LoanOrder { forward: false, backward: true };
    let (o, l, r, expected) = if c == 0 {
        (no_order, field(7), field(7), Project::Continue)
    } else if c == 1 {
        (no_order, field(7), field(8), Project::Separate)
    } else if c == 2 {
        (no_order, field(7), interval(0, 2), Project::Overlap)
    } else if c == 3 {
        (no_order, interval(0, 2), interval(2, 4), Project::Separate)
    } else if c == 4 {
        (no_order, interval(2, 4), interval(0, 2), Project::Separate)
    } else if c == 5 {
        (fwd, interval(0, 3), interval(2, 4), Project::Overlap)
    } else if c == 6 {
        (no_order, interval(0, 3), interval(0, 3), Project::Continue)
    } else if c == 7 {
        (no_order, interval(1, 2), element(1), Project::Overlap)
    } else if c == 8 {
        (no_order, unknown(), unknown(), Project::Overlap)
    } else if c == 9 {
        (fwd, named(1, 2), named(3, 4), Project::Separate)
    } else if c == 10 {
        (bwd, named(3, 4), named(1, 2), Project::Separate)
    } else if c == 11 {
        (fwd, named(1, ABSENT), named(3, 4), Project::Overlap)
    } else if c == 12 {
        (no_order, named(1, 2), named(1, 2), Project::Continue)
    } else if c == 13 {
        (no_order, named(ABSENT, ABSENT), named(ABSENT, ABSENT), Project::Overlap)
    } else {
        (no_order, named(1, 2), named(3, 4), Project::Overlap)
    };
    project(o, l, r, ABSENT) == expected
}

fn path_observe(c: u64) -> bool {
    let mut path = ChunkSeq::new[LoanStep]();
    let mut stored = ChunkSeq::new[LoanStep]();
    let mut orders = ChunkSeq::new[LoanOrder]();
    if c == 9 {
        path.push(field(0)); path.push(field(1)); stored.push(field(2));
        let cur = LoanCursor { index: 1, decision: Project::Continue };
        return loan_step(in path, in stored, in orders, ABSENT, ABSENT, cur).is_none();
    }
    let base: u64 = if c == 10 { 1 } else { 0 };
    if c == 10 { stored.push(field(99)); }
    if c != 0 {
        path.push(if c == 4 { unknown() } else if c == 5 { named(1, 2) } else if c == 11 { named(ABSENT, ABSENT) } else { field(7) });
        stored.push(if c == 1 { field(8) } else if c == 4 { unknown() } else if c == 5 { named(1, 2) } else if c == 11 { named(ABSENT, ABSENT) } else { field(7) });
    }
    if c == 2 { path.push(interval(0, 2)); stored.push(interval(2, 4)); }
    if c == 3 { stored.push(field(8)); }
    if c == 4 || c == 5 || c == 11 { path.push(field(8)); stored.push(field(9)); }
    if c == 6 || c == 7 { path.push(named(1, 2)); stored.push(named(3, 4)); }
    if c == 6 {
        orders.push(LoanOrder { forward: false, backward: false });
        orders.push(LoanOrder { forward: true, backward: false });
    }
    if c == 8 { path.push(field(8)); }
    if c == 10 { path.push(element(0)); stored.push(element(1)); }
    let count = if c == 8 { 2 } else { stored.len() -% base };
    let overlaps = loan_overlap(in path, in stored, in orders, base, ABSENT, path.len(), count);
    overlaps == (c != 1 && c != 2 && c != 5 && c != 6 && c != 10)
}

fn row(binding: u64, exclusive: bool, kind: u8, start: u64) -> ArgumentLoan {
    ArgumentLoan { binding, start, count: 1, exclusive, kind }
}
fn conflict_observe(c: u64) -> bool {
    let mut loans = ChunkSeq::new[ArgumentLoan]();
    let kind = if c == 4 { LoanKind::SequenceIteration } else if c == 6 || c == 8 { LoanKind::ElementMatch } else { LoanKind::Argument };
    loans.push(row(7, c != 2 && c != 8 && c != 11, kind, 0));
    if c >= 6 && c <= 8 {
        return match_read_conflict(in loans, true, 7, 0) == (c == 6);
    }
    loan_conflict(in loans, c != 5, if c == 1 { 8 } else { 7 }, c != 2 && c != 10, c == 3 || c == 4, if c == 9 { 8 } else { 0 })
        == (c == 0 || c == 4 || c == 10 || c == 11)
}

fn prefix_observe(c: u64) -> bool {
    let mut loans = ChunkSeq::new[ArgumentLoan]();
    loans.push(row(7, true, LoanKind::Argument, 10));
    loans.push(row(7, true, LoanKind::SequenceIteration, 20));
    loans.push(row(7, true, LoanKind::PushGenerator, 30));
    loans.push(row(7, true, LoanKind::ElementMatch, 40));
    let mut hit = ChunkSeq::new[bool]();
    hit.push(c == 0 || c == 1);
    if c != 3 {
        hit.push(c == 0 || c == 1 || c == 4);
        hit.push(c == 0 || c == 1 || c == 4 || c == 5);
        hit.push(c == 4 || c == 5);
    }
    if c == 6 || c == 8 {
        let mut path = ChunkSeq::new[LoanStep]();
        path.push(field(1)); path.push(field(2)); path.push(element(0));
        let mut indexed = ChunkSeq::new[bool]();
        indexed.push(false);
        if c == 6 { indexed.push(false); indexed.push(true); }
        return sequence_prefix(in path, in indexed) == (if c == 6 { 2 } else { 1 });
    }
    if c == 7 {
        return loan_fault_code(LoanKind::Argument) == LinearCode::ArgumentLoan
            && loan_fault_code(LoanKind::SequenceIteration) == LinearCode::IterationLoan
            && loan_fault_code(LoanKind::PushGenerator) == LinearCode::PushGeneratorLoan
            && loan_fault_code(LoanKind::ElementMatch) == LinearCode::MatchLoan
            && loan_fault_code(99) == LinearCode::ArgumentLoan;
    }
    let first: u64 = if c == 1 { 1 } else if c == 5 { 4 } else { 0 };
    let found = first_conflict(in loans, in hit, first);
    if c == 2 || c == 5 { return found.is_none(); }
    let Some(selected) = found else { return false; };
    let expected: u64 = if c == 0 { 10 } else { 20 };
    selected.start == expected
}

fn main() -> i32 {
    for c in 0..PROJECT_CASES { if !project_observe(c) { return wrapping_i32(c +% 1); } }
    for c in 0..PATH_CASES { if !path_observe(c) { return wrapping_i32(c +% 16); } }
    for c in 0..CONFLICT_CASES { if !conflict_observe(c) { return wrapping_i32(c +% 28); } }
    for c in 0..PREFIX_CASES { if !prefix_observe(c) { return wrapping_i32(c +% 50); } }
    42
}
```

## Mutation controls

Each change below is applied separately to the production declaration
in the standalone closure. The executable observation must fail with
its indicated status; the indicated observation is also the expected
false Lean witness in its separately emitted mutant module.

| Mutation | Observed function | Case | Expected native exit |
| --- | --- | ---: | ---: |
| field eq | `project_observe` | 0 | 1 |
| strict touch | `project_observe` | 3 | 4 |
| skip backward | `project_observe` | 4 | 5 |
| unknown continue | `project_observe` | 8 | 3 |
| ignore named missing | `project_observe` | 11 | 12 |
| unknown equal | `project_observe` | 13 | 14 |
| ignore stop | `path_observe` | 4 | 20 |
| overflow check | `path_observe` | 9 | 25 |
| ignore base | `path_observe` | 10 | 26 |
| same root | `conflict_observe` | 1 | 29 |
| probe kind | `conflict_observe` | 3 | 31 |
| shared conflict | `conflict_observe` | 2 | 30 |
| match kind | `conflict_observe` | 7 | 35 |
| ignore prefix | `prefix_observe` | 1 | 51 |
| skip hit | `prefix_observe` | 0 | 50 |
| fault kind | `prefix_observe` | 7 | 57 |

* **field eq**: replace `if left.start == right.start {` with `if left.start != right.start {` (whitespace normalized here).
* **strict touch**: replace `return first.end <= second.start;` with `return first.end < second.start;` (whitespace normalized here).
* **skip backward**: replace `|| named_ends_before(order.backward, right, left, absent)` with `|| false` (whitespace normalized here).
* **unknown continue**: replace `} else if !is_range_step(left) || !is_range_step(right) { Project::Overlap` with `} else if !is_range_step(left) || !is_range_step(right) { Project::Continue` (whitespace normalized here).
* **ignore named missing**: replace `if first.end_name == absent || second.start_name == absent { return false;` with `if first.end_name == absent || second.start_name == absent { return ordered;` (whitespace normalized here).
* **unknown equal**: replace `known && left.start == right.start` with `true && left.start == right.start` (whitespace normalized here).
* **ignore stop**: replace `if cursor.decision != Project::Continue {` with `if false {` (whitespace normalized here).
* **overflow check**: replace `if slot < base {` with `if false {` (whitespace normalized here).
* **ignore base**: replace `let slot = base +% cursor.index;` with `let slot = cursor.index;` (whitespace normalized here).
* **same root**: replace `loan.binding == binding && (!probe` with `true && (!probe` (whitespace normalized here).
* **probe kind**: replace `(!probe || loan.kind != LoanKind::Argument)` with `true` (whitespace normalized here).
* **shared conflict**: replace `(exclusive || loan.exclusive)` with `true` (whitespace normalized here).
* **match kind**: replace `loan.kind == LoanKind::ElementMatch && loan.exclusive` with `true && loan.exclusive` (whitespace normalized here).
* **ignore prefix**: replace `count -% first, first` with `count -% first, 0` (whitespace normalized here).
* **skip hit**: replace `Some(hit) => if hit { None } else { Some(i +% 1) }` with `Some(hit) => if !hit { None } else { Some(i +% 1) }` (whitespace normalized here).
* **fault kind**: replace `if kind == LoanKind::SequenceIteration { LinearCode::IterationLoan` with `if kind == LoanKind::SequenceIteration { LinearCode::ArgumentLoan` (whitespace normalized here).

## Public source controls

These independent programs illustrate checker behavior at the public
language boundary, not the extraction's universal proof. The five
positive programs should check and return 42; the three deliberate
overlap programs should be rejected with E0301.

### flat disjoint

Expected: 42.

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

### flat overlap

Expected: E0301.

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

### field disjoint

Expected: 42.

```vesper
copy struct Pair { left: u64, right: u64 }
fn put_two(inout a: u64, inout b: u64) -> u64 { a = 20; b = 22; a +% b }
pub fn main() -> u64 { let mut x = Pair {left:0,right:0}; put_two(inout x.left, inout x.right) }
```

### field overlap

Expected: E0301.

```vesper
copy struct Pair { left: u64, right: u64 }
fn put_two(inout a: u64, inout b: u64) -> u64 { a = 20; b = 22; a +% b }
pub fn main() -> u64 { let mut x = Pair {left:0,right:0}; put_two(inout x.left, inout x.left) }
```

### shared overlap

Expected: 42.

```vesper
fn read_two(in a: Slice[u64], in b: Slice[u64]) -> u64 { a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0) }
pub fn main() -> u64 { let mut v = ChunkSeq::new[u64](); v.push(21); v.push(7); read_two(in v[0..1], in v[0..2]) }
```

### read write disjoint

Expected: 42.

```vesper
fn borrow_write(in a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let n = a.try_get(0).unwrap_or(0);
    let ok = b.try_set(0, 22);
    n +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 { let mut v = ChunkSeq::new[u64](); v.push(20); v.push(0); borrow_write(in v[0..1], inout v[1..2]) }
```

### read write overlap

Expected: E0301.

```vesper
fn borrow_write(in a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let n = a.try_get(0).unwrap_or(0);
    let ok = b.try_set(0, 22);
    n +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 { let mut v = ChunkSeq::new[u64](); v.push(20); v.push(0); borrow_write(in v[0..1], inout v[0..2]) }
```

### different roots

Expected: 42.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 { let p = a.try_set(0,20); let q = b.try_set(0,22); a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0) }
pub fn main() -> u64 { let mut a = ChunkSeq::new[u64](); let mut b = ChunkSeq::new[u64](); a.push(0); b.push(0); put_two(inout a[0..1], inout b[0..1]) }
```
