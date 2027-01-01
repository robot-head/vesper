# Cut-order traversal and branch-join extraction

This proof supplies an implementation-side bridge for the graph decisions in
[CutCorrespondence.lean](CutCorrespondence.lean). It concerns the actual
`ordered_cuts` and `join_cuts` functions in
[linear.ves](../src/linear.ves), including their scratch arrays and the
nested branch-join loops, rather than another implementation of the walk.

## Scope and premises

* The graph rows are non-strict order facts over stable resolved binding
  slots. The slot count, graph and scratch-array lengths fit in the word
  representation. The rooted traversal has valid endpoints and graph edges
  under the slot bound. For the exact finite trace theorem, the trace has
  sufficient extraction fuel and nonwrapping trace cost. The explicit
  malformed endpoint controls remain separate from the valid-graph theorem.
* A completed rooted trace describes the actual queue/visited operations.
  The graph correspondence proves both directions for such a trace, not
  termination/trace existence for arbitrary source programs or fuel.
* The branch snapshots share the binding numbering and retained prefix.
  Their supplied edges must denote valid non-strict comparisons in the
  respective value environments. The finite join trace threads the actual
  scratch state through prior, left, and right queries. A newly appended
  common edge is valid in both branch environments under the given query
  traces and comparison assumptions. The return-only and empty-arm
  paths are specified separately. This is not a universal assertion that
  every frontend branch fact is harvested, or that the compiler discovers
  every possible common order.
* AST resolution, whole-function write discovery, cross-call stable
  binding identities, and actual mutable-argument loan admission remain
  separate obligations. The proof neither weakens those decisions nor
  admits rebound or otherwise uncertified endpoints.

The source-step lemmas establish reset, reflexive/empty/outside cases,
head advance, enqueue/visited ordering, and positive reachability. The
queue-closure invariant and negative trace establish the converse in
`rooted_entry_exact`. The surviving-arm copy, empty-arm truncation,
candidate truth table, source-level nested join trace and common-edge
validity connect the merge implementation to the abstract graph reasoning.

## Source projection

Use the pinned repository compiler and Lean version. In a standalone
Vesper source file, copy these declarations in order, unchanged, from the
following production sources:

1. `CutOrder` from [linear.ves](../src/linear.ves).
2. `CutStep`, `follow_cut`, `remaining_arm`, `new_order` from
   [cut_transfer.ves](../src/cut_transfer.ves).
3. `inc`, `copy_seq` from
   [util.ves](../../vesper-check-data/src/util.ves).
4. The following state projection, then the complete unchanged
   `ordered_cuts` and `join_cuts` definitions from linear.ves.

```vesper
struct Lc {
    cut_order: ChunkSeq[CutOrder],
    env: ChunkSeq[u8],
    visited: ChunkSeq[bool],
    pending: ChunkSeq[u64],
}
```

Only the environment length is read by these functions. The environment
payload is replaced by bytes, with its length preserved; all other fields of
the production checker are unobserved and omitted. The projected
`cut_order`, `visited`, and `pending` types are unchanged. Source blob
identities for this projection are
`dcf4a44ff3a11017c41a5269554b1f66cc59a763`,
`2420d713e721b5c72972be30aab76200289b7f2a`,
and `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25` respectively.

Append the following executable observations to this projection:

```vesper
fn add_edge(inout g: ChunkSeq[CutOrder], lo: u64, hi: u64) { g.push(CutOrder { lower: lo, upper: hi }); }
fn graph_fixture(c: u64) -> ChunkSeq[CutOrder] {
    let mut g = ChunkSeq::new[CutOrder]();
    if c == 0 { return g; }
    if c == 1 { add_edge(inout g, 0, 1); }
    if c == 2 || c == 3 {
        add_edge(inout g, 1, 2); add_edge(inout g, 0, 1);
    }
    if c == 4 || c == 5 || c == 6 {
        add_edge(inout g, 1, 0); add_edge(inout g, 0, 1); add_edge(inout g, 1, 2);
    }
    if c == 7 { add_edge(inout g, 0, 9); }
    if c == 8 { add_edge(inout g, 0, 9); add_edge(inout g, 9, 2); }
    if c == 9 { add_edge(inout g, 0, 1); add_edge(inout g, 0, 1); add_edge(inout g, 1, 2); }
    g
}
fn ordered_observe(c: u64) -> bool {
    let g = graph_fixture(c);
    let mut seen = ChunkSeq::new[bool](); seen.push(true); seen.push(true);
    let mut pending = ChunkSeq::new[u64](); pending.push(9);
    let lo: u64 = if c == 3 { 2 } else if c == 6 { 9 } else { 0 };
    let hi: u64 = if c == 0 || c == 1 { 1 } else if c == 3 { 0 } else if c == 5 { 3 } else if c == 7 { 9 } else { 2 };
    let expected = c == 1 || c == 2 || c == 4 || c == 9;
    let result = ordered_cuts(in g.as_slice(), 4, lo, hi, inout seen, inout pending);
    if result != expected { return false; }
    if c == 9 && pending.len() != 2 { return false; }
    // Reusing the scratch arrays must not leak a prior successful search.
    !ordered_cuts(in g.as_slice(), 4, 3, 2, inout seen, inout pending)
}
fn join_fixture(c: u64) -> Lc {
    let mut l = Lc { cut_order: ChunkSeq::new[CutOrder](), env: ChunkSeq::new[u8](),
        visited: ChunkSeq::new[bool](), pending: ChunkSeq::new[u64]() };
    for i in 0..6 { l.env.push(0); }
    let mut yes = ChunkSeq::new[CutOrder]();
    let mark: u64 = if c == 5 || c == 6 { 1 } else { 0 };
    if mark == 1 { add_edge(inout l.cut_order, 4, 5); add_edge(inout yes, 4, 5); }
    if c != 4 && c != 6 { add_edge(inout yes, 1, 2); add_edge(inout yes, 0, 1); }
    if c != 3 {
        add_edge(inout l.cut_order, 0, 3);
        add_edge(inout l.cut_order, 3, if c == 7 { 1 } else { 2 });
    }
    join_cuts(inout l, mark, in yes, c == 1, c == 2);
    l
}
fn join_observe(c: u64) -> bool {
    let mut l = join_fixture(c);
    let expected_len: u64 = if c == 0 || c == 7 { 1 } else if c == 1 || c == 2 || c == 5 { 2 } else if c == 6 { 1 } else { 0 };
    if l.cut_order.len() != expected_len { return false; }
    if c == 5 || c == 6 {
        let Some(prior) = l.cut_order.try_get(0) else { return false; };
        if prior.lower != 4 || prior.upper != 5 { return false; }
    }
    let slots = l.env.len();
    let has_common = ordered_cuts(in l.cut_order.as_slice(), slots, 0, 2, inout l.visited, inout l.pending);
    let has_yes = ordered_cuts(in l.cut_order.as_slice(), slots, 0, 1, inout l.visited, inout l.pending);
    let has_no = ordered_cuts(in l.cut_order.as_slice(), slots, 0, 3, inout l.visited, inout l.pending);
    has_common == (c == 0 || c == 1 || c == 2 || c == 5) &&
    has_yes == (c == 2 || c == 7) && has_no == (c == 1)
}
fn main() -> i32 {
    for c in 0..10 { if !ordered_observe(c) { return wrapping_i32(c +% 1); } }
    for c in 0..8 { if !join_observe(c) { return wrapping_i32(c +% 11); } }
    let empty = ChunkSeq::new[CutOrder]();
    let mut a = ChunkSeq::new[bool](); let mut b = ChunkSeq::new[u64]();
    if !ordered_cuts(in empty.as_slice(), 0, 0, 0, inout a, inout b) { return 19; }
    42
}
```

The standalone source must pass the compiler check, yield 42 in the evaluator,
JIT and native executable, and emit Lean as `CutGraphExtract.lean` using
`vesper emit --emit lean`. Compile that emitted module as
`CutGraphExtract.olean`, then check [CutGraphProof.lean](CutGraphProof.lean)
with the emitted module on Lean's module search path. The checked module
includes axiom inspections. Its named `replayFuel` is for the concrete
observations; the finite-trace statements quantify their actual fuel costs.

## Mutation controls

Each change applies to the production declaration in the source projection,
not to a Lean model or the observation oracle. Re-extract and check the
corresponding concrete observation with the actual emitted function; the
expected value changes from `some true` to `some false`.

| Production mutation | Observation function and case |
| --- | --- |
| Compare current to upper instead of lower in `follow_cut` | ordered_observe 1 |
| Remove enqueue append | ordered_observe 2 |
| Mark each enqueued row false instead of true | ordered_observe 9 |
| Keep the previous pending queue | ordered_observe 8 |
| Disable the endpoint bound refusal | ordered_observe 7 |
| Intersect branch facts with OR instead of AND | join_observe 0 |
| Reverse the surviving arm decision | join_observe 1 |
| Omit truncation when a branch has no new facts | join_observe 4 |
| Select the lower instead of upper field of the last edge | join_observe 0 |

## Source caller controls

A stable parameter chain and a surviving guarded arm should accept the
following source consumers, returning 42 in the evaluator, JIT and native
builds. The chain also admits Lean extraction.

### Stable parameter chain

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a: u64, in m: u64, in b: u64) -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    if a <= m && m <= b { put_two(inout v[0..a], inout v[b..4]) } else { 0 }
}
pub fn main() -> u64 { guarded(1,2,3) }
```

### Surviving guarded arm

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a: u64, in b: u64) -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    if a > b { return 0; }
    put_two(inout v[0..a], inout v[b..4])
}
pub fn main() -> u64 { guarded(1,3) }
```

Early-return CFG extraction is not supported for the surviving-arm example
by the pinned Lean emitter; it remains a native/evaluator control. A nested
diamond and a missing branch fact remain conservative refusals (E0301);
a guarded local literal chain can pass the earlier checker/evaluator but
still be refused at native lowering. These observations delimit, rather
than expand, the scope of the source correspondence.

### Nested diamond (refusal)

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a: u64, in m: u64, in b: u64, choose: bool) -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    if choose {
        if a > m { return 0; }
        if m > b { return 0; }
    } else {
        if a > b { return 0; }
    }
    put_two(inout v[0..a], inout v[b..4])
}
pub fn main() -> u64 { let p = guarded(1,2,3,true); let q = guarded(1,2,3,false); if p == 42 { q } else { 0 } }
```

### One branch missing the order (refusal)

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a: u64, in m: u64, in b: u64, choose: bool) -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    if choose {
        if a > m { return 0; }
        if m > b { return 0; }
    }
    put_two(inout v[0..a], inout v[b..4])
}
pub fn main() -> u64 { guarded(1,2,3,true) }
```

### Local literal guard (native refusal)

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    let a = 1u64; let m = 2u64; let b = 3u64;
    if a <= m && m <= b { put_two(inout v[0..a], inout v[b..4]) } else { 0 }
}
```
