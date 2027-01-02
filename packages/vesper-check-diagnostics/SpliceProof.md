# Source edit splice correspondence

The common edit applier in
[`src/callbacks.ves`](src/callbacks.ves) supplies the rewritten source
to callback lowering, [lent state](src/lent_state.ves) and
[mutable-match writeback](src/match_writes.ves).
The proof covers the actual edit-registration and application routines,
not how those callers derive edit coordinates from syntax or whether
their rewrites preserve the semantics of every source program.

## Scope and premises

The extracted unit copies `NEWLINE`, `Edit`, `add_edit` and `apply`
from the actual source without modifying the bodies, including their
original `String::from_utf8` conversion. `Plan` retains only the three
fields read or written by those routines. The unit has no callback AST,
type-directed edit planner, reusable work vectors or other caller fields.
The stable-sort and splice results use the actual emitted Option fuel
semantics; the named fuel values count emitted blocks, not machine
instruction estimates. Array lengths and indices must fit in a word.
For the byte splice to correspond to native slicing, all source
coordinates lie within the source length and replacement intervals within
the blob. The overlap and reversed-interval refusals are separately
proved; the code does not separately validate every bound.

`add_exact` appends replacement bytes to the blob and registers its
exact offset pair. `actual_apply_stable` characterizes the actual
nonempty-plan entry: the sort preserves the entire row permutation,
unchanged blob and tail, and every equal-start subsequence. It produces
nondecreasing source starts. The inner swap is strict; the equal-start
break and relative ordering protect inserts at the same position.
The empty-plan entry goes straight to the splice.

After sorting, `splice_from_start` clears any supplied output buffer
and walks from source offset zero. Each successful edit copies the
untouched source interval before its start and the exact replacement
blob interval, then advances the source cursor to the edit's end.
A missing row, overlapping start or reversed interval returns None.
At completion the actual source appends the untouched suffix, newline
and generated declarations, then calls the actual emitted UTF-8
decoder on precisely those bytes. This proof identifies the decoder
input but does not prove general UTF-8 validation correctness. The
concrete kernel and native cases cover both valid non-ASCII bytes
and invalid UTF-8 refusal.

## Source projection and controls

Use the current source definitions listed above, with this projected
record, for the Vesper unit whose Lean module is `SpliceExtract`:

```vesper
pub struct Plan {
    edits: ChunkSeq[Edit],
    blob: ChunkSeq[u8],
    tail: ChunkSeq[u8],
}
```

The proof imports the compiler-emitted module and audits its named
theorems. The original Vesper projection, with the fixture below
appended in the same module, returns 42 on the evaluator, JIT and
Linux x86-64 native execution. No additional automation is required.

```vesper
fn plan() -> Plan {
    Plan { edits: ChunkSeq::new[Edit](), blob: ChunkSeq::new[u8](), tail: ChunkSeq::new[u8]() }
}
fn equal(in a: Slice[u8], in b: Slice[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0..a.len() { if a.try_get(i) != b.try_get(i) { return false; } }
    true
}
fn rendered(in src: Str, inout p: Plan, in expected: Str) -> bool {
    let mut buffer = ChunkSeq::new[u8]();
    buffer.push(33);
    match apply(in src.as_bytes(), inout p, sink buffer) {
        Some(text) => equal(in text.as_bytes(), in expected.as_bytes()),
        None => false,
    }
}
fn main() -> u64 {
    let mut p = plan();
    if !rendered(in "abcd", inout p, in "abcd\n") { return 1; }
    add_edit(inout p, 3, 4, in "Z".as_bytes());
    add_edit(inout p, 1, 2, in "X".as_bytes());
    if !rendered(in "abcd", inout p, in "aXcZ\n") { return 2; }
    if let Some(r) = p.edits.try_get(0) {
        if r.start != 1 || r.from != 1 || r.to != 2 { return 3; }
    } else { return 3; }
    let mut q = plan();
    add_edit(inout q, 2, 2, in "X".as_bytes());
    add_edit(inout q, 2, 2, in "Y".as_bytes());
    q.tail.extend(in "tail".as_bytes());
    if !rendered(in "abcd", inout q, in "abXYcd\ntail") { return 4; }
    let mut t = plan();
    add_edit(inout t, 0, 1, in "".as_bytes());
    add_edit(inout t, 4, 4, in "Q".as_bytes());
    if !rendered(in "abcd", inout t, in "bcdQ\n") { return 5; }
    let mut u = plan();
    add_edit(inout u, 0, 2, in "X".as_bytes());
    add_edit(inout u, 1, 3, in "Y".as_bytes());
    match apply(in "abcd".as_bytes(), inout u, ChunkSeq::new[u8]()) { Some(_) => return 6, None => (), };
    let mut v = plan();
    add_edit(inout v, 3, 1, in "Y".as_bytes());
    match apply(in "abcd".as_bytes(), inout v, ChunkSeq::new[u8]()) { Some(_) => return 7, None => (), };
    let mut w = plan();
    let mut invalid = ChunkSeq::new[u8]();
    invalid.push(255);
    add_edit(inout w, 1, 1, in invalid.as_slice());
    match apply(in "ab".as_bytes(), inout w, ChunkSeq::new[u8]()) { Some(_) => return 8, None => (), };
    let mut x = plan();
    add_edit(inout x, 0, 2, in "é".as_bytes());
    if !rendered(in "ab", inout x, in "é\n") { return 9; }
    42
}
```

Each individual source substitution below changes the corresponding
concrete kernel observation, disproves the baseline value and rejects
the native fixture at the first affected case. These are semantic
controls, not independent implementation changes.

| Exact substitution | Expected native case |
|---|---:|
| Retain old output buffer instead of clearing | 1 |
| Use strict less-than break instead of less-than-or-equal | 4 |
| Reverse the order comparison | 2 |
| Start every replacement blob at zero | 2 |
| Advance splice cursor to start instead of end | 2 |
| Return the partial buffer on overlap instead of None | 6 |
| Omit reversed-interval refusal | 7 |
| Append space instead of newline | 1 |
| Omit generated declaration tail | 4 |

## Source-level consumer fixtures

The following separate source modules exercise actual lowering paths
that use the edit applier. Each returns 42 on the evaluator, JIT and
native executable. Its actual Lean extraction has `Vesper.main = 42`.
The lent examples generate explicit environment parameters (the
two-capture version generates a record); the mutable-match example
generates an arm binding. They are concrete correspondence controls,
not a general semantics preservation proof for these rewrites.

### One captured place

```vesper
fn twice(inout f: fn(u64) -> u64) -> u64 { let a = f(20); f(22) }
pub fn main() -> u64 { let mut total = 0u64; let r = twice(inout |x:u64| { total = total +% x; total }); r }
```

### Mutable match writeback

```vesper
struct Pair { a: u64, b: u64 }
pub fn main() -> u64 { let mut p = Pair { a: 20, b: 22 }; match inout p { Pair { a, b } => { a = a +% b; b = 0; }, }; p.a +% p.b }
```

### Two captured places

```vesper
fn twice(inout f: fn(u64) -> u64) -> u64 { let a = f(20); f(22) }
pub fn main() -> u64 { let mut first = 0u64; let mut second = 0u64; let r = twice(inout |x:u64| { first = first +% x; second = second +% 1; first +% second }); first }
```
