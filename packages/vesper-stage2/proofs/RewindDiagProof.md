# Source-linked region diagnostic normalization (Chapter 1)

`RewindDiagProof.lean` imports the normal Lean extraction of the compact
Vesper closure below. It retains the following actual production definitions:

- `packages/vesper-check-lower-input/src/rewind.ves`: `instance_shift`,
  `same_rewind`, and `source_rows`.
- `packages/vesper-place-ir-lower/src/ast.ves`: `RegionSpan`.
- `packages/vesper-check-data/src/diag.ves`: `DiagRow`, `RelRow`,
  `Diags`, `diags_new`, `Diags::row`, and `Diags::len`.
- `packages/vesper-check-data/src/util.ves`: `add` and `w`.

The `Ast` and `L` types are read-only projections of the original fields
used by these helpers (only `ast.region_spans`); their other fields
are irrelevant to these routines. No spelling, source-map, or equality
oracle replaces an actual function body.

## Scope and premises

The generated finite-fuel equations cover the half-open source interval
scan (hit, miss to the next index, and exhaustion), primary span/count/total
text length comparison, related span comparison, missing-left-label
refusal, finished related scan into the actual byte scan, byte comparison
and exhaustion, and the normalization/retention continuations. For a
generated diagnostic, the primary and related endpoints subtract the same
shift, without changing their text offsets. Once a duplicate has been found
the accumulator stays true; when false, an actual `same_rewind` result
feeds it. The retained-row branch appends only when not duplicate; the
zero-shift path bypasses duplicate comparison and always appends its
current row. At completion, the emitted final block replaces only the
diagnostic row array.

The word equations use the actual wrapping arithmetic. For a valid
source map, span bounds and table indices fit in 64 bits, subtracting a
shift does not underflow, text ranges and related index/count ranges
refer to present data, and related label index ranges of different
diagnostics are disjoint (so shifting one cannot retroactively move a
prior retained row's labels). The supplied map identifies the clone's
source shift; the proof does not establish its construction by
`record_region_spans` or `region_instance_shift`. The first matching
entry wins if intervals overlap. The exact equality predicate compares
total byte range contents, primary coordinates and number of related
labels, and related coordinates in order; it does not independently
compare the subdivisions of the text range or text-offset identities.
Missing related rows refuse, while two missing text bytes can compare
equal under the actual Option comparison; valid text ranges are thus
a premise of the text equivalence interpretation. The malformed
one-sided missing controls are explicit refusal observations, not proof
of a full malformed-input validator.

The proof is a finite set of actual block equations and executable
observations, not an induction over arbitrary whole scans or proof of
the entire diagnostic system, region checker, or generic elaborator.
No older-mark commit, runtime allocator, or general region-safety
claim is made.

## Replay

Use the pinned Vesper compiler to check the standalone fixture below as
`main.ves`, then emit the Lean module (`vesper emit main.ves --emit lean -o
RewindDiagExtract.lean`). Compile the generated file using Lean 4.37.1
(`lean -o RewindDiagExtract.olean RewindDiagExtract.lean`), and load
`RewindDiagProof.lean` with that module in Lean's search path. The
observation entry point should return 42 under the evaluator, JIT, and
native execution. The concrete equations use the named `replayFuel`;
the symbolic equations use arbitrary remaining fuel. The axiom audit
should report only ordinary Lean axioms.

```vesper
pub copy struct RegionSpan {
    start: u64,
    stop: u64,
    shift: u64,
}

struct Ast { region_spans: ChunkSeq[RegionSpan] }
struct L { ast: Ast }

pub copy struct DiagRow {
    code_a: u64,
    msg_a: u64,
    // end of the message (related label texts follow it)
    msg_b: u64,
    help_a: u64,
    end: u64,
    start: u64,
    stop: u64,
    // related labels: rel[ra..ra+rn]
    ra: u32,
    rn: u32,
}

pub copy struct RelRow {
    a: u64,
    b: u64,
    start: u64,
    stop: u64,
}

pub struct Diags {
    text: ChunkSeq[u8],
    rows: ChunkSeq[DiagRow],
    rel: ChunkSeq[RelRow],
}

pub fn diags_new() -> Diags {
    Diags {
        text: ChunkSeq::new[u8](),
        rows: ChunkSeq::new[DiagRow](),
        rel: ChunkSeq::new[RelRow](),
    }
}

impl Diags {
pub fn len(in self) -> u64 {
        self.rows.len()
    }
pub fn row(in self, i: u64) -> DiagRow {
        match self.rows.try_get(i) {
            Option::Some(row) => row,
            Option::None => DiagRow {
                code_a: 0,
                msg_a: 0,
                msg_b: 0,
                help_a: 0,
                end: 0,
                start: 0,
                stop: 0,
                ra: 0,
                rn: 0,
            },
        }
    }
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

fn instance_shift(in low: L, pos: u64) -> u64 {
    for i in 0..low.ast.region_spans.len() {
        if let Option::Some(span) = low.ast.region_spans.try_get(i) {
            if pos >= span.start && pos < span.stop {
                return span.shift;
            }
        }
    }
    0
}

fn same_rewind(in rows: Diags, a: DiagRow, b: DiagRow) -> bool {
    if a.start != b.start
        || a.stop != b.stop
        || a.rn != b.rn
        || (a.end -% a.code_a) != (b.end -% b.code_a)
    {
        return false;
    }
    for i in 0..w(a.rn) {
        let Option::Some(left) = rows.rel.try_get(add(w(a.ra), i)) else {
            return false;
        };
        let Option::Some(right) = rows.rel.try_get(add(w(b.ra), i)) else {
            return false;
        };
        if left.start != right.start || left.stop != right.stop {
            return false;
        }
    }
    for i in 0..(a.end -% a.code_a) {
        if rows.text.try_get(add(a.code_a, i)) != rows.text.try_get(add(b.code_a, i)) {
            return false;
        }
    }
    true
}

fn source_rows(in low: L, inout rows: Diags) {
    let mut kept = ChunkSeq::new[DiagRow]();
    for i in 0..rows.len() {
        let mut d = rows.row(i);
        let shift = instance_shift(in low, d.start);
        let mut duplicate = false;
        if shift != 0 {
            d.start = d.start -% shift;
            d.stop = d.stop -% shift;
            for j in 0..w(d.rn) {
                let index = add(w(d.ra), j);
                if let Option::Some(rel) = rows.rel.try_get(index) {
                    let mut label = rel;
                    label.start = label.start -% shift;
                    label.stop = label.stop -% shift;
                    rows.rel.try_set(index, label);
                }
            }
            for j in 0..kept.len() {
                if let Option::Some(prev) = kept.try_get(j) {
                    duplicate = duplicate || same_rewind(in rows, d, prev);
                }
            }
        }
        if !duplicate {
            kept.push(d);
        }
    }
    rows.rows = kept;
}

const SHIFT_CASES:u64=8;
const EQUALITY_CASES:u64=13;
const NORMALIZE_CASES:u64=14;
fn span(start:u64,stop:u64,shift:u64)->RegionSpan {RegionSpan{start,stop,shift}}
fn shifts()->L {
    let mut low=L{ast:Ast{region_spans:ChunkSeq::new[RegionSpan]()}};
    low.ast.region_spans.push(span(110,130,100));
    low.ast.region_spans.push(span(120,140,90));
    low.ast.region_spans.push(span(210,230,200));
    low
}
fn shift_observe(c:u64)->bool {
    let low=shifts();
    if c==0 {return instance_shift(in low,109)==0;}
    if c==1 {return instance_shift(in low,110)==100;}
    if c==2 {return instance_shift(in low,120)==100;}
    if c==3 {return instance_shift(in low,129)==100;}
    if c==4 {return instance_shift(in low,130)==90;}
    if c==5 {return instance_shift(in low,140)==0;}
    if c==6 {return instance_shift(in low,209)==0;}
    instance_shift(in low,210)==200 && instance_shift(in low,230)==0
}
fn drow(code:u64,length:u64,start:u64,stop:u64,ra:u32,rn:u32)->DiagRow {
    DiagRow{code_a:code,msg_a:code+%1,msg_b:code+%2,help_a:code+%2,end:code+%length,start,stop,ra,rn}
}
fn rel(a:u64,b:u64,start:u64,stop:u64)->RelRow {RelRow{a,b,start,stop}}
fn bytes(inout rows:Diags) {
    rows.text.push(65u8);rows.text.push(66u8);rows.text.push(67u8);
    rows.text.push(65u8);rows.text.push(66u8);rows.text.push(67u8);
    rows.text.push(65u8);rows.text.push(90u8);rows.text.push(67u8);
}
fn eq_rows()->Diags {
    let mut rows=diags_new();bytes(inout rows);
    rows.rel.push(rel(0,1,8,9));rows.rel.push(rel(3,4,8,9));
    rows.rel.push(rel(3,4,7,9));rows.rel.push(rel(3,4,8,10));
    rows.rel.push(rel(3,4,8,9));rows.rel.push(rel(3,4,8,10));
    rows
}
fn equality_observe(c:u64)->bool {
    let rows=eq_rows();
    let a=drow(0,3,10,12,0,1);
    if c==0 {return same_rewind(in rows,a,drow(3,3,10,12,1,1));}
    if c==1 {return !same_rewind(in rows,a,drow(3,3,11,12,1,1));}
    if c==2 {return !same_rewind(in rows,a,drow(3,3,10,13,1,1));}
    if c==3 {return !same_rewind(in rows,a,drow(3,3,10,12,1,0));}
    if c==4 {return !same_rewind(in rows,a,drow(3,2,10,12,1,1));}
    if c==5 {return !same_rewind(in rows,a,drow(3,3,10,12,2,1));}
    if c==6 {return !same_rewind(in rows,a,drow(3,3,10,12,3,1));}
    if c==7 {return !same_rewind(in rows,a,drow(6,3,10,12,1,1));}
    if c==8 {return !same_rewind(in rows,a,drow(3,3,10,12,99,1));}
    if c==9 {return !same_rewind(in rows,drow(0,3,10,12,99,1),drow(3,3,10,12,1,1));}
    if c==10 {return !same_rewind(in rows,a,drow(9,3,10,12,1,1));}
    if c==11 {return same_rewind(in rows,drow(0,3,10,12,0,0),drow(3,3,10,12,99,0));}
    !same_rewind(in rows,drow(0,3,10,12,0,2),drow(3,3,10,12,4,2))
}
fn source_base()->Diags {
    let mut rows=diags_new();bytes(inout rows);
    rows.rows.push(drow(0,3,10,12,0,1));
    rows.rel.push(rel(0,1,8,9));
    rows
}
fn append_row(inout rows:Diags,code:u64,length:u64,start:u64,stop:u64,anchor:u64,finish:u64) {
    let ra=wrapping_u32(rows.rel.len());
    rows.rel.push(rel(code,code+%1,anchor,finish));
    rows.rows.push(drow(code,length,start,stop,ra,1));
}
fn label(in rows:Diags,i:u64)->RelRow {rows.rel.try_get(i).unwrap_or(rel(0,0,0,0))}
fn normalize_observe(c:u64)->bool {
    let low=shifts();let mut rows=source_base();
    if c==0||c==1||c==2||c==3||c==4||c==5||c==6||c==7 {
        if c==0 {append_row(inout rows,3,3,110,112,108,109);}
        else if c==1 {append_row(inout rows,3,3,210,212,208,209);}
        else if c==2 {append_row(inout rows,3,3,110,113,108,109);}
        else if c==3 {append_row(inout rows,3,3,110,112,107,109);}
        else if c==4 {append_row(inout rows,6,3,110,112,108,109);}
        else if c==5 {append_row(inout rows,3,2,110,112,108,109);}
        else if c==6 {append_row(inout rows,3,3,10,12,8,9);}
        else {append_row(inout rows,3,3,130,132,128,129);}
    } else if c==8 {
        rows.rows.clear();rows.rel.clear();
        append_row(inout rows,0,3,110,112,108,109);
        append_row(inout rows,3,3,210,212,208,209);
    } else if c==9 {
        rows.rows.clear();rows.rel.clear();
        append_row(inout rows,0,3,110,112,108,109);
        append_row(inout rows,3,3,10,12,8,9);
    } else if c==10 {
        append_row(inout rows,3,3,110,112,108,109);
        append_row(inout rows,6,3,210,212,208,209);
    } else if c==11 {
        // Two related labels must both be normalized, and count difference
        // prevents this report from matching the original.
        rows.rel.push(rel(3,4,108,109));rows.rel.push(rel(4,5,106,107));
        rows.rows.push(drow(3,3,110,112,1,2));
    } else if c==12 {
        rows.rows.push(drow(3,3,110,112,1,0));
    } else {
        append_row(inout rows,6,3,210,212,208,209);
        append_row(inout rows,3,3,110,112,108,109);
    }
    source_rows(in low,inout rows);
    if rows.text.len()!=9 || rows.text.try_get(7)!=Some(90u8) {return false;}
    if c==0||c==1||c==8 {
        return rows.len()==1 && rows.row(0).start==10 && rows.row(0).stop==12 &&
            label(in rows,1).start==8 && label(in rows,1).stop==9 &&
            label(in rows,1).a==3 && label(in rows,1).b==4;
    }
    if rows.len()!=2 || rows.row(0).start!=10 || rows.row(0).code_a!=0 {return false;}
    let second=rows.row(1);
    if c==7 {return second.start==40 && second.stop==42 && label(in rows,1).start==38 && label(in rows,1).stop==39;}
    if c==10||c==13 {return second.code_a==6 && second.start==10 && second.stop==12 && rows.rel.len()==3 && label(in rows,2).start==8 && label(in rows,2).stop==9;}
    if second.start!=10 || second.code_a!=(if c==4 {6}else{3}) {return false;}
    if c==2 {return second.stop==13 && label(in rows,1).start==8;}
    if c==3 {return second.stop==12 && label(in rows,1).start==7 && label(in rows,1).stop==9;}
    if c==5 {return second.end==5 && label(in rows,1).start==8;}
    if c==11 {return second.rn==2 && label(in rows,1).start==8 && label(in rows,2).start==6 && label(in rows,2).stop==7;}
    if c==12 {return second.rn==0 && rows.rel.len()==1;}
    second.stop==12 && label(in rows,1).start==8 && label(in rows,1).stop==9
}
fn main()->i32 {
    for c in 0..SHIFT_CASES {if !shift_observe(c){return wrapping_i32(c+%1);}}
    for c in 0..EQUALITY_CASES {if !equality_observe(c){return wrapping_i32(c+%10);}}
    for c in 0..NORMALIZE_CASES {if !normalize_observe(c){return wrapping_i32(c+%50);}}
    42
}
```

## Mutation expectations

Apply each independent production source substitution to a separate
fixture copy. Check, build, and emit the actual mutated source. Its
listed concrete observer should return false, and the original observer
theorem should be rejected by the kernel. The changed observer equation
with `some false` should hold with the same `replayFuel` under Option.

- `span_start`: `shift_observe(1)`.
  Original production fragment:
  ```vesper
  pos >= span.start && pos < span.stop
  ```
  Mutated fragment:
  ```vesper
  pos > span.start && pos < span.stop
  ```

- `span_stop`: `shift_observe(4)`.
  Original production fragment:
  ```vesper
  pos >= span.start && pos < span.stop
  ```
  Mutated fragment:
  ```vesper
  pos >= span.start && pos <= span.stop
  ```

- `span_first`: `shift_observe(2)`.
  Original production fragment:
  ```vesper
  return span.shift;
  ```
  Mutated fragment:
  ```vesper
  if span.shift != 100 {return span.shift;}
  ```

- `primary_start`: `equality_observe(1)`.
  Original production fragment:
  ```vesper
  if a.start != b.start
          || a.stop != b.stop
  ```
  Mutated fragment:
  ```vesper
  if a.stop != b.stop
  ```

- `primary_stop`: `equality_observe(2)`.
  Original production fragment:
  ```vesper
  || a.stop != b.stop
          || a.rn != b.rn
  ```
  Mutated fragment:
  ```vesper
  || a.rn != b.rn
  ```

- `related_count`: `equality_observe(3)`.
  Original production fragment:
  ```vesper
  || a.rn != b.rn
  ```
  Mutated fragment:
  ```vesper
  || false
  ```

- `text_length`: `equality_observe(4)`.
  Original production fragment:
  ```vesper
  || (a.end -% a.code_a) != (b.end -% b.code_a)
  ```
  Mutated fragment:
  ```vesper
  || false
  ```

- `related_start`: `equality_observe(5)`.
  Original production fragment:
  ```vesper
  left.start != right.start || left.stop != right.stop
  ```
  Mutated fragment:
  ```vesper
  left.stop != right.stop
  ```

- `related_stop`: `equality_observe(6)`.
  Original production fragment:
  ```vesper
  left.start != right.start || left.stop != right.stop
  ```
  Mutated fragment:
  ```vesper
  left.start != right.start
  ```

- `text_bytes`: `equality_observe(7)`.
  Original production fragment:
  ```vesper
  if rows.text.try_get(add(a.code_a, i)) != rows.text.try_get(add(b.code_a, i))
  ```
  Mutated fragment:
  ```vesper
  if false
  ```

- `missing_rel`: `equality_observe(8)`.
  Original production fragment:
  ```vesper
  let Option::Some(right) = rows.rel.try_get(add(w(b.ra), i)) else {
              return false;
          };
  ```
  Mutated fragment:
  ```vesper
  let right = rows.rel.try_get(add(w(b.ra), i)).unwrap_or(left);
  ```

- `rel_tail`: `equality_observe(12)`.
  Original production fragment:
  ```vesper
  for i in 0..w(a.rn)
  ```
  Mutated fragment:
  ```vesper
  for i in 0..(if a.rn > 1 {1u64}else{w(a.rn)})
  ```

- `primary_shift`: `normalize_observe(0)`.
  Original production fragment:
  ```vesper
  d.start = d.start -% shift;
  ```
  Mutated fragment:
  ```vesper
  d.start = d.start;
  ```

- `stop_shift`: `normalize_observe(0)`.
  Original production fragment:
  ```vesper
  d.stop = d.stop -% shift;
  ```
  Mutated fragment:
  ```vesper
  d.stop = d.stop;
  ```

- `label_start`: `normalize_observe(0)`.
  Original production fragment:
  ```vesper
  label.start = label.start -% shift;
  ```
  Mutated fragment:
  ```vesper
  label.start = label.start;
  ```

- `label_stop`: `normalize_observe(0)`.
  Original production fragment:
  ```vesper
  label.stop = label.stop -% shift;
  ```
  Mutated fragment:
  ```vesper
  label.stop = label.stop;
  ```

- `drop_generated`: `normalize_observe(2)`.
  Original production fragment:
  ```vesper
  if !duplicate {
              kept.push(d);
  ```
  Mutated fragment:
  ```vesper
  if !duplicate && shift == 0 {
              kept.push(d);
  ```

- `always_keep`: `normalize_observe(0)`.
  Original production fragment:
  ```vesper
  if !duplicate {
              kept.push(d);
  ```
  Mutated fragment:
  ```vesper
  if true {
              kept.push(d);
  ```

- `duplicate_or`: `normalize_observe(13)`.
  Original production fragment:
  ```vesper
  duplicate = duplicate || same_rewind(in rows, d, prev);
  ```
  Mutated fragment:
  ```vesper
  duplicate = same_rewind(in rows, d, prev);
  ```

- `unshifted_drop`: `normalize_observe(6)`.
  Original production fragment:
  ```vesper
  if shift != 0 {
              d.start
  ```
  Mutated fragment:
  ```vesper
  if true {
              d.start
  ```

- `skip_rel_tail`: `normalize_observe(11)`.
  Original production fragment:
  ```vesper
  for j in 0..w(d.rn)
  ```
  Mutated fragment:
  ```vesper
  for j in 0..(if d.rn > 1 {1u64}else{w(d.rn)})
  ```

## Public checker controls

The valid generic latest-checkpoint commit case should produce 42.
A stale use in one or two region instances of the same generic body
should yield one E0796 at the same original source span, with its
related rewind span. Two distinct source-use sites must remain
distinct, both in a generic body and an ordinary function. Source
coordinates are byte offsets in the original fixture, rather than
the instance copies. These public cases are independently executable
checker controls, not a general theorem about all callers.

### generic_valid: 42

```vesper
fn value[r: Region]() -> u64 eff [r: Region] {let m=r.checkpoint();let v=r.box(21u64);r.commit(sink m);r.get(v)}
fn main()->u64 {region a {let x=value[a: Region]();region b {x+%value[b: Region]()}}}
```

### single_generic_stale: E0796 one source occurrence

```vesper
fn stale[r: Region]() -> u64 eff [r: Region] {let m=r.checkpoint();let v=r.box(21u64);r.rewind(sink m);r.get(v)}
fn main()->u64 {region a {stale[a: Region]()}}
```

### two_generic_stale: E0796 one source occurrence

```vesper
fn stale[r: Region]() -> u64 eff [r: Region] {let m=r.checkpoint();let v=r.box(21u64);r.rewind(sink m);r.get(v)}
fn main()->u64 {region a {let x=stale[a: Region]();region b {x+%stale[b: Region]()}}}
```

### generic_distinct_stale: E0796 two distinct source occurrences

```vesper
fn stale[r: Region]() -> u64 eff [r: Region] {let m=r.checkpoint();let v=r.box(21u64);r.rewind(sink m);let x=r.get(v);x+%r.get(v)}
fn main()->u64 {region a {let x=stale[a: Region]();region b {x+%stale[b: Region]()}}}
```

### plain_stale: E0796 two distinct source occurrences

```vesper
fn main()->u64 {region a {let m=a.checkpoint();let v=a.box(21u64);a.rewind(sink m);let x=a.get(v);x+%a.get(v)}}
```
