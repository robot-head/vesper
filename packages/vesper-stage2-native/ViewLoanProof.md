# Private native slice-loan admission correspondence

[sequence_loans.ves](src/sequence_loans.ves) supplies the private
native ABI call admission rule for word and element slice descriptors
in [native.ves](src/native.ves). This proof uses the actual emitted
`disjoint_view_call`, its half-open `separate` predicate, and its
real candidate scan and push continuation. The compiler-independent
[LoanCoverage model](../../lean/LoanCoverage.lean) treats a more general
source loan relation; this file connects the actual native admission
predicate to a specific element and byte nonoverlap consequence.

## Premises and limits

The proof projects decoded Place IR and lowering AST tables into their
flat records. Word and row lookups preserve original absence
defaults and optional root encoding. The supplied scalar-kind table
and raise flag must agree with the real native classifier and
call-resolution decision. Certified ranges and frame region-owner
facts are supplied by preceding analysis; their correctness is an
explicit premise, not proved by the admission function. Where
arithmetic describes a real memory address, the descriptor and
bounds are valid, lengths/offsets fit the machine word, and both
ranges have the same valid owner/base/stride. Distinct owner identity
must imply separate owners under the actual private ABI; the source
comparison alone does not establish this. No proof of arbitrary
native/foreign pointer safety, temporal lifetime or all source loan
checking follows.

For the same owner where either loan writes, the emitted separation
predicate accepts two known valid half-open intervals exactly when
there is no element that belongs to both (`actual_separation`).
Empty ranges and touching endpoints are allowed. Two shared loans
or different owners are accepted; where either writes, same-owner
unknown ranges are conservatively refused. With one valid common
owner/base/stride, the byte-address consequence follows for offsets
strictly below the stride and no machine address wrap.

The emitted candidate entry screens the complete earlier-loan prefix.
It refuses at the first nonseparate row, or appends exactly one loan
and resumes the actual outer argument loop after checking every
earlier row. The pairwise invariant is preserved by that append
under a pairwise existing prefix. The finite fuel equations count
actual emitted blocks, not instruction estimates. The whole call
admission observation exercises argument modes, target, type/arity
and effect constraints, certified ranges, region-owner fallbacks,
formal forwarding and all earlier loans. Those complete calls are
concrete controls; the universal source theorem is the finite
candidate scan and pair preservation, not arbitrary full compiler
or machine execution.

## Source projection

For the Vesper unit whose emitted Lean module is `ViewLoanExtract`,
copy declarations in this order from current native sources:

- `CALL_COUNT`, `CALL_ARGUMENTS`, `ARGUMENT_WORDS`,
  `PLAIN_READ_WORDS`, `READ_PATH`, `READ_PROJECTIONS`,
  `ARGUMENT_VALUE`, `ARGUMENT_ROOT` from [call_graph](src/call_graph.ves);
  `READ_PASS`, `ARGUMENT_PATH` from native;
  `NO_VALUE` from native-backend scalar.
- `NONE32`, `NONE64` from place-ir-lower AST;
  `ARGUMENTS`, `STACK_PROBE_INTERVAL` from native-backend x86_64;
  `SPILL_SLOT_BYTES`, `MAX_ARGUMENTS` from native-backend scalar.
  The original constant expression for the argument limit is retained.
- `Op`, `Term` from [Place IR codes](../vesper-place-ir/src/codes.ves);
  `TyPass` from [check-data types](../vesper-check-data/src/types.ves);
  `ScalarKind` from [abi](src/abi.ves).
- `FnRow`, `BlockRow`, `InstRow`, `PathRow` from
  [Place IR](../vesper-place-ir/src/lib.ves);
  `FnR`, `Pm` from [lowering AST](../vesper-place-ir-lower/src/ast.ves);
  `StaticRange`, `ViewSlot` from [sequence](src/sequence.ves);
  `CertifiedRange`, `CallLoan` from sequence_loans;
  `add`, `inc`, `n32`, `w` from [check-data util](../vesper-check-data/src/util.ves).

Use these projected records and accessors:

```vesper
struct Program {
    ops: ChunkSeq[u64],
    insts: ChunkSeq[InstRow],
    blocks: ChunkSeq[BlockRow],
    paths: ChunkSeq[PathRow],
}
impl Program {
    pub fn op(in self, i: u64) -> u64 {
        self.ops.try_get(i).unwrap_or(0)
    }

    pub fn inst(in self, i: u64) -> InstRow {
        match self.insts.try_get(i) {
            Option::Some(x) => x,
            Option::None => InstRow {
                dest: 0,
                ty: 0,
                s0: 0,
                s1: 0,
                has_token: 0,
                tin: 0,
                tout: 0,
                fallible: 0,
                op: Op::Unit,
                a: 0,
                n: 0,
            },
        }
    }

    pub fn block(in self, i: u64) -> BlockRow {
        match self.blocks.try_get(i) {
            Option::Some(x) => x,
            Option::None =>
                BlockRow { ha: 0, hn: 0, i0: 0, ic: 0, term: Term::Unreachable, ta: 0, tn: 0 },
        }
    }

    pub fn path(in self, i: u64) -> PathRow {
        match self.paths.try_get(i) {
            Option::Some(x) => x,
            Option::None => PathRow { a: 0, n: 0 },
        }
    }
}
struct Ast {
    fns: ChunkSeq[FnR],
    pms: ChunkSeq[Pm],
    fn_by_key: ChunkSeq[u32],
}
impl Ast {
    pub fn fn_index(in self, key: u32) -> u64 {
        if key == NONE32 {
            return NONE64;
        }
        let entry = self.fn_by_key.try_get(w(key)).unwrap_or(0);
        if entry == 0 { NONE64 } else { w(entry -% 1) }
    }

    pub fn function(in self, i: u64) -> FnR {
        match self.fns.try_get(i) {
            Option::Some(row) => row,
            Option::None => FnR {
                key: 0,
                name: 0,
                has_body: false,
                constant: false,
                fip: false,
                body: NONE64,
                param_start: 0,
                param_count: 0,
                result: 0,
                effects: 0,
                generic_start: 0,
                generic_count: 0,
                cap_start: 0,
                cap_count: 0,
                owner: 0,
                ext_start: 0,
                ext_count: 0,
            },
        }
    }

    pub fn param(in self, i: u64) -> Pm {
        match self.pms.try_get(i) {
            Option::Some(row) => row,
            Option::None => Pm {
                name: 0,
                pass: 0,
                lent_inout: false,
                proj_start: 0,
                proj_count: 0,
                ty: 0,
                s0: 0,
                s1: 0,
            },
        }
    }
}
struct Types { empty_row: u32 }
struct Ctx { types: Types }
struct L {
    ast: Ast,
    program: Program,
    ctx: Ctx,
    scalar: ChunkSeq[u8],
    raised: bool,
}
fn scalar_kind(in low: L, ty: u32) -> u8 {
    low.scalar.try_get(w(ty)).unwrap_or(ScalarKind::Unsupported)
}
fn is_raise(in low: L, inst: InstRow) -> bool { low.raised }
struct SequenceFrame {
    subslices: ChunkSeq[CertifiedRange],
    views: ChunkSeq[ViewSlot],
}
impl SequenceFrame {
    pub fn region_view_owner(in self, dest: u32) -> Option[u64] {
        match self.view(dest) {
            Option::Some(slot) => slot.region_owner,
            Option::None => Option::None,
        }
    }

    fn view(in self, dest: u32) -> Option[ViewSlot] {
        for i in 0..self.views.len() {
            if let Option::Some(slot) = self.views.try_get(i) {
                if slot.dest == dest {
                    return Option::Some(slot);
                }
            }
        }
        Option::None
    }
}
```

Then copy, in order, actual `call_arity`, `call_argument`,
`argument_root` from call_graph, `is_private_slice` from abi,
and `range_at`, `plain_read`, `separate`, `disjoint_view_call`,
`formal_read` from sequence_loans without changing their bodies.
Append the following fixture to that unit. The emitted module
contains both source routines and concrete observations. The fixture
returns 42 on the evaluator, JIT and Linux x86-64 native execution.

```vesper
fn fn_row(start: u64, count: u64, body: bool, effects: u32) -> FnR {
    FnR { key: 0, name: 0, has_body: body, constant: false, fip: false, body: 0, param_start: start, param_count: count, result: 0, effects, generic_start: 0, generic_count: 0, cap_start: 0, cap_count: 0, owner: 0, ext_start: 0, ext_count: 0 }
}
fn param(name: u32, pass: u8, ty: u32) -> Pm {
    Pm { name, pass, lent_inout: false, proj_start: 0, proj_count: 0, ty, s0: 0, s1: 0 }
}
fn inst_row(op: u8, dest: u32, a: u64, n: u64) -> InstRow {
    InstRow { dest, ty: 1, s0: 0, s1: 0, has_token: 0, tin: 0, tout: 0, fallible: 0, op, a, n }
}
fn certified(dest: u32, owner: u32, start: u64, end: u64) -> CertifiedRange {
    CertifiedRange { dest, owner, range: StaticRange { start, end } }
}
fn main_observe(c: u64) -> bool {
    let formal = c >= 20 && c <= 25;
    let count: u64 = if c == 26 || c == 27 { 3 } else { 2 };
    let mut pass1: u8 = 1;
    let mut pass2: u8 = 1;
    if c == 4 { pass1 = 0; pass2 = 0; }
    if c == 10 { pass2 = 2; }
    if c == 16 || c == 18 || c == 19 { pass1 = 0; }
    let ty1: u32 = if c >= 16 && c <= 19 { 2 } else { 1 };
    let mut ops = ChunkSeq::new[u64]();
    ops.push(if c == 14 { 99 } else { 0 });
    ops.push(count);
    ops.push(if c == 9 { 0 } else { widen_u64(pass1) }); ops.push(5); ops.push(if formal { 11 } else { 0 }); ops.push(0);
    ops.push(widen_u64(pass2)); ops.push(6); ops.push(if formal { if c == 21 { 11 } else { 12 } } else { 0 }); ops.push(if c == 11 { 1 } else { 0 });
    if count == 3 { ops.push(1); ops.push(7); ops.push(0); ops.push(0); }
    ops.push(0); ops.push(0);
    let body_words = ops.len();
    ops.push(10); ops.push(if c == 25 { 1 } else { 0 }); ops.push(if c == 23 { 0 } else { 1 }); ops.push(0);
    ops.push(if c == 21 { 10 } else { 11 }); ops.push(0); ops.push(1); ops.push(0);
    let mut program = Program { ops, insts: ChunkSeq::new[InstRow](), blocks: ChunkSeq::new[BlockRow](), paths: ChunkSeq::new[PathRow]() };
    program.insts.push(inst_row(Op::Read, 5, body_words, 4));
    program.insts.push(inst_row(Op::Read, if c == 22 { 99 } else { 6 }, body_words +% 4, 4));
    program.blocks.push(BlockRow { ha: 0, hn: 0, i0: 0, ic: 2, term: Term::Unreachable, ta: 0, tn: 0 });
    program.paths.push(PathRow { a: 0, n: 0 });
    program.paths.push(PathRow { a: 0, n: 1 });
    let mut ast = Ast { fns: ChunkSeq::new[FnR](), pms: ChunkSeq::new[Pm](), fn_by_key: ChunkSeq::new[u32]() };
    ast.fns.push(fn_row(0, count, c != 12, if c == 13 { 1 } else { 0 }));
    ast.fn_by_key.push(1);
    ast.pms.push(param(30, pass1, ty1)); ast.pms.push(param(31, pass2, 1));
    if count == 3 { ast.pms.push(param(32, 1, 1)); }
    ast.pms.push(param(10, if c == 24 { 0 } else { 1 }, 1)); ast.pms.push(param(11, 1, 1));
    let mut scalar = ChunkSeq::new[u8](); scalar.push(0); scalar.push(ScalarKind::WordSlice);
    scalar.push(if c == 18 { ScalarKind::WordSequence } else if c == 19 { ScalarKind::Function } else { ScalarKind::U64 });
    let low = L { ast, program, ctx: Ctx { types: Types { empty_row: 0 } }, scalar, raised: false };
    let mut frame = SequenceFrame { subslices: ChunkSeq::new[CertifiedRange](), views: ChunkSeq::new[ViewSlot]() };
    frame.subslices.push(certified(5, 7, 0, 2));
    if c < 5 || c > 8 {
        let start: u64 = if c == 1 || c == 3 || c == 4 { 1 } else if c == 2 { 1 } else { 2 };
        let end: u64 = if c == 2 { 1 } else { 4 };
        frame.subslices.push(certified(6, if c == 3 { 9 } else { 7 }, start, end));
    } else if c != 8 {
        frame.views.push(ViewSlot { dest: 6, offset: 0, region_owner: Option::Some(if c == 5 { 8 } else if c == 6 { 10 } else { 0 }), range: Option::None });
    }
    if count == 3 {
        frame.subslices.push(certified(7, 7, if c == 26 { 0 } else { 4 }, if c == 26 { 1 } else { 6 }));
    }
    let caller = fn_row(count, 2, true, 0);
    let row = FnRow { name: 0, ha: 0, hn: 0, b0: 0, bc: 1, ta: 0, tn: 0 };
    let inst = inst_row(Op::Call, 9, 0, if c == 15 { body_words -% 1 } else { body_words });
    disjoint_view_call(in low, caller, row, inst, in frame)
}
fn main() -> i32 {
    for i in 0..28 {
        let expected = i == 0 || i == 2 || i == 3 || i == 4 || i == 6 || i == 16 || i == 20 || i == 27;
        if main_observe(i) != expected { return wrapping_i32(i +% 1); }
    }
    42
}
```

The concrete kernel observations name each of the 28 cases, including
the third-argument conflict with the first but not the last loan.
Each individual source mutation changes a concrete kernel observation
and rejects the native fixture at the indicated first failing case.

| Source substitution | Expected native case |
| --- | ---: |
| Reverse-oriented touching comparison made strict | 1 |
| Omit empty interval exemptions | 3 |
| Omit distinct-owner exemption | 4 |
| Omit shared-only exemption | 5 |
| Accept unknown same-owner range | 6 |
| Ignore zero region-owner sentinel | 8 |
| Ignore argument versus declared mode | 10 |
| Ignore missing callee body | 13 |
| Ignore nonempty callee effects | 14 |
| Ignore mode on formal read | 24 |
| Check only last prior loan instead of full prefix | 27 |

## Actual source consumers

The positive examples each return 42 in source execution and actual
native lowering; their independently emitted Lean modules have
`Vesper.main = 42` kernel theorems. The two refusals below are
source checker E0301 cases: an overlapping writable pair and a
conservatively refused empty interior subrange. The latter is not
a contradiction with the private ABI predicate, which accepts
an explicitly certified empty interval. Do not weaken the front
end based on this backend lemma.

### split

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64]();
    v.push(0); v.push(7); v.push(0); v.push(8);
    let sum = put_two(inout v[0..2], inout v[2..4]);
    if v.try_get(1) == Option::Some(7) && v.try_get(3) == Option::Some(8) { sum } else { 0 }
}
```

### separate

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut a = ChunkSeq::new[u64](); let mut b = ChunkSeq::new[u64]();
    a.push(0); b.push(0);
    put_two(inout a[0..1], inout b[0..1])
}
```

### forward

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn forward(inout a: Slice[u64], inout b: Slice[u64]) -> u64 { put_two(inout a, inout b) }
pub fn main() -> u64 {
    let mut a = ChunkSeq::new[u64](); let mut b = ChunkSeq::new[u64](); a.push(0); b.push(0);
    forward(inout a[0..1], inout b[0..1])
}
```

### Overlapping writable (source refusal)

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64]();
    v.push(0); v.push(7); v.push(0); v.push(8);
    let sum = put_two(inout v[0..2], inout v[1..3]);
    if v.try_get(1) == Option::Some(7) && v.try_get(3) == Option::Some(8) { sum } else { 0 }
}
```

### shared

```vesper
fn sum(in a: Slice[u64], in b: Slice[u64]) -> u64 { a.try_get(1).unwrap_or(0) +% b.try_get(0).unwrap_or(0) }
pub fn main() -> u64 { let mut v = ChunkSeq::new[u64](); v.push(0); v.push(21); v.push(1); sum(in v[0..2], in v[1..3]) }
```

### Empty interior (source refusal)

```vesper
fn sum(inout a: Slice[u64], inout b: Slice[u64]) -> u64 { if a.len() == 0 { let q = b.try_set(0, 42); b.try_get(0).unwrap_or(0) } else { 0 } }
pub fn main() -> u64 { let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); sum(inout v[1..1], inout v[0..2]) }
```
