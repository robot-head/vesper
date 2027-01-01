# Native range certification correspondence

[sequence_loans.ves](src/sequence_loans.ves) establishes static
half-open range candidates for the private native slice descriptor
ABI. The caller in [sequence.ves](src/sequence.ves) additionally
checks `range.end <= minimum` and that the receiver root equals the
sequence owner before appending a CertifiedRange. The downstream private view-loan admission predicate consumes those
certified ranges. This proof covers the actual endpoint derivation
and range assembly, not the general control-flow or sequence length
analysis that establishes the caller's facts.

## Premises and results

The projection retains actual flat instruction, path, operand and
tag tables, with original row defaults and SourceOffset-to-Raw
normalization. The scalar-kind, sequence-operation and raise
decisions must agree with the compiler's real classifications.
All instruction and operand intervals and indices are valid,
finite and nonwrapping. The supplied exact length table must
agree with preceding sequence-state analysis. The caller's
minimum-length invariant and receiver/owner identity must hold
for allocation and access validity; they are inputs here, not
proved by the range derivation.

The unsigned literal proof covers the actual decoder, including
the high-limb and literal-kind checks. Actual backward traversal
examines the latest matching definition before the requested
coordinate, skipping only nonmatching rows; its finite trace
proof covers both a match and the block floor. A matched
definition declines when its scalar kind is not U64 or it is
fallible, decodes an appropriately shaped literal, or scans the
full exact-length table to the first matching destination.
The actual plain-read alias path follows a completed
`immutable_source` lookup to an earlier instruction or refuses
the sentinel. Exact emitted alias-registration and mutable-root
refusal branches show that the binding is not replaced after
a second binding, mutable read or non-shared root use. The alias-step theorem resumes at the actual earlier instruction
coordinate and the finite backward definition trace cannot skip a
matching row. This is not a recursive correctness theorem for every
alias chain or globally inferred binding/CFG edge.

The actual `proven_range` entry decodes both tagged endpoint
arguments and returns a range with precisely the resolved ordered
endpoints, conditional on the emitted endpoint lookups completing.
Missing arguments or endpoints and reversed intervals decline.
The conditional caller-bound theorem establishes that the
additional end<=minimum check, given minimum<=length, implies
every point of that half-open interval is below length. It is an
arithmetic consequence of the actual call-site guard, not
extraction of the full surrounding sequence state machine.
The emitted Option fuel equations count source blocks, not
instruction time or unrestricted termination.

## Source projection

For the Vesper unit whose Lean module is `RangeCertExtract`, copy
the following declarations from the current sources in order:

- `CALL_COUNT`, `CALL_ARGUMENTS`, `ARGUMENT_WORDS`,
  `PLAIN_READ_WORDS`, `READ_PATH`, `READ_PROJECTIONS`,
  `ARGUMENT_VALUE`, `ARGUMENT_ROOT` from [call_graph](src/call_graph.ves);
  `READ_PASS`, `ARGUMENT_PATH` from [native](src/native.ves);
  `NO_VALUE` from native-backend scalar.
- `NONE32`, `NONE64` from place-ir-lower AST;
  `ARGUMENTS`, `STACK_PROBE_INTERVAL` from native-backend x86_64;
  `SPILL_SLOT_BYTES`, `MAX_ARGUMENTS` from native-backend scalar.
- `Op`, `Term` from Place IR codes; `TyPass` from check-data
  types; `ScalarKind` from [abi](src/abi.ves).
- `BlockRow`, `InstRow`, `PathRow` from Place IR;
  `StaticRange` from sequence;
  `add`, `inc`, `n32`, `w` from check-data util.
- `Tag`, `Pat`, `Lit` from Place IR codes; `SequenceOp`,
  `SequenceArgument` from sequence; `KnownLength` from sequence_loans.
- `PREDICATED_ARGS`, `ARGUMENT_LIMIT` from sequence;
  `BIND_PATTERN` from native; `PATTERN_HEADER_WORDS` from patterns;
  `BIND_NAME` from native; `LITERAL_WORDS` from patterns;
  `LITERAL_LOW`, `LITERAL_HIGH` from [integer_bounds](src/integer_bounds.ves);
  `BYTE_BITS`, `WORD_BITS`, `DWORD_BITS`, `QWORD_BITS`,
  `ALL_REGISTER_BITS` from native-backend x86_64.

Use these decoded records and accessors:

```vesper
struct Program {
    ops: ChunkSeq[u64],
    tags: ChunkSeq[u8],
    insts: ChunkSeq[InstRow],
    blocks: ChunkSeq[BlockRow],
    paths: ChunkSeq[PathRow],
}
impl Program {
    pub fn tag(in self, i: u64) -> u8 {
        let mut kind: u8 = 0;
        if let Option::Some(x) = self.tags.try_get(i) {
            kind = x;
        }
        if kind == Tag::SourceOffset {
            Tag::Raw
        } else {
            kind
        }
    }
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
struct L {
    program: Program,
    scalar: ChunkSeq[u8],
    raised: bool,
    sequence_kinds: ChunkSeq[Option[u8]],
}
fn scalar_kind(in low: L, ty: u32) -> u8 {
    low.scalar.try_get(w(ty)).unwrap_or(ScalarKind::Unsupported)
}
fn is_raise(in low: L, inst: InstRow) -> bool { low.raised }
fn sequence_op(in low: L, inst: InstRow) -> Option[u8] {
    low.sequence_kinds.try_get(w(inst.dest)).unwrap_or(Option::None)
}
```

Copy, in order, the actual `call_arity`, `call_argument`,
`argument_root` from call_graph; `is_private_slice`,
`is_stack_sequence`, `is_private_sequence`, `is_borrowed_bytes`,
`is_float`, `abi_width`, `is_integer`, `is_signed` from abi;
`literal_bits`, `low_bits_mask`, `sign_bit` from integer_bounds;
`sequence_argument` from sequence; and `plain_read`, `shared_root`,
`immutable_source`, `endpoint`, `proven_range` from sequence_loans.
Their decision bodies are unchanged. Append the fixture below to
that unit. The real emitted module contains both the decision
routines and 30 concrete controls; the fixture returns 42 on
evaluator, JIT and Linux x86-64 native execution.

```vesper
fn word(inout p: Program, value: u64, tag: u8) {
    p.ops.push(value); p.tags.push(tag);
}
fn emit_inst(inout p: Program, op: u8, dest: u32, ty: u32, fallible: u64, start: u64) -> InstRow {
    let row = InstRow { dest, ty, s0: 0, s1: 0, has_token: 0, tin: 0, tout: 0, fallible, op, a: start, n: p.ops.len() -% start };
    p.insts.push(row); row
}
fn literal(inout p: Program, dest: u32, ty: u32, fallible: u64, kind: u64, bits: u64, high: u64) {
    let start = p.ops.len();
    word(inout p, kind, Tag::Raw); word(inout p, bits, Tag::Raw); word(inout p, high, Tag::Raw);
    let _ = emit_inst(inout p, Op::Const, dest, ty, fallible, start);
}
fn binding(inout p: Program, name: u32, source: u64, op: u8) {
    let start = p.ops.len();
    word(inout p, source, Tag::Value); word(inout p, Pat::Bind, Tag::Raw);
    word(inout p, 0, Tag::Raw); word(inout p, 0, Tag::Raw); word(inout p, w(name), Tag::Name);
    let _ = emit_inst(inout p, op, 0, 1, 0, start);
}
fn read(inout p: Program, name: u32, dest: u32, pass: u64, path: u64) {
    let start = p.ops.len();
    word(inout p, w(name), Tag::Name); word(inout p, path, Tag::Path);
    word(inout p, pass, Tag::Raw); word(inout p, 0, Tag::Raw);
    let _ = emit_inst(inout p, Op::Read, dest, 1, 0, start);
}
fn root_use(inout p: Program, c: u64) {
    let start = p.ops.len();
    let is_seq = c == 13 || c == 14;
    word(inout p, 0, if is_seq { Tag::Pool } else { Tag::Name }); word(inout p, 1, Tag::Raw);
    word(inout p, if c == 12 { TyPass::Inout } else { TyPass::In }, Tag::Raw);
    word(inout p, 10, Tag::Value);
    word(inout p, 101, if c == 14 { Tag::Name } else { Tag::OptName });
    word(inout p, 0, Tag::Path);
    if !is_seq { word(inout p, 0, Tag::Raw); word(inout p, 0, Tag::Raw); }
    let _ = emit_inst(inout p, if is_seq { Op::Seq } else { Op::Call }, 0, 1, 0, start);
}
fn case_observe(c: u64) -> bool {
    let mut p = Program { ops: ChunkSeq::new[u64](), tags: ChunkSeq::new[u8](), insts: ChunkSeq::new[InstRow](), blocks: ChunkSeq::new[BlockRow](), paths: ChunkSeq::new[PathRow]() };
    p.paths.push(PathRow { a: 0, n: 0 }); p.paths.push(PathRow { a: 0, n: 1 });
    literal(inout p, 10, 1, 0, Lit::Int, if c == 24 { u64::MAX } else { 2 }, 0);
    literal(inout p, 11, if c == 3 { 2 } else { 1 }, if c == 4 { 1 } else { 0 }, if c == 5 { Lit::Float } else { Lit::Int }, if c == 1 { 1 } else if c == 24 { u64::MAX } else { 4 }, if c == 2 { 1 } else { 0 });
    binding(inout p, 100, 10, if c == 28 { Op::Unit } else { Op::Bind });
    if c == 8 {
        binding(inout p, 100, 11, Op::Bind);
    } else if c == 9 || c == 29 {
        read(inout p, 100, 30, if c == 9 { TyPass::Inout } else { TyPass::In }, 0);
    } else if c == 10 || c == 27 {
        let start = p.ops.len();
        word(inout p, 100, if c == 27 { Tag::SourceOffset } else { Tag::Name });
        let _ = emit_inst(inout p, Op::Write, 0, 1, 0, start);
    } else if c >= 11 && c <= 14 {
        root_use(inout p, c);
    } else if c == 26 {
        literal(inout p, 10, 1, 0, Lit::Int, 3, 0);
    } else {
        let start = p.ops.len(); let _ = emit_inst(inout p, Op::Unit, 0, 1, 0, start);
    }
    read(inout p, 100, 12, if c == 15 { TyPass::Inout } else { TyPass::In }, if c == 16 { 1 } else { 0 });
    let start = p.ops.len(); let _ = emit_inst(inout p, Op::Seq, 13, 1, 0, start);
    binding(inout p, 101, 12, Op::Bind);
    read(inout p, 101, 14, TyPass::In, 0);
    let before = p.insts.len();
    let start = p.ops.len();
    word(inout p, 0, Tag::Pool); word(inout p, 3, Tag::Raw);
    word(inout p, TyPass::In, Tag::Raw); word(inout p, 1, Tag::Value); word(inout p, 0, Tag::OptName); word(inout p, 0, Tag::Path);
    let lo = if (c >= 7 && c <= 16) || c >= 27 { 14 } else { 10 };
    let hi = if c >= 17 && c <= 20 { 13 } else { 11 };
    word(inout p, TyPass::Sink, Tag::Raw); word(inout p, lo, if c == 21 { Tag::Raw } else { Tag::Value }); word(inout p, 0, Tag::OptName); word(inout p, 0, Tag::Path);
    word(inout p, TyPass::Sink, Tag::Raw); word(inout p, hi, Tag::Value); word(inout p, 0, if c == 22 { Tag::Raw } else { Tag::OptName }); word(inout p, 0, Tag::Path);
    let mut inst = emit_inst(inout p, Op::Seq, 50, 1, 0, start);
    if c == 23 { inst.n = inst.n -% 1; }
    let mut scalar = ChunkSeq::new[u8](); scalar.push(0); scalar.push(ScalarKind::U64); scalar.push(ScalarKind::I64);
    let mut kinds = ChunkSeq::new[Option[u8]]();
    for j in 0..14 { kinds.push(if j == 13 { Option::Some(SequenceOp::Length) } else { Option::None }); }
    let low = L { program: p, scalar, raised: false, sequence_kinds: kinds };
    let block = BlockRow { ha: 0, hn: 0, i0: if c == 25 { 1 } else { 0 }, ic: before, term: Term::Unreachable, ta: 0, tn: 0 };
    let mut facts = ChunkSeq::new[KnownLength]();
    if c == 19 { facts.push(KnownLength { dest: 99, value: 87 }); }
    if c != 18 {
        facts.push(KnownLength { dest: 13, value: if c == 20 { 2 } else { 4 } });
        if c == 20 { facts.push(KnownLength { dest: 13, value: 4 }); }
    }
    let result = proven_range(in low, block, if c == 6 { 1 } else { before }, inst, in facts);
    let accepts = c == 0 || c == 7 || c == 11 || c == 13 || c == 17 || c == 19 || c == 20 || c == 24 || c == 26 || c == 27 || c == 29;
    match result {
        Option::Some(range) => accepts
            && range.start == (if c == 24 { u64::MAX } else if c == 26 { 3 } else { 2 })
            && range.end == (if c == 24 { u64::MAX } else if c == 20 { 2 } else { 4 }),
        Option::None => !accepts,
    }
}
fn main() -> i32 {
    for c in 0..30 {
        if !case_observe(c) { return wrapping_i32(c +% 1); }
    }
    42
}
```

Each independent substitution changes its corresponding concrete
kernel observation and rejects the original projected native
fixture at the indicated first failing case.

| Source substitution | Expected native case |
| --- | ---: |
| Accept reversed endpoints | 2 |
| Ignore the literal high limb | 3 |
| Ignore endpoint scalar kind | 4 |
| Ignore endpoint fallibility | 5 |
| Permit duplicate binding | 9 |
| Permit inout name read | 10 |
| Permit direct write of alias | 11 |
| Permit mutable call root | 13 |
| Permit projected alias read | 17 |
| Select an unrelated length fact | 20 |
| Ignore endpoint value-tag requirement | 22 |
| Ignore truncated argument row | 24 |
| Scan before the current block floor | 26 |
| Treat SourceOffset provenance as a name | 28 |

## Actual source boundary controls

The following alias-literal, exact length and shared read examples
return 42 and their independently emitted Lean modules satisfy
`Vesper.main = 42` in the kernel. The overlap example is rejected
with E0301 by source checking. The rebound example is accepted
by source check/evaluator/JIT but the pinned native build declines
with E0301. That conservative native restriction is not removed
or claimed solved by this scope-limited proof.

### alias literal

```vesper
fn update(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(0); v.push(8);
    let mid = 2u64; let split = mid;
    let r = update(inout v[0..split], inout v[split..4]);
    if v.try_get(1) == Option::Some(7) && v.try_get(3) == Option::Some(8) { r } else { 0 }
}
```

### length bound

```vesper
fn update(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(0); v.push(8);
    let end = v.len();
    let r = update(inout v[0..2], inout v[2..end]);
    if v.try_get(1) == Option::Some(7) && v.try_get(3) == Option::Some(8) { r } else { 0 }
}
```

### shared read

```vesper
fn update(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn identity(x: u64) -> u64 { x }
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(0); v.push(8);
    let m = 2u64; let ignored = identity(m);
    let r = update(inout v[0..m], inout v[m..4]);
    r
}
```

### overlap literals

```vesper
fn update(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(0); v.push(8);
    let a = 3u64; let b = 1u64;
    update(inout v[0..a], inout v[b..4])
}
```

### rebound

```vesper
fn update(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0, 20); let q = b.try_set(0, 22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main() -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(0); v.push(8);
    let mut m = 2u64; m = 3;
    update(inout v[0..m], inout v[m..4])
}
```
