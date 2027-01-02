# Box credit and destination plan correspondence

Chapter 1 items 7 and 18 (#7802). This standalone exact-source replay connects the Place IR Box-credit label and trailer readers to the scalar codegen plan. It covers finite complete state observations of reuse destinations, credit-slot deduplication, join transfer publication, and malformed-input refusals. It complements source ownership and native Box-flow evidence; it does not prove that the producer generates complete or consistent credit records, that a credit identifies an actual live pointer, that a join occurs at runtime, or full allocation-free, temporal safety or `@fip` correctness.

## Exact production closure

- `packages/vesper-place-ir/src/box_slots.ves` (`3a5f1daf0352d6d2892f8ed99833337f8754cbf6`)
- `packages/vesper-place-ir/src/lib.ves` (`2dfd7966f04bdb8c96cf72cea35e07a09c0e3814`)
- `packages/vesper-place-ir/src/codes.ves` (`03af8da6cb8447d87e71614c7be5ad04132e18d9`)
- `packages/vesper-check-data/src/names.ves` (`8bde4f8a97050bcb9151284790bc189de0183145`)
- `packages/vesper-check-data/src/util.ves` (`f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`)
- `packages/vesper-codegen-scalar/src/fip.ves` (`5c8b2299ed42f3c76b3cce4738898f81c6f171cd`)

The fixture copies the full actual `call_destination`, `part`, `number` and `box_credit`, actual `Names` byte and prefix access, full `Program` row shapes/readers, and actual `BoxPlan::empty/slot/intern/destination/scan/prepare` and `after_slots`. Fixture-only constructors supply raw name storage (the label has neighboring sentinel bytes) and trailer words plus a controlled Fip instruction. There is no replacement for a production parser or plan body and no assumed name-spelling oracle.

For interpretation as a valid compiler representation, supplied name spans must be complete and nonwrapping, containing the selected bytes within the backing table. Trailer offset/word counts, block indices, operation and pool indices must correspond to the function and fit their declared widths. The call slot section contains a count and complete five-word rows, followed by join groups, three-word join heads and three-word source records. The full scan independently validates lengths, kinds and predecessor bounds; a refusal can leave the actual already-collected credit/transfer prefix, and does not establish transactional rollback. The first matching call row determines the destination even if a later row is invalid; the full planner may reject that trailer. The label reader accepts all three checked decimal magnitudes, returns only bind/index, and rejects any trailing bytes. `number`'s cursor and accumulator on failure are also observed (including a first overflowing digit left unconsumed). Repeated credits select the first slot and repeated valid source records publish repeated transfers. Raw malformed records are exercised as boundary controls, not as language-valid programs.

The direct Lean equations cover 42 complete actual label observations, 62 actual trailer/slot/transfer-plan observations, and 15 full prepare observations with the controlled Fip labels. The independent expected vectors use the raw label grammar with decimal magnitude bounds, prefix/cursor state and a direct ordered scan of the supplied trailer sections. These are finite kernel replays of the actual emitted source functions, not universally quantified parser/plan correctness or the full compiler path.

## Replay

Use official bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Save the complete fixture below as scratch `Main.ves`. Expected: check JSON no diagnostics; evaluator/JIT/native entry returns 42, while a rejected observation returns its case index plus 100.

For compact replay retain all definitions before the first `// case 0:`, the complete case_0 function and `fn main()->u64 {if case_0(){42}else{100}}` as scratch `Compact.ves`. With the scratch directory in Lean's module search path:

```
vesper emit Compact.ves --emit lean -o Extract.lean
lean -o Extract.olean Extract.lean
lean BoxCreditPlanDirectProof.lean
```

Each complete observation must kernel-check; the named fuel is a finite replay allowance. Permitted axioms are standard Lean logical axioms only, not `sorryAx`.

## Actual source mutation controls

Apply one substitution to the exact named production function, leaving independent expected observations unchanged. The full source native replay must reject at the case shown. The compact case-specific source must admit normal Lean emission. These are source mutation controls, not independent mutated kernel proofs.

| Production function | Original | Substitute | Rejecting case |
| --- | --- | --- | --- |
| `call_destination` | `f.tn == 0` | `f.tn == 1` | 82 |
| `call_destination` | `f.tn > p.ops.len() -% f.ta` | `f.tn >= p.ops.len() -% f.ta` | 42 |
| `call_destination` | `p.op(f.ta) > (f.tn -% 1) / CALL_SLOT_WORDS` | `p.op(f.ta) >= (f.tn -% 1) / CALL_SLOT_WORDS` | 42 |
| `call_destination` | `p.op(at) == dest` | `p.op(at) != dest` | 46 |
| `call_destination` | `FORWARD_SLOT => BoxDestination::ForwardCell` | `FORWARD_SLOT => BoxDestination::FreshCell` | 46 |
| `call_destination` | `bind: p.op(add(at, CALL_BIND))` | `bind: p.op(add(at, CALL_INDEX))` | 50 |
| `call_destination` | `index: p.op(add(at, CALL_INDEX))` | `index: p.op(add(at, CALL_BIND))` | 50 |
| `call_destination` | `_ => BoxDestination::InvalidCell` | `_ => BoxDestination::ForwardCell` | 88 |
| `part` | `bytes.try_get(i) != Option::Some(names.byte(label, pos))` | `bytes.try_get(i) == Option::Some(names.byte(label, pos))` | 0 |
| `part` | `pos = inc(pos);` | `pos = pos;` | 0 |
| `number` | `value = 0;` | `value = 1;` | 0 |
| `number` | `digit < DIGIT_ZERO \|\| digit > DIGIT_NINE` | `digit <= DIGIT_ZERO \|\| digit > DIGIT_NINE` | 0 |
| `number` | `digit < DIGIT_ZERO \|\| digit > DIGIT_NINE` | `digit < DIGIT_ZERO \|\| digit >= DIGIT_NINE` | 2 |
| `number` | `value > (MAX_WORD -% n) / DECIMAL_RADIX` | `value >= (MAX_WORD -% n) / DECIMAL_RADIX` | 2 |
| `number` | `value > (MAX_WORD -% n) / DECIMAL_RADIX` | `false` | 9 |
| `number` | `value = add(value *% DECIMAL_RADIX, n);` | `value = add(value *% DECIMAL_RADIX, 0);` | 1 |
| `number` | `start != pos` | `start == pos` | 0 |
| `box_credit` | `&& pos == names.size(label)` | `&& pos <= names.size(label)` | 23 |
| `box_credit` | `in REUSE_INDEX)` | `in REUSE_SIZE)` | 0 |
| `box_credit` | `bind, index` | `bind: index, index: bind` | 1 |
| `slot` | `credit.bind == key.bind && credit.index == key.index` | `credit.bind == key.bind \|\| credit.index == key.index` | 62 |
| `slot` | `return i;` | `return 0;` | 62 |
| `intern` | `previous != ABSENT` | `previous == ABSENT` | 50 |
| `destination` | `BoxDestination::InvalidCell => ABSENT` | `BoxDestination::InvalidCell => FRESH` | 85 |
| `destination` | `BoxDestination::ForwardCell => CALLER` | `BoxDestination::ForwardCell => FRESH` | 46 |
| `scan` | `end > p.ops.len()` | `end >= p.ops.len()` | 42 |
| `scan` | `p.op(f.ta) > (end -% at) / CALL_SLOT_WORDS` | `p.op(f.ta) >= (end -% at) / CALL_SLOT_WORDS` | 42 |
| `scan` | `kind != FORWARD_SLOT` | `kind == FORWARD_SLOT` | 46 |
| `scan` | `if at >= end` | `if at > end` | 84 |
| `scan` | `p.op(at) >= f.bc` | `p.op(at) > f.bc` | 93 |
| `scan` | `n == 0 \|\| n > (end -% at) / JOIN_SOURCE_WORDS` | `n > (end -% at) / JOIN_SOURCE_WORDS` | 95 |
| `scan` | `predecessor >= f.bc` | `predecessor > f.bc` | 97 |
| `scan` | `from, to });` | `from: to, to: from });` | 62 |
| `scan` | `let to = self.intern(key);` | `let to = from;` | 62 |
| `prepare` | `self.scan(in p, f, true)` | `self.scan(in p, f, false)` | 111 |
| `prepare` | `if i.op == Op::Fip` | `if i.op != Op::Fip` | 104 |
| `prepare` | `Option::None => return false` | `Option::None => return true` | 107 |
| `prepare` | `let _ = self.intern(key);` | `let _ = key;` | 104 |

## Exact complete replay fixture

```vesper
pub enum Op: _ {
    Const = 0,
    Unit = 1,
    Read = 2,
    Bind = 3,
    Write = 4,
    Unary = 5,
    Binary = 6,
    Tuple = 7,
    Data = 8,
    Project = 9,
    Index = 10,
    Call = 11,
    Indirect = 12,
    Try = 13,
    Closure = 14,
    Handle = 15,
    Vector = 16,
    Tiled = 17,
    Seq = 18,
    Fip = 19,
    Loop = 20,
    Exit = 21,
    // The end of the scope of the bindings it names (a count, then the
    // names). Lowering writes it for a drop planner that releases there:
    // the `.vsys` handle drops (@vesper/ffi-drops) and the `Shared` handle
    // drops of a program that reads a count (@vesper/library-ir drops.ves).
    // The reader of those releases takes it out or reads it as `Unit`.
    ScopeEnd = 22,
}

pub enum Term: _ {
    Return = 0,
    Jump = 1,
    Branch = 2,
    Match = 3,
    Unreachable = 4,
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn inc(value: u64) -> u64 {
    value +% 1
}

pub fn u64_at(in seq: ChunkSeq[u64], i: u64) -> u64 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub copy struct FnRow {
    name: u32,
    // header words: ops[ha..ha+hn]
    ha: u64,
    hn: u64,
    // blocks[b0..b0+bc]
    b0: u64,
    bc: u64,
    // trailer words (the fip side tables): ops[ta..ta+tn]
    ta: u64,
    tn: u64,
}

pub copy struct BlockRow {
    // header words (tokens and params): ops[ha..ha+hn]
    ha: u64,
    hn: u64,
    // insts[i0..i0+ic]
    i0: u64,
    ic: u64,
    // terminator code and its words ops[ta..ta+tn]
    term: u8,
    ta: u64,
    tn: u64,
}

pub copy struct InstRow {
    dest: u32,
    ty: u32,
    s0: u64,
    s1: u64,
    has_token: u64,
    tin: u64,
    tout: u64,
    fallible: u64,
    op: u8,
    // operands: ops[a..a+n]
    a: u64,
    n: u64,
}

pub copy struct PoolRow {
    kind: u64,
    // the operation's `Debug` text (symbol 0 for an expression)
    label: u32,
}

pub copy struct PathRow {
    // path_syms[a..a+n]
    a: u64,
    n: u64,
}

pub struct Program {
    fns: ChunkSeq[FnRow],
    blocks: ChunkSeq[BlockRow],
    insts: ChunkSeq[InstRow],
    ops: ChunkSeq[u64],
    tags: ChunkSeq[u8],
    paths: ChunkSeq[PathRow],
    path_syms: ChunkSeq[u32],
    pool: ChunkSeq[PoolRow],
}

pub fn program_new() -> Program {
    Program {
        fns: ChunkSeq::new[FnRow](),
        blocks: ChunkSeq::new[BlockRow](),
        insts: ChunkSeq::new[InstRow](),
        ops: ChunkSeq::new[u64](),
        tags: ChunkSeq::new[u8](),
        paths: ChunkSeq::new[PathRow](),
        path_syms: ChunkSeq::new[u32](),
        pool: ChunkSeq::new[PoolRow](),
    }
}

impl Program {
    pub fn block(in self, i: u64) -> BlockRow {
        match self.blocks.try_get(i) {
            Option::Some(x) => x,
            Option::None =>
                BlockRow { ha: 0, hn: 0, i0: 0, ic: 0, term: Term::Unreachable, ta: 0, tn: 0 },
        }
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
    pub fn pool_row(in self, i: u64) -> PoolRow {
        match self.pool.try_get(i) {
            Option::Some(x) => x,
            Option::None => PoolRow { kind: 0, label: 0 },
        }
    }
    pub fn op(in self, i: u64) -> u64 {
        u64_at(in self.ops, i)
    }
}

pub struct Names {
    text: ChunkSeq[u8],
    starts: ChunkSeq[u64],
    hashes: ChunkSeq[u64],
    slots: ChunkSeq[u32],
    mask: u64,
}

impl Names {
    pub fn has_prefix(in self, sym: u32, in bytes: Slice[u8]) -> bool {
        let start = self.start(sym);
        let len = self.end(sym) -% start;
        if len < bytes.len() {
            return false;
        }
        let text = self.text.as_slice();
        for i in 0..bytes.len() {
            let mut actual: u8 = 0;
            if let Option::Some(x) = text.try_get(start +% i) {
                actual = x;
            }
            let mut expected: u8 = 0;
            if let Option::Some(x) = bytes.try_get(i) {
                expected = x;
            }
            if actual != expected {
                return false;
            }
        }
        true
    }
    pub fn start(in self, sym: u32) -> u64 {
        if let Option::Some(v) = self.starts.try_get(widen_u64(sym)) {
            return v;
        }
        0
    }
    pub fn end(in self, sym: u32) -> u64 {
        if let Option::Some(v) = self.starts.try_get(widen_u64(sym) +% 1) {
            return v;
        }
        0
    }
    pub fn size(in self, sym: u32) -> u64 {
        self.end(sym) -% self.start(sym)
    }
    pub fn byte(in self, sym: u32, i: u64) -> u8 {
        let start = self.start(sym);
        match self.text.try_get(start +% i) {
            Option::Some(b) => b,
            Option::None => 0,
        }
    }
}

pub const CALL_SLOT_WORDS: u64 = 5;

pub const FORWARD_SLOT: u64 = 0;

pub const REUSE_SLOT: u64 = 1;

pub const CALL_BIND: u64 = 2;

pub const CALL_INDEX: u64 = 3;

pub const REUSE_PREFIX: Str = "BoxReuse { bind_dest: ";

const REUSE_INDEX: Str = ", slot_index: ";

const REUSE_SIZE: Str = ", size: ";

const REUSE_END: Str = " }";

const DIGIT_ZERO: u8 = 48;

const DIGIT_NINE: u8 = 57;

const DECIMAL_RADIX: u64 = 10;

const MAX_WORD: u64 = 18446744073709551615;

pub copy struct BoxCredit {
    bind: u64,
    index: u64,
}

pub copy enum BoxDestination {
    FreshCell,
    ForwardCell,
    ReuseCellAt(BoxCredit),
    InvalidCell,
}

pub fn call_destination(in p: Program, f: FnRow, dest: u64) -> BoxDestination {
    if f.tn == 0 {
        return BoxDestination::FreshCell;
    }
    if f.ta >= p.ops.len()
        || f.tn > p.ops.len() -% f.ta
        || p.op(f.ta) > (f.tn -% 1) / CALL_SLOT_WORDS
    {
        return BoxDestination::InvalidCell;
    }
    for i in 0..p.op(f.ta) {
        let at = add(inc(f.ta), i *% CALL_SLOT_WORDS);
        if p.op(at) == dest {
            return match p.op(inc(at)) {
                FORWARD_SLOT => BoxDestination::ForwardCell,
                REUSE_SLOT => BoxDestination::ReuseCellAt(BoxCredit {
                    bind: p.op(add(at, CALL_BIND)),
                    index: p.op(add(at, CALL_INDEX)),
                }),
                _ => BoxDestination::InvalidCell,
            };
        }
    }
    BoxDestination::FreshCell
}

fn part(in names: Names, label: u32, inout pos: u64, in expected: Str) -> bool {
    let bytes = expected.as_bytes();
    for i in 0..bytes.len() {
        if pos >= names.size(label) || bytes.try_get(i) != Option::Some(names.byte(label, pos)) {
            return false;
        }
        pos = inc(pos);
    }
    true
}

fn number(in names: Names, label: u32, inout pos: u64, inout value: u64) -> bool {
    let start = pos;
    value = 0;
    while pos < names.size(label) {
        let digit = names.byte(label, pos);
        if digit < DIGIT_ZERO || digit > DIGIT_NINE {
            break;
        }
        let n = widen_u64(digit -% DIGIT_ZERO);
        if value > (MAX_WORD -% n) / DECIMAL_RADIX {
            return false;
        }
        value = add(value *% DECIMAL_RADIX, n);
        pos = inc(pos);
    }
    start != pos
}

pub fn box_credit(in names: Names, label: u32) -> Option[BoxCredit] {
    let mut pos: u64 = 0;
    let mut bind: u64 = 0;
    let mut index: u64 = 0;
    let mut size: u64 = 0;
    if part(in names, label, inout pos, in REUSE_PREFIX)
        && number(in names, label, inout pos, inout bind)
        && part(in names, label, inout pos, in REUSE_INDEX)
        && number(in names, label, inout pos, inout index)
        && part(in names, label, inout pos, in REUSE_SIZE)
        && number(in names, label, inout pos, inout size)
        && part(in names, label, inout pos, in REUSE_END)
        && pos == names.size(label)
    {
        return Option::Some(BoxCredit { bind, index });
    }
    Option::None
}

pub const JOIN_COUNT: u64 = 2;

pub const JOIN_GROUP_WORDS: u64 = 2;

pub const JOIN_HEAD_WORDS: u64 = 3;

pub const JOIN_SOURCE_WORDS: u64 = 3;

const ABSENT: u64 = 18446744073709551615;

pub const CALLER: u64 = ABSENT - 1;

pub const FRESH: u64 = ABSENT - 2;

pub copy struct BoxTransfer {
    predecessor: u64,
    from: u64,
    to: u64,
}

pub struct BoxPlan {
    credits: ChunkSeq[BoxCredit],
    transfers: ChunkSeq[BoxTransfer],
}

fn credit_at(in p: Program, at: u64) -> BoxCredit {
    BoxCredit { bind: p.op(at), index: p.op(inc(at)) }
}

impl BoxPlan {
    pub fn empty() -> BoxPlan {
        BoxPlan { credits: ChunkSeq::new[BoxCredit](), transfers: ChunkSeq::new[BoxTransfer]() }
    }
    pub fn slot(in self, key: BoxCredit) -> u64 {
        for i in 0..self.credits.len() {
            if let Option::Some(credit) = self.credits.try_get(i) {
                if credit.bind == key.bind && credit.index == key.index {
                    return i;
                }
            }
        }
        ABSENT
    }
    fn intern(inout self, key: BoxCredit) -> u64 {
        let previous = self.slot(key);
        if previous != ABSENT {
            return previous;
        }
        let index = self.credits.len();
        self.credits.push(key);
        index
    }
    pub fn destination(in self, in p: Program, f: FnRow, dest: u64) -> u64 {
        match call_destination(in p, f, dest) {
            BoxDestination::ForwardCell => CALLER,
            BoxDestination::ReuseCellAt(credit) => self.slot(credit),
            BoxDestination::FreshCell => FRESH,
            BoxDestination::InvalidCell => ABSENT,
        }
    }
    fn scan(inout self, in p: Program, f: FnRow, collect: bool) -> u64 {
        let end = add(f.ta, f.tn);
        if f.ta >= end || end > p.ops.len() {
            return ABSENT;
        }
        let mut at = inc(f.ta);
        if p.op(f.ta) > (end -% at) / CALL_SLOT_WORDS {
            return ABSENT;
        }
        for i in 0..p.op(f.ta) {
            let kind = p.op(inc(at));
            if kind == REUSE_SLOT {
                if collect {
                    let _ = self.intern(credit_at(in p, add(at, CALL_BIND)));
                }
            } else if kind != FORWARD_SLOT {
                return ABSENT;
            }
            at = add(at, CALL_SLOT_WORDS);
        }
        if at >= end {
            return ABSENT;
        }
        let groups = p.op(at);
        at = inc(at);
        for g in 0..groups {
            if add(at, JOIN_GROUP_WORDS) > end || p.op(at) >= f.bc {
                return ABSENT;
            }
            let count = p.op(inc(at));
            at = add(at, JOIN_GROUP_WORDS);
            for j in 0..count {
                if add(at, JOIN_HEAD_WORDS) > end {
                    return ABSENT;
                }
                let key = credit_at(in p, at);
                let n = p.op(add(at, JOIN_COUNT));
                at = add(at, JOIN_HEAD_WORDS);
                if n == 0 || n > (end -% at) / JOIN_SOURCE_WORDS {
                    return ABSENT;
                }
                for k in 0..n {
                    let predecessor = p.op(at);
                    if predecessor >= f.bc {
                        return ABSENT;
                    }
                    if collect {
                        let from = self.intern(credit_at(in p, inc(at)));
                        let to = self.intern(key);
                        self.transfers.push(BoxTransfer { predecessor, from, to });
                    }
                    at = add(at, JOIN_SOURCE_WORDS);
                }
            }
        }
        at
    }
    pub fn prepare(inout self, in p: Program, in names: Names, f: FnRow) -> bool {
        if f.tn != 0 && self.scan(in p, f, true) == ABSENT {
            return false;
        }
        for bi in f.b0..add(f.b0, f.bc) {
            let b = p.block(bi);
            for ii in b.i0..add(b.i0, b.ic) {
                let i = p.inst(ii);
                if i.op == Op::Fip {
                    let label = p.pool_row(p.op(i.a)).label;
                    if names.has_prefix(label, in REUSE_PREFIX.as_bytes()) {
                        match box_credit(in names, label) {
                            Option::Some(key) => {
                                let _ = self.intern(key);
                            },
                            Option::None => return false,
                        }
                    }
                }
            }
        }
        true
    }
}

pub fn after_slots(in p: Program, f: FnRow) -> u64 {
    let mut plan = BoxPlan::empty();
    plan.scan(in p, f, false)
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}


fn make_names(in text: ChunkSeq[u8]) -> Names {
    let mut bytes=ChunkSeq::new[u8]();
    bytes.push(255);
    bytes.extend(in text.as_slice());
    bytes.push(254);
    let mut starts=ChunkSeq::new[u64]();
    starts.push(0); starts.push(1); starts.push(text.len()+%1); starts.push(text.len()+%2);
    Names {text:bytes, starts, hashes:ChunkSeq::new[u64](), slots:ChunkSeq::new[u32](), mask:0}
}
fn observe_label(in raw: ChunkSeq[u8]) -> ChunkSeq[u64] {
    let names=make_names(in raw);
    let mut observed=ChunkSeq::new[u64]();
    match box_credit(in names,1) {
        Option::Some(c)=>{observed.push(1); observed.push(c.bind); observed.push(c.index);},
        Option::None=>{observed.push(0); observed.push(0); observed.push(0);},
    }
    let mut pos:u64=0;
    let p=part(in names,1,inout pos,in REUSE_PREFIX);
    observed.push(if p {1}else{0});
    observed.push(pos);
    let mut value:u64=987654321;
    let n=number(in names,1,inout pos,inout value);
    observed.push(if n {1}else{0});
    observed.push(pos);
    observed.push(value);
    observed
}
fn dump_plan(in plan: BoxPlan, inout observed: ChunkSeq[u64]) {
    observed.push(plan.credits.len());
    for c in plan.credits {observed.push(c.bind);observed.push(c.index);}
    observed.push(plan.transfers.len());
    for t in plan.transfers {observed.push(t.predecessor); observed.push(t.from); observed.push(t.to);}
}
fn make_f(in words: ChunkSeq[u64])->FnRow{
    FnRow{name:0,ha:0,hn:0,b0:0,bc:u64_at(in words,2),ta:u64_at(in words,0),tn:u64_at(in words,1)}
}
fn make_p(in words:ChunkSeq[u64])->Program {
    let mut p=program_new();
    for i in 4..words.len(){p.ops.push(u64_at(in words,i));}
    p
}
fn observe_plan(in words:ChunkSeq[u64])->ChunkSeq[u64]{
    let f=make_f(in words);
    let p=make_p(in words);
    let mut plan=BoxPlan::empty();
    let end=plan.scan(in p,f,true);
    let after=after_slots(in p,f);
    let dest=u64_at(in words,3);
    let mut obs=ChunkSeq::new[u64]();
    match call_destination(in p,f,dest){
        BoxDestination::FreshCell=>{obs.push(0);obs.push(0);obs.push(0);},
        BoxDestination::ForwardCell=>{obs.push(1);obs.push(0);obs.push(0);},
        BoxDestination::ReuseCellAt(c)=>{obs.push(2);obs.push(c.bind);obs.push(c.index);},
        BoxDestination::InvalidCell=>{obs.push(3);obs.push(0);obs.push(0);},
    }
    obs.push(end); obs.push(after); obs.push(plan.destination(in p,f,dest));
    dump_plan(in plan,inout obs);
    obs
}
fn observe_prepare(in words:ChunkSeq[u64],in raw:ChunkSeq[u8], opcode:u8)->ChunkSeq[u64] {
    let f=make_f(in words);
    let mut p=make_p(in words);
    let a=p.ops.len();
    p.ops.push(0);
    p.pool.push(PoolRow{kind:0,label:1});
    p.insts.push(InstRow{dest:0,ty:0,s0:0,s1:0,has_token:0,tin:0,tout:0,fallible:0,op:opcode,a,n:1});
    p.blocks.push(BlockRow{ha:0,hn:0,i0:0,ic:1,term:Term::Return,ta:0,tn:0});
    let names=make_names(in raw);
    let mut plan=BoxPlan::empty();
    let ok=plan.prepare(in p,in names,f);
    let mut obs=ChunkSeq::new[u64]();
    obs.push(if ok {1}else{0});
    obs.push(plan.destination(in p,f,u64_at(in words,3)));
    dump_plan(in plan,inout obs);
    obs
}
fn same_words(in a:ChunkSeq[u64], in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}

// case 0: label "BoxReuse { bind_dest: 0, slot_index: 0, size: 0 }"
fn case_0()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20302c20736c6f745f696e6465783a20302c2073697a653a2030207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("01000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3 }"
fn case_1()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("01000000000000000100000000000000020000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 2: label "BoxReuse { bind_dest: 18446744073709551615, slot_index: 18446744073709551615, size: 18446744073709551615 }"
fn case_2()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2031383434363734343037333730393535313631352c20736c6f745f696e6465783a2031383434363734343037333730393535313631352c2073697a653a203138343436373434303733373039353531363135207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("0100000000000000ffffffffffffffffffffffffffffffff0100000000000000160000000000000001000000000000002a00000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 3: label "BoxReuse { bind_dest: 18446744073709551615, slot_index: 0, size: 8 }"
fn case_3()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2031383434363734343037333730393535313631352c20736c6f745f696e6465783a20302c2073697a653a2038207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("0100000000000000ffffffffffffffff00000000000000000100000000000000160000000000000001000000000000002a00000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 4: label "BoxReuse { bind_dest: 0, slot_index: 18446744073709551615, size: 1 }"
fn case_4()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20302c20736c6f745f696e6465783a2031383434363734343037333730393535313631352c2073697a653a2031207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("01000000000000000000000000000000ffffffffffffffff01000000000000001600000000000000010000000000000017000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: label "BoxReuse { bind_dest: 0, slot_index: 0, size: 18446744073709551615 }"
fn case_5()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20302c20736c6f745f696e6465783a20302c2073697a653a203138343436373434303733373039353531363135207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("01000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: label "BoxReuse { bind_dest: 00042, slot_index: 0007, size: 000 }"
fn case_6()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2030303034322c20736c6f745f696e6465783a20303030372c2073697a653a20303030207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("01000000000000002a0000000000000007000000000000000100000000000000160000000000000001000000000000001b000000000000002a00000000000000");
    same_words(in actual,in expected)
}

// case 7: label "BoxReuse { bind_dest: 10, slot_index: 9, size: 20 }"
fn case_7()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2031302c20736c6f745f696e6465783a20392c2073697a653a203230207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("01000000000000000a00000000000000090000000000000001000000000000001600000000000000010000000000000018000000000000000a00000000000000");
    same_words(in actual,in expected)
}

// case 8: label "BoxReuse { bind_dest: 000000000000000000000000000000000000001, slot_index: 2, size: 3 }"
fn case_8()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a203030303030303030303030303030303030303030303030303030303030303030303030303030312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("0100000000000000010000000000000002000000000000000100000000000000160000000000000001000000000000003d000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 9: label "BoxReuse { bind_dest: 18446744073709551616, slot_index: 0, size: 0 }"
fn case_9()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2031383434363734343037333730393535313631362c20736c6f745f696e6465783a20302c2073697a653a2030207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000029000000000000009999999999999919");
    same_words(in actual,in expected)
}

// case 10: label "BoxReuse { bind_dest: 1, slot_index: 18446744073709551616, size: 0 }"
fn case_10()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a2031383434363734343037333730393535313631362c2073697a653a2030207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 11: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 18446744073709551616 }"
fn case_11()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a203138343436373434303733373039353531363136207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 12: label "BoxReuse { bind_dest: 999999999999999999999999999, slot_index: 0, size: 1 }"
fn case_12()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a203939393939393939393939393939393939393939393939393939392c20736c6f745f696e6465783a20302c2073697a653a2031207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000100000000000000160000000000000000000000000000002900000000000000ffffe7890423c78a");
    same_words(in actual,in expected)
}

// case 13: label "BoxReuse { bind_dest: , slot_index: 2, size: 3 }"
fn case_13()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a202c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000016000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: label "BoxReuse { bind_dest: 1, slot_index: , size: 3 }"
fn case_14()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a202c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 15: label "BoxReuse { bind_dest: 1, slot_index: 2, size:  }"
fn case_15()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a20207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 16: label "BoxReuse { bind_dest: -1, slot_index: 2, size: 3 }"
fn case_16()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a202d312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000016000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: label "BoxReuse { bind_dest: +1, slot_index: 2, size: 3 }"
fn case_17()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a202b312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000016000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: label "BoxReuse { bind_dest: 1x, slot_index: 2, size: 3 }"
fn case_18()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2031782c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 19: label "BoxReuse { bind_dest: 1  , slot_index: 2, size: 3 }"
fn case_19()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a203120202c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 20: label "BoxReuse { bind_dest: ９, slot_index: 2, size: 3 }"
fn case_20()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20efbc992c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000016000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: label "BoxReuse { bind_dest: 1, slot_index: ², size: 3 }"
fn case_21()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20c2b22c2073697a653a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 22: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3x }"
fn case_22()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a203378207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 23: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3 }x"
fn case_23()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d78");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 24: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3 } "
fn case_24()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d20");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 25: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3 }\n"
fn case_25()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d0a");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 26: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3 }\u0000"
fn case_26()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d00");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 27: label "BoxReuse { bind_dest: "
fn case_27()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000016000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 28: label "BoxReuse { bind_dest: 0"
fn case_28()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2030");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 29: label "BoxReuse { bind_dest: 18446744073709551616"
fn case_29()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a203138343436373434303733373039353531363136");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000000000000000000029000000000000009999999999999919");
    same_words(in actual,in expected)
}

// case 30: label "BoxReuse"
fn case_30()->bool {
    let raw=bytes_from_hex("426f785265757365");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 31: label ""
fn case_31()->bool {
    let raw=bytes_from_hex("");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 32: label "0"
fn case_32()->bool {
    let raw=bytes_from_hex("30");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 33: label "123x"
fn case_33()->bool {
    let raw=bytes_from_hex("31323378");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000003000000000000007b00000000000000");
    same_words(in actual,in expected)
}

// case 34: label "18446744073709551615"
fn case_34()->bool {
    let raw=bytes_from_hex("3138343436373434303733373039353531363135");
    let actual=observe_label(in raw);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001400000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 35: label "18446744073709551616"
fn case_35()->bool {
    let raw=bytes_from_hex("3138343436373434303733373039353531363136");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000000000009999999999999919");
    same_words(in actual,in expected)
}

// case 36: label "184467440737095516150"
fn case_36()->bool {
    let raw=bytes_from_hex("313834343637343430373337303935353136313530");
    let actual=observe_label(in raw);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 37: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3}"
fn case_37()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a20337d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 38: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3  }"
fn case_38()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a203320207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 39: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3 }\nother"
fn case_39()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d0a6f74686572");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 40: label "BoxReuse { bind_dest: 1, slot_index: 2, size: 3"
fn case_40()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 41: label "BoxReuse { bind_dest: 1, slot_index: 2, SIZE: 3 }"
fn case_41()->bool {
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2053495a453a2033207d");
    let actual=observe_label(in raw);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000001600000000000000010000000000000017000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 42: valid trailer 0 dest 7
fn case_42()->bool {
    let words=words_from_hex("000000000000000002000000000000000300000000000000070000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000002000000000000000200000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 43: valid trailer 0 dest 8
fn case_43()->bool {
    let words=words_from_hex("000000000000000002000000000000000300000000000000080000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000002000000000000000200000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 44: valid trailer 0 dest 0
fn case_44()->bool {
    let words=words_from_hex("000000000000000002000000000000000300000000000000000000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000002000000000000000200000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 45: valid trailer 0 dest 99
fn case_45()->bool {
    let words=words_from_hex("000000000000000002000000000000000300000000000000630000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000002000000000000000200000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 46: valid trailer 1 dest 7
fn case_46()->bool {
    let words=words_from_hex("0200000000000000070000000000000003000000000000000700000000000000df03000000000000e0030000000000000100000000000000070000000000000000000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("01000000000000000000000000000000000000000000000009000000000000000900000000000000feffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 47: valid trailer 1 dest 8
fn case_47()->bool {
    let words=words_from_hex("0200000000000000070000000000000003000000000000000800000000000000df03000000000000e0030000000000000100000000000000070000000000000000000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000009000000000000000900000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 48: valid trailer 1 dest 0
fn case_48()->bool {
    let words=words_from_hex("0200000000000000070000000000000003000000000000000000000000000000df03000000000000e0030000000000000100000000000000070000000000000000000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000009000000000000000900000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 49: valid trailer 1 dest 99
fn case_49()->bool {
    let words=words_from_hex("0200000000000000070000000000000003000000000000006300000000000000df03000000000000e0030000000000000100000000000000070000000000000000000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000009000000000000000900000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 50: valid trailer 2 dest 7
fn case_50()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000007000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d00000000000000030000000000000007000000000000000700000000000000000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 51: valid trailer 2 dest 8
fn case_51()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000008000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000007000000000000000700000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 52: valid trailer 2 dest 0
fn case_52()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000000000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000007000000000000000700000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 53: valid trailer 2 dest 99
fn case_53()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000063000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000007000000000000000700000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 54: valid trailer 3 dest 7
fn case_54()->bool {
    let words=words_from_hex("0200000000000000110000000000000003000000000000000700000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000003000000000000000000000000000000070000000000000000000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d00000000000000030000000000000013000000000000001300000000000000000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 55: valid trailer 3 dest 8
fn case_55()->bool {
    let words=words_from_hex("0200000000000000110000000000000003000000000000000800000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000003000000000000000000000000000000070000000000000000000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d00000000000000030000000000000013000000000000001300000000000000000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 56: valid trailer 3 dest 0
fn case_56()->bool {
    let words=words_from_hex("0200000000000000110000000000000003000000000000000000000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000003000000000000000000000000000000070000000000000000000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000013000000000000001300000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 57: valid trailer 3 dest 99
fn case_57()->bool {
    let words=words_from_hex("0200000000000000110000000000000003000000000000006300000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000003000000000000000000000000000000070000000000000000000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000013000000000000001300000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 58: valid trailer 4 dest 7
fn case_58()->bool {
    let words=words_from_hex("00000000000000000c00000000000000030000000000000007000000000000000200000000000000070000000000000000000000000000002d0000000000000003000000000000000000000000000000070000000000000001000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0100000000000000000000000000000000000000000000000c000000000000000c00000000000000feffffffffffffff0100000000000000630000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 59: valid trailer 4 dest 8
fn case_59()->bool {
    let words=words_from_hex("00000000000000000c00000000000000030000000000000008000000000000000200000000000000070000000000000000000000000000002d0000000000000003000000000000000000000000000000070000000000000001000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000c000000000000000c00000000000000fdffffffffffffff0100000000000000630000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 60: valid trailer 4 dest 0
fn case_60()->bool {
    let words=words_from_hex("00000000000000000c00000000000000030000000000000000000000000000000200000000000000070000000000000000000000000000002d0000000000000003000000000000000000000000000000070000000000000001000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000c000000000000000c00000000000000fdffffffffffffff0100000000000000630000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 61: valid trailer 4 dest 99
fn case_61()->bool {
    let words=words_from_hex("00000000000000000c00000000000000030000000000000063000000000000000200000000000000070000000000000000000000000000002d0000000000000003000000000000000000000000000000070000000000000001000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000c000000000000000c00000000000000fdffffffffffffff0100000000000000630000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 62: valid trailer 5 dest 7
fn case_62()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000000700000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000004000000000000000000000000000000090000000000000001000000000000002e00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000020000000000000000000000000000002e00000000000000030000000000000002000000000000002d000000000000000400000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d0000000000000003000000000000001e000000000000001e00000000000000000000000000000003000000000000002d0000000000000003000000000000002d0000000000000004000000000000002e0000000000000003000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 63: valid trailer 5 dest 8
fn case_63()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000000800000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000004000000000000000000000000000000090000000000000001000000000000002e00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000020000000000000000000000000000002e00000000000000030000000000000002000000000000002d000000000000000400000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d0000000000000004000000000000001e000000000000001e00000000000000010000000000000003000000000000002d0000000000000003000000000000002d0000000000000004000000000000002e0000000000000003000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 64: valid trailer 5 dest 0
fn case_64()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000000000000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000004000000000000000000000000000000090000000000000001000000000000002e00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000020000000000000000000000000000002e00000000000000030000000000000002000000000000002d000000000000000400000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000001e000000000000001e00000000000000fdffffffffffffff03000000000000002d0000000000000003000000000000002d0000000000000004000000000000002e0000000000000003000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 65: valid trailer 5 dest 99
fn case_65()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000006300000000000000df03000000000000e0030000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000004000000000000000000000000000000090000000000000001000000000000002e00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000020000000000000000000000000000002e00000000000000030000000000000002000000000000002d000000000000000400000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000001e000000000000001e00000000000000fdffffffffffffff03000000000000002d0000000000000003000000000000002d0000000000000004000000000000002e0000000000000003000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 66: valid trailer 6 dest 7
fn case_66()->bool {
    let words=words_from_hex("0000000000000000170000000000000003000000000000000700000000000000010000000000000007000000000000000100000000000000ffffffffffffffffffffffffffffffff0000000000000000010000000000000002000000000000000100000000000000ffffffffffffffffffffffffffffffff03000000000000000000000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000063000000000000005800000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0200000000000000ffffffffffffffffffffffffffffffff1500000000000000150000000000000000000000000000000200000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 67: valid trailer 6 dest 8
fn case_67()->bool {
    let words=words_from_hex("0000000000000000170000000000000003000000000000000800000000000000010000000000000007000000000000000100000000000000ffffffffffffffffffffffffffffffff0000000000000000010000000000000002000000000000000100000000000000ffffffffffffffffffffffffffffffff03000000000000000000000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000063000000000000005800000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000015000000000000001500000000000000fdffffffffffffff0200000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 68: valid trailer 6 dest 0
fn case_68()->bool {
    let words=words_from_hex("0000000000000000170000000000000003000000000000000000000000000000010000000000000007000000000000000100000000000000ffffffffffffffffffffffffffffffff0000000000000000010000000000000002000000000000000100000000000000ffffffffffffffffffffffffffffffff03000000000000000000000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000063000000000000005800000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000015000000000000001500000000000000fdffffffffffffff0200000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 69: valid trailer 6 dest 99
fn case_69()->bool {
    let words=words_from_hex("0000000000000000170000000000000003000000000000006300000000000000010000000000000007000000000000000100000000000000ffffffffffffffffffffffffffffffff0000000000000000010000000000000002000000000000000100000000000000ffffffffffffffffffffffffffffffff03000000000000000000000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000063000000000000005800000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000015000000000000001500000000000000fdffffffffffffff0200000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 70: valid trailer 7 dest 7
fn case_70()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000000700000000000000df03000000000000e00300000000000000000000000000000200000000000000000000000000000002000000000000000c000000000000000100000000000000020000000000000000000000000000000a00000000000000010000000000000001000000000000000b0000000000000001000000000000000c000000000000000200000000000000010000000000000002000000000000000c000000000000000100000000000000020000000000000001000000000000000d000000000000000300000000000000010000000000000001000000000000000c0000000000000002000000000000007b00000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000001d000000000000001d00000000000000fdffffffffffffff05000000000000000a0000000000000001000000000000000c0000000000000001000000000000000b0000000000000001000000000000000c0000000000000002000000000000000d0000000000000003000000000000000400000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000003000000000000000400000000000000");
    same_words(in actual,in expected)
}

// case 71: valid trailer 7 dest 8
fn case_71()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000000800000000000000df03000000000000e00300000000000000000000000000000200000000000000000000000000000002000000000000000c000000000000000100000000000000020000000000000000000000000000000a00000000000000010000000000000001000000000000000b0000000000000001000000000000000c000000000000000200000000000000010000000000000002000000000000000c000000000000000100000000000000020000000000000001000000000000000d000000000000000300000000000000010000000000000001000000000000000c0000000000000002000000000000007b00000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000001d000000000000001d00000000000000fdffffffffffffff05000000000000000a0000000000000001000000000000000c0000000000000001000000000000000b0000000000000001000000000000000c0000000000000002000000000000000d0000000000000003000000000000000400000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000003000000000000000400000000000000");
    same_words(in actual,in expected)
}

// case 72: valid trailer 7 dest 0
fn case_72()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000000000000000000000df03000000000000e00300000000000000000000000000000200000000000000000000000000000002000000000000000c000000000000000100000000000000020000000000000000000000000000000a00000000000000010000000000000001000000000000000b0000000000000001000000000000000c000000000000000200000000000000010000000000000002000000000000000c000000000000000100000000000000020000000000000001000000000000000d000000000000000300000000000000010000000000000001000000000000000c0000000000000002000000000000007b00000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000001d000000000000001d00000000000000fdffffffffffffff05000000000000000a0000000000000001000000000000000c0000000000000001000000000000000b0000000000000001000000000000000c0000000000000002000000000000000d0000000000000003000000000000000400000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000003000000000000000400000000000000");
    same_words(in actual,in expected)
}

// case 73: valid trailer 7 dest 99
fn case_73()->bool {
    let words=words_from_hex("02000000000000001c0000000000000003000000000000006300000000000000df03000000000000e00300000000000000000000000000000200000000000000000000000000000002000000000000000c000000000000000100000000000000020000000000000000000000000000000a00000000000000010000000000000001000000000000000b0000000000000001000000000000000c000000000000000200000000000000010000000000000002000000000000000c000000000000000100000000000000020000000000000001000000000000000d000000000000000300000000000000010000000000000001000000000000000c0000000000000002000000000000007b00000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000001d000000000000001d00000000000000fdffffffffffffff05000000000000000a0000000000000001000000000000000c0000000000000001000000000000000b0000000000000001000000000000000c0000000000000002000000000000000d0000000000000003000000000000000400000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000003000000000000000400000000000000");
    same_words(in actual,in expected)
}

// case 74: valid trailer 8 dest 7
fn case_74()->bool {
    let words=words_from_hex("0000000000000000090000000000000003000000000000000700000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000009000000000000000900000000000000fdffffffffffffff0100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 75: valid trailer 8 dest 8
fn case_75()->bool {
    let words=words_from_hex("0000000000000000090000000000000003000000000000000800000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000009000000000000000900000000000000fdffffffffffffff0100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 76: valid trailer 8 dest 0
fn case_76()->bool {
    let words=words_from_hex("0000000000000000090000000000000003000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("0200000000000000000000000000000000000000000000000900000000000000090000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 77: valid trailer 8 dest 99
fn case_77()->bool {
    let words=words_from_hex("0000000000000000090000000000000003000000000000006300000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000009000000000000000900000000000000fdffffffffffffff0100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 78: valid trailer 9 dest 7
fn case_78()->bool {
    let words=words_from_hex("02000000000000000f0000000000000003000000000000000700000000000000df03000000000000e0030000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000010000000000000000000000000000002d000000000000000300000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d00000000000000030000000000000011000000000000001100000000000000000000000000000001000000000000002d0000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 79: valid trailer 9 dest 8
fn case_79()->bool {
    let words=words_from_hex("02000000000000000f0000000000000003000000000000000800000000000000df03000000000000e0030000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000010000000000000000000000000000002d000000000000000300000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000011000000000000001100000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 80: valid trailer 9 dest 0
fn case_80()->bool {
    let words=words_from_hex("02000000000000000f0000000000000003000000000000000000000000000000df03000000000000e0030000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000010000000000000000000000000000002d000000000000000300000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000011000000000000001100000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 81: valid trailer 9 dest 99
fn case_81()->bool {
    let words=words_from_hex("02000000000000000f0000000000000003000000000000006300000000000000df03000000000000e0030000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000010000000000000000000000000000002d000000000000000300000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000011000000000000001100000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 82: boundary trailer 0
fn case_82()->bool {
    let words=words_from_hex("0000000000000000000000000000000003000000000000000700000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 83: boundary trailer 1
fn case_83()->bool {
    let words=words_from_hex("01000000000000000000000000000000030000000000000007000000000000006300000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 84: boundary trailer 2
fn case_84()->bool {
    let words=words_from_hex("00000000000000000100000000000000030000000000000007000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 85: boundary trailer 3
fn case_85()->bool {
    let words=words_from_hex("01000000000000000100000000000000030000000000000007000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 86: boundary trailer 4
fn case_86()->bool {
    let words=words_from_hex("000000000000000002000000000000000300000000000000070000000000000001000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 87: boundary trailer 5
fn case_87()->bool {
    let words=words_from_hex("00000000000000000800000000000000030000000000000007000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 88: boundary trailer 6
fn case_88()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000007000000000000000100000000000000070000000000000002000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 89: boundary trailer 7
fn case_89()->bool {
    let words=words_from_hex("00000000000000000c00000000000000030000000000000007000000000000000200000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000007000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d000000000000000300000000000000ffffffffffffffffffffffffffffffff000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 90: boundary trailer 8
fn case_90()->bool {
    let words=words_from_hex("00000000000000000600000000000000030000000000000007000000000000000100000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("02000000000000002d000000000000000300000000000000ffffffffffffffffffffffffffffffff000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 91: boundary trailer 9
fn case_91()->bool {
    let words=words_from_hex("00000000000000000200000000000000030000000000000007000000000000000000000000000000ffffffffffffffff");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 92: boundary trailer 10
fn case_92()->bool {
    let words=words_from_hex("0000000000000000030000000000000003000000000000000700000000000000000000000000000001000000000000000100000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 93: boundary trailer 11
fn case_93()->bool {
    let words=words_from_hex("00000000000000000400000000000000030000000000000007000000000000000000000000000000010000000000000003000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 94: boundary trailer 12
fn case_94()->bool {
    let words=words_from_hex("000000000000000005000000000000000300000000000000070000000000000000000000000000000100000000000000010000000000000001000000000000006300000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 95: boundary trailer 13
fn case_95()->bool {
    let words=words_from_hex("000000000000000007000000000000000300000000000000070000000000000000000000000000000100000000000000010000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 96: boundary trailer 14
fn case_96()->bool {
    let words=words_from_hex("000000000000000007000000000000000300000000000000070000000000000000000000000000000100000000000000010000000000000001000000000000002d0000000000000003000000000000000100000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 97: boundary trailer 15
fn case_97()->bool {
    let words=words_from_hex("00000000000000000a000000000000000300000000000000070000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000010000000000000003000000000000000b000000000000000200000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 98: boundary trailer 16
fn case_98()->bool {
    let words=words_from_hex("00000000000000000d000000000000000300000000000000070000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000020000000000000000000000000000000b00000000000000020000000000000003000000000000000c000000000000000200000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffdffffffffffffff02000000000000000b0000000000000002000000000000002d0000000000000003000000000000000100000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 99: boundary trailer 17
fn case_99()->bool {
    let words=words_from_hex("ffffffffffffffff02000000000000000300000000000000070000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 100: boundary trailer 18
fn case_100()->bool {
    let words=words_from_hex("0100000000000000ffffffffffffffff0300000000000000070000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 101: boundary trailer 19
fn case_101()->bool {
    let words=words_from_hex("0000000000000000020000000000000003000000000000000700000000000000ffffffffffffffff0000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 102: boundary trailer 20
fn case_102()->bool {
    let words=words_from_hex("00000000000000000c0000000000000003000000000000000800000000000000020000000000000007000000000000000200000000000000010000000000000002000000000000000000000000000000080000000000000001000000000000000300000000000000040000000000000000000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("020000000000000003000000000000000400000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 103: boundary trailer 21
fn case_103()->bool {
    let words=words_from_hex("00000000000000000d0000000000000003000000000000000700000000000000010000000000000007000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000050000000000000006000000000000000000000000000000");
    let actual=observe_plan(in words);
    let expected=words_from_hex("030000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 104: prepare 0
fn case_104()->bool {
    let words=words_from_hex("0000000000000000000000000000000001000000000000000700000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034352c20736c6f745f696e6465783a20332c2073697a653a2038207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000fdffffffffffffff01000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 105: prepare 1
fn case_105()->bool {
    let words=words_from_hex("0000000000000000000000000000000001000000000000000700000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034352c20736c6f745f696e6465783a20332c2073697a653a2038207d");
    let actual=observe_prepare(in words,in raw,0);
    let expected=words_from_hex("0100000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 106: prepare 2
fn case_106()->bool {
    let words=words_from_hex("0000000000000000000000000000000000000000000000000700000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034352c20736c6f745f696e6465783a20332c2073697a653a2038207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 107: prepare 3
fn case_107()->bool {
    let words=words_from_hex("0000000000000000000000000000000001000000000000000700000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20626164");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0000000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 108: prepare 4
fn case_108()->bool {
    let words=words_from_hex("0000000000000000000000000000000001000000000000000700000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20626164");
    let actual=observe_prepare(in words,in raw,0);
    let expected=words_from_hex("0100000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 109: prepare 5
fn case_109()->bool {
    let words=words_from_hex("0000000000000000000000000000000001000000000000000700000000000000");
    let raw=bytes_from_hex("426f785265757365207b");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000fdffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 110: prepare 6
fn case_110()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000007000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034352c20736c6f745f696e6465783a20332c2073697a653a2038207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 111: prepare 7
fn case_111()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000007000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034352c20736c6f745f696e6465783a20342c2073697a653a2038207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000000000000000000002000000000000002d0000000000000003000000000000002d0000000000000004000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 112: prepare 8
fn case_112()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000007000000000000000100000000000000070000000000000001000000000000002d00000000000000030000000000000000000000000000000000000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034352c20736c6f745f696e6465783a20332c2073697a653a203138343436373434303733373039353531363136207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0000000000000000000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 113: prepare 9
fn case_113()->bool {
    let words=words_from_hex("00000000000000001100000000000000030000000000000007000000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000003000000000000000000000000000000070000000000000000000000000000006300000000000000020000000000000000000000000000000000000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2039392c20736c6f745f696e6465783a20322c2073697a653a2038207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000000000000000000002000000000000002d000000000000000300000000000000630000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 114: prepare 10
fn case_114()->bool {
    let words=words_from_hex("0000000000000000170000000000000003000000000000000700000000000000010000000000000007000000000000000100000000000000ffffffffffffffffffffffffffffffff0000000000000000010000000000000002000000000000000100000000000000ffffffffffffffffffffffffffffffff03000000000000000000000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000063000000000000005800000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2031383434363734343037333730393535313631352c20736c6f745f696e6465783a2031383434363734343037333730393535313631352c2073697a653a2030207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("010000000000000000000000000000000200000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 115: prepare 11
fn case_115()->bool {
    let words=words_from_hex("0000000000000000170000000000000003000000000000000700000000000000010000000000000007000000000000000100000000000000ffffffffffffffffffffffffffffffff0000000000000000010000000000000002000000000000000100000000000000ffffffffffffffffffffffffffffffff03000000000000000000000000000000ffffffffffffffffffffffffffffffff01000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000063000000000000005800000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("010000000000000000000000000000000300000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000010000000000000002000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 116: prepare 12
fn case_116()->bool {
    let words=words_from_hex("00000000000000000700000000000000030000000000000007000000000000000100000000000000070000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0000000000000000ffffffffffffffff00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 117: prepare 13
fn case_117()->bool {
    let words=words_from_hex("00000000000000000c00000000000000030000000000000007000000000000000200000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a20312c20736c6f745f696e6465783a20322c2073697a653a2033207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0000000000000000000000000000000001000000000000002d0000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 118: prepare 14
fn case_118()->bool {
    let words=words_from_hex("00000000000000001c00000000000000030000000000000007000000000000000300000000000000070000000000000001000000000000002d0000000000000003000000000000000000000000000000080000000000000001000000000000002d0000000000000004000000000000000000000000000000090000000000000001000000000000002e00000000000000030000000000000000000000000000000100000000000000010000000000000001000000000000002d000000000000000300000000000000020000000000000000000000000000002e00000000000000030000000000000002000000000000002d000000000000000400000000000000");
    let raw=bytes_from_hex("426f785265757365207b2062696e645f646573743a2034362c20736c6f745f696e6465783a20332c2073697a653a2030207d");
    let actual=observe_prepare(in words,in raw,19);
    let expected=words_from_hex("0100000000000000000000000000000003000000000000002d0000000000000003000000000000002d0000000000000004000000000000002e0000000000000003000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

fn main()->u64 {
if !case_0(){return 100;}
if !case_1(){return 101;}
if !case_2(){return 102;}
if !case_3(){return 103;}
if !case_4(){return 104;}
if !case_5(){return 105;}
if !case_6(){return 106;}
if !case_7(){return 107;}
if !case_8(){return 108;}
if !case_9(){return 109;}
if !case_10(){return 110;}
if !case_11(){return 111;}
if !case_12(){return 112;}
if !case_13(){return 113;}
if !case_14(){return 114;}
if !case_15(){return 115;}
if !case_16(){return 116;}
if !case_17(){return 117;}
if !case_18(){return 118;}
if !case_19(){return 119;}
if !case_20(){return 120;}
if !case_21(){return 121;}
if !case_22(){return 122;}
if !case_23(){return 123;}
if !case_24(){return 124;}
if !case_25(){return 125;}
if !case_26(){return 126;}
if !case_27(){return 127;}
if !case_28(){return 128;}
if !case_29(){return 129;}
if !case_30(){return 130;}
if !case_31(){return 131;}
if !case_32(){return 132;}
if !case_33(){return 133;}
if !case_34(){return 134;}
if !case_35(){return 135;}
if !case_36(){return 136;}
if !case_37(){return 137;}
if !case_38(){return 138;}
if !case_39(){return 139;}
if !case_40(){return 140;}
if !case_41(){return 141;}
if !case_42(){return 142;}
if !case_43(){return 143;}
if !case_44(){return 144;}
if !case_45(){return 145;}
if !case_46(){return 146;}
if !case_47(){return 147;}
if !case_48(){return 148;}
if !case_49(){return 149;}
if !case_50(){return 150;}
if !case_51(){return 151;}
if !case_52(){return 152;}
if !case_53(){return 153;}
if !case_54(){return 154;}
if !case_55(){return 155;}
if !case_56(){return 156;}
if !case_57(){return 157;}
if !case_58(){return 158;}
if !case_59(){return 159;}
if !case_60(){return 160;}
if !case_61(){return 161;}
if !case_62(){return 162;}
if !case_63(){return 163;}
if !case_64(){return 164;}
if !case_65(){return 165;}
if !case_66(){return 166;}
if !case_67(){return 167;}
if !case_68(){return 168;}
if !case_69(){return 169;}
if !case_70(){return 170;}
if !case_71(){return 171;}
if !case_72(){return 172;}
if !case_73(){return 173;}
if !case_74(){return 174;}
if !case_75(){return 175;}
if !case_76(){return 176;}
if !case_77(){return 177;}
if !case_78(){return 178;}
if !case_79(){return 179;}
if !case_80(){return 180;}
if !case_81(){return 181;}
if !case_82(){return 182;}
if !case_83(){return 183;}
if !case_84(){return 184;}
if !case_85(){return 185;}
if !case_86(){return 186;}
if !case_87(){return 187;}
if !case_88(){return 188;}
if !case_89(){return 189;}
if !case_90(){return 190;}
if !case_91(){return 191;}
if !case_92(){return 192;}
if !case_93(){return 193;}
if !case_94(){return 194;}
if !case_95(){return 195;}
if !case_96(){return 196;}
if !case_97(){return 197;}
if !case_98(){return 198;}
if !case_99(){return 199;}
if !case_100(){return 200;}
if !case_101(){return 201;}
if !case_102(){return 202;}
if !case_103(){return 203;}
if !case_104(){return 204;}
if !case_105(){return 205;}
if !case_106(){return 206;}
if !case_107(){return 207;}
if !case_108(){return 208;}
if !case_109(){return 209;}
if !case_110(){return 210;}
if !case_111(){return 211;}
if !case_112(){return 212;}
if !case_113(){return 213;}
if !case_114(){return 214;}
if !case_115(){return 215;}
if !case_116(){return 216;}
if !case_117(){return 217;}
if !case_118(){return 218;}
42
}

```
