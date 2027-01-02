# Linear block pure replay, part 1 of 3

Concatenate the Vesper code blocks in alphabetical part order; preserve newlines. See [LinearBlockProof.md](LinearBlockProof.md) for the premises and expected observations.

```vesper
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

pub copy enum SemLinearOp {
    SemBindLinear(u32),
    // A borrow of a place, which must still own its value.
    SemBorrowLinear(u32),
    SemUseLinear(u32),
    SemKillLinear(u32),
    // Read the incoming set at a suspension without changing ownership.
    SemObserveLinear,
}

pub copy struct LinearCfgBlock {
    // ops[op_start..op_start+op_count]
    op_start: u64,
    op_count: u64,
    // succs[succ_start..succ_start+succ_count]
    succ_start: u64,
    succ_count: u64,
    // Whether the function returns at the end of the block.
    returns: bool,
}

pub copy enum LinearIrCheck {
    LinIrBalanced,
    LinIrUseWithoutLive(u64, u32),
    LinIrDoubleUse(u64, u32),
    LinIrKillWithoutUse(u64, u32),
    LinIrBindOverLive(u64, u32),
    LinIrBranchJoinImbalance(u64),
    LinIrUnbalancedAtReturn(u64),
}

const SLOTS_PER_WORD: u64 = 64;

fn word_at(in set: Slice[u64], i: u64) -> u64 {
    set.try_get(i).unwrap_or(0)
}

fn slot_word(slot: u32) -> u64 {
    widen_u64(slot) / SLOTS_PER_WORD
}

fn slot_mask(slot: u32) -> u64 {
    wrapping_shl_u64(1, wrapping_u32(widen_u64(slot) % SLOTS_PER_WORD))
}

fn has(in set: ChunkSeq[u64], slot: u32) -> bool {
    (word_at(in set.as_slice(), slot_word(slot)) & slot_mask(slot)) != 0
}

fn flip(inout set: ChunkSeq[u64], slot: u32) {
    let at = slot_word(slot);
    let old = word_at(in set.as_slice(), at);
    let _ = set.try_set(at, old ^ slot_mask(slot));
}

fn set_of(words: u64, in slots: Slice[u32]) -> ChunkSeq[u64] {
    let mut set: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words);
    set.resize(words, 0);
    for i in 0..slots.len() {
        let slot = slots.try_get(i).unwrap_or(0);
        if !has(in set, slot) {
            flip(inout set, slot);
        }
    }
    set
}

pub fn verify_semantic_linear_cfg(
    in blocks: Slice[LinearCfgBlock],
    in succs: Slice[u64],
    in ops: Slice[SemLinearOp],
    slots: u64,
    in entry: Slice[u32],
    in exit: Slice[u32],
) -> LinearIrCheck {
    let mut observed = ChunkSeq::new[u64]();
    check_and_observe(in blocks, in succs, in ops, slots, in entry, in exit, inout observed)
}

fn check_and_observe(
    in blocks: Slice[LinearCfgBlock],
    in succs: Slice[u64],
    in ops: Slice[SemLinearOp],
    slots: u64,
    in entry: Slice[u32],
    in exit: Slice[u32],
    inout observed: ChunkSeq[u64],
) -> LinearIrCheck {
    let n = blocks.len();
    if n == 0 {
        return LinearIrCheck::LinIrBalanced;
    }
    let words = add(slots, SLOTS_PER_WORD -% 1) / SLOTS_PER_WORD;
    let at_exit = set_of(words, in exit);
    let entry_live = set_of(words, in entry);
    let mut visited: ChunkSeq[bool] = ChunkSeq::with_capacity[bool](n);
    visited.resize(n, false);
    let mut incoming: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n *% words);
    incoming.resize(n *% words, 0);
    for k in 0..words {
        let _ = incoming.try_set(k, word_at(in entry_live.as_slice(), k));
    }
    let mut live: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words);
    live.resize(words, 0);
    let mut used: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words);
    used.resize(words, 0);
    let _ = visited.try_set(0, true);
    let mut queue: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n);
    // Each block enters the worklist at most once, on its first visit.
    queue.resize(n, 0);
    let mut tail: u64 = 1;
    let mut head: u64 = 0;
    while head < tail {
        let bi = u64_at(in queue, head);
        head = inc(head);
        let blk = match blocks.try_get(bi) {
            Option::Some(b) => b,
            Option::None => continue,
        };
        for k in 0..words {
            let _ = live.try_set(k, u64_at(in incoming, add(bi *% words, k)));
            let _ = used.try_set(k, 0);
        }
        for k in 0..blk.op_count {
            let op = match ops.try_get(add(blk.op_start, k)) {
                Option::Some(o) => o,
                Option::None => continue,
            };
            match op {
                SemLinearOp::SemObserveLinear => {
                    observed.clear();
                    observed.extend(in live.as_slice());
                },
                SemLinearOp::SemBindLinear(slot) => {
                    if has(in live, slot) {
                        return LinearIrCheck::LinIrBindOverLive(bi, slot);
                    }
                    flip(inout live, slot);
                },
                SemLinearOp::SemBorrowLinear(slot) => {
                    if !has(in live, slot) {
                        return LinearIrCheck::LinIrUseWithoutLive(bi, slot);
                    }
                },
                SemLinearOp::SemUseLinear(slot) => {
                    if !has(in live, slot) {
                        return LinearIrCheck::LinIrUseWithoutLive(bi, slot);
                    }
                    if has(in used, slot) {
                        return LinearIrCheck::LinIrDoubleUse(bi, slot);
                    }
                    flip(inout used, slot);
                },
                SemLinearOp::SemKillLinear(slot) => {
                    if !has(in live, slot) || !has(in used, slot) {
                        return LinearIrCheck::LinIrKillWithoutUse(bi, slot);
                    }
                    flip(inout live, slot);
                    flip(inout used, slot);
                },
            }
        }
        if blk.returns {
            for k in 0..words {
                if word_at(in live.as_slice(), k) != word_at(in at_exit.as_slice(), k) {
                    return LinearIrCheck::LinIrUnbalancedAtReturn(bi);
                }
            }
        }
        for s in 0..blk.succ_count {
            let succ = succs.try_get(add(blk.succ_start, s)).unwrap_or(n);
            if succ >= n {
                continue;
            }
            if !visited.try_get(succ).unwrap_or(false) {
                let _ = visited.try_set(succ, true);
                for k in 0..words {
                    let _ = incoming.try_set(add(succ *% words, k), word_at(in live.as_slice(), k));
                }
                let _ = queue.try_set(tail, succ);
                tail = inc(tail);
            } else {
                for k in 0..words {
                    if u64_at(in incoming, add(succ *% words, k))
                        != word_at(in live.as_slice(), k)
                    {
                        return LinearIrCheck::LinIrBranchJoinImbalance(succ);
                    }
                }
            }
        }
    }
    LinearIrCheck::LinIrBalanced
}

pub fn n32(value: u64) -> u32 {
    wrapping_u32(value)
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

pub enum Tag: _ {
    Raw = 0,
    Name = 1,
    OptName = 2,
    Type = 3,
    Path = 4,
    Pool = 5,
    Value = 6,
    Block = 7,
    // Internal lowering provenance only. Read and serialized as Raw.
    SourceOffset = 8,
}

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

pub enum Pat: _ {
    Wild = 0,
    Bind = 1,
    Literal = 2,
    Tuple = 3,
    Constructor = 4,
    Range = 5,
}

pub enum TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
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

pub copy struct PathRow {
    // path_syms[a..a+n]
    a: u64,
    n: u64,
}

pub copy struct PoolRow {
    kind: u64,
    // the operation's `Debug` text (symbol 0 for an expression)
    label: u32,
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
    pub fn op(in self, i: u64) -> u64 {
        u64_at(in self.ops, i)
    }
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
    pub fn path(in self, i: u64) -> PathRow {
        match self.paths.try_get(i) {
            Option::Some(x) => x,
            Option::None => PathRow { a: 0, n: 0 },
        }
    }
    pub fn path_name(in self, i: u64, k: u64) -> u32 {
        let p = self.path(i);
        if let Option::Some(x) = self.path_syms.try_get(add(p.a, k)) {
            return x;
        }
        0
    }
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
}

const NONE: u32 = 4294967295;

const PAIR_WORDS: u64 = 2;

const ARG_WORDS: u64 = 4;

const ARG_VALUE_AT: u64 = 1;

const ARG_ROOT_AT: u64 = 2;

const ARG_PATH_AT: u64 = 3;

const READ_PATH_AT: u64 = 1;

const READ_PASS_AT: u64 = 2;

const WRITE_OP_AT: u64 = 1;

const WRITE_VALUE_AT: u64 = 2;

const DATA_COUNT_AT: u64 = 1;

const HANDLE_VALUE_AT: u64 = 1;

const HANDLE_ALIASES_AT: u64 = 3;

const CLOSURE_ALIASES_AT: u64 = 1;

const PATTERN_HEAD: u64 = 3;

const LITERAL_WORDS: u64 = 3;

const RANGE_HEAD_WORDS: u64 = 1;

const CTOR_COUNT_AT: u64 = 2;

const CTOR_FIELDS_AT: u64 = 3;

struct Tracker {
    // type id -> `MODE_*`, under no bounds
    modes: ChunkSeq[u8],
    // name symbol -> the slot of the local it names, or `NONE`
    named: ChunkSeq[u32],
    assign: u32,
    raise: u32,
}

struct Body {
    blocks: ChunkSeq[LinearCfgBlock],
    succs: ChunkSeq[u64],
    ops: ChunkSeq[SemLinearOp],
    // value id -> slot, or `NONE`
    valued: ChunkSeq[u32],
    slots: u32,
    site: u64,
    slot_types: ChunkSeq[u32],
    parts: ChunkSeq[Part],
    entry: ChunkSeq[u32],
    exit: ChunkSeq[u32],
}

copy struct Part {
    parent: u32,
    name: u32,
    slot: u32,
}

enum Access: u8 {
    Bind = 0,
    Borrow = 1,
    Consume = 2,
}

enum PatternUse: _ {
    Bind = 0,
    Ignore = 1,
    Borrow = 2,
}

fn value_slot(in b: Body, value: u64) -> u32 {
    b.valued.try_get(value).unwrap_or(NONE)
}

fn name_slot(in named: Slice[u32], name: u64) -> u32 {
    named.try_get(name).unwrap_or(NONE)
}

fn part_slot(in parts: Slice[Part], parent: u32, name: u32) -> u32 {
    for part in parts {
        if part.parent == parent && part.name == name {
            return part.slot;
        }
    }
    NONE
}

fn projected_slot(in parts: Slice[Part], in p: Program, root: u32, path: u64, borrow: bool) -> u32 {
    let mut slot = root;
    for i in 0..p.path(path).n {
        let next = part_slot(in parts, slot, p.path_name(path, i));
        if next == NONE {
            if !borrow {
                return NONE;
            }
            // A copy field of a split record is independent of its
            // linear siblings. An unsplit resource stays borrowed.
            for part in parts {
                if part.parent == slot {
                    return NONE;
                }
            }
            return slot;
        }
        slot = next;
    }
    slot
}

fn access(inout ops: ChunkSeq[SemLinearOp], in parts: Slice[Part], slot: u32, action: u8) {
    if slot == NONE {
        return;
    }
    let mut split = false;
    for part in parts {
        if part.parent == slot {
            split = true;
            access(inout ops, in parts, part.slot, action);
        }
    }
    if !split {
        if action == Access::Bind {
            ops.push(SemLinearOp::SemBindLinear(slot));
        } else if action == Access::Borrow {
            ops.push(SemLinearOp::SemBorrowLinear(slot));
        } else {
            ops.push(SemLinearOp::SemUseLinear(slot));
            ops.push(SemLinearOp::SemKillLinear(slot));
        }
    }
}

fn bind(inout b.{ops, parts}: Body, slot: u32) {
    access(inout b.ops, in b.parts.as_slice(), slot, Access::Bind);
}

fn consume(inout b.{ops, parts}: Body, slot: u32) {
    access(inout b.ops, in b.parts.as_slice(), slot, Access::Consume);
}

fn walk_pattern(
    inout named: ChunkSeq[u32],
    inout b: Body,
    in p: Program,
    pos: u64,
    use_: u8,
    inout changed: bool,
) -> u64 {
    let kind = p.op(pos);
    let body = add(pos, PATTERN_HEAD);
    if kind == widen_u64(Pat::Bind) {
        let name = p.op(body);
        let slot = name_slot(in named.as_slice(), name);
        if use_ == PatternUse::Bind {
            bind(inout b, slot);
        } else if use_ == PatternUse::Borrow && slot != NONE {
            let _ = named.try_set(name, NONE);
            changed = true;
        }
        inc(body)
    } else if kind == widen_u64(Pat::Literal) {
        add(body, LITERAL_WORDS)
    } else if kind == widen_u64(Pat::Range) {
        let first = walk_pattern(
            inout named,
            inout b,
            in p,
            add(body, RANGE_HEAD_WORDS),
            PatternUse::Ignore,
            inout changed,
        );
        walk_pattern(inout named, inout b, in p, first, PatternUse::Ignore, inout changed)
    } else if kind == widen_u64(Pat::Tuple) {
        let n = p.op(body);
        let mut at = inc(body);
        for _ in 0..n {
            at = walk_pattern(inout named, inout b, in p, at, use_, inout changed);
        }
        at
    } else if kind == widen_u64(Pat::Constructor) {
        let n = p.op(add(body, CTOR_COUNT_AT));
        let mut at = add(body, CTOR_FIELDS_AT);
        for _ in 0..n {
            at = walk_pattern(inout named, inout b, in p, inc(at), use_, inout changed);
        }
        at
    } else {
        body
    }
}

fn read_slot(in named: ChunkSeq[u32], in b: Body, in p: Program, a: u64) -> u32 {
    let root = name_slot(in named.as_slice(), p.op(a));
    projected_slot(in b.parts.as_slice(), in p, root, p.op(add(a, READ_PATH_AT)), false)
}

fn moves(in named: ChunkSeq[u32], in b: Body, in p: Program, a: u64) -> bool {
    p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::Sink)
        && read_slot(in named, in b, in p, a) != NONE
}

fn drop_borrows(inout named: ChunkSeq[u32], inout b: Body, in p: Program, f: FnRow) {
    loop {
        let mut changed = false;
        for k in 0..f.bc {
            let bk = p.block(add(f.b0, k));
            for j in 0..bk.ic {
                let i = p.inst(add(bk.i0, j));
                let dest = widen_u64(i.dest);
                if i.op == Op::Closure || (i.op == Op::Data && p.op(add(i.a, DATA_COUNT_AT)) == 0) {
                    if value_slot(in b, dest) != NONE {
                        let _ = b.valued.try_set(dest, NONE);
                        changed = true;
                    }
                } else if i.op == Op::Read {
                    if value_slot(in b, dest) != NONE && !moves(in named, in b, in p, i.a) {
                        let _ = b.valued.try_set(dest, NONE);
                        changed = true;
                    }
                } else if i.op == Op::Seq {
                    // The receiver comes first; a shared one lends elements.
                    let args = inc(i.a);
                    if value_slot(in b, dest) != NONE
                        && p.op(args) != 0
                        && p.op(inc(args)) == widen_u64(TyPass::In)
                    {
                        let _ = b.valued.try_set(dest, NONE);
                        changed = true;
                    }
                } else if i.op == Op::Bind && value_slot(in b, p.op(i.a)) == NONE {
                    let end = walk_pattern(
                        inout named,
                        inout b,
                        in p,
                        inc(i.a),
                        PatternUse::Borrow,
                        inout changed,
                    );
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn argument_tokens(in t: Tracker, inout b: Body, in p: Program, pos: u64, observe: bool) {
    let n = p.op(pos);
    for i in 0..n {
        let at = add(inc(pos), i *% ARG_WORDS);
        let pass = p.op(at);
        if pass == widen_u64(TyPass::Sink) {
            consume(inout b, value_slot(in b, p.op(add(at, ARG_VALUE_AT))));
        }
    }
    // At a park, sink arguments are in the callee. Out arguments and the
    // result only become the caller's obligations when the call returns.
    if observe {
        b.ops.push(SemLinearOp::SemObserveLinear);
    }
    for i in 0..n {
        let at = add(inc(pos), i *% ARG_WORDS);
        // The root word is the name plus one, or 0 for an argument with no place.
        let root = p.op(add(at, ARG_ROOT_AT));
        if p.op(at) == widen_u64(TyPass::Out)
            && root != 0
            && p.path(p.op(add(at, ARG_PATH_AT))).n == 0
        {
            bind(inout b, name_slot(in t.named.as_slice(), root -% 1));
        }
    }
}

fn moved_slot(in t: Tracker, in p: Program, pos: u64, root: u64) -> u32 {
    let mut slot = name_slot(in t.named.as_slice(), root);
    for i in 0..p.op(pos) {
        if slot != NONE {
            break;
        }
        let first = add(inc(pos), i *% PAIR_WORDS);
        if p.op(first) == root {
            slot = name_slot(in t.named.as_slice(), p.op(inc(first)));
        } else if p.op(inc(first)) == root {
            slot = name_slot(in t.named.as_slice(), p.op(first));
        }
    }
    slot
}

fn moved_tokens(in t: Tracker, inout b.{ops, parts}: Body, in p: Program, pos: u64) {
    let at = add(inc(pos), p.op(pos) *% PAIR_WORDS);
    let n = p.op(at);
    for i in 0..n {
        let place = add(inc(at), i *% PAIR_WORDS);
        let root = moved_slot(in t, in p, pos, p.op(place));
        let slot = projected_slot(in b.parts.as_slice(), in p, root, p.op(inc(place)), false);
        consume(inout b, slot);
    }
}

fn operand_tokens(inout b: Body, in p: Program, i: InstRow) {
    for k in 0..i.n {
        let x = add(i.a, k);
        if p.tag(x) == Tag::Value {
            consume(inout b, value_slot(in b, p.op(x)));
        }
    }
}

fn instruction_tokens(inout t: Tracker, inout b: Body, in p: Program, i: InstRow, observe: bool) {
    let op = i.op;
    let a = i.a;
    let dest = value_slot(in b, widen_u64(i.dest));
    if op == Op::Read {
        let slot = read_slot(in t.named, in b, in p, a);
        if slot != NONE && p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::Sink) {
            consume(inout b, slot);
            bind(inout b, dest);
        } else {
            let root = name_slot(in t.named.as_slice(), p.op(a));
            let place = projected_slot(
                in b.parts.as_slice(),
                in p,
                root,
                p.op(add(a, READ_PATH_AT)),
                true,
            );
            access(inout b.ops, in b.parts.as_slice(), place, Access::Borrow);
        }
        return;
    }
    if op == Op::Bind {
        let source = value_slot(in b, p.op(a));
        consume(inout b, source);
        if source != NONE {
            let mut unused = false;
            let end = walk_pattern(
                inout t.named,
                inout b,
                in p,
                inc(a),
                PatternUse::Bind,
                inout unused,
            );
        }
        return;
    }
    if op == Op::Write {
        consume(inout b, value_slot(in b, p.op(add(a, WRITE_VALUE_AT))));
        if n32(p.op(add(a, WRITE_OP_AT))) == t.assign {
            bind(inout b, name_slot(in t.named.as_slice(), p.op(a)));
        }
        return;
    }
    if op == Op::Call || op == Op::Seq || op == Op::Tiled || op == Op::Fip {
        argument_tokens(in t, inout b, in p, inc(a), observe);
    } else if op == Op::Indirect {
        consume(inout b, value_slot(in b, p.op(a)));
        argument_tokens(in t, inout b, in p, inc(a), observe);
    } else if op == Op::Closure {
        moved_tokens(in t, inout b, in p, add(a, CLOSURE_ALIASES_AT));
    } else if op == Op::Handle {
        moved_tokens(in t, inout b, in p, add(a, HANDLE_ALIASES_AT));
        if p.op(a) != 0 {
            consume(inout b, value_slot(in b, p.op(add(a, HANDLE_VALUE_AT))));
        }
        if observe {
            b.ops.push(SemLinearOp::SemObserveLinear);
        }
    } else {
        operand_tokens(inout b, in p, i);
    }
    bind(inout b, dest);
}

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub fn u8_at(in seq: ChunkSeq[u8], i: u64) -> u8 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub fn fold(hash: u64, word: u64) -> u64 {
    (hash ^ word) *% 1099511628211
}

pub fn work_vectors() -> WorkVectors {
    WorkVectors {
        ids: ChunkSeq::new[ChunkSeq[u32]](),
        words: ChunkSeq::new[ChunkSeq[u64]](),
        bytes: ChunkSeq::new[ChunkSeq[u8]](),
        flags: ChunkSeq::new[ChunkSeq[bool]](),
    }
}

pub struct WorkVectors {
    ids: ChunkSeq[ChunkSeq[u32]],
    words: ChunkSeq[ChunkSeq[u64]],
    bytes: ChunkSeq[ChunkSeq[u8]],
    flags: ChunkSeq[ChunkSeq[bool]],
}

const NONE32: u32 = 4294967295;

const CTOR_UNINDEXED: u64 = 18446744073709551615;

pub enum TyMode: _ {
    Copy = 0,
    Affine = 1,
    Linear = 2,
}

pub enum TyKind: _ {
    Lit = 0,
    Named = 1,
    Tuple = 2,
    Fn = 3,
    Row = 4,
    Infer = 5,
}

pub copy struct TypeNode {
    kind: u8,
    mode: u8,
    // Named: the name. Function: unused.
    name: u32,
    // Named/Tuple: arguments; Function: parameters (items[a..a+n]).
    a: u32,
    n: u32,
    // Function: result type; Function/Row: `r2` is the row id.
    r: u32,
    r2: u32,
    lit: i64,
}

pub copy struct RowNode {
    // effects[a..a+n]
    a: u32,
    n: u32,
    // tail symbol + 1, or 0
    tail: u32,
}

pub copy struct EffNode {
    // label symbol + 1, or 0
    label: u32,
    name: u32,
    // effect arguments: items[a..a+n]
    a: u32,
    n: u32,
}

pub struct Types {
    // For checking passes that own the current heap. Scratch vectors never
    // survive a clone or a rewind and do not participate in type identity.
    work: WorkVectors,
    nodes: ChunkSeq[TypeNode],
    items: ChunkSeq[u32],
    passes: ChunkSeq[u8],
    hashes: ChunkSeq[u64],
    slots: ChunkSeq[u32],
    mask: u64,
    rows: ChunkSeq[RowNode],
    effs: ChunkSeq[EffNode],
    row_hashes: ChunkSeq[u64],
    row_slots: ChunkSeq[u32],
    row_mask: u64,
    // Well-known names, interned at creation.
    s_dyn: u32,
    s_u64: u32,
    s_i64: u32,
    s_i128: u32,
    s_unit: u32,
    s_row_var: u32,
    unit: u32,
    infer: u32,
    empty_row: u32,
    // The kind an unsuffixed literal takes, in place of `i64`, when nothing
    // constrains it (NONE32 for `i64`), and the largest magnitudes of that
    // kind's values and of its negative values.
    literal_kind: u32,
    literal_max: u64,
    literal_min: u64,
}

impl Types {
    pub fn node(in self, ty: u32) -> TypeNode {
        match self.nodes.try_get(widen_u64(ty)) {
            Option::Some(node) => node,
            Option::None =>
                TypeNode { kind: TyKind::Infer, mode: 0, name: 0, a: 0, n: 0, r: 0, r2: 0, lit: 0 },
        }
    }
    pub fn name(in self, ty: u32) -> u32 {
        let node = self.node(ty);
        if node.kind == TyKind::Named {
            node.name
        } else {
            0
        }
    }
    pub fn arity(in self, ty: u32) -> u64 {
        let node = self.node(ty);
        if node.kind == TyKind::Named || node.kind == TyKind::Tuple || node.kind == TyKind::Fn {
            w(node.n)
        } else {
            0
        }
    }
    pub fn arg(in self, ty: u32, i: u64) -> u32 {
        let node = self.node(ty);
        if i >= widen_u64(node.n) {
            return NONE32;
        }
        u32_at(in self.items, widen_u64(node.a) +% i)
    }
}

pub copy struct Adt {
    name: u32,
    mode: u8,
    ga: u32,
    gn: u32,
    va: u32,
    vn: u32,
    is_enum: bool,
    // tile width + 1, or 0
    tile: u32,
    span_zero: bool,
}

pub copy struct Generic {
    name: u32,
    bound: u8,
    row: bool,
}

pub copy struct Variant {
    name: u32,
    fa: u32,
    fc: u32,
    named: bool,
}

pub copy struct SentinelRow {
    variant: u32,
    value: u64,
}

pub copy struct Field {
    name: u32,
    ty: u32,
    // mode + 1, or 0 when the field inherits its component kind
    modality: u8,
    // `FIELD_HOT` or `FIELD_COLD` in a `tiled(N) struct`, else 0
    temperature: u8,
}

pub copy struct EffectRow {
    name: u32,
    linear: bool,
}

pub copy struct SpanRow {
    start: u64,
    end: u64,
    ty: u32,
}

pub copy struct AtomicTarget {
    function: u32,
    operation: u8,
}

pub copy struct BorrowedTextTarget {
    method: u32,
    target: u32,
}

pub copy struct Known {
    string: u32,
    str_: u32,
    dyn_: u32,
    region_box: u32,
    region_ref: u32,
    region_seq: u32,
    region_slice: u32,
    slot_arena: u32,
    node_id: u32,
    watermark: u32,
    chunk_seq: u32,
    slice: u32,
    tiled_seq: u32,
    box_: u32,
    shared: u32,
    atomic_box: u32,
    vec: u32,
    mask: u32,
    u8_: u32,
    u16_: u32,
    u32_: u32,
    u64_: u32,
    usize_: u32,
    i8_: u32,
    i16_: u32,
    i32_: u32,
    i64_: u32,
    isize_: u32,
    i128_: u32,
    u128_: u32,
    f32_: u32,
    f64_: u32,
    bool_: u32,
    unit: u32,
    never: u32,
    region: u32,
    len: u32,
    cap: u32,
    data: u32,
    option: u32,
    nonzero_u64: u32,
}

pub struct World {
    adts: ChunkSeq[Adt],
    generics: ChunkSeq[Generic],
    variants: ChunkSeq[Variant],
    fields: ChunkSeq[Field],
    // symbol -> adt index + 1
    by_name: ChunkSeq[u32],
    box_active: bool,
    // Whether the synthetic prelude, not a user declaration, owns Atomic.
    atomic_prelude: bool,
    // Whether `Shared` is the shared prelude's handle, a box whose block holds
    // the strong count after the value (`mark_shared`).
    shared_active: bool,
    // Whether `AtomicBox` is the atomic box prelude's cell, a box whose block
    // holds another box's address or nothing (`mark_shared`).
    atomic_box_active: bool,
    k: Known,
    // Whether structs keep every field in words of its own: a library build,
    // whose exported values the host reads word by word.
    word_layout: bool,
    // `world.effects`.
    effects: ChunkSeq[EffectRow],
    // The `@sentinel` variants of the packed closed enums, in variant order.
    sentinels: ChunkSeq[SentinelRow],
    // The placeholder variant of each carrier type of two words.
    pair_carriers: ChunkSeq[u32],
    // symbol -> effect index + 1
    effect_by_name: ChunkSeq[u32],
    // `world.types`: the type of each checked expression span. In a package
    // the upper word of the start is the file slot and both offsets are local.
    expr_types: ChunkSeq[SpanRow],
    // Assembly-local module slots, in source-base order. Standalone and
    // legacy wire inputs leave this empty. Portable lookups use the host's
    // package/file identity and are resolved against their assembly.
    source_bases: ChunkSeq[u64],
    worker_functions: ChunkSeq[u32],
    native_utf8_constructor: u32,
    native_utf8_validator: u32,
    atomic_type: u32,
    atomic_targets: ChunkSeq[AtomicTarget],
    borrowed_text_targets: ChunkSeq[BorrowedTextTarget],
    // `world.partial_ops` and `world.overflow_ops`.
    partial_ops: ChunkSeq[SpanRow],
    overflow_ops: ChunkSeq[SpanRow],
    // `World::constructor`'s index (`index_constructors`): an open-addressing
    // table from a variant name's symbol + 1 (0 is an empty slot) to the
    // first ADT, in table order, that has a variant of that name. It holds
    // while `ctor_adts` and `ctor_variants` are the table sizes it was built
    // from; `CTOR_UNINDEXED` there means none was built.
    ctor_keys: ChunkSeq[u32],
    ctor_firsts: ChunkSeq[u32],
    ctor_adts: u64,
    ctor_variants: u64,
    // `Ast::open_enums` by type name: `(name, start, end)` triples.
    open_enums: ChunkSeq[u32],
}

pub fn world_new(k: Known) -> World {
    World {
        adts: ChunkSeq::new[Adt](),
        generics: ChunkSeq::new[Generic](),
        variants: ChunkSeq::new[Variant](),
        fields: ChunkSeq::new[Field](),
        by_name: ChunkSeq::new[u32](),
        box_active: false,
        atomic_prelude: false,
        shared_active: false,
        atomic_box_active: false,
        open_enums: ChunkSeq::new[u32](),
        word_layout: false,
        k,
        effects: ChunkSeq::new[EffectRow](),
        sentinels: ChunkSeq::new[SentinelRow](),
        pair_carriers: ChunkSeq::new[u32](),
        effect_by_name: ChunkSeq::new[u32](),
        expr_types: ChunkSeq::new[SpanRow](),
        source_bases: ChunkSeq::new[u64](),
        worker_functions: ChunkSeq::new[u32](),
        native_utf8_constructor: NONE32,
        native_utf8_validator: NONE32,
        atomic_type: NONE32,
        atomic_targets: ChunkSeq::new[AtomicTarget](),
        borrowed_text_targets: ChunkSeq::new[BorrowedTextTarget](),
        partial_ops: ChunkSeq::new[SpanRow](),
        overflow_ops: ChunkSeq::new[SpanRow](),
        ctor_keys: ChunkSeq::new[u32](),
        ctor_firsts: ChunkSeq::new[u32](),
        ctor_adts: CTOR_UNINDEXED,
        ctor_variants: CTOR_UNINDEXED,
    }
}

const PARAM_PASS_AT: u64 = 1;

const PARAM_PROJECTION_COUNT_AT: u64 = 2;

const PARAM_TYPE_AT: u64 = 3;

const PARAM_FIXED_WORDS: u64 = 6;

const RESULT_AND_EFFECT_WORDS: u64 = 2;

const HEADER_INCOMING_AT: u64 = 1;

const HEADER_FIXED_WORDS: u64 = 3;

const EXIT_OWNER_AT: u64 = 1;

copy struct Header {
    params: u64,
    param_count: u64,
    bounds: u64,
    bound_count: u64,
    captures: u64,
    capture_count: u64,
    values: u64,
    value_count: u64,
    locals: u64,
    local_count: u64,
}

fn header_of(in p: Program, f: FnRow) -> Header {
    let np = p.op(f.ha);
    let params = inc(f.ha);
    let mut at = params;
    for _ in 0..np {
        at = add(at, add(PARAM_FIXED_WORDS, p.op(add(at, PARAM_PROJECTION_COUNT_AT))));
    }
    at = add(at, RESULT_AND_EFFECT_WORDS);
    let nb = p.op(at);
    let bounds = inc(at);
    at = add(bounds, nb *% PAIR_WORDS);
    let nc = p.op(at);
    let captures = inc(at);
    at = add(captures, nc);
    let nv = p.op(at);
    let values = inc(at);
    at = add(values, nv *% PAIR_WORDS);
    Header {
        params,
        param_count: np,
        bounds,
        bound_count: nb,
        captures,
        capture_count: nc,
        values,
        value_count: nv,
        locals: inc(at),
        local_count: p.op(at),
    }
}

fn forget(inout t.{named}: Tracker, in p: Program, h: Header) {
    for i in 0..h.local_count {
        let _ = t.named.try_set(w(n32(p.op(add(h.locals, i *% PAIR_WORDS)))), NONE);
    }
    let mut at = h.params;
    for _ in 0..h.param_count {
        let _ = t.named.try_set(w(n32(p.op(at))), NONE);
        at = add(at, add(PARAM_FIXED_WORDS, p.op(add(at, PARAM_PROJECTION_COUNT_AT))));
    }
}

fn block_tokens(
    inout t: Tracker,
    inout b: Body,
    in p: Program,
    in types: Types,
    in world: World,
    f: FnRow,
    bk: BlockRow,
) {
    let op_start = b.ops.len();
    let succ_start = b.succs.len();
    let mut returns = false;
    let mut diverges = false;
    let params = add(
        bk.ha,
        add(HEADER_FIXED_WORDS, p.op(add(bk.ha, HEADER_INCOMING_AT)) *% PAIR_WORDS),
    );
    for k in 0..p.op(params) {
        bind(inout b, value_slot(in b, p.op(add(inc(params), k))));
    }
    for k in 0..bk.ic {
        let site = add(bk.i0, k);
        let i = p.inst(site);
        if i.op == Op::Exit {
            consume(inout b, value_slot(in b, p.op(i.a)));
            returns = p.op(add(i.a, EXIT_OWNER_AT)) == widen_u64(f.name);
            diverges = true;
            break;
        }
        let observe = site == b.site;
        instruction_tokens(inout t, inout b, in p, i, observe);
        if types.node(i.ty).name == world.k.never
            || (i.op == Op::Call && n32(p.op(i.a)) == t.raise)
        {
            diverges = true;
            break;
        }
    }
    if !diverges {
        if bk.term == Term::Return {
            consume(inout b, value_slot(in b, p.op(bk.ta)));
            returns = true;
        } else {
            for k in 0..bk.tn {
                let x = add(bk.ta, k);
                if p.tag(x) == Tag::Block {
                    b.succs.push(p.op(x));
                } else if bk.term == Term::Jump && p.tag(x) == Tag::Value {
                    consume(inout b, value_slot(in b, p.op(x)));
                }
            }
        }
    }
    b.blocks.push(LinearCfgBlock {
        op_start,
        op_count: b.ops.len() -% op_start,
        succ_start,
        succ_count: b.succs.len() -% succ_start,
        returns,
    });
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

fn make_known()->Known { Known { string:100,str_:101,dyn_:102,region_box:103,region_ref:104,region_seq:105,region_slice:106,slot_arena:107,node_id:108,watermark:109,chunk_seq:110,slice:111,tiled_seq:112,box_:113,shared:114,atomic_box:115,vec:116,mask:117,u8_:118,u16_:119,u32_:120,u64_:121,usize_:122,i8_:123,i16_:124,i32_:125,i64_:126,isize_:127,i128_:128,u128_:129,f32_:130,f64_:131,bool_:132,unit:133,never:134,region:135,len:136,cap:137,data:138,option:139,nonzero_u64:140 } }
fn type_row(kind:u8,mode:u8,name:u32,a:u32,n:u32)->TypeNode {
    TypeNode{kind,mode,name,a,n,r:0,r2:0,lit:0}
}
fn make_types()->Types {
    let mut t=Types {
        work:work_vectors(), nodes:ChunkSeq::new[TypeNode](),items:ChunkSeq::new[u32](),passes:ChunkSeq::new[u8](),hashes:ChunkSeq::new[u64](),slots:ChunkSeq::new[u32](),mask:0,
        rows:ChunkSeq::new[RowNode](),effs:ChunkSeq::new[EffNode](),row_hashes:ChunkSeq::new[u64](),row_slots:ChunkSeq::new[u32](),row_mask:0,
        s_dyn:102,s_u64:121,s_i64:126,s_i128:128,s_unit:133,s_row_var:0,unit:0,infer:0,empty_row:0,literal_kind:NONE32,literal_max:0,literal_min:0
    };
    t.items.push(1);t.items.push(2);t.items.push(2);t.items.push(1);
    t.nodes.push(type_row(TyKind::Infer,0,0,0,0));
    t.nodes.push(type_row(TyKind::Named,0,121,0,0));
    t.nodes.push(type_row(TyKind::Named,0,60,0,0));
    t.nodes.push(type_row(TyKind::Named,0,118,0,0));
    t.nodes.push(type_row(TyKind::Named,0,100,0,0));
    t.nodes.push(type_row(TyKind::Named,0,61,0,0));
    t.nodes.push(type_row(TyKind::Named,0,62,0,0));
    t.nodes.push(type_row(TyKind::Named,0,63,0,0));
    t.nodes.push(type_row(TyKind::Named,0,134,0,0));
    t.nodes.push(type_row(TyKind::Fn,TyMode::Linear,0,0,0));
    t.nodes.push(type_row(TyKind::Tuple,0,0,0,2));
    t.nodes.push(type_row(TyKind::Named,0,64,2,1));
    t.nodes.push(type_row(TyKind::Named,0,65,0,0));
    t.nodes.push(type_row(TyKind::Named,0,64,3,1));
    t.nodes.push(type_row(TyKind::Named,0,66,0,0));
    t
}
fn declared(name:u32,mode:u8,ga:u32,gn:u32,va:u32,is_enum:bool)->Adt {
    Adt{name,mode,ga,gn,va,vn:1,is_enum,tile:0,span_zero:false}
}
fn field_row(name:u32,ty:u32,modality:u8)->Field {Field{name,ty,modality,temperature:0}}
fn make_world()->World {
    let mut world=world_new(make_known());
    world.by_name.resize(141,0);
    world.adts.push(declared(60,TyMode::Linear,0,0,0,false));
    world.adts.push(declared(61,TyMode::Copy,0,0,1,false));
    world.adts.push(declared(62,TyMode::Copy,0,0,2,false));
    world.adts.push(declared(64,TyMode::Copy,0,1,3,false));
    world.adts.push(declared(65,TyMode::Copy,0,0,4,false));
    world.adts.push(declared(66,TyMode::Copy,0,0,5,true));
    let _=world.by_name.try_set(60,1);let _=world.by_name.try_set(61,2);let _=world.by_name.try_set(62,3);
    let _=world.by_name.try_set(64,4);let _=world.by_name.try_set(65,5);let _=world.by_name.try_set(66,6);
    world.generics.push(Generic{name:63,bound:TyMode::Linear,row:false});
    world.variants.push(Variant{name:60,fa:0,fc:1,named:true});
    world.variants.push(Variant{name:61,fa:1,fc:3,named:true});
    world.variants.push(Variant{name:62,fa:4,fc:2,named:true});
    world.variants.push(Variant{name:64,fa:6,fc:1,named:true});
    world.variants.push(Variant{name:65,fa:7,fc:1,named:true});
    world.variants.push(Variant{name:66,fa:8,fc:1,named:true});
    world.fields.push(field_row(9,1,0));
    world.fields.push(field_row(10,2,0));
    world.fields.push(field_row(11,2,0));
    world.fields.push(field_row(12,1,0));
    world.fields.push(field_row(13,5,0));
    world.fields.push(field_row(14,2,0));
    world.fields.push(field_row(15,7,0));
    world.fields.push(field_row(16,1,3));
    world.fields.push(field_row(17,2,0));
    world
}


struct Input {
    p:Program,
    f:FnRow,
    t:Tracker,
    b:Body,
    active:bool,
}
fn body_new(slots:u32,site:u64)->Body {
    Body{blocks:ChunkSeq::new[LinearCfgBlock](),succs:ChunkSeq::new[u64](),ops:ChunkSeq::new[SemLinearOp](),valued:ChunkSeq::new[u32](),slots,site,slot_types:ChunkSeq::new[u32](),parts:ChunkSeq::new[Part](),entry:ChunkSeq::new[u32](),exit:ChunkSeq::new[u32]()}
}
fn tracker_new(count:u64,types_count:u64)->Tracker {
    let mut named=ChunkSeq::new[u32]();named.resize(count,NONE);
    let mut modes=ChunkSeq::new[u8]();modes.resize(types_count,0);
    Tracker{modes,named,assign:7,raise:8}
}
fn decode(in raw:ChunkSeq[u64])->Input {
    let site=u64_at(in raw,0);let name=n32(u64_at(in raw,1));let hn=u64_at(in raw,2);
    let slots=n32(u64_at(in raw,3));let nn=u64_at(in raw,4);let nv=u64_at(in raw,5);let np=u64_at(in raw,6);let npaths=u64_at(in raw,7);let nps=u64_at(in raw,8);let ni=u64_at(in raw,9);let nb=u64_at(in raw,10);let no=u64_at(in raw,11);let ne=u64_at(in raw,12);let nx=u64_at(in raw,13);let nst=u64_at(in raw,14);let active=u64_at(in raw,15)!=0;
    let mut t=tracker_new(nn,15);let mut b=body_new(slots,site);let mut p=program_new();let mut at:u64=16;
    for i in 0..nn {let _=t.named.try_set(i,n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..nv {b.valued.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..np {b.parts.push(Part{parent:n32(u64_at(in raw,at)),name:n32(u64_at(in raw,at+%1)),slot:n32(u64_at(in raw,at+%2))});at=at+%3;}
    for i in 0..npaths {p.paths.push(PathRow{a:u64_at(in raw,at),n:u64_at(in raw,at+%1)});at=at+%2;}
    for i in 0..nps {p.path_syms.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..ni {p.insts.push(InstRow{dest:n32(u64_at(in raw,at)),ty:n32(u64_at(in raw,at+%1)),s0:0,s1:0,has_token:0,tin:0,tout:0,fallible:0,op:wrapping_u8(u64_at(in raw,at+%2)),a:u64_at(in raw,at+%3),n:u64_at(in raw,at+%4)});at=at+%5;}
    for i in 0..nb {p.blocks.push(BlockRow{ha:u64_at(in raw,at),hn:u64_at(in raw,at+%1),i0:u64_at(in raw,at+%2),ic:u64_at(in raw,at+%3),term:wrapping_u8(u64_at(in raw,at+%4)),ta:u64_at(in raw,at+%5),tn:u64_at(in raw,at+%6)});at=at+%7;}
    for i in 0..no {p.ops.push(u64_at(in raw,at));p.tags.push(wrapping_u8(u64_at(in raw,at+%1)));at=at+%2;}
    for i in 0..ne {b.entry.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..nx {b.exit.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..nst {b.slot_types.push(n32(u64_at(in raw,at)));at=inc(at);}
    Input{p,f:FnRow{name,ha:0,hn,b0:0,bc:nb,ta:0,tn:0},t,b,active}
}
fn dump_u32(inout out_words:ChunkSeq[u64],in xs:ChunkSeq[u32]) {
    out_words.push(xs.len());for x in xs {out_words.push(w(x));}
}
fn dump_header(inout obs:ChunkSeq[u64],h:Header) {
    obs.push(h.params);obs.push(h.param_count);obs.push(h.bounds);obs.push(h.bound_count);obs.push(h.captures);obs.push(h.capture_count);obs.push(h.values);obs.push(h.value_count);obs.push(h.locals);obs.push(h.local_count);
}
fn dump_check(inout result:ChunkSeq[u64],check:LinearIrCheck) {
    match check {
        LinearIrCheck::LinIrBalanced=>{result.push(0);result.push(0);result.push(0);},
        LinearIrCheck::LinIrUseWithoutLive(b,s)=>{result.push(1);result.push(b);result.push(w(s));},
        LinearIrCheck::LinIrDoubleUse(b,s)=>{result.push(2);result.push(b);result.push(w(s));},
        LinearIrCheck::LinIrKillWithoutUse(b,s)=>{result.push(3);result.push(b);result.push(w(s));},
        LinearIrCheck::LinIrBindOverLive(b,s)=>{result.push(4);result.push(b);result.push(w(s));},
        LinearIrCheck::LinIrBranchJoinImbalance(b)=>{result.push(5);result.push(b);result.push(0);},
        LinearIrCheck::LinIrUnbalancedAtReturn(b)=>{result.push(6);result.push(b);result.push(0);},
    }
}
fn dump_token(inout result:ChunkSeq[u64], token:SemLinearOp) {
    match token {
        SemLinearOp::SemBindLinear(s)=>{result.push(0);result.push(w(s));},
        SemLinearOp::SemBorrowLinear(s)=>{result.push(1);result.push(w(s));},
        SemLinearOp::SemUseLinear(s)=>{result.push(2);result.push(w(s));},
        SemLinearOp::SemKillLinear(s)=>{result.push(3);result.push(w(s));},
        SemLinearOp::SemObserveLinear=>{result.push(4);result.push(0);},
    }
}
fn dump_seed(inout obs:ChunkSeq[u64],in t:Tracker,in b:Body) {
    obs.push(w(b.slots));dump_u32(inout obs,in t.named);dump_u32(inout obs,in b.valued);dump_u32(inout obs,in b.slot_types);dump_u32(inout obs,in b.entry);dump_u32(inout obs,in b.exit);
    obs.push(b.parts.len());for r in b.parts {obs.push(w(r.parent));obs.push(w(r.name));obs.push(w(r.slot));}
}
fn finish(inout t:Tracker,inout b:Body,in p:Program,in types:Types,in world:World,f:FnRow,h:Header,active:bool)->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    dump_header(inout obs,h);obs.push(if active {1}else{0});
    if !active {obs.push(1);obs.push(0);return obs;}
    dump_seed(inout obs,in t,in b);
    drop_borrows(inout t.named,inout b,in p,f);
    dump_u32(inout obs,in t.named);dump_u32(inout obs,in b.valued);
    for k in 0..f.bc {block_tokens(inout t,inout b,in p,in types,in world,f,p.block(add(f.b0,k)));}
    obs.push(b.blocks.len());for x in b.blocks {obs.push(x.op_start);obs.push(x.op_count);obs.push(x.succ_start);obs.push(x.succ_count);obs.push(if x.returns{1}else{0});}
    obs.push(b.succs.len());obs.extend(in b.succs.as_slice());
    obs.push(b.ops.len());for token in b.ops {dump_token(inout obs,token);}
    forget(inout t,in p,h);dump_u32(inout obs,in t.named);
    let mut observed=ChunkSeq::new[u64]();
    let verdict=check_and_observe(in b.blocks.as_slice(),in b.succs.as_slice(),in b.ops.as_slice(),w(b.slots),in b.entry.as_slice(),in b.exit.as_slice(),inout observed);
    dump_check(inout obs,verdict);obs.push(observed.len());obs.extend(in observed.as_slice());
    if let LinearIrCheck::LinIrBalanced=verdict {
        obs.push(1);
        let count_at=obs.len();obs.push(0);
        let mut count:u64=0;
        if b.site!=18446744073709551615 {
            for i in 0..b.slot_types.len() {if has(in observed,n32(i)){obs.push(i);obs.push(w(b.slot_types.try_get(i).unwrap_or(0)));count=inc(count);}}
        }
        let _=obs.try_set(count_at,count);
    } else {obs.push(0);obs.push(0);}
    obs
}
fn observe(in raw:ChunkSeq[u64])->ChunkSeq[u64] {
    let mut data=decode(in raw);
    let types=make_types();let world=make_world();let h=header_of(in data.p,data.f);
    finish(inout data.t,inout data.b,in data.p,in types,in world,data.f,h,data.active)
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}

// case 0: no linear function fast path
fn case_0()->bool {
    let raw=words_from_hex("ffffffffffffffff5000000000000000130000000000000000000000000000001400000000000000000000000000000000000000000000000c000000000000000e000000000000000100000000000000010000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000001000000000000000000000000000000170000000000000001000000000000001300000000000000040000000000000000000000000000000100000000000000000000000000000018000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000b0000000000000000000000000000000c00000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00000000000000000000000000000001000000000000000600000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000c0000000000000000000000000000000d0000000000000000000000000000000e00000000000000010000000000000011000000000000000100000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: sink parameter existing numbered local
fn case_1()->bool {
    let raw=words_from_hex("ffffffffffffffff5000000000000000110000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000190000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d0000000000000001000000000000000200000000000000020000000000000015000000000000000300000000000000110000000000000004000000000000000000000000000000010000000000000000000000000000001800000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000600000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000001000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000020000000000000002000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: sink parameter allocated without local
fn case_2()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000f0000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000170000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000002000000000000000200000000000000130000000000000003000000000000000f000000000000000400000000000000000000000000000001000000000000000000000000000000160000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000600000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000000000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000020000000000000002000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: in borrowed parameter preserved
fn case_3()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000f0000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000170000000000000001000000000000000100000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000002000000000000000200000000000000130000000000000003000000000000000f0000000000000004000000000000000000000000000000010000000000000000000000000000001600000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000000000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000200000000000000020000000000000002000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: inout parameter move and writeback
fn case_4()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000f0000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e00000000000000020000000000000001000000000000001a0000000000000001000000000000000100000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d0000000000000001000000000000000200000000000000020000000000000013000000000000000300000000000000000000000000000000000000000000000400000000000000160000000000000003000000000000000f0000000000000004000000000000000000000000000000020000000000000000000000000000001900000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000001000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000000000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000200000000000000020000000000000002000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000010000000000000000000000000000000600000000000000000000000000000000000000000000000100000000000000000000000000000006000000000000000200000000000000000000000000000003000000000000000000000000000000000000000000000001000000000000000200000000000000010000000000000003000000000000000100000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: out parameter obligation filled by call
fn case_5()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000d0000000000000001000000000000001400000000000000000000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000180000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000000000000000000000000000000000000b00000000000000110000000000000006000000000000000d0000000000000004000000000000000000000000000000010000000000000000000000000000001700000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000001000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000000000000000000000d0000000000000000000000000000000100000000000000010000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000001000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: out unfilled return fault
fn case_6()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000d0000000000000001000000000000001400000000000000000000000000000000000000000000000c000000000000000e0000000000000000000000000000000100000000000000120000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d000000000000000d0000000000000004000000000000000000000000000000000000000000000000000000000000001100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000000000000000000000d0000000000000000000000000000000100000000000000010000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000001000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: synthetic sink capture not tracked
fn case_7()->bool {
    let raw=words_from_hex("ffffffffffffffff5100000000000000110000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e000000000000000100000000000000010000000000000019000000000000000000000000000000000000000000000002000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d000000000000000100000000000000020000000000000002000000000000001500000000000000030000000000000011000000000000000400000000000000000000000000000001000000000000000000000000000000180000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f000000000000000100000000000000010000000000000002000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000200000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff00000000ffffffff00000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: capture clears previously numbered local
fn case_8()->bool {
    let raw=words_from_hex("ffffffffffffffff5000000000000000120000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e00000000000000010000000000000001000000000000001a000000000000000100000000000000010000000000000002000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d0000000000000001000000000000000200000000000000020000000000000016000000000000000300000000000000120000000000000004000000000000000000000000000000010000000000000000000000000000001900000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000001000000000000000d00000000000000010000000000000010000000000000000100000000000000010000000000000002000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000020000000000000002000000000000000200000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff00000000ffffffff00000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: linear locals number before params and values
fn case_9()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000001e0000000000000005000000000000001400000000000000060000000000000000000000000000000c000000000000000e00000000000000020000000000000001000000000000002700000000000000020000000000000001000000000000000500000000000000010000000000000001000000000000000200000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000004000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d0000000000000001000000000000000200000000000000020000000000000022000000000000000300000000000000000000000000000000000000000000000700000000000000250000000000000001000000000000001e0000000000000004000000000000000000000000000000020000000000000000000000000000002600000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000110000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000006000000000000000000000000000000060000000000000001000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000002000000000000001100000000000000000000000000000012000000000000000000000000000000130000000000000002000000000000001800000000000000030000000000000001000000000000000500000000000000140000000000000001000000000000000200000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000600000000000000ffffffff000000000300000000000000ffffffff00000000ffffffff00000000ffffffff000000000400000000000000050000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000001000000000000000200000000000000010000000000000002000000000000000000000000000000140000000000000001000000000000000200000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000600000000000000ffffffff000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000004000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000002000000000000000100000000000000030000000000000001000000000000000000000000000000030000000000000002000000000000000300000000000000030000000000000003000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: mode bound copy avoids ownership
fn case_10()->bool {
    let raw=words_from_hex("ffffffffffffffff5000000000000000110000000000000000000000000000001400000000000000000000000000000000000000000000000c000000000000000e000000000000000100000000000000010000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000007000000000000000200000000000000150000000000000003000000000000001100000000000000040000000000000000000000000000000100000000000000000000000000000018000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000600000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000001000000000000000d0000000000000000000000000000000e00000000000000010000000000000011000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: mode bound linear tracks generic
fn case_11()->bool {
    let raw=words_from_hex("ffffffffffffffff5000000000000000110000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000190000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000007000000000000000200000000000000150000000000000003000000000000001100000000000000040000000000000000000000000000000100000000000000000000000000000018000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000003f0000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000600000000000000000000000000000007000000000000000700000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000001000000000000000d0000000000000000000000000000000e000000000000000100000000000000110000000000000000000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000020000000000000007000000000000000700000000000000010000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

```
