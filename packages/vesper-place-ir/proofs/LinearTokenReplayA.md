# Linear token replay, part A

The first exact Vesper source segment of [the complete replay](LinearTokenProof.md). Append the code in part B without changing this segment.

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


fn make_body(slots:u32,site:u64)->Body {
    Body{blocks:ChunkSeq::new[LinearCfgBlock](),succs:ChunkSeq::new[u64](),ops:ChunkSeq::new[SemLinearOp](),valued:ChunkSeq::new[u32](),slots,site,slot_types:ChunkSeq::new[u32](),parts:ChunkSeq::new[Part](),entry:ChunkSeq::new[u32](),exit:ChunkSeq::new[u32]()}
}
fn dump_check(inout result:ChunkSeq[u64], check:LinearIrCheck) {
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
        SemLinearOp::SemBindLinear(s) => {result.push(0);result.push(w(s));},
        SemLinearOp::SemBorrowLinear(s) => {result.push(1);result.push(w(s));},
        SemLinearOp::SemUseLinear(s) => {result.push(2);result.push(w(s));},
        SemLinearOp::SemKillLinear(s) => {result.push(3);result.push(w(s));},
        SemLinearOp::SemObserveLinear => {result.push(4);result.push(0);},
    }
}
fn observe(in raw:ChunkSeq[u64])->ChunkSeq[u64] {
    let slots=n32(u64_at(in raw,0));
    let site=u64_at(in raw,1);
    let drops=u64_at(in raw,2)!=0;
    let mut t=Tracker{modes:ChunkSeq::new[u8](),named:ChunkSeq::new[u32](),assign:n32(u64_at(in raw,3)),raise:n32(u64_at(in raw,4))};
    let mut b=make_body(slots,site);
    let nn=u64_at(in raw,5);let nv=u64_at(in raw,6);let np=u64_at(in raw,7);
    let npaths=u64_at(in raw,8);let nps=u64_at(in raw,9);
    let ni=u64_at(in raw,10);let nb=u64_at(in raw,11);let ns=u64_at(in raw,12);
    let no=u64_at(in raw,13);let ne=u64_at(in raw,14);let nx=u64_at(in raw,15);
    let mut at:u64=16;
    for i in 0..nn {t.named.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..nv {b.valued.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..np {
        b.parts.push(Part{parent:n32(u64_at(in raw,at)),name:n32(u64_at(in raw,at+%1)),slot:n32(u64_at(in raw,at+%2))});
        at=at+%3;
    }
    let mut p=program_new();
    for i in 0..npaths {p.paths.push(PathRow{a:u64_at(in raw,at),n:u64_at(in raw,at+%1)});at=at+%2;}
    for i in 0..nps {p.path_syms.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..ni {
        p.insts.push(InstRow{dest:n32(u64_at(in raw,at+%1)),ty:0,s0:0,s1:0,has_token:0,tin:0,tout:0,fallible:0,op:wrapping_u8(u64_at(in raw,at)),a:u64_at(in raw,at+%2),n:u64_at(in raw,at+%3)});
        at=at+%4;
    }
    let mut groups=ChunkSeq::new[u64]();
    for k in 0..nb {
        p.blocks.push(BlockRow{ha:0,hn:0,i0:u64_at(in raw,at),ic:u64_at(in raw,at+%1),term:Term::Return,ta:0,tn:0});
        groups.push(u64_at(in raw,at+%2));groups.push(u64_at(in raw,at+%3));groups.push(u64_at(in raw,at+%4));
        at=at+%5;
    }
    for i in 0..ns {b.succs.push(u64_at(in raw,at));at=inc(at);}
    for i in 0..no {p.ops.push(u64_at(in raw,at));p.tags.push(wrapping_u8(u64_at(in raw,at+%1)));at=at+%2;}
    for i in 0..ne {b.entry.push(n32(u64_at(in raw,at)));at=inc(at);}
    for i in 0..nx {b.exit.push(n32(u64_at(in raw,at)));at=inc(at);}
    let f=FnRow{name:0,ha:0,hn:0,b0:0,bc:nb,ta:0,tn:0};
    if drops {drop_borrows(inout t.named,inout b,in p,f);}
    for k in 0..nb {
        let block=p.block(k);
        let from=b.ops.len();
        for j in 0..block.ic {let i=add(block.i0,j);instruction_tokens(inout t,inout b,in p,p.inst(i),i==site);}
        b.blocks.push(LinearCfgBlock{op_start:from,op_count:b.ops.len()-%from,succ_start:u64_at(in groups,k*%3),succ_count:u64_at(in groups,k*%3+%1),returns:u64_at(in groups,k*%3+%2)!=0});
    }
    let mut observed=ChunkSeq::new[u64]();
    let verdict=check_and_observe(in b.blocks.as_slice(),in b.succs.as_slice(),in b.ops.as_slice(),w(slots),in b.entry.as_slice(),in b.exit.as_slice(),inout observed);
    let mut result=ChunkSeq::new[u64]();
    result.push(t.named.len());for x in t.named {result.push(w(x));}
    result.push(b.valued.len());for x in b.valued {result.push(w(x));}
    result.push(b.blocks.len());for x in b.blocks {result.push(x.op_start);result.push(x.op_count);result.push(x.succ_start);result.push(x.succ_count);result.push(if x.returns {1}else{0});}
    result.push(b.ops.len());for x in b.ops {dump_token(inout result,x);}
    dump_check(inout result,verdict);
    result.push(observed.len());result.extend(in observed.as_slice());
    result
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}

// case 0: empty body
fn case_0()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: sink whole read then consume
fn case_1()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000200000000000000010000000000000000000000000000000400000000000000010000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000200000000000000010000000000000000000000000000000300000000000000070000000000000000000000000000000300000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000006000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff00000000010000000000000000000000000000000500000000000000000000000000000000000000000000000100000000000000050000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000040000000000000002000000000000000400000000000000030000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: in read keeps owner
fn case_2()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000002000000000000000100000000000000000000000000000003000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: inout read keeps owner
fn case_3()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000002000000000000000100000000000000000000000000000003000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: sink read without owner
fn case_4()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a000000000000006300000000000000020000000000000001000000000000000000000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000003000000000000000200000000000000000000000000000003000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: sink read then borrow missing
fn case_5()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000200000000000000010000000000000000000000000000000600000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a000000000000006300000000000000020000000000000001000000000000000000000000000000030000000000000002000000000000000200000000000000030000000000000003000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000020000000000000000000000000000000300000000000000000000000000000000000000000000000400000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: nested projected sink and sibling
fn case_6()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000400000000000000010000000000000000000000000000000800000000000000020000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a000000000000006300000000000000020000000000000001000000000000000000000000000000030000000000000007000000000000000000000000000000030000000000000001000000000000000200000000000000020000000000000004000000000000000300000000000000070000000000000000000000000000000700000000000000010000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000010000000000000006000000000000000000000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000060000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff00000000010000000000000000000000000000000a000000000000000000000000000000000000000000000001000000000000000a00000000000000020000000000000003000000000000000300000000000000030000000000000000000000000000000400000000000000020000000000000004000000000000000300000000000000040000000000000002000000000000000200000000000000030000000000000002000000000000000000000000000000050000000000000002000000000000000500000000000000030000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: whole split read consumes leaf order
fn case_7()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000200000000000000010000000000000000000000000000000400000000000000020000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000002000000000000000100000000000000000000000000000003000000000000000700000000000000000000000000000003000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000060000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000007000000000000000000000000000000000000000000000001000000000000000700000000000000020000000000000003000000000000000300000000000000030000000000000002000000000000000200000000000000030000000000000002000000000000000000000000000000040000000000000002000000000000000400000000000000030000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: borrow split root
fn case_8()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000020000000000000002000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000200000000000000010000000000000000000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000030000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff00000000010000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: copy field of split root independent
fn case_9()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000020000000000000002000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000200000000000000010000000000000000000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200000000000000030000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: unknown unsplit borrowed field keeps root
fn case_10()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000002000000000000000100000000000000000000000000000003000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: nested split copy sibling independent
fn case_11()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000020000000000000002000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000200000000000000010000000000000000000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000200000000000000030000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: missing sink projection becomes borrow of unsplit root
fn case_12()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000002000000000000000100000000000000000000000000000003000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: projected sink leaves sibling debt
fn case_13()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000200000000000000010000000000000000000000000000000400000000000000020000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000002000000000000000100000000000000000000000000000003000000000000000700000000000000000000000000000003000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000100000000000000060000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff00000000010000000000000000000000000000000500000000000000000000000000000000000000000000000100000000000000050000000000000002000000000000000300000000000000030000000000000003000000000000000000000000000000040000000000000002000000000000000400000000000000030000000000000004000000000000000600000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: bind name from tracked value
fn case_14()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000500000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a000000000000006300000000000000030000000000000000000000000000000000000000000000050000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000003000000000000000200000000000000040000000000000003000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: bind tuple two names from tracked value
fn case_15()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000d00000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000300000000000000000000000000000000000000000000000d000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000040000000000000000000000000000000100000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000020000000000000004000000000000000300000000000000040000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 16: bind nested constructor pattern
fn case_16()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000001800000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a000000000000006300000000000000030000000000000000000000000000000000000000000000180000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000200000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000020000000000000004000000000000000300000000000000040000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: bind literal/range then next tuple field
fn case_17()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000001f00000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000300000000000000000000000000000000000000000000001f0000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000004000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000003000000000000000200000000000000040000000000000003000000000000000400000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: untracked source does not bind pattern
fn case_18()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000300000000000000000000000000000000000000000000000500000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 19: assignment consumes and binds
fn case_19()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a00000000000000630000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000070000000000000000000000000000000100000000000000000000000000000004000000000000000000000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000001000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000003000000000000000200000000000000040000000000000003000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 20: nonassign write consumes without binding
fn case_20()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000009000000000000000000000000000000010000000000000000000000000000000400000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff00000000010000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000020000000000000002000000000000000400000000000000030000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: assign split parent binds leaf order
fn case_21()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000300000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000002000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff0000000000000000000000000a00000000000000010000000000000000000000000000000b00000000000000020000000000000001000000000000000c0000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a000000000000006300000000000000040000000000000000000000000000000000000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000700000000000000000000000000000001000000000000000000000000000000040000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000020000000000000004000000000000000300000000000000040000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: call sink before park out and result
fn case_22()->bool {
    let words=words_from_hex("10000000000000000000000000000000000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000a00000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000b00000000000000020000000000000000000000000000000a000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000063000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000500000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000500000000000000020000000000000004000000000000000300000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: call no park
fn case_23()->bool {
    let words=words_from_hex("1000000000000000ffffffffffffffff000000000000000007000000000000000800000000000000060000000000000008000000000000000000000000000000060000000000000007000000000000000100000000000000010000000000000000000000000000000a00000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000020000000000000004000000000000000100000000000000050000000000000002000000000000000a000000000000000b000000000000000a000000000000000c0000000000000063000000000000000a0000000000000063000000000000000b00000000000000020000000000000000000000000000000a000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000063000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000500000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("06000000000000000000000000000000010000000000000002000000000000000300000000000000ffffffff00000000ffffffff000000000800000000000000ffffffff00000000040000000000000005000000000000000600000000000000070000000000000008000000000000000900000000000000ffffffff000000000100000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000020000000000000004000000000000000300000000000000040000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

```
