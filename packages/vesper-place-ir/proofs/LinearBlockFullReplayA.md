# Linear block full replay, part 1 of 3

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

pub struct Names {
    text: ChunkSeq[u8],
    starts: ChunkSeq[u64],
    hashes: ChunkSeq[u64],
    slots: ChunkSeq[u32],
    mask: u64,
}

impl Names {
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
    pub fn spells(in self, sym: u32, in bytes: Slice[u8]) -> bool {
        let start = self.start(sym);
        let end = self.end(sym);
        if end -% start != bytes.len() {
            return false;
        }
        start <= end && end <= self.text.len() && self.text[start..end].eq(in bytes)
    }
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
}

const NO_ADT: u32 = NONE32;

pub const REGION_STORAGE_ARITY: u32 = 2;

const UNBOUND_MODE: u8 = 255;

const MODE_HASH_SEED: u64 = 14695981039346656037;

pub const VECTOR_TYPE_ARGS: u32 = 2;

pub const BASELINE_BITS: u32 = 128;

pub const AVX2_BITS: u32 = 256;

pub const AVX512_BITS: u32 = 512;

pub const BASELINE_PROFILE: Str = "Baseline128";

pub const AVX2_PROFILE: Str = "Avx2";

pub const AVX512_PROFILE: Str = "Avx512";

pub const SVE_PROFILE: Str = "Sve2";

pub const RVV_PROFILE: Str = "Rvv1";

const PROFILE_VECTOR_NAME: Str = "VVec";

const PROFILE_MASK_NAME: Str = "VMask";

pub const HALFWORD_BITS: u32 = 16;

pub const SINGLE_BITS: u32 = 32;

pub const WORD_BITS: u32 = 64;

pub const SCALABLE_SLOT_BITS: u32 = 2048;

pub const BITS_PER_BYTE: u32 = 8;

const SCALABLE_MASK_BITS: u32 = SCALABLE_SLOT_BITS / BITS_PER_BYTE;

const SCALABLE_VECTOR_WORDS: u32 = SCALABLE_SLOT_BITS / WORD_BITS;

const SCALABLE_MASK_WORDS: u32 = SCALABLE_MASK_BITS / WORD_BITS;

pub const SVE_SLOT: Str = "$Sve2";

pub const RVV_SLOT: Str = "$Rvv1";

pub enum VectorElem: _ {
    Invalid = 0,
    U8 = 1,
    U32 = 2,
    U64 = 3,
    I64 = 4,
    F32 = 5,
    F64 = 6,
    I8 = 7,
    U16 = 8,
    I16 = 9,
    I32 = 10,
}

pub fn vector_elem_bits(elem: u8) -> u32 {
    match elem {
        VectorElem::U8 | VectorElem::I8 => BITS_PER_BYTE,
        VectorElem::U16 | VectorElem::I16 => HALFWORD_BITS,
        VectorElem::U32 | VectorElem::I32 | VectorElem::F32 => SINGLE_BITS,
        VectorElem::U64 | VectorElem::I64 | VectorElem::F64 => WORD_BITS,
        _ => 0,
    }
}

pub fn scalable_profile(in names: Names, name: u32) -> bool {
    names.spells(name, in SVE_PROFILE.as_bytes()) || names.spells(name, in RVV_PROFILE.as_bytes())
}

pub fn scalable_slot(in names: Names, name: u32) -> bool {
    names.spells(name, in SVE_SLOT.as_bytes()) || names.spells(name, in RVV_SLOT.as_bytes())
}

pub fn profile_bits(in names: Names, profile: u32) -> u32 {
    if names.spells(profile, in BASELINE_PROFILE.as_bytes()) {
        BASELINE_BITS
    } else if names.spells(profile, in AVX2_PROFILE.as_bytes()) {
        AVX2_BITS
    } else if names.spells(profile, in AVX512_PROFILE.as_bytes()) {
        AVX512_BITS
    } else {
        0
    }
}

pub fn profile_vector(in names: Names, sym: u32) -> bool {
    names.spells(sym, in PROFILE_VECTOR_NAME.as_bytes())
        || names.spells(sym, in PROFILE_MASK_NAME.as_bytes())
}

pub fn vector_words(in types: Types, in names: Names, known: Known, ty: u32) -> u32 {
    let node = types.node(ty);
    if node.kind != TyKind::Named || node.n != VECTOR_TYPE_ARGS {
        return 0;
    }
    if node.name != known.vec && node.name != known.mask {
        if !profile_vector(in names, node.name) {
            return 0;
        }
        let p = types.node(types.arg(ty, 0));
        let t = types.node(types.arg(ty, 1));
        if p.kind != TyKind::Named
            || p.n != 0
            || t.kind != TyKind::Named
            || t.n != 0
            || known.elem_bits(t.name) == 0
        {
            return 0;
        }
        if scalable_profile(in names, p.name) {
            if names.spells(node.name, in PROFILE_MASK_NAME.as_bytes()) {
                return SCALABLE_MASK_WORDS;
            }
            return SCALABLE_VECTOR_WORDS;
        }
        return profile_bits(in names, p.name) / WORD_BITS;
    }
    let elem = types.arg(ty, 0);
    let count = types.arg(ty, 1);
    let count_node = types.node(count);
    if count_node.kind != TyKind::Named || count_node.n != 0 {
        return 0;
    }
    if scalable_slot(in names, count_node.name) && known.elem_bits(types.name(elem)) != 0 {
        if node.name == known.mask {
            return SCALABLE_MASK_WORDS;
        }
        return SCALABLE_VECTOR_WORDS;
    }
    let size = names.size(count_node.name);
    if size == 0 {
        return 0;
    }
    let mut lanes: u64 = 0;
    for i in 0..size {
        let digit = names.byte(count_node.name, i);
        if digit < 48 || digit > 57 {
            return 0;
        }
        lanes = (lanes *% 10) +% widen_u64(digit -% 48);
        if lanes > 65535 {
            return 0;
        }
    }
    let elem_node = types.node(elem);
    if elem_node.kind != TyKind::Named || elem_node.n != 0 {
        return 0;
    }
    let bits = w(known.elem_bits(elem_node.name)) *% lanes;
    if bits == 128 || bits == 256 || bits == 512 {
        n32(bits / 64)
    } else {
        0
    }
}

impl Known {
    pub fn region_pointer(self, sym: u32) -> bool {
        sym == self.region_box || sym == self.region_ref
    }
    pub fn region_collection(self, sym: u32) -> bool {
        sym == self.region_slice || sym == self.slot_arena
    }
    pub fn region_storage(self, sym: u32) -> bool {
        self.region_pointer(sym) || self.region_collection(sym) || sym == self.region_seq
    }
    pub fn is_integer(self, sym: u32) -> bool {
        sym == self.u8_
            || sym == self.u16_
            || sym == self.u32_
            || sym == self.u64_
            || sym == self.usize_
            || sym == self.i8_
            || sym == self.i16_
            || sym == self.i32_
            || sym == self.i64_
            || sym == self.isize_
            || sym == self.i128_
            || sym == self.u128_
    }
    pub fn is_wide(self, sym: u32) -> bool {
        sym == self.i128_ || sym == self.u128_
    }
    pub fn is_scalar(self, sym: u32) -> bool {
        self.is_integer(sym)
            || self.is_wide(sym)
            || sym == self.f32_
            || sym == self.f64_
            || sym == self.bool_
            || sym == self.unit
            || sym == self.never
    }
    pub fn vector_elem(self, sym: u32) -> u8 {
        if sym == self.u8_ {
            VectorElem::U8
        } else if sym == self.i8_ {
            VectorElem::I8
        } else if sym == self.u16_ {
            VectorElem::U16
        } else if sym == self.i16_ {
            VectorElem::I16
        } else if sym == self.u32_ {
            VectorElem::U32
        } else if sym == self.i32_ {
            VectorElem::I32
        } else if sym == self.u64_ {
            VectorElem::U64
        } else if sym == self.i64_ {
            VectorElem::I64
        } else if sym == self.f32_ {
            VectorElem::F32
        } else if sym == self.f64_ {
            VectorElem::F64
        } else {
            VectorElem::Invalid
        }
    }
    pub fn elem_bits(self, sym: u32) -> u32 {
        vector_elem_bits(self.vector_elem(sym))
    }
}

pub struct Vars {
    keys: ChunkSeq[u32],
    vals: ChunkSeq[u32],
}

pub fn vars_new() -> Vars {
    Vars { keys: ChunkSeq::new[u32](), vals: ChunkSeq::new[u32]() }
}

impl Vars {
    pub fn get(in self, key: u32) -> u32 {
        for i in 0..self.keys.len() {
            if u32_at(in self.keys, i) == key {
                return u32_at(in self.vals, i);
            }
        }
        NONE32
    }
    pub fn set(inout self, key: u32, value: u32) {
        for i in 0..self.keys.len() {
            if u32_at(in self.keys, i) == key {
                let ok = self.vals.try_set(i, value);
                return;
            }
        }
        self.keys.push(key);
        self.vals.push(value);
    }
}

pub struct Bounds {
    keys: ChunkSeq[u32],
    modes: ChunkSeq[u8],
}

pub fn bounds_new() -> Bounds {
    Bounds { keys: ChunkSeq::new[u32](), modes: ChunkSeq::new[u8]() }
}

impl Bounds {
    pub fn get(in self, key: u32) -> u8 {
        for i in 0..self.keys.len() {
            if u32_at(in self.keys, i) == key {
                return u8_at(in self.modes, i);
            }
        }
        UNBOUND_MODE
    }
    pub fn set(inout self, key: u32, mode: u8) {
        for i in 0..self.keys.len() {
            if u32_at(in self.keys, i) == key {
                let ok = self.modes.try_set(i, mode);
                return;
            }
        }
        self.keys.push(key);
        self.modes.push(mode);
    }
}

impl World {
    pub fn lookup(in self, name: u32) -> u32 {
        let entry = u32_at(in self.by_name, w(name));
        if entry == 0 { NO_ADT } else { entry -% 1 }
    }
    pub fn adt(in self, i: u32) -> Adt {
        match self.adts.try_get(w(i)) {
            Option::Some(adt) => adt,
            Option::None => Adt {
                name: 0,
                mode: 0,
                ga: 0,
                gn: 0,
                va: 0,
                vn: 0,
                is_enum: false,
                tile: 0,
                span_zero: false,
            },
        }
    }
    pub fn generic(in self, i: u64) -> Generic {
        match self.generics.try_get(i) {
            Option::Some(generic) => generic,
            Option::None => Generic { name: 0, bound: 0, row: false },
        }
    }
    pub fn variant(in self, i: u64) -> Variant {
        match self.variants.try_get(i) {
            Option::Some(variant) => variant,
            Option::None => Variant { name: 0, fa: 0, fc: 0, named: false },
        }
    }
    pub fn field(in self, i: u64) -> Field {
        match self.fields.try_get(i) {
            Option::Some(field) => field,
            Option::None => Field { name: 0, ty: 0, modality: 0, temperature: 0 },
        }
    }
    pub fn vars_of(in self, in types: Types, adt: Adt, ty: u32) -> Vars {
        let mut vars = vars_new();
        let arity = types.arity(ty);
        for i in 0..w(adt.gn) {
            if i >= arity {
                break;
            }
            let generic = self.generic(add(w(adt.ga), i));
            vars.set(generic.name, types.arg(ty, i));
        }
        vars
    }
}

copy struct ModeFrame {
    first: u64,
    end: u64,
}

copy struct ModeBinding {
    name: u32,
    mode: u8,
}

copy struct ModeNode {
    name: u32,
    key: u64,
    stop: u8,
    mode: u8,
    // The last round that walked it, and whether that walk is still running.
    round: u64,
    open: bool,
}

struct ModeWalk {
    frames: ChunkSeq[ModeFrame],
    bindings: ChunkSeq[ModeBinding],
    // Each instance is walked once a round, however many places name it.
    nodes: ChunkSeq[ModeNode],
    round: u64,
    // Whether this round asked for the mode of a walk still running, so the
    // types contain each other, and whether it raised a mode.
    cyclic: bool,
    rose: bool,
}

fn mode_walk() -> ModeWalk {
    ModeWalk {
        frames: ChunkSeq::new[ModeFrame](),
        bindings: ChunkSeq::new[ModeBinding](),
        nodes: ChunkSeq::new[ModeNode](),
        round: 0,
        cyclic: false,
        rose: false,
    }
}

impl ModeWalk {
    fn bound(in self, in root: Bounds, name: u32) -> u8 {
        if self.frames.is_empty() {
            return root.get(name);
        }
        if let Option::Some(frame) = self.frames.try_get(self.frames.len() -% 1) {
            // Bounds::set keeps the last value for a repeated name.
            let mut i = frame.end;
            while i > frame.first {
                i = i -% 1;
                if let Option::Some(binding) = self.bindings.try_get(i) {
                    if binding.name == name {
                        return binding.mode;
                    }
                }
            }
        }
        UNBOUND_MODE
    }
    fn find(in self, name: u32, key: u64, stop: u8) -> Option[u64] {
        for i in 0..self.nodes.len() {
            if let Option::Some(node) = self.nodes.try_get(i) {
                if node.name == name && node.key == key && node.stop == stop {
                    return Option::Some(i);
                }
            }
        }
        Option::None
    }
}

fn join(a: u8, b: u8) -> u8 {
    if a > b { a } else { b }
}

pub fn mode_of(
    in types: Types,
    in names: Names,
    in world: World,
    ty: u32,
    in bounds: Bounds,
) -> u8 {
    read_mode(in types, in names, in world, ty, in bounds)
}

pub fn read_mode(
    in types: Types,
    in names: Names,
    in world: World,
    ty: u32,
    in bounds: Bounds,
) -> u8 {
    settled_mode(in types, in names, in world, ty, in bounds, TyMode::Linear)
}

fn settled_mode(
    in types: Types,
    in names: Names,
    in world: World,
    ty: u32,
    in bounds: Bounds,
    stop: u8,
) -> u8 {
    let mut walk = mode_walk();
    loop {
        walk.round = walk.round +% 1;
        walk.cyclic = false;
        walk.rose = false;
        let mode = mode_visit(in types, in names, in world, ty, in bounds, stop, inout walk);
        if !(walk.cyclic && walk.rose) {
            return mode;
        }
    }
}

fn mode_visit(
    in types: Types,
    in names: Names,
    in world: World,
    ty: u32,
    in bounds: Bounds,
    stop: u8,
    inout walk: ModeWalk,
) -> u8 {
    let node = types.node(ty);
    let known = world.k;
    if node.kind == TyKind::Infer || node.kind == TyKind::Lit || node.kind == TyKind::Row {
        return TyMode::Copy;
    }
    if node.name == known.region_seq {
        return TyMode::Affine;
    }
    if node.kind == TyKind::Tuple {
        let mut mode = TyMode::Copy;
        for i in 0..w(node.n) {
            let part_mode = mode_visit(
                in types,
                in names,
                in world,
                u32_at(in types.items, add(w(node.a), i)),
                in bounds,
                stop,
                inout walk,
            );
            mode = join(mode, part_mode);
            if mode >= stop {
                break;
            }
        }
        return mode;
    }
    if node.kind == TyKind::Fn {
        return node.mode;
    }
    let bound_mode = walk.bound(in bounds, node.name);
    if bound_mode != UNBOUND_MODE {
        return bound_mode;
    }
    if vector_words(in types, in names, known, ty) != 0 {
        return TyMode::Copy;
    }
    let adt_index = world.lookup(node.name);
    if known.is_scalar(node.name) || (adt_index == NO_ADT && node.name == known.node_id) {
        return TyMode::Copy;
    }
    if node.name == known.string || node.name == known.str_ || node.name == known.dyn_ {
        return TyMode::Affine;
    }
    if adt_index == NO_ADT && known.region_storage(node.name) {
        if node.n < REGION_STORAGE_ARITY {
            return TyMode::Linear;
        }
        return mode_visit(
            in types,
            in names,
            in world,
            types.arg(ty, 1),
            in bounds,
            stop,
            inout walk,
        );
    }
    if node.name == known.chunk_seq || node.name == known.slice || node.name == known.tiled_seq {
        if node.n == 0 || stop == TyMode::Affine {
            return TyMode::Affine;
        }
        let part_mode = mode_visit(
            in types,
            in names,
            in world,
            types.arg(ty, 0),
            in bounds,
            stop,
            inout walk,
        );
        return join(part_mode, TyMode::Affine);
    }
    if adt_index == NO_ADT {
        return TyMode::Linear;
    }
    let adt = world.adt(adt_index);
    if adt.mode >= stop {
        return adt.mode;
    }
    let first = walk.bindings.len();
    // Resolve arguments exactly for the recursion key, even when the
    // caller needs only copyability.
    // The instance's key: the argument count and modes.
    let mut key = fold(MODE_HASH_SEED, w(node.n));
    for i in 0..w(node.n) {
        let part_mode = mode_visit(
            in types,
            in names,
            in world,
            u32_at(in types.items, add(w(node.a), i)),
            in bounds,
            TyMode::Linear,
            inout walk,
        );
        if i < w(adt.gn) {
            let name = world.generic(add(w(adt.ga), i)).name;
            walk.bindings.push(ModeBinding { name, mode: part_mode });
        }
        key = fold(key, widen_u64(part_mode));
    }
    let mut node_at = walk.nodes.len();
    let mut known_mode = adt.mode;
    if let Option::Some(i) = walk.find(node.name, key, stop) {
        if let Option::Some(found) = walk.nodes.try_get(i) {
            if found.round == walk.round {
                walk.bindings.truncate(first);
                if found.open {
                    walk.cyclic = true;
                }
                return found.mode;
            }
            node_at = i;
            known_mode = found.mode;
        }
    }
    let mut entry = ModeNode {
        name: node.name,
        key,
        stop,
        mode: known_mode,
        round: walk.round,
        open: true,
    };
    if node_at == walk.nodes.len() {
        walk.nodes.push(entry);
    } else {
        let _ = walk.nodes.try_set(node_at, entry);
    }
    let end = walk.bindings.len();
    walk.frames.push(ModeFrame { first, end });
    let mut mode = known_mode;
    for vi in 0..w(adt.vn) {
        if mode >= stop {
            break;
        }
        let variant = world.variant(add(w(adt.va), vi));
        for fi in 0..w(variant.fc) {
            let field = world.field(add(w(variant.fa), fi));
            let intrinsic = if field.modality == 0 {
                mode_visit(in types, in names, in world, field.ty, in bounds, stop, inout walk)
            } else {
                field.modality -% 1
            };
            mode = join(mode, intrinsic);
            if mode >= stop {
                break;
            }
        }
    }
    walk.frames.truncate(walk.frames.len() -% 1);
    walk.bindings.truncate(first);
    if mode > known_mode {
        walk.rose = true;
    }
    entry.mode = mode;
    entry.open = false;
    let _ = walk.nodes.try_set(node_at, entry);
    mode
}

const MODE_UNKNOWN: u8 = 0;

const MODE_LINEAR: u8 = 1;

const MODE_OTHER: u8 = 2;

const NO_OBSERVATION: u64 = 0xffff_ffff_ffff_ffff;

const SYNTHETIC_PREFIX: Str = "$";

fn linear_under(
    in types: Types,
    in names: Names,
    in world: World,
    ty: u32,
    in bounds: Bounds,
) -> bool {
    let node = types.node(ty);
    node.name != world.k.never
        && mode_of(in types, in names, in world, ty, in bounds) == TyMode::Linear
}

fn linear_type(
    inout t.{modes}: Tracker,
    in types: Types,
    in names: Names,
    in world: World,
    ty: u32,
    in bounds: Bounds,
    bounded: bool,
) -> bool {
    if bounded {
        return linear_under(in types, in names, in world, ty, in bounds);
    }
    let at = w(ty);
    let known = t.modes.try_get(at).unwrap_or(MODE_UNKNOWN);
    if known != MODE_UNKNOWN {
        return known == MODE_LINEAR;
    }
    let linear = linear_under(in types, in names, in world, ty, in bounds);
    let _ = t.modes.try_set(at, if linear { MODE_LINEAR } else { MODE_OTHER });
    linear
}

fn fn_bounds(in p: Program, h: Header) -> Bounds {
    let mut bounds = bounds_new();
    for i in 0..h.bound_count {
        let at = add(h.bounds, i *% PAIR_WORDS);
        bounds.set(n32(p.op(at)), wrapping_u8(p.op(inc(at))));
    }
    bounds
}

fn holds_linear(
    inout t.{modes}: Tracker,
    in p: Program,
    in types: Types,
    in names: Names,
    in world: World,
    h: Header,
    in bounds: Bounds,
) -> bool {
    let bounded = h.bound_count != 0;
    let mut at = h.params;
    for _ in 0..h.param_count {
        let k = p.op(add(at, PARAM_PROJECTION_COUNT_AT));
        let ty = n32(p.op(add(add(at, PARAM_TYPE_AT), k)));
        if linear_type(inout t, in types, in names, in world, ty, in bounds, bounded) {
            return true;
        }
        at = add(at, add(PARAM_FIXED_WORDS, k));
    }
    for i in 0..h.value_count {
        let ty = n32(p.op(inc(add(h.values, i *% PAIR_WORDS))));
        if linear_type(inout t, in types, in names, in world, ty, in bounds, bounded) {
            return true;
        }
    }
    for i in 0..h.local_count {
        let ty = n32(p.op(inc(add(h.locals, i *% PAIR_WORDS))));
        if linear_type(inout t, in types, in names, in world, ty, in bounds, bounded) {
            return true;
        }
    }
    false
}

fn next_slot(inout b.{slot_types, slots}: Body, ty: u32) -> u32 {
    let slot = b.slots;
    b.slot_types.push(ty);
    b.slots = slot +% 1;
    slot
}

fn number(
    inout t.{modes, named}: Tracker,
    inout b.{entry, exit, slot_types, slots, valued}: Body,
    in p: Program,
    in types: Types,
    in names: Names,
    in world: World,
    h: Header,
    in bounds: Bounds,
    synthetic: bool,
) {
    let bounded = h.bound_count != 0;
    for i in 0..h.local_count {
        let at = add(h.locals, i *% PAIR_WORDS);
        let name = w(n32(p.op(at)));
        let ty = n32(p.op(inc(at)));
        if linear_type(inout t, in types, in names, in world, ty, in bounds, bounded) {
            let _ = t.named.try_set(name, next_slot(inout b, ty));
        }
    }
    let mut at = h.params;
    for _ in 0..h.param_count {
        let name = w(n32(p.op(at)));
        let pass = p.op(add(at, PARAM_PASS_AT));
        let k = p.op(add(at, PARAM_PROJECTION_COUNT_AT));
        let ty = n32(p.op(add(add(at, PARAM_TYPE_AT), k)));
        at = add(at, add(PARAM_FIXED_WORDS, k));
        if !linear_type(inout t, in types, in names, in world, ty, in bounds, bounded) {
            continue;
        }
        let mut slot = t.named.try_get(name).unwrap_or(NONE);
        if synthetic && pass == widen_u64(TyPass::Sink) {
            // Synthetic closure/handler bodies may receive borrowed captures as `sink`.
            let _ = t.named.try_set(name, NONE);
            continue;
        }
        if slot == NONE {
            slot = next_slot(inout b, ty);
            let _ = t.named.try_set(name, slot);
        }
        if pass == widen_u64(TyPass::In) || pass == widen_u64(TyPass::Inout) {
            b.entry.push(slot);
            b.exit.push(slot);
        } else if pass == widen_u64(TyPass::Out) {
            b.exit.push(slot);
        } else {
            b.entry.push(slot);
        }
    }
    // A capture belongs to the enclosing function.
    for i in 0..h.capture_count {
        let _ = t.named.try_set(w(n32(p.op(add(h.captures, i)))), NONE);
    }
    for i in 0..h.value_count {
        let pair = add(h.values, i *% PAIR_WORDS);
        let value = p.op(pair);
        let ty = n32(p.op(inc(pair)));
        if linear_type(inout t, in types, in names, in world, ty, in bounds, bounded) {
            if value >= b.valued.len() {
                b.valued.resize(inc(value), NONE);
            }
            let slot = next_slot(inout b, ty);
            let _ = b.valued.try_set(value, slot);
        }
    }
}

fn split_record(
    inout b.{entry, exit, parts, slot_types, slots}: Body,
    in types: Types,
    in names: Names,
    in world: World,
    in bounds: Bounds,
    parent: u32,
) {
    for slot in b.exit {
        if slot == parent {
            return;
        }
    }
    for part in b.parts {
        if part.parent == parent {
            return;
        }
    }
    let Option::Some(ty) = b.slot_types.try_get(w(parent)) else {
        return;
    };
    let index = world.lookup(types.name(ty));
    if index == NONE {
        return;
    }
    let adt = world.adt(index);
    if adt.is_enum || adt.vn != 1 {
        return;
    }
    let mut fields = bounds_new();
    let vars = world.vars_of(in types, adt, ty);
    for i in 0..w(adt.gn) {
        let generic = world.generic(add(w(adt.ga), i));
        let arg = vars.get(generic.name);
        if arg != NONE {
            fields.set(generic.name, mode_of(in types, in names, in world, arg, in bounds));
        }
    }
    // A sink parameter is live at entry. Replace its entry bit by the
    // bits of its fields. Ordinary locals are bound by their instruction.
    let mut entry = b.entry.len();
    for k in 0..b.entry.len() {
        if b.entry.try_get(k) == Option::Some(parent) {
            entry = k;
            break;
        }
    }
    let mut replace = entry < b.entry.len();
    let variant = world.variant(w(adt.va));
    for i in 0..w(variant.fc) {
        let field = world.field(add(w(variant.fa), i));
        if field.modality != TyMode::Linear +% 1
            && !linear_under(in types, in names, in world, field.ty, in fields)
        {
            continue;
        }
        let actual = vars.get(types.name(field.ty));
        let slot = next_slot(inout b, if actual == NONE { field.ty } else { actual });
        b.parts.push(Part { parent, name: field.name, slot });
        if entry < b.entry.len() {
            if replace {
                let _ = b.entry.try_set(entry, slot);
                replace = false;
            } else {
                b.entry.push(slot);
            }
        }
    }
}

fn split_places(
    in t: Tracker,
    inout b: Body,
    in p: Program,
    in types: Types,
    in names: Names,
    in world: World,
    in bounds: Bounds,
    f: FnRow,
) {
    for k in 0..f.bc {
        let block = p.block(add(f.b0, k));
        for j in 0..block.ic {
            let inst = p.inst(add(block.i0, j));
            if inst.op != Op::Read
                || p.op(add(inst.a, READ_PASS_AT)) != widen_u64(TyPass::Sink)
                || value_slot(in b, w(inst.dest)) == NONE
            {
                continue;
            }
            let path = p.op(add(inst.a, READ_PATH_AT));
            let mut slot = name_slot(in t.named.as_slice(), p.op(inst.a));
            for i in 0..p.path(path).n {
                if slot == NONE {
                    break;
                }
                split_record(inout b, in types, in names, in world, in bounds, slot);
                slot = part_slot(in b.parts.as_slice(), slot, p.path_name(path, i));
            }
        }
    }
}

pub copy struct LinearOwner {
    slot: u32,
    ty: u32,
}

fn function_balance(
    inout t: Tracker,
    in p: Program,
    in types: Types,
    in names: Names,
    in world: World,
    f: FnRow,
    site: u64,
) -> Option[ChunkSeq[LinearOwner]] {
    let mut owners = ChunkSeq::new[LinearOwner]();
    let h = header_of(in p, f);
    let bounds = fn_bounds(in p, h);
    if !holds_linear(inout t, in p, in types, in names, in world, h, in bounds) {
        return Option::Some(owners);
    }
    let mut b = Body {
        blocks: ChunkSeq::new[LinearCfgBlock](),
        succs: ChunkSeq::new[u64](),
        ops: ChunkSeq::new[SemLinearOp](),
        valued: ChunkSeq::new[u32](),
        slots: 0,
        site,
        slot_types: ChunkSeq::new[u32](),
        parts: ChunkSeq::new[Part](),
        entry: ChunkSeq::new[u32](),
        exit: ChunkSeq::new[u32](),
    };
    let synthetic = names.has_prefix(f.name, in SYNTHETIC_PREFIX.as_bytes());
    number(inout t, inout b, in p, in types, in names, in world, h, in bounds, synthetic);
    split_places(in t, inout b, in p, in types, in names, in world, in bounds, f);
    drop_borrows(inout t.named, inout b, in p, f);
    for k in 0..f.bc {
        block_tokens(inout t, inout b, in p, in types, in world, f, p.block(add(f.b0, k)));
    }
    forget(inout t, in p, h);
    let mut observed = ChunkSeq::new[u64]();
    match check_and_observe(
        in b.blocks.as_slice(),
        in b.succs.as_slice(),
        in b.ops.as_slice(),
        widen_u64(b.slots),
        in b.entry.as_slice(),
        in b.exit.as_slice(),
        inout observed,
    ) {
        LinearIrCheck::LinIrBalanced => {
            if site == NO_OBSERVATION {
                return Option::Some(owners);
            }
            for j in 0..b.slot_types.len() {
                if has(in observed, n32(j)) {
                    owners.push(LinearOwner {
                        slot: n32(j),
                        ty: b.slot_types.try_get(j).unwrap_or(0),
                    });
                }
            }
            Option::Some(owners)
        },
        _ => Option::None,
    }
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

fn make_names()->Names {
    let mut text=ChunkSeq::new[u8]();let mut starts=ChunkSeq::new[u64]();
    for i in 0..141 {
        starts.push(text.len());
        if i==80 {text.extend(in "func".as_bytes());}
        if i==81 {text.extend(in "$synthetic".as_bytes());}
    }
    starts.push(text.len());
    Names{text,starts,hashes:ChunkSeq::new[u64](),slots:ChunkSeq::new[u32](),mask:0}
}
fn observe(in raw:ChunkSeq[u64])->ChunkSeq[u64] {
    let data=decode(in raw);let types=make_types();let world=make_world();let names=make_names();
    let mut call_tracker=tracker_new(data.t.named.len(),types.nodes.len());
    let owners=function_balance(inout call_tracker,in data.p,in types,in names,in world,data.f,data.b.site);
    let mut t=tracker_new(data.t.named.len(),types.nodes.len());
    let mut b=body_new(0,data.b.site);
    let h=header_of(in data.p,data.f);let bounds=fn_bounds(in data.p,h);
    let active=holds_linear(inout t,in data.p,in types,in names,in world,h,in bounds);
    if active {
        let synthetic=names.has_prefix(data.f.name,in SYNTHETIC_PREFIX.as_bytes());
        number(inout t,inout b,in data.p,in types,in names,in world,h,in bounds,synthetic);
        split_places(in t,inout b,in data.p,in types,in names,in world,in bounds,data.f);
    }
    let mut result=finish(inout t,inout b,in data.p,in types,in world,data.f,h,active);
    match owners {
        Option::Some(owners)=>{result.push(1);result.push(owners.len());for o in owners {result.push(w(o.slot));result.push(w(o.ty));}},
        Option::None=>{result.push(0);result.push(0);},
    }
    result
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
    let expected=words_from_hex("010000000000000001000000000000000c0000000000000000000000000000000d0000000000000000000000000000000e0000000000000001000000000000001100000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: sink parameter existing numbered local
fn case_1()->bool {
    let raw=words_from_hex("ffffffffffffffff5000000000000000110000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000190000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d0000000000000001000000000000000200000000000000020000000000000015000000000000000300000000000000110000000000000004000000000000000000000000000000010000000000000000000000000000001800000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000600000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000001000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000020000000000000002000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: sink parameter allocated without local
fn case_2()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000f0000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000170000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000002000000000000000200000000000000130000000000000003000000000000000f000000000000000400000000000000000000000000000001000000000000000000000000000000160000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000600000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000000000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff000000000100000000000000020000000000000002000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000100000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: in borrowed parameter preserved
fn case_3()->bool {
    let raw=words_from_hex("ffffffffffffffff50000000000000000f0000000000000002000000000000001400000000000000020000000000000000000000000000000c000000000000000e0000000000000001000000000000000100000000000000170000000000000001000000000000000100000000000000020000000000000001000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000003000000000000000200000000000000050000000000000002000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d0000000000000001000000000000000a000000000000000b000000000000000c000000000000000d000000000000000a000000000000000d000000000000000b000000000000000e000000000000000f00000000000000100000000000000063000000000000000d000000000000000c000000000000000d00000000000000010000000000000002000000000000000200000000000000130000000000000003000000000000000f0000000000000004000000000000000000000000000000010000000000000000000000000000001600000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    let expected=words_from_hex("010000000000000001000000000000000a0000000000000000000000000000000b0000000000000000000000000000000c0000000000000001000000000000000f0000000000000000000000000000000100000000000000020000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff0000000001000000000000000200000000000000020000000000000002000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000014000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000200000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000001400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

```
