# Source place pure replay, part 1 of 2

Concatenate the Vesper blocks in alphabetical order preserving newlines. See [SourcePlaceProof.md](SourcePlaceProof.md) for scope and expected observations.

```vesper
pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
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
struct L {alias_trail:ChunkSeq[u64],aliases:ChunkSeq[u32],program:Program,operands:ChunkSeq[u64],operand_tags:ChunkSeq[u8]}
pub const NONE32: u32 = 4294967295;

pub const NONE64: u64 = 18446744073709551615;

const LOW32: u64 = 4294967295;

const ALIAS_SYMBOL_SHIFT: u32 = 32;

impl Program {
    pub fn add_path(inout self.{path_syms, paths}, in names: ChunkSeq[u32]) -> u64 {
        let i = self.paths.len();
        self.paths.push(PathRow { a: self.path_syms.len(), n: names.len() });
        for k in 0..names.len() {
            self.path_syms.push(u32_at(in names, k));
        }
        i
    }

    pub fn put(inout self.{ops, tags}, x: u64, tag: u8) {
        self.ops.push(x);
        self.tags.push(tag);
    }
}

pub fn set_by_symbol(inout table: ChunkSeq[u32], name: u32, value: u32) {
    loop {
        if table.len() > w(name) {
            break;
        }
        table.push(0);
    }
    let ok = table.try_set(w(name), value);
}

fn alias_of(in l: L, sym: u32) -> u32 {
    let entry = u32_at(in l.aliases, w(sym));
    if entry == 0 { NONE32 } else { entry -% 1 }
}

fn has_alias(in l: L, sym: u32) -> bool {
    u32_at(in l.aliases, w(sym)) != 0
}

fn set_alias(inout l.{alias_trail, aliases}: L, sym: u32, slot: u32) {
    let old = u32_at(in l.aliases, w(sym));
    l.alias_trail.push(wrapping_shl_u64(w(sym), ALIAS_SYMBOL_SHIFT) | w(old));
    set_by_symbol(inout l.aliases, sym, slot +% 1);
}

pub fn restore(inout l.{alias_trail, aliases}: L, mark: u64) {
    loop {
        let n = l.alias_trail.len();
        if n <= mark {
            break;
        }
        let entry = u64_at(in l.alias_trail, n -% 1);
        set_by_symbol(
            inout l.aliases,
            n32(wrapping_shr_u64(entry, ALIAS_SYMBOL_SHIFT)),
            n32(entry & LOW32),
        );
        l.alias_trail.truncate(n -% 1);
    }
}

fn put(inout l.{operand_tags, operands}: L, word: u64, tag: u8) {
    l.operands.push(word);
    l.operand_tags.push(tag);
}

fn put_read(
    inout l.{operand_tags, operands}: L,
    root: u32,
    path: u64,
    pass: u8,
    in proj_paths: ChunkSeq[u64],
) {
    put(inout l, w(root), Tag::Name);
    put(inout l, path, Tag::Path);
    put(inout l, widen_u64(pass), Tag::Raw);
    let proj_count = proj_paths.len();
    put(inout l, proj_count, Tag::Raw);
    for i in 0..proj_count {
        put(inout l, u64_at(in proj_paths, i), Tag::Path);
    }
}

fn same_path(in l: L, a: u64, b: u64) -> bool {
    let left = l.program.path(a);
    let right = l.program.path(b);
    if left.n != right.n {
        return false;
    }
    for k in 0..left.n {
        if l.program.path_name(a, k) != l.program.path_name(b, k) {
            return false;
        }
    }
    true
}

fn add_place(in l: L, root: u32, path: u64, proj: u64, inout r#out: ChunkSeq[u32]) {
    r#out.push(root);
    let path_row = l.program.path(path);
    let mut n = path_row.n;
    if proj != NONE64 {
        n = add(n, l.program.path(proj).n);
    }
    r#out.push(n32(n));
    for k in 0..path_row.n {
        r#out.push(l.program.path_name(path, k));
    }
    if proj != NONE64 {
        for k in 0..l.program.path(proj).n {
            r#out.push(l.program.path_name(proj, k));
        }
    }
}

fn has_place(in l: L, in places: ChunkSeq[u32], root: u32, path: u64) -> bool {
    let path_row = l.program.path(path);
    let mut i: u64 = 0;
    loop {
        if i >= places.len() {
            return false;
        }
        let n = w(u32_at(in places, inc(i)));
        if u32_at(in places, i) == root && n == path_row.n {
            let mut same = true;
            for k in 0..n {
                if u32_at(in places, add(add(i, 2), k)) != l.program.path_name(path, k) {
                    same = false;
                }
            }
            if same {
                return true;
            }
        }
        i = add(add(i, 2), n);
    }
}


const HEX_ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% HEX_ASCII_ZERO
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


fn make_lower()->L {L{alias_trail:ChunkSeq::new[u64](),aliases:ChunkSeq::new[u32](),program:program_new(),operands:ChunkSeq::new[u64](),operand_tags:ChunkSeq::new[u8]()}}
fn read_raw(in raw:ChunkSeq[u64],inout at:u64)->u64 {
    let x=u64_at(in raw,at);at=inc(at);x
}
fn read_ids(in raw:ChunkSeq[u64],inout at:u64)->ChunkSeq[u32] {
    let n=read_raw(in raw,inout at);let mut ids=ChunkSeq::new[u32]();
    for i in 0..n {ids.push(n32(read_raw(in raw,inout at)));}
    ids
}
fn dump_ids(inout obs:ChunkSeq[u64],in ids:ChunkSeq[u32]) {
    obs.push(ids.len());for id in ids {obs.push(w(id));}
}
fn dump_words(inout obs:ChunkSeq[u64],in xs:ChunkSeq[u64]) {
    obs.push(xs.len());obs.extend(in xs.as_slice());
}
fn dump_token(inout obs:ChunkSeq[u64],token:SemLinearOp) {
    match token {
        SemLinearOp::SemBindLinear(s)=>{obs.push(0);obs.push(w(s));},
        SemLinearOp::SemBorrowLinear(s)=>{obs.push(1);obs.push(w(s));},
        SemLinearOp::SemUseLinear(s)=>{obs.push(2);obs.push(w(s));},
        SemLinearOp::SemKillLinear(s)=>{obs.push(3);obs.push(w(s));},
        SemLinearOp::SemObserveLinear=>{obs.push(4);obs.push(0);},
    }
}
fn dump_check(inout obs:ChunkSeq[u64],v:LinearIrCheck) {
    match v {
        LinearIrCheck::LinIrBalanced=>{obs.push(0);obs.push(0);obs.push(0);},
        LinearIrCheck::LinIrUseWithoutLive(b,s)=>{obs.push(1);obs.push(b);obs.push(w(s));},
        LinearIrCheck::LinIrDoubleUse(b,s)=>{obs.push(2);obs.push(b);obs.push(w(s));},
        LinearIrCheck::LinIrKillWithoutUse(b,s)=>{obs.push(3);obs.push(b);obs.push(w(s));},
        LinearIrCheck::LinIrBindOverLive(b,s)=>{obs.push(4);obs.push(b);obs.push(w(s));},
        LinearIrCheck::LinIrBranchJoinImbalance(b)=>{obs.push(5);obs.push(b);obs.push(0);},
        LinearIrCheck::LinIrUnbalancedAtReturn(b)=>{obs.push(6);obs.push(b);obs.push(0);},
    }
}
fn observe(in raw:ChunkSeq[u64])->ChunkSeq[u64] {
    let mut l=make_lower();let mut at:u64=0;let mut obs=ChunkSeq::new[u64]();
    let n_alias=read_raw(in raw,inout at);
    for i in 0..n_alias {
        let kind=read_raw(in raw,inout at);let a=read_raw(in raw,inout at);let b=read_raw(in raw,inout at);
        if kind==0 {set_alias(inout l,n32(a),n32(b));} else {restore(inout l,a);}
    }
    let n_ex=read_raw(in raw,inout at);
    for i in 0..n_ex {
        let kind=wrapping_u8(read_raw(in raw,inout at));let s0=read_raw(in raw,inout at);let s1=read_raw(in raw,inout at);let a=read_raw(in raw,inout at);let b=read_raw(in raw,inout at);let c=read_raw(in raw,inout at);
        
    }
    let n_spans=read_raw(in raw,inout at);
    for i in 0..n_spans {
        let start=read_raw(in raw,inout at);let end=read_raw(in raw,inout at);let ty=n32(read_raw(in raw,inout at));
        
    }
    let n_bases=read_raw(in raw,inout at);
    for i in 0..n_bases {let base=read_raw(in raw,inout at);}
    let query=read_raw(in raw,inout at);let allow_index=read_raw(in raw,inout at)!=0;let pass=wrapping_u8(read_raw(in raw,inout at));
    let supplied_name=n32(read_raw(in raw,inout at));let supplied_like=read_raw(in raw,inout at)!=0;
    let supplied_path=read_ids(in raw,inout at);
    let mut path=read_ids(in raw,inout at);let projected=read_ids(in raw,inout at);let probe=read_ids(in raw,inout at);let include_proj=read_raw(in raw,inout at)!=0;let query_root=n32(read_raw(in raw,inout at));
    let named=read_ids(in raw,inout at);let valued=read_ids(in raw,inout at);
    let slots=n32(read_raw(in raw,inout at));let n_parts=read_raw(in raw,inout at);let mut parts=ChunkSeq::new[Part]();
    for i in 0..n_parts {parts.push(Part{parent:n32(read_raw(in raw,inout at)),name:n32(read_raw(in raw,inout at)),slot:n32(read_raw(in raw,inout at))});}
    let entry=read_ids(in raw,inout at);let exit=read_ids(in raw,inout at);
    let is_return=read_raw(in raw,inout at)!=0;let dest=n32(read_raw(in raw,inout at));
    let root=if supplied_name==NONE32 {NONE32}else{alias_of(in l,supplied_name)};let like=supplied_like;if root!=NONE32 {path.extend(in supplied_path.as_slice());}
    dump_ids(inout obs,in l.aliases);dump_words(inout obs,in l.alias_trail);
    obs.push(w(root));obs.push(if like {1}else{0});obs.push(if has_alias(in l,supplied_name) {1}else{0});
    dump_ids(inout obs,in path);
    if root!=NONE32 {
        let id=l.program.add_path(in path);
        let proj=l.program.add_path(in projected);
        let probe_id=l.program.add_path(in probe);
        let mut proj_paths=ChunkSeq::new[u64]();
        if include_proj {proj_paths.push(proj);}
        put_read(inout l,root,id,pass,in proj_paths);
        l.program.ops.extend(in l.operands.as_slice());l.program.tags.extend(in l.operand_tags.as_slice());
        let mut packed=ChunkSeq::new[u32]();
        add_place(in l,root,id,if include_proj {proj}else{NONE64},inout packed);
        dump_ids(inout obs,in packed);
        obs.push(if has_place(in l,in packed,query_root,probe_id){1}else{0});
        obs.push(if same_path(in l,id,probe_id){1}else{0});
        let mut t=Tracker{named,modes:ChunkSeq::new[u8](),assign:7,raise:8};
        let mut b=Body{blocks:ChunkSeq::new[LinearCfgBlock](),succs:ChunkSeq::new[u64](),ops:ChunkSeq::new[SemLinearOp](),valued,slots,site:0,slot_types:ChunkSeq::new[u32](),parts,entry,exit};
        let i=InstRow{dest,ty:0,s0:0,s1:0,has_token:1,tin:0,tout:0,fallible:0,op:Op::Read,a:0,n:l.program.ops.len()};
        instruction_tokens(inout t,inout b,in l.program,i,false);
        obs.push(b.ops.len());for token in b.ops {dump_token(inout obs,token);}
        b.blocks.push(LinearCfgBlock{op_start:0,op_count:b.ops.len(),succ_start:0,succ_count:0,returns:is_return});
        let mut observed=ChunkSeq::new[u64]();
        let verdict=check_and_observe(in b.blocks.as_slice(),in b.succs.as_slice(),in b.ops.as_slice(),w(slots),in b.entry.as_slice(),in b.exit.as_slice(),inout observed);
        dump_check(inout obs,verdict);
    } else {obs.push(0);}
    dump_words(inout obs,in l.program.ops);obs.push(l.program.tags.len());for tag in l.program.tags {obs.push(widen_u64(tag));}
    obs.push(l.program.paths.len());for row in l.program.paths {obs.push(row.a);obs.push(row.n);}dump_ids(inout obs,in l.program.path_syms);
    
    obs
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}

// case 0: direct name alias borrow preserves custody
fn case_0()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000010000000000000001000000000000000100000000000000000000000000000002000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 1: direct sink consumes source binds destination
fn case_1()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000010000000000000001000000000000000300000000000000020000000000000000000000000000000300000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000020000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 2: borrow of dead resource rejected
fn case_2()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000010000000000000001000000000000000100000000000000000000000000000002000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 3: sink into live destination rejected
fn case_3()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000100000000000000080000000000000000000000000000000200000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000010000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000010000000000000001000000000000000300000000000000020000000000000000000000000000000300000000000000000000000000000000000000000000000100000000000000040000000000000000000000000000000100000000000000040000000000000001000000000000000000000000000000020000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 4: missing alias refuses path
fn case_4()->bool {
    let raw=words_from_hex("0000000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("00000000000000000000000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 5: root alias shadows then restores original
fn case_5()->bool {
    let raw=words_from_hex("0300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000700000000000000010000000000000001000000000000000000000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000010000000000000001000000000000000100000000000000000000000000000002000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 6: shadowed alias resolves new root
fn case_6()->bool {
    let raw=words_from_hex("0200000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000700000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000c00000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000800000000000000020000000000000000000000010000000200000001000000070000000000000001000000000000000100000000000000000000000000000002000000000000000700000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000007000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 7: restore multiple names across mark
fn case_7()->bool {
    let raw=words_from_hex("0500000000000000000000000000000001000000000000000100000000000000000000000000000002000000000000000700000000000000000000000000000001000000000000000800000000000000000000000000000003000000000000000900000000000000010000000000000002000000000000000000000000000000010000000000000002000000000000000a00000000000000140000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000c00000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("04000000000000000000000000000000020000000000000008000000000000000000000000000000020000000000000000000000010000000000000002000000070000000000000001000000000000000100000000000000000000000000000002000000000000000700000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000007000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 8: restore to empty retains zero alias slots
fn case_8()->bool {
    let raw=words_from_hex("0300000000000000000000000000000001000000000000000100000000000000000000000000000003000000000000000700000000000000010000000000000000000000000000000000000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 9: restore out of range mark is no-op
fn case_9()->bool {
    let raw=words_from_hex("0200000000000000000000000000000001000000000000000700000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000c00000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000080000000000000001000000000000000000000001000000070000000000000001000000000000000100000000000000000000000000000002000000000000000700000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000007000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 10: single field path on unsplit owner borrow
fn case_10()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000010000000000000001000000000000000100000000000000020000000000000003000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 11: nested fields reverse to root-to-leaf order
fn case_11()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e00000000000000000000000000000004000000000000000000000000000000050000000000000015000000000000001e00000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000400000000000000020000000000000000000000000000000000000000000000020000000000000004000000000000000200000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000200000000000000000000000000000004000000000000000200000000000000020000000000000002000000000000000300000000000000010000000000000003000000000000000100000000000000030000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000100000000000000010000000000000002000000000000000400000000000000020000000000000004000000000000000100000000000000020000000000000004000000000000000200000000000000010000000000000001000000000000000100000000000000010000000000000003000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000040000000000000000000000000000000000000000000000030000000000000000000000000000000200000000000000020000000000000000000000000000000200000000000000020000000000000004000000000000000400000000000000020000000000000004000000000000000200000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 12: linear split sibling exact borrow
fn case_12()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000010000000000000001000000000000000800000000000000020000000000000000000000000000000200000000000000020000000000000000000000000000000300000000000000030000000000000002000000000000000200000000000000030000000000000002000000000000000200000000000000030000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000010000000000000001000000000000000100000000000000020000000000000003000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000001000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 13: sink split field retires only selected sibling
fn case_13()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000010000000000000001000000000000000800000000000000020000000000000000000000000000000200000000000000020000000000000000000000000000000300000000000000030000000000000002000000000000000200000000000000030000000000000002000000000000000100000000000000030000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000100000000000000010000000000000001000000000000000200000000000000030000000000000001000000000000000100000000000000020000000000000001000000000000000100000000000000030000000000000002000000000000000200000000000000030000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000200000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 14: copy field of split root creates no linear access
fn case_14()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000008000000000000000000000000000000000000000000000001000000000000000800000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000010000000000000001000000000000000800000000000000020000000000000000000000000000000200000000000000020000000000000000000000000000000300000000000000030000000000000002000000000000000200000000000000030000000000000002000000000000000200000000000000030000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000100000000000000010000000000000001000000000000000800000000000000030000000000000001000000000000000100000000000000080000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000008000000000000000800000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 15: unrecognized field sink remains conservative borrow
fn case_15()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000000001000000000000000100000000000000010000000000000008000000000000000000000000000000000000000000000001000000000000000800000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000010000000000000001000000000000000100000000000000080000000000000003000000000000000100000000000000010000000000000008000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000008000000000000000800000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 16: whole split resource consumes all leaves
fn case_16()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000100000000000000080000000000000002000000000000000000000000000000020000000000000002000000000000000000000000000000030000000000000003000000000000000200000000000000020000000000000003000000000000000100000000000000010000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000100000000000000010000000000000000000000000000000200000000000000010000000000000000000000000000000100000000000000010000000000000005000000000000000200000000000000020000000000000003000000000000000200000000000000020000000000000003000000000000000300000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000020000000000000000000000000000000400000000000000010000000000000004000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 17: prefix retained on successful path
fn case_17()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000050000000000000015000000000000001e00000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000004000000000000000000000000000000020000000000000004000000000000000200000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000200000000000000000000000000000004000000000000000200000000000000020000000000000002000000000000000300000000000000010000000000000003000000000000000100000000000000030000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000100000000000000010000000000000002000000000000000400000000000000020000000000000004000000000000000100000000000000020000000000000004000000000000000200000000000000010000000000000001000000000000000100000000000000010000000000000003000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000040000000000000000000000000000000000000000000000030000000000000000000000000000000200000000000000020000000000000000000000000000000200000000000000020000000000000004000000000000000400000000000000020000000000000004000000000000000200000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 18: partial failed field traversal preserves caller prefix
fn case_18()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000020000000000000000000000000000000a000000000000001400000000000000000000000000000000000000000000000000000000000000050000000000000015000000000000001e0000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000ffffffff0000000000000000000000000100000000000000020000000000000001000000000000000400000000000000000000000000000001000000000000000400000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff00000000000000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 19: literal is place-like but not resolvable
fn case_19()->bool {
    let raw=words_from_hex("01000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000029000000000000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 20: index disallowed even with checked tuple literal
fn case_20()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000000000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000002000000000000000000000000000000020000000000000000000000000000000100000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000001000000000000000500000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 21: tuple first index resolves interned zero field
fn case_21()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000000000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a0000000000000014000000000000000200000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000001000000000000000500000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000100000000000000000000000000000005000000000000000200000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000000000000000000001000000000000000100000000000000050000000000000003000000000000000100000000000000010000000000000005000000000000000100000000000000010000000000000001000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000001000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000005000000000000000500000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 22: tuple last index resolves existing decimal symbol
fn case_22()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000200000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a0000000000000014000000000000000200000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000006000000000000000000000000000000000000000000000001000000000000000600000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000100000000000000000000000000000006000000000000000200000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000000000000000000001000000000000000100000000000000060000000000000003000000000000000100000000000000010000000000000006000000000000000100000000000000010000000000000001000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000001000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000006000000000000000600000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 23: tuple interior index interns canonical new decimal
fn case_23()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000100000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a000000000000001400000000000000020000000000000000000000000000000200000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000a000000000000000000000000000000000000000000000001000000000000000a00000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000000000000000000010000000000000001000000000000000a000000000000000300000000000000010000000000000001000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000000000000000000000100000000000000000000000000000004000000000000000100000000000000040000000000000000000000000000000000000000000000030000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000002000000000000000a000000000000000a00000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 24: tuple double-digit existing decimal reused
fn case_24()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000a00000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a0000000000000014000000000000000300000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000009000000000000000000000000000000000000000000000001000000000000000900000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("020000000000000000000000000000000200000000000000010000000000000000000000010000000100000000000000000000000000000001000000000000000100000000000000090000000000000003000000000000000100000000000000010000000000000009000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000001000000000000000000000000000000040000000000000001000000000000000400000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000009000000000000000900000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 25: tuple double-digit new decimal canonical
fn case_25()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000b00000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a000000000000001400000000000000030000000000000000000000000000000200000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000a000000000000000000000000000000000000000000000001000000000000000a00000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000000000000000000010000000000000001000000000000000a000000000000000300000000000000010000000000000001000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000000000000000000000100000000000000000000000000000004000000000000000100000000000000040000000000000000000000000000000000000000000000030000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000002000000000000000a000000000000000a00000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 26: tuple arity upper bound refuses exact endpoint
fn case_26()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000300000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000002000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 27: tuple zero arity refuses any index
fn case_27()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000000000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000007000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 28: named type with arity is not tuple
fn case_28()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000100000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000004000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 29: function arity is not tuple
fn case_29()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000100000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000005000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 30: missing span resolves Infer and refuses
fn case_30()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000100000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 31: noninteger literal refuses
fn case_31()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000001000000000000000000000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000002000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 32: wide high word refuses integer literal
fn case_32()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000000000000000000010000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000002000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 33: dynamic name index refuses
fn case_33()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000030000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000002000000000000000a00000000000000140000000000000002000000000000000000000000000000000000000000000006000000000000001f00000000000000280000000000000000000000000000000100000000000000000000000000000001000000000000000a00000000000000140000000000000002000000000000000000000000000000020000000000000001000000000000000100000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("02000000000000000000000000000000020000000000000001000000000000000000000001000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 34: nested fixed indices intern new labels in leaf-first order
fn case_34()->bool {
    let raw=words_from_hex("0100000000000000000000000000000001000000000000000100000000000000050000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000100000000000000000000000000000006000000000000001f000000000000002800000000000000000000000000000001000000000000000000000000000000010000000000000029000000000000002a0000000000000000000000000000000b00000000000000000000000000000006000000000000001f00000000000000280000000000000002000000000000000300000000000000000000000000000002000000000000000a00000000000000140000000000000002000000000000001f000000000000002800000000000000030000000000000000000000000000000400000000000000010000000000000001000000000000000100000000000000000000000000000002000000000000000b000000000000000a000000000000000000000000000000000000000000000002000000000000000b000000000000000a00000000000000000000000000000001000000000000000c00000000000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000008000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let expected=words_from_hex("0200000000000000000000000000000002000000000000000100000000000000000000000100000001000000000000000000000000000000010000000000000002000000000000000b000000000000000a000000000000000400000000000000010000000000000002000000000000000b000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000000000000000000000100000000000000000000000000000004000000000000000100000000000000040000000000000000000000000000000000000000000000030000000000000000000000000000000200000000000000020000000000000000000000000000000200000000000000020000000000000004000000000000000b000000000000000a000000000000000b000000000000000a00000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

```
