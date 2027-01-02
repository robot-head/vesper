# Lower flush pure replay, part 1 of 2

Concatenate the Vesper blocks in alphabetical part order, preserving newlines. See [LowerFlushProof.md](LowerFlushProof.md) for scope and expected observations.

```vesper
fn min_u64(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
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

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

pub fn n32(value: u64) -> u32 {
    wrapping_u32(value)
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

pub struct WorkVectors {
    ids: ChunkSeq[ChunkSeq[u32]],
    words: ChunkSeq[ChunkSeq[u64]],
    bytes: ChunkSeq[ChunkSeq[u8]],
    flags: ChunkSeq[ChunkSeq[bool]],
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

pub fn work_vectors() -> WorkVectors {
    WorkVectors {
        ids: ChunkSeq::new[ChunkSeq[u32]](),
        words: ChunkSeq::new[ChunkSeq[u64]](),
        bytes: ChunkSeq::new[ChunkSeq[u8]](),
        flags: ChunkSeq::new[ChunkSeq[bool]](),
    }
}

const NONE32: u32 = 4294967295;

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
}

struct Types {work:WorkVectors}
fn make_types()->Types {Types{work:work_vectors()}}

pub copy struct FnR {
    key: u32,
    name: u32,
    has_body: bool,
    // This row supplies a compile-time initializer.
    constant: bool,
    fip: bool,
    body: u64,
    // params pms[param_start..param_start+param_count]
    param_start: u64,
    param_count: u64,
    result: u32,
    effects: u32,
    // generics gens[generic_start..generic_start+generic_count]
    generic_start: u64,
    generic_count: u64,
    // capabilities caps[cap_start..cap_start+2*cap_count] (label, effect)
    cap_start: u64,
    cap_count: u64,
    // the function a `return` leaves (a handler body's enclosing owner)
    owner: u32,
    // external captures exts[ext_start..ext_start+ext_count]
    ext_start: u64,
    ext_count: u64,
}

pub copy struct Pm {
    name: u32,
    pass: u8,
    // Lowering passes an inout callback as in. Keep the source mode for diagnostics.
    lent_inout: bool,
    proj_start: u64,
    proj_count: u64,
    ty: u32,
    s0: u64,
    s1: u64,
}

pub copy struct Gn {
    name: u32,
    bound: u8,
    is_row: bool,
    // Optional type or effect row, in declaration order. NONE32 means required.
    default_ty: u32,
}

pub copy struct PathR {
    a: u64,
    n: u64,
}
copy struct Bk {
    param: u32,
    term: u8,
    term_start: u64,
    term_count: u64,
}

copy struct In {
    block: u64,
    dest: u32,
    ty: u32,
    s0: u64,
    s1: u64,
    fallible: bool,
    action: bool,
    read: bool,
    op: u8,
    a: u64,
    n: u64,
}

struct Ast {pms:ChunkSeq[Pm],projs:ChunkSeq[u64],paths:ChunkSeq[PathR],psyms:ChunkSeq[u32],gens:ChunkSeq[Gn],exts:ChunkSeq[u32]}
struct Ctx {names:Names,types:Types}
struct L {
    handler_restores:ChunkSeq[u64],ctx:Ctx,ast:Ast,program:Program,path_map:ChunkSeq[u64],
    next_id:u32,cur_block:u64,blocks:ChunkSeq[Bk],insts:ChunkSeq[In],operands:ChunkSeq[u64],operand_tags:ChunkSeq[u8],
    value_types:ChunkSeq[u32],local_ty:ChunkSeq[u32],locals:ChunkSeq[u32],
    div_sym:u32,rem_sym:u32,shl_sym:u32,shr_sym:u32,
}


impl Ast {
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

    pub fn generic(in self, i: u64) -> Gn {
        match self.gens.try_get(i) {
            Option::Some(row) => row,
            Option::None => Gn { name: 0, bound: 0, is_row: false, default_ty: NONE32 },
        }
    }

    pub fn path(in self, i: u64) -> PathR {
        match self.paths.try_get(i) {
            Option::Some(row) => row,
            Option::None => PathR { a: 0, n: 0 },
        }
    }

    pub fn psym(in self, i: u64) -> u32 {
        u32_at(in self.psyms, i)
    }

    pub fn proj(in self, i: u64) -> u64 {
        widen_u64(n32(u64_at(in self.projs, i)))
    }

    pub fn ext(in self, i: u64) -> u32 {
        u32_at(in self.exts, i)
    }
}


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


pub const NONE64: u64 = 18446744073709551615;

const LOW32: u64 = 4294967295;

const PENDING_RESTORE: u64 = 9223372036854775808;

const RESTORE_WORDS: u64 = 2;

pub fn take_vector[T](inout pool: ChunkSeq[ChunkSeq[T]]) -> ChunkSeq[T] {
    match pool.pop() {
        Option::Some(values) => values,
        Option::None => ChunkSeq::new[T](),
    }
}

pub fn return_vector[T: mod affine](inout pool: ChunkSeq[ChunkSeq[T]], sink values: ChunkSeq[T]) {
    let mut buf = values;
    buf.clear();
    pool.push(sink buf);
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

fn copy_words(in words: ChunkSeq[u64]) -> ChunkSeq[u64] {
    let mut r#out: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words.len());
    r#out.extend(in words.as_slice());
    r#out
}

fn put(inout l.{operand_tags, operands}: L, word: u64, tag: u8) {
    l.operands.push(word);
    l.operand_tags.push(tag);
}

fn put_p(inout l.{program.ops, program.tags}: L, word: u64, tag: u8) {
    l.program.put(word, tag);
}

fn sop(in l: L, i: u64) -> u64 {
    u64_at(in l.operands, i)
}

pub fn new_block(inout l.{blocks}: L) -> u64 {
    let n = l.blocks.len();
    l.blocks.push(Bk { param: NONE32, term: Term::Unreachable, term_start: 0, term_count: 0 });
    n
}

pub fn set_param(inout l: L, block_id: u64, value: u32) {
    let mut row = bk(in l, block_id);
    row.param = value;
    let ok = l.blocks.try_set(block_id, row);
}

fn set_term(inout l: L, block_id: u64, term: u8, ops_start: u64) {
    let mut row = bk(in l, block_id);
    row.term = term;
    row.term_start = ops_start;
    row.term_count = l.operands.len() -% ops_start;
    let ok = l.blocks.try_set(block_id, row);
}

pub fn jump(inout l: L, from: u64, to: u64, arg: u32) {
    let ops_start = l.operands.len();
    put(inout l, to, Tag::Block);
    if arg == NONE32 {
        put(inout l, 0, Tag::Raw);
    } else {
        put(inout l, 1, Tag::Raw);
        put(inout l, w(arg), Tag::Value);
    }
    set_term(inout l, from, Term::Jump, ops_start);
}

fn branch(inout l: L, from: u64, condition: u32, then_block: u64, else_block: u64) {
    let ops_start = l.operands.len();
    put(inout l, w(condition), Tag::Value);
    put(inout l, then_block, Tag::Block);
    put(inout l, else_block, Tag::Block);
    set_term(inout l, from, Term::Branch, ops_start);
}

fn bk(in l: L, i: u64) -> Bk {
    match l.blocks.try_get(i) {
        Option::Some(row) => row,
        Option::None => Bk { param: NONE32, term: Term::Unreachable, term_start: 0, term_count: 0 },
    }
}

fn inst_at(in l: L, i: u64) -> In {
    match l.insts.try_get(i) {
        Option::Some(inst) => inst,
        Option::None => In {
            block: 0,
            dest: 0,
            ty: 0,
            s0: 0,
            s1: 0,
            fallible: false,
            action: false,
            read: false,
            op: Op::Unit,
            a: 0,
            n: 0,
        },
    }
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

fn ppath(inout l.{path_map, program.path_syms, program.paths, ast}: L, input_path: u64) -> u64 {
    let entry = u64_at(in l.path_map, input_path);
    if entry != 0 {
        return entry -% 1;
    }
    let path_row = l.ast.path(input_path);
    let mut syms = ChunkSeq::with_capacity[u32](path_row.n);
    syms.resize(path_row.n, 0);
    for k in 0..path_row.n {
        syms.try_set(k, l.ast.psym(add(path_row.a, k)));
    }
    let id = l.program.add_path(in syms);
    loop {
        if l.path_map.len() > input_path {
            break;
        }
        l.path_map.push(0);
    }
    let ok = l.path_map.try_set(input_path, inc(id));
    id
}

fn cmp_names(in names: Names, a: u32, b: u32) -> u8 {
    if a == b {
        return 1;
    }
    let len_a = names.size(a);
    let len_b = names.size(b);
    let n = if len_a < len_b { len_a } else { len_b };
    for i in 0..n {
        let byte_a = names.byte(a, i);
        let byte_b = names.byte(b, i);
        if byte_a < byte_b {
            return 0;
        }
        if byte_a > byte_b {
            return 2;
        }
    }
    if len_a < len_b {
        0
    } else if len_a > len_b {
        2
    } else {
        1
    }
}

fn sort_by_name(in names: Names, inout words: ChunkSeq[u64]) {
    let n = words.len();
    let mut src = copy_words(in words);
    let mut dst: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n);
    dst.resize(n, 0);
    let mut width: u64 = 1;
    loop {
        if width >= n {
            break;
        }
        let mut lo: u64 = 0;
        loop {
            if lo >= n {
                break;
            }
            let mid = min_u64(add(lo, width), n);
            let hi = min_u64(add(mid, width), n);
            let mut i = lo;
            let mut j = mid;
            let mut k = lo;
            loop {
                if k >= hi {
                    break;
                }
                let take_left = if i < mid && j < hi {
                    let sym_a = n32(wrapping_shr_u64(u64_at(in src, i), 32));
                    let sym_b = n32(wrapping_shr_u64(u64_at(in src, j), 32));
                    cmp_names(in names, sym_a, sym_b) != 2
                } else {
                    i < mid
                };
                if take_left {
                    let ok = dst.try_set(k, u64_at(in src, i));
                    i = inc(i);
                } else {
                    let ok = dst.try_set(k, u64_at(in src, j));
                    j = inc(j);
                }
                k = inc(k);
            }
            lo = hi;
        }
        swap(inout src, inout dst);
        width = width *% 2;
    }
    words = src;
}

fn local_of(in l: L, sym: u32) -> u32 {
    let entry = u32_at(in l.local_ty, w(sym));
    if entry == 0 { NONE32 } else { entry -% 1 }
}

fn set_local(inout l.{local_ty, locals}: L, sym: u32, ty: u32) {
    if u32_at(in l.local_ty, w(sym)) == 0 {
        l.locals.push(sym);
    }
    set_by_symbol(inout l.local_ty, sym, ty +% 1);
}

fn file_restores(inout restores: ChunkSeq[u64], local: u64, placed: u64) {
    let key = local | PENDING_RESTORE;
    let mut found = NONE64;
    let mut at: u64 = 0;
    while at < restores.len() {
        if restores.try_get(at) == Option::Some(key) {
            found = at;
        }
        let count = restores.try_get(inc(at)).unwrap_or(0);
        at = add(add(at, RESTORE_WORDS), count *% RESTORE_WORDS);
    }
    if found != NONE64 {
        let _ = restores.try_set(found, placed);
    }
}

fn header(inout l: L, func: FnR) {
    put_p(inout l, func.param_count, Tag::Raw);
    for i in 0..func.param_count {
        let param = l.ast.param(add(func.param_start, i));
        put_p(inout l, w(param.name), Tag::Name);
        put_p(inout l, widen_u64(param.pass), Tag::Raw);
        put_p(inout l, param.proj_count, Tag::Raw);
        for j in 0..param.proj_count {
            let id = ppath(inout l, l.ast.proj(add(param.proj_start, j)));
            put_p(inout l, id, Tag::Path);
        }
        put_p(inout l, w(param.ty), Tag::Type);
        put_p(inout l, param.s0, Tag::SourceOffset);
        put_p(inout l, param.s1, Tag::SourceOffset);
    }
    put_p(inout l, w(func.result), Tag::Type);
    put_p(inout l, w(func.effects), Tag::Type);
    // bounds: the non-row generics by name; a repeated name keeps its last.
    let mut generic_keys: ChunkSeq[u64] = ChunkSeq::new[u64]();
    for i in 0..func.generic_count {
        let generic = l.ast.generic(add(func.generic_start, i));
        if !generic.is_row {
            generic_keys.push(wrapping_shl_u64(w(generic.name), 32) | add(func.generic_start, i));
        }
    }
    sort_by_name(in l.ctx.names, inout generic_keys);
    let mut bound_generics: ChunkSeq[u64] = take_vector[u64](inout l.ctx.types.work.words);
    for i in 0..generic_keys.len() {
        let key = u64_at(in generic_keys, i);
        let is_last = inc(i) >= generic_keys.len()
            || wrapping_shr_u64(u64_at(in generic_keys, inc(i)), 32) != wrapping_shr_u64(key, 32);
        if is_last {
            bound_generics.push(key & LOW32);
        }
    }
    put_p(inout l, bound_generics.len(), Tag::Raw);
    for i in 0..bound_generics.len() {
        let generic = l.ast.generic(u64_at(in bound_generics, i));
        put_p(inout l, w(generic.name), Tag::Name);
        put_p(inout l, widen_u64(generic.bound), Tag::Raw);
    }
    // external captures (sorted when the handler body was nested)
    put_p(inout l, func.ext_count, Tag::Raw);
    for i in 0..func.ext_count {
        put_p(inout l, w(l.ast.ext(add(func.ext_start, i))), Tag::Name);
    }
    let count_at = l.program.ops.len();
    put_p(inout l, 0, Tag::Raw);
    let mut typed_count: u64 = 0;
    for value in 0..l.value_types.len() {
        let ty = u32_at(in l.value_types, value);
        if ty != NONE32 {
            put_p(inout l, value, Tag::Value);
            put_p(inout l, w(ty), Tag::Type);
            typed_count = typed_count +% 1;
        }
    }
    let _ = l.program.ops.try_set(count_at, typed_count);
    let mut local_keys = ChunkSeq::with_capacity[u64](l.locals.len());
    for i in 0..l.locals.len() {
        local_keys.push(wrapping_shl_u64(w(u32_at(in l.locals, i)), 32));
    }
    sort_by_name(in l.ctx.names, inout local_keys);
    put_p(inout l, local_keys.len(), Tag::Raw);
    for i in 0..local_keys.len() {
        let sym = n32(wrapping_shr_u64(u64_at(in local_keys, i), 32));
        put_p(inout l, w(sym), Tag::Name);
        put_p(inout l, w(local_of(in l, sym)), Tag::Type);
    }
    return_vector[u64](inout l.ctx.types.work.words, sink bound_generics);
}

fn flush(inout l: L, func: FnR) {
    let block_count = l.blocks.len();
    // Instructions grouped by block, in order (a counting sort).
    let mut block_starts: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](inc(block_count));
    block_starts.resize(inc(block_count), 0);
    for inst in l.insts.as_slice() {
        let slot = inst.block +% 1;
        let _ = block_starts.try_set(slot, u64_at(in block_starts, slot) +% 1);
    }
    for block_id in 0..block_count {
        let ok = block_starts.try_set(
            inc(block_id),
            add(u64_at(in block_starts, block_id), u64_at(in block_starts, inc(block_id))),
        );
    }
    let mut block_fill = copy_words(in block_starts);
    let mut inst_order: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](l.insts.len());
    inst_order.resize(l.insts.len(), 0);
    let mut index: u64 = 0;
    for inst in l.insts.as_slice() {
        let block_id = inst.block;
        let slot = u64_at(in block_fill, block_id);
        let _ = inst_order.try_set(slot, index);
        let _ = block_fill.try_set(block_id, slot +% 1);
        index = index +% 1;
    }
    // A block's input token is its index. Allocate action tokens in
    // instruction order while emitting each block.
    let mut next_token = block_count;
    // Instruction ordering is fixed. Reuse its fill cursors for outgoing tokens.
    let mut outgoing = block_fill;
    // Count incoming edges to reserve the right number of pairs per header.
    let mut incoming: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](block_count);
    incoming.resize(block_count, 0);
    for block_id in 0..block_count {
        let block_row = bk(in l, block_id);
        for j in block_row.term_start..add(block_row.term_start, block_row.term_count) {
            if u8_at(in l.operand_tags, j) == Tag::Block {
                let target = sop(in l, j);
                let ok = incoming.try_set(target, inc(u64_at(in incoming, target)));
            }
        }
    }
    // The function row.
    let header_start = l.program.ops.len();
    header(inout l, func);
    let header_len = l.program.ops.len() -% header_start;
    let first_block = l.program.blocks.len();
    for block_id in 0..block_count {
        let block_row = bk(in l, block_id);
        let block_header_start = l.program.ops.len();
        put_p(inout l, block_id, Tag::Raw);
        let edge_count = u64_at(in incoming, block_id);
        put_p(inout l, edge_count, Tag::Raw);
        let ok = incoming.try_set(block_id, l.program.ops.len());
        for _ in 0..edge_count {
            put_p(inout l, 0, Tag::Block);
            put_p(inout l, 0, Tag::Raw);
        }
        let outgoing_at = l.program.ops.len();
        put_p(inout l, 0, Tag::Raw);
        if block_row.param == NONE32 {
            put_p(inout l, 0, Tag::Raw);
        } else {
            put_p(inout l, 1, Tag::Raw);
            put_p(inout l, w(block_row.param), Tag::Value);
        }
        let block_header_len = l.program.ops.len() -% block_header_start;
        let first_inst = l.program.insts.len();
        let mut token = block_id;
        let begin = u64_at(in block_starts, block_id);
        let end = u64_at(in block_starts, block_id +% 1);
        for i in inst_order[begin..end] {
            let inst = inst_at(in l, i);
            let ops_start = l.program.ops.len();
            let limit = inst.a +% inst.n;
            if inst.op == Op::Handle {
                file_restores(inout l.handler_restores, inst.a, ops_start);
            }
            l.program.ops.extend(in l.operands[inst.a..limit]);
            l.program.tags.extend(in l.operand_tags[inst.a..limit]);
            let has_token = inst.action || inst.read;
            let tin = if has_token { token } else { 0 };
            if inst.action {
                token = next_token;
                next_token = next_token +% 1;
            }
            l.program.insts.push(InstRow {
                dest: inst.dest,
                ty: inst.ty,
                s0: inst.s0,
                s1: inst.s1,
                has_token: if has_token { 1 } else { 0 },
                tin,
                tout: if has_token { token } else { 0 },
                fallible: if inst.fallible { 1 } else { 0 },
                op: inst.op,
                a: ops_start,
                n: inst.n,
            });
        }
        let _ = outgoing.try_set(block_id, token);
        let _ = l.program.ops.try_set(outgoing_at, token);
        let inst_count = l.program.insts.len() -% first_inst;
        let term_start = l.program.ops.len();
        let limit = block_row.term_start +% block_row.term_count;
        l.program.ops.extend(in l.operands[block_row.term_start..limit]);
        l.program.tags.extend(in l.operand_tags[block_row.term_start..limit]);
        l.program.blocks.push(BlockRow {
            ha: block_header_start,
            hn: block_header_len,
            i0: first_inst,
            ic: inst_count,
            term: block_row.term,
            ta: term_start,
            tn: l.program.ops.len() -% term_start,
        });
    }
    // Visit each terminator again to fill the reserved pairs in source order.
    for block_id in 0..block_count {
        let block_row = bk(in l, block_id);
        let token = u64_at(in outgoing, block_id);
        for j in block_row.term_start..add(block_row.term_start, block_row.term_count) {
            if u8_at(in l.operand_tags, j) == Tag::Block {
                let target = sop(in l, j);
                if target < block_count {
                    let source_at = u64_at(in incoming, target);
                    let token_at = inc(source_at);
                    let source_set = l.program.ops.try_set(source_at, block_id);
                    let token_set = l.program.ops.try_set(token_at, token);
                    let cursor_set = incoming.try_set(target, inc(token_at));
                }
            }
        }
    }
    // The trailer: no fip side tables at lowering.
    let trailer_start = l.program.ops.len();
    for j in 0..5 {
        put_p(inout l, 0, Tag::Raw);
    }
    l.program.fns.push(FnRow {
        name: func.name,
        ha: header_start,
        hn: header_len,
        b0: first_block,
        bc: block_count,
        ta: trailer_start,
        tn: l.program.ops.len() -% trailer_start,
    });
}

pub fn fresh(inout l.{next_id, value_types}: L) -> u32 {
    let id = l.next_id;
    l.next_id = id +% 1;
    l.value_types.push(NONE32);
    id
}

pub fn set_val(inout l.{value_types}: L, value: u32, ty: u32) {
    let ok = l.value_types.try_set(w(value), ty);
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


fn lower_names()->Names {
    let mut text=ChunkSeq::new[u8]();let mut starts=ChunkSeq::new[u64]();
    for i in 0..141 {
        starts.push(text.len());
        if i==0 {text.extend(in "z".as_bytes());}
        if i==1 {text.extend(in "a".as_bytes());}
        if i==2 {text.extend(in "aa".as_bytes());}
        if i==3 {text.extend(in "b".as_bytes());}
        if i==4 {text.extend(in "a0".as_bytes());}
        if i==5 {text.extend(in "c".as_bytes());}
        if i==6 {text.extend(in "black_box".as_bytes());}
        if i==7 {text.extend(in "assign".as_bytes());}
        if i==8 {text.extend(in "raise".as_bytes());}
        if i==9 {text.extend(in "/".as_bytes());}
        if i==10 {text.extend(in "%".as_bytes());}
        if i==11 {text.extend(in "<<".as_bytes());}
        if i==12 {text.extend(in ">>".as_bytes());}
        if i==63 {text.extend(in "T".as_bytes());}
        if i==80 {text.extend(in "func".as_bytes());}
        if i==81 {text.extend(in "$synthetic".as_bytes());}
    }
    starts.push(text.len());
    Names{text,starts,hashes:ChunkSeq::new[u64](),slots:ChunkSeq::new[u32](),mask:0}
}
fn lower_new()->L {
    L{handler_restores:ChunkSeq::new[u64](),ctx:Ctx{names:lower_names(),types:make_types()},
    ast:Ast{pms:ChunkSeq::new[Pm](),projs:ChunkSeq::new[u64](),paths:ChunkSeq::new[PathR](),psyms:ChunkSeq::new[u32](),gens:ChunkSeq::new[Gn](),exts:ChunkSeq::new[u32]()},
    program:program_new(),path_map:ChunkSeq::new[u64](),next_id:0,cur_block:0,blocks:ChunkSeq::new[Bk](),insts:ChunkSeq::new[In](),operands:ChunkSeq::new[u64](),operand_tags:ChunkSeq::new[u8](),
    value_types:ChunkSeq::new[u32](),local_ty:ChunkSeq::new[u32](),locals:ChunkSeq::new[u32](),div_sym:9,rem_sym:10,shl_sym:11,shr_sym:12}
}
fn take_raw(in raw:ChunkSeq[u64],inout at:u64)->u64 {
    let v=u64_at(in raw,at);at=inc(at);v
}
fn decode_lower(in raw:ChunkSeq[u64])->L {
    let mut l=lower_new();let mut at:u64=0;
    let prefix=take_raw(in raw,inout at);let _=take_raw(in raw,inout at);
    if prefix%2!=0 {
        l.program.put(777,Tag::Raw);
        l.program.blocks.push(BlockRow{ha:0,hn:0,i0:0,ic:0,term:Term::Unreachable,ta:0,tn:0});
        l.program.insts.push(InstRow{dest:99,ty:1,s0:0,s1:0,has_token:0,tin:0,tout:0,fallible:0,op:Op::Unit,a:0,n:0});
        l.program.fns.push(FnRow{name:79,ha:0,hn:0,b0:0,bc:1,ta:0,tn:0});
    }
    let np=take_raw(in raw,inout at);
    for i in 0..np {
        let n=take_raw(in raw,inout at);let start=l.ast.psyms.len();
        for j in 0..n {l.ast.psyms.push(n32(take_raw(in raw,inout at)));}
        l.ast.paths.push(PathR{a:start,n});
    }
    let npmap=take_raw(in raw,inout at);
    for i in 0..npmap {let _=ppath(inout l,take_raw(in raw,inout at));}
    let nparams=take_raw(in raw,inout at);
    for i in 0..nparams {
        let name=n32(take_raw(in raw,inout at));let pass=wrapping_u8(take_raw(in raw,inout at));let ty=n32(take_raw(in raw,inout at));let s0=take_raw(in raw,inout at);let s1=take_raw(in raw,inout at);
        let n=take_raw(in raw,inout at);let start=l.ast.projs.len();
        for j in 0..n {l.ast.projs.push(take_raw(in raw,inout at));}
        l.ast.pms.push(Pm{name,pass,ty,s0,s1,proj_start:start,proj_count:n,lent_inout:false});
    }
    let ng=take_raw(in raw,inout at);
    for i in 0..ng {let name=n32(take_raw(in raw,inout at));let bound=wrapping_u8(take_raw(in raw,inout at));let is_row=take_raw(in raw,inout at)!=0;l.ast.gens.push(Gn{name,bound,is_row,default_ty:NONE32});}
    let nx=take_raw(in raw,inout at);
    for i in 0..nx {l.ast.exts.push(n32(take_raw(in raw,inout at)));}
    let nl=take_raw(in raw,inout at);
    for i in 0..nl {let name=n32(take_raw(in raw,inout at));let ty=n32(take_raw(in raw,inout at));set_local(inout l,name,ty);}
    let nv=take_raw(in raw,inout at);
    for i in 0..nv {let ty=n32(take_raw(in raw,inout at));let value=fresh(inout l);set_val(inout l,value,ty);}
    let nb=take_raw(in raw,inout at);
    for i in 0..nb {let b=new_block(inout l);let p=n32(take_raw(in raw,inout at));if p!=NONE32{set_param(inout l,b,p);}}
    let ni=take_raw(in raw,inout at);
    for i in 0..ni {
        l.cur_block=take_raw(in raw,inout at);
        let op=wrapping_u8(take_raw(in raw,inout at));let s0=take_raw(in raw,inout at);let s1=take_raw(in raw,inout at);let ty=n32(take_raw(in raw,inout at));
        let fallible=take_raw(in raw,inout at)!=0;let supplied_action=take_raw(in raw,inout at)!=0;
        let operands=l.operands.len();let n=take_raw(in raw,inout at);
        if op==Op::Read {
            let root=n32(take_raw(in raw,inout at));let path=take_raw(in raw,inout at);let pass=wrapping_u8(take_raw(in raw,inout at));let mut projs=ChunkSeq::new[u64]();
            for j in 0..n {projs.push(take_raw(in raw,inout at));}
            put_read(inout l,root,path,pass,in projs);
        } else {
            for j in 0..n {let v=take_raw(in raw,inout at);let tag=wrapping_u8(take_raw(in raw,inout at));put(inout l,v,tag);}
        }
        let dest=fresh(inout l);set_val(inout l,dest,ty);
        l.insts.push(In{block:l.cur_block,dest,ty,s0,s1,fallible,action:supplied_action,read:op==Op::Read,op,a:operands,n:l.operands.len() -% operands});
    }
    for b in 0..nb {
        let term=wrapping_u8(take_raw(in raw,inout at));
        let n=take_raw(in raw,inout at);
        if term==255 {continue;}
        if term==Term::Jump {
            let target=take_raw(in raw,inout at);let arg=n32(take_raw(in raw,inout at));jump(inout l,b,target,arg);
        } else if term==Term::Branch {
            let cond=n32(take_raw(in raw,inout at));let yes=take_raw(in raw,inout at);let no=take_raw(in raw,inout at);branch(inout l,b,cond,yes,no);
        } else {
            let start=l.operands.len();
            for j in 0..n {let v=take_raw(in raw,inout at);let tag=wrapping_u8(take_raw(in raw,inout at));put(inout l,v,tag);}
            set_term(inout l,b,term,start);
        }
    }
    let nr=take_raw(in raw,inout at);
    for i in 0..nr {l.handler_restores.push(take_raw(in raw,inout at));}
    l
}
fn fixture_function(in l:L,result:u32)->FnR {
    FnR{key:80,name:80,has_body:true,constant:false,fip:false,body:0,param_start:0,param_count:l.ast.pms.len(),result,effects:0,generic_start:0,generic_count:l.ast.gens.len(),cap_start:0,cap_count:0,owner:80,ext_start:0,ext_count:l.ast.exts.len()}
}
fn dump_words(inout obs:ChunkSeq[u64],in xs:ChunkSeq[u64]) {obs.push(xs.len());obs.extend(in xs.as_slice());}
fn dump_small(inout obs:ChunkSeq[u64],in xs:ChunkSeq[u32]) {obs.push(xs.len());for x in xs {obs.push(w(x));}}
fn dump_lower(in l:L)->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    dump_words(inout obs,in l.program.ops);obs.push(l.program.tags.len());for tag in l.program.tags {obs.push(widen_u64(tag));}
    obs.push(l.program.fns.len());for row in l.program.fns {obs.push(w(row.name));obs.push(row.ha);obs.push(row.hn);obs.push(row.b0);obs.push(row.bc);obs.push(row.ta);obs.push(row.tn);}
    obs.push(l.program.blocks.len());for row in l.program.blocks {obs.push(row.ha);obs.push(row.hn);obs.push(row.i0);obs.push(row.ic);obs.push(widen_u64(row.term));obs.push(row.ta);obs.push(row.tn);}
    obs.push(l.program.insts.len());for row in l.program.insts {obs.push(w(row.dest));obs.push(w(row.ty));obs.push(row.s0);obs.push(row.s1);obs.push(row.has_token);obs.push(row.tin);obs.push(row.tout);obs.push(row.fallible);obs.push(widen_u64(row.op));obs.push(row.a);obs.push(row.n);}
    obs.push(l.program.paths.len());for row in l.program.paths {obs.push(row.a);obs.push(row.n);}
    dump_small(inout obs,in l.program.path_syms);dump_words(inout obs,in l.path_map);dump_words(inout obs,in l.handler_restores);
    obs
}
fn observe(in raw:ChunkSeq[u64])->ChunkSeq[u64] {
    let mut l=decode_lower(in raw);let f=fixture_function(in l,n32(u64_at(in raw,1)));flush(inout l,f);
    let mut obs=dump_lower(in l);
    
    obs
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}

// case 0: empty return block and empty function header
fn case_0()->bool {
    let raw=words_from_hex("020000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffff00000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("13000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000006000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000900000000000000000000000000000001000000000000000e0000000000000005000000000000000100000000000000090000000000000004000000000000000000000000000000000000000000000000000000000000000d00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 1: scalar read and constant threaded independently
fn case_1()->bool {
    let raw=words_from_hex("020000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000a000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff0000000002000000000000000000000000000000020000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000001000000000000002a00000000000000000000000000000000000000000000000100000000000000010000000000000006000000000000000000000000000000");
    let expected=words_from_hex("2000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000a0000000000000014000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000001000000000000000000000000000000000000000000000003000000000000000800000000000000080000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000600000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000001100000000000000000000000000000001000000000000001b0000000000000005000000000000000100000000000000110000000000000004000000000000000000000000000000020000000000000000000000000000001a00000000000000010000000000000002000000000000000000000000000000010000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000150000000000000004000000000000000100000000000000010000000000000064000000000000006e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 2: sink parameter read and return reaches actual balanced verdict
fn case_2()->bool {
    let raw=words_from_hex("020000000000000002000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000002000000000000000a000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000020000000000000064000000000000006e00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("1d00000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000a00000000000000140000000000000002000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d00000000000000000000000000000001000000000000000000000000000000000000000000000003000000000000000800000000000000080000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000f00000000000000000000000000000001000000000000001800000000000000050000000000000001000000000000000f0000000000000004000000000000000000000000000000010000000000000000000000000000001700000000000000010000000000000001000000000000000000000000000000020000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000130000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 3: unconsumed sink rejected by actual verifier
fn case_3()->bool {
    let raw=words_from_hex("020000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000002000000000000000a0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffff00000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("1900000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000000000000000000000000000100000000000000000000000000000000000000000000000300000000000000080000000000000008000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000006000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000f00000000000000000000000000000001000000000000001400000000000000050000000000000001000000000000000f0000000000000004000000000000000000000000000000000000000000000000000000000000001300000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 4: borrowed linear parameter not consumed
fn case_4()->bool {
    let raw=words_from_hex("020000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000a0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffff0000000001000000000000000000000000000000020000000000000064000000000000006e00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("1f00000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000a0000000000000014000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0000000000000000000000000000000100000000000000000000000000000000000000000000000300000000000000080000000000000008000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000006000000000000000300000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000001100000000000000000000000000000001000000000000001a0000000000000005000000000000000100000000000000110000000000000004000000000000000000000000000000010000000000000000000000000000001900000000000000010000000000000001000000000000000100000000000000020000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000150000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 5: return sink through jump block parameter
fn case_5()->bool {
    let raw=words_from_hex("020000000000000002000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000002000000000000000a0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000200000000000000ffffffff00000000000000000000000001000000000000000000000000000000020000000000000064000000000000006e000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000002000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("2900000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000a000000000000001400000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000010000000000000000000000000000000000000000000000030000000000000008000000000000000800000000000000030000000000000003000000000000000000000000000000000000000000000000000000000000000600000000000000030000000000000006000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000070000000000000000000000000000000600000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000005000000000000000000000000000000011000000000000000000000000000000020000000000000024000000000000000500000000000000020000000000000011000000000000000400000000000000000000000000000001000000000000000100000000000000190000000000000003000000000000001c0000000000000007000000000000000100000000000000000000000000000000000000000000002300000000000000010000000000000001000000000000000100000000000000020000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000150000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 6: branch both consume same sink and return
fn case_6()->bool {
    let raw=words_from_hex("020000000000000002000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000002000000000000000a0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000002000000000000000200000000000000020000000000000064000000000000006e0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000000000000020000000000000064000000000000006e00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000300000000000000000000000000000001000000000000000200000000000000000000000000000001000000000000000200000000000000060000000000000000000000000000000100000000000000010000000000000006000000000000000000000000000000");
    let expected=words_from_hex("3500000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000a000000000000001400000000000000020000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000010000000000000001000000000000000200000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035000000000000000000000000000000010000000000000000000000000000000000000000000000030000000000000008000000000000000800000000000000030000000000000003000000000000000000000000000000000000000000000000000000000000000600000000000000030000000000000006000000000000000300000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000700000000000000070000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000005000000000000000000000000000000013000000000000000000000000000000030000000000000030000000000000000500000000000000030000000000000013000000000000000400000000000000000000000000000000000000000000000200000000000000170000000000000003000000000000001a00000000000000060000000000000000000000000000000100000000000000000000000000000024000000000000000100000000000000250000000000000006000000000000000100000000000000010000000000000000000000000000002f00000000000000010000000000000002000000000000000200000000000000020000000000000064000000000000006e0000000000000001000000000000000100000000000000010000000000000000000000000000000200000000000000200000000000000004000000000000000100000000000000020000000000000064000000000000006e00000000000000010000000000000002000000000000000200000000000000000000000000000002000000000000002b0000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 7: branch one path leaves sink debt
fn case_7()->bool {
    let raw=words_from_hex("020000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000002000000000000000a0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000100000000000000020000000000000064000000000000006e00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000300000000000000000000000000000001000000000000000200000000000000000000000000000001000000000000000100000000000000060000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("2f00000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000a00000000000000140000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00000000000000000000000000000001000000000000000000000000000000000000000000000003000000000000000800000000000000080000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000600000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000007000000000000000700000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000001100000000000000000000000000000003000000000000002a000000000000000500000000000000030000000000000011000000000000000400000000000000000000000000000000000000000000000200000000000000150000000000000003000000000000001800000000000000060000000000000000000000000000000100000000000000000000000000000022000000000000000100000000000000230000000000000006000000000000000100000000000000000000000000000000000000000000002900000000000000010000000000000001000000000000000100000000000000020000000000000064000000000000006e00000000000000010000000000000001000000000000000100000000000000000000000000000002000000000000001e0000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 8: out parameter unfilled return fault
fn case_8()->bool {
    let raw=words_from_hex("020000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000100000000000000000000000000000001000000000000000000000000000000030000000000000002000000000000000a0000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000ffffffff00000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("1900000000000000010000000000000000000000000000000300000000000000000000000000000002000000000000000a000000000000001400000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000000000000000000000000000100000000000000000000000000000000000000000000000300000000000000080000000000000008000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000006000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000f00000000000000000000000000000001000000000000001400000000000000050000000000000001000000000000000f0000000000000004000000000000000000000000000000000000000000000000000000000000001300000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 9: absolute nonzero program offsets and return
fn case_9()->bool {
    let raw=words_from_hex("010000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000010000000000000064000000000000006e00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("14000000000000000903000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000004f00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000500000000000000001000000000000000900000000000000010000000000000001000000000000000f000000000000000500000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000a0000000000000004000000000000000100000000000000010000000000000000000000000000000e0000000000000001000000000000000200000000000000630000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000064000000000000006e00000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000e0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 10: stable interleaved instruction ordering across three blocks
fn case_10()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000006000000000000000200000000000000000000000000000064000000000000006e000000000000000100000000000000000000000000000000000000000000000100000000000000140000000000000000000000000000000000000000000000040000000000000064000000000000006e000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000001000000000000000a0000000000000000000000000000000200000000000000020000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000003000000000000000900000000000000010000000000000000000000000000000600000000000000010000000000000006000000000000000100000000000000050000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000002000000000000000600000000000000010000000000000000000000000000000600000000000000010000000000000002000000000000000100000000000000ffffffff00000000010000000000000002000000000000000200000000000000ffffffff0000000000000000000000000100000000000000030000000000000006000000000000000000000000000000");
    let expected=words_from_hex("3900000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000090000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000400000000000000050000000000000000000000000000000a000000000000000600000000000000000000000000000002000000000000000000000000000000020000000000000001000000000000000100000000000000050000000000000002000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003900000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000600000000000000030000000000000006000000000000000300000000000000060000000000000003000000000000000600000000000000030000000000000006000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000006000000000000000600000000000000070000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000006000000000000000700000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000050000000000000000000000000000000130000000000000000000000000000000300000000000000340000000000000005000000000000000300000000000000130000000000000004000000000000000000000000000000020000000000000001000000000000001b0000000000000002000000000000001d00000000000000060000000000000002000000000000000200000000000000010000000000000026000000000000000200000000000000280000000000000006000000000000000400000000000000020000000000000000000000000000003300000000000000010000000000000006000000000000000100000000000000010000000000000064000000000000006e0000000000000001000000000000000000000000000000030000000000000000000000000000000400000000000000170000000000000001000000000000000400000000000000010000000000000064000000000000006e0000000000000001000000000000000300000000000000040000000000000000000000000000000600000000000000180000000000000003000000000000000200000000000000010000000000000064000000000000006e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230000000000000001000000000000000500000000000000010000000000000064000000000000006e0000000000000001000000000000000100000000000000050000000000000000000000000000000500000000000000240000000000000002000000000000000000000000000000010000000000000064000000000000006e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e0000000000000001000000000000000300000000000000010000000000000064000000000000006e00000000000000010000000000000002000000000000000200000000000000000000000000000002000000000000002f0000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 11: branch duplicate target creates two source token pairs
fn case_11()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000040000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000000000000000000000200000000000000030000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("1e000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000700000000000000070000000000000000000000000000000000000000000000070000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000050000000000000000000000000000000090000000000000000000000000000000200000000000000190000000000000005000000000000000200000000000000090000000000000004000000000000000000000000000000010000000000000002000000000000000d000000000000000300000000000000100000000000000008000000000000000100000000000000000000000000000000000000000000001800000000000000010000000000000001000000000000000000000000000000010000000000000064000000000000006e00000000000000010000000000000000000000000000000200000000000000000000000000000004000000000000000d0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 12: diamond join predecessor order despite instruction insertion order
fn case_12()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000004000000000000000200000000000000040000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000040000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000064000000000000006e0000000000000001000000000000000000000000000000000000000000000000000000000000000300000000000000020000000000000064000000000000006e00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000300000000000000020000000000000002000000000000000100000000000000010000000000000002000000000000000300000000000000ffffffff00000000010000000000000002000000000000000300000000000000ffffffff0000000000000000000000000100000000000000030000000000000006000000000000000000000000000000");
    let expected=words_from_hex("3800000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000003000000000000000000000000000000020000000000000001000000000000000000000000000000000000000000000005000000000000000000000000000000030000000000000000000000000000000300000000000000020000000000000001000000000000000400000000000000020000000000000005000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000600000000000000030000000000000006000000000000000300000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000700000000000000070000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000f00000000000000000000000000000004000000000000003300000000000000050000000000000004000000000000000f00000000000000040000000000000000000000000000000100000000000000020000000000000013000000000000000300000000000000160000000000000006000000000000000100000000000000010000000000000001000000000000001c0000000000000002000000000000001e00000000000000060000000000000002000000000000000100000000000000010000000000000024000000000000000200000000000000260000000000000008000000000000000300000000000000010000000000000000000000000000003200000000000000010000000000000004000000000000000200000000000000010000000000000064000000000000006e0000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000130000000000000000000000000000000100000000000000010000000000000064000000000000006e00000000000000010000000000000001000000000000000400000000000000000000000000000004000000000000001c0000000000000000000000000000000000000000000000010000000000000064000000000000006e0000000000000001000000000000000200000000000000050000000000000000000000000000000400000000000000240000000000000000000000000000000300000000000000010000000000000064000000000000006e00000000000000010000000000000003000000000000000300000000000000000000000000000002000000000000002e0000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 13: self back edge preserves action token
fn case_13()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff0000000001000000000000000000000000000000040000000000000064000000000000006e000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000002000000000000000000000000000000ffffffff000000000000000000000000");
    let expected=words_from_hex("1600000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000000000000000000000600000000000000030000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000050000000000000000000000000000000090000000000000000000000000000000100000000000000110000000000000005000000000000000100000000000000090000000000000006000000000000000000000000000000010000000000000001000000000000000f00000000000000020000000000000001000000000000000000000000000000010000000000000064000000000000006e00000000000000010000000000000000000000000000000100000000000000000000000000000004000000000000000f0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 14: back edge to earlier block and no-op middle block
fn case_14()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000002000000000000000200000000000000040000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000050000000000000064000000000000006e00000000000000010000000000000000000000000000000100000000000000010000000000000006000000000000000100000000000000010000000000000002000000000000000100000000000000ffffffff00000000010000000000000002000000000000000200000000000000ffffffff00000000010000000000000002000000000000000000000000000000ffffffff000000000000000000000000");
    let expected=words_from_hex("2900000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000002000000000000000400000000000000030000000000000000000000000000000600000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002900000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000600000000000000030000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000100000000000000070000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000b00000000000000000000000000000003000000000000002400000000000000050000000000000003000000000000000b00000000000000060000000000000000000000000000000100000000000000010000000000000012000000000000000200000000000000140000000000000006000000000000000100000000000000000000000000000001000000000000001a0000000000000002000000000000001c0000000000000006000000000000000100000000000000010000000000000001000000000000002200000000000000020000000000000002000000000000000100000000000000010000000000000064000000000000006e0000000000000001000000000000000000000000000000030000000000000000000000000000000500000000000000110000000000000001000000000000000000000000000000010000000000000064000000000000006e0000000000000001000000000000000200000000000000040000000000000000000000000000000400000000000000220000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 15: unreachable block has no successors
fn case_15()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000ffffffff00000000ffffffff0000000001000000000000000100000000000000040000000000000064000000000000006e0000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000600000000000000040000000000000000000000000000000000000000000000");
    let expected=words_from_hex("170000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000000006000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000050000000000000000000000000000000090000000000000000000000000000000200000000000000120000000000000005000000000000000200000000000000090000000000000004000000000000000000000000000000000000000000000000000000000000000d0000000000000001000000000000000e0000000000000004000000000000000000000000000000010000000000000004000000000000001200000000000000000000000000000001000000000000000000000000000000010000000000000064000000000000006e0000000000000001000000000000000100000000000000020000000000000000000000000000000400000000000000120000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 16: match term with repeated and distinct block tags
fn case_16()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000001000000000000000000000000000000010000000000000064000000000000006e000000000000000100000000000000000000000000000000000000000000000000000000000000030000000000000005000000000000000000000000000000060000000000000001000000000000000700000000000000020000000000000007000000000000000100000000000000070000000000000037000000000000000000000000000000000000000000000001000000000000000000000000000000060000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("27000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000010000000000000037000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000200000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002700000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000060000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000700000000000000070000000000000007000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000050000000000000000000000000000000090000000000000000000000000000000300000000000000220000000000000005000000000000000300000000000000090000000000000004000000000000000000000000000000010000000000000003000000000000000d000000000000000500000000000000120000000000000008000000000000000100000000000000000000000000000000000000000000001a0000000000000001000000000000001b0000000000000006000000000000000100000000000000000000000000000000000000000000002100000000000000010000000000000001000000000000000000000000000000010000000000000064000000000000006e00000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000d0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 17: no-value and value jump count distinct
fn case_17()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000300000000000000ffffffff000000000000000000000000ffffffff0000000000000000000000000100000000000000020000000000000001000000000000000000000000000000010000000000000002000000000000000200000000000000ffffffff0000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("2500000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000200000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000000000000000000000600000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000600000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000007000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000050000000000000000000000000000000090000000000000000000000000000000300000000000000200000000000000005000000000000000300000000000000090000000000000004000000000000000000000000000000000000000000000001000000000000000d0000000000000003000000000000001000000000000000070000000000000000000000000000000000000000000000010000000000000017000000000000000200000000000000190000000000000006000000000000000000000000000000000000000000000000000000000000001f00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 18: parameter paths intern in requested order and reuse cached path
fn case_18()->bool {
    let raw=words_from_hex("000000000000000001000000000000000600000000000000000000000000000001000000000000000a0000000000000001000000000000000b0000000000000002000000000000000d000000000000000a0000000000000002000000000000000d000000000000000b0000000000000001000000000000000f000000000000000400000000000000000000000000000003000000000000000100000000000000030000000000000002000000000000000000000000000000010000000000000001000000000000000a000000000000001400000000000000040000000000000003000000000000000100000000000000020000000000000003000000000000000100000000000000000000000000000001000000000000000b00000000000000150000000000000002000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000ffffffff00000000000000000000000000000000000000000100000000000000000000000000000006000000000000000000000000000000");
    let expected=words_from_hex("23000000000000000200000000000000000000000000000001000000000000000400000000000000010000000000000002000000000000000300000000000000010000000000000001000000000000000a0000000000000014000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000001000000000000000b00000000000000150000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000300000000000000080000000000000008000000000000000100000000000000000000000000000000000000000000000400000000000000040000000000000003000000000000000800000000000000080000000000000003000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000001900000000000000000000000000000001000000000000001e0000000000000005000000000000000100000000000000190000000000000004000000000000000000000000000000000000000000000000000000000000001d00000000000000010000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000d000000000000000a000000000000000a000000000000000b000000000000000f0000000000000006000000000000000100000000000000030000000000000004000000000000000200000000000000000000000000000005000000000000000000000000000000");
    let actual=observe(in raw);
    same_words(in actual,in expected)
}

// case 19: non-row bounds lexical spelling sort and repeated last entry
```
