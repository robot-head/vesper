# Canonical projection proof replay A — production excerpts and declared adapters

This is the first source segment of the standalone replay. See
[CanonicalProjectionReplay.md](CanonicalProjectionReplay.md) for the exact
join, source locks, scope and proof commands.

```vesper
// Canonical source-table replay. Production function bodies below are
// exact source selections. Adapter record projections are explicit.
// Restricted to direct unqualified named calls, canonical interned
// names, valid bounded AST list/typed expression rows, and supplied
// lowered Program rows. Does not assert a source parser or root
// identity derivation. Root is independently joined by caller.
const NONE32: u32 = 4294967295;
const NONE64: u64 = 18446744073709551615;
const ABSENT_CHILD: u32 = 4294967295;
const E_OTHER: u8 = 0;
const E_NAME: u8 = 5;
const E_CALL: u8 = 9;
const E_FIELD: u8 = 10;
const PROJECTION_BRANCH_WORDS: u64 = 2;
const PROJECTION_BRANCH_PATH: u64 = 1;
const READ_PASS: u64 = 2;
const READ_COUNT: u64 = 3;
const READ_PROJECTIONS: u64 = 4;
pub enum TyPass: _ { In = 0, Inout = 1, Sink = 2, Out = 3, Escrow = 4 }
pub enum Op: _ { Unit = 1, Read = 2, Call = 11 }


pub copy struct Idx[T] {
    raw: u32,
}

pub fn idx_from_raw[T](raw: u32) -> Idx[T] {
    Idx { raw }
}

pub struct Arena[T] {
    items: ChunkSeq[T],
}

impl [T: mod affine] Arena[T] {
    pub fn len(in self) -> u64 {
        self.items.len()
    }
}
impl [T: mod copy] Arena[T] {
    pub fn get(in self, i: Idx[T]) -> Option[T] {
        self.items.try_get(widen_u64(i.raw))
    }
    pub fn get_or(in self, i: Idx[T], fallback: T) -> T {
        match self.items.try_get(widen_u64(i.raw)) {
            Option::Some(v) => v,
            Option::None => fallback,
        }
    }
    pub fn at(in self, k: u64) -> Option[T] {
        self.items.try_get(k)
    }
}

pub copy struct ListRef {
    first: u32,
    len: u32,
}

pub copy struct ExprNode {
    kind: u8,
    start: u32,
    end: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
}

pub copy struct ArgNode {
    pass: u8,
    explicit: bool,
    expr: u32,
    // A flat list alternating passing modes and lists of field symbols.
    projections: u32,
}

pub copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}

pub fn none() -> u32 { ABSENT_CHILD }

pub struct Ast {
    params: Arena[ParamNode],
    args: Arena[ArgNode],
    exprs: Arena[ExprNode],
    lists: Arena[ListRef],
    pool: ChunkSeq[u32],
    // Supplied source-name index -> canonical checker Names symbol.
    name_syms: ChunkSeq[u32],
}

pub fn list_len(in a: Ast, list: u32) -> u64 {
    match a.lists.get(idx_from_raw[ListRef](list)) {
        Option::Some(r) => widen_u64(r.len),
        Option::None => 0,
    }
}

pub fn list_at(in a: Ast, list: u32, i: u64) -> u32 {
    match a.lists.get(idx_from_raw[ListRef](list)) {
        Option::Some(r) => match a.pool.try_get(widen_u64(r.first) +% i) {
            Option::Some(v) => v,
            Option::None => none(),
        },
        Option::None => none(),
    }
}

pub fn expr_at(in a: Ast, i: u32) -> ExprNode {
    read_expr(in a.exprs, i)
}

pub fn read_expr(in exprs: Arena[ExprNode], i: u32) -> ExprNode {
    match exprs.at(widen_u64(i)) {
        Option::Some(node) => node,
        Option::None => ExprNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 },
    }
}

pub copy struct Ex {
    kind: u8,
    start: u64,
    end: u64,
    a: u32,
    n: u32,
    b: u32,
    m: u32,
    x: u32,
    y: u32,
    z: u32,
    neg: bool,
    mag: u64,
    // An integer literal's magnitude high word (`E_WIDE_INT`).
    hi: u64,
}

pub copy struct Arg {
    pass: u8,
    explicit: bool,
    expr: u32,
}

pub copy struct FnSig {
    name: u32,
    generic_start: u32,
    generic_count: u32,
    param_start: u32,
    param_count: u32,
    result: u32,
    effectful: bool,
    constant: bool,
    // `world.function_results`, or the declared result
    inferred: u32,
    // The effect instances of the function's row (`Inst`s), or for an
    // effect operation its effect's name (NONE32 for a function).
    inst_start: u32,
    inst_count: u32,
    effect: u32,
    // The row's tail symbol + 1, or 0 (closed).
    row_tail: u32,
    // A method declared without `pub`, private to its package.
    private: bool,
}

pub copy struct ParamSig {
    pass: u8,
    name: u32,
    ty: u32,
    projections: u32,
    start: u64,
    end: u64,
}

// Canonicalized name adapter. A supplied name symbol is the result of
// original name_text(..).as_bytes() and Names.intern(..). The function
// below retains the exact call shape but the payload is the symbol,
// not reconstructed text. Injective canonical spelling agreement is a
// required premise; no interner correctness theorem.
copy struct NameText { symbol: u32 }
impl NameText {
    pub fn as_bytes(in self) -> u32 { self.symbol }
}
struct Names { unit: u32 }
impl Names {
    pub fn intern(inout self, in symbol: u32) -> u32 { symbol }
}
fn name_text(in a: Ast, name: u32) -> NameText {
    NameText { symbol: a.name_syms.try_get(w(name)).unwrap_or(NONE32) }
}
struct Ctx {
    names: Names,
    nmap: ChunkSeq[u32],
}
pub struct Ck {
    ctx: Ctx,
    exs: ChunkSeq[Ex],
    args: ChunkSeq[Arg],
    fns: ChunkSeq[FnSig],
    params: ChunkSeq[ParamSig],
    fn_by_name: ChunkSeq[u32],
    ex_sites: ChunkSeq[u64],
}
// Restricted direct-unqualified adapter: production callee_fn's first
// branch is exactly this lookup for y==0 (or recognized direct name).
fn callee_fn(in ck: Ck, callee: Ex) -> u32 {
    fn_index(in ck, callee.x)
}

impl Ck {
    pub fn ex(in self, i: u32) -> Ex {
        match self.exs.try_get(w(i)) {
            Option::Some(x) => x,
            Option::None => Ex {
                kind: E_OTHER,
                start: 0,
                end: 0,
                a: 0,
                n: 0,
                b: 0,
                m: 0,
                x: NONE32,
                y: 0,
                z: NONE32,
                neg: false,
                mag: 0,
                hi: 0,
            },
        }
    }
    fn arg(in self, i: u64) -> Arg {
        match self.args.try_get(i) {
            Option::Some(x) => x,
            Option::None => Arg { pass: 0, explicit: false, expr: NONE32 },
        }
    }
    pub fn fsig(in self, i: u32) -> FnSig {
        match self.fns.try_get(w(i)) {
            Option::Some(x) => x,
            Option::None => FnSig {
                name: 0,
                generic_start: 0,
                generic_count: 0,
                param_start: 0,
                param_count: 0,
                result: 0,
                effectful: true,
                constant: false,
                inferred: 0,
                inst_start: 0,
                inst_count: 0,
                effect: NONE32,
                row_tail: 0,
                private: false,
            },
        }
    }
    pub fn param(in self, i: u64) -> ParamSig {
        match self.params.try_get(i) {
            Option::Some(x) => x,
            Option::None => ParamSig { pass: 0, name: 0, ty: 0, projections: 0, start: 0, end: 0 },
        }
    }
}

pub fn actual_arg(in ck: Ck, ex: Ex, i: u64) -> Arg {
    ck.arg(add(w(ex.a), i))
}

pub fn fn_index(in ck: Ck, name: u32) -> u32 {
    let entry = u32_at(in ck.fn_by_name, w(name));
    if entry == 0 { NONE32 } else { entry -% 1 }
}

pub fn ex_site(in ck: Ck, e: u32) -> u64 {
    ck.ex_sites.try_get(w(e)).unwrap_or(NONE64)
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

pub struct Program {
    insts: ChunkSeq[InstRow],
    ops: ChunkSeq[u64],
    paths: ChunkSeq[PathRow],
    path_syms: ChunkSeq[u32],
}
pub struct L {
    ctx: Ctx,
    program: Program,
    skipped: u64,
}
impl Program {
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
    pub fn op(in self, i: u64) -> u64 {
        u64_at(in self.ops, i)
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
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

pub fn n32(value: u64) -> u32 {
    wrapping_u32(value)
}

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub fn u64_at(in seq: ChunkSeq[u64], i: u64) -> u64 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub copy struct ProjParam {
    start: u64,
    end: u64,
    first: u64,
    count: u64,
}

pub copy struct ProjPath {
    at: u64,
    len: u64,
    pass: u8,
}

pub struct Projections {
    params: ChunkSeq[ProjParam],
    paths: ChunkSeq[ProjPath],
    syms: ChunkSeq[u32],
    // The AST's projection rows are well-formed and every explicit
    // argument has a unique, matching direct parameter (E0308).
    valid: bool,
    // When every invalid argument is a known E0308, its typed expression.
    // An unprovable argument invalidates the entire list.
    mismatches: ChunkSeq[u32],
}

pub fn projections_of(inout ck: Ck, in a: Ast) -> Projections {
    let mut params: ChunkSeq[ProjParam] = ChunkSeq::new[ProjParam]();
    let mut paths: ChunkSeq[ProjPath] = ChunkSeq::new[ProjPath]();
    let mut syms: ChunkSeq[u32] = ChunkSeq::new[u32]();
    for i in 0..a.params.len() {
        let p = a.params.get_or(
            idx_from_raw[ParamNode](wrapping_u32(i)),
            ParamNode {
                name: none(),
                pass: 0,
                projections: 0,
                projection_passes: 0,
                ty: none(),
                start: 0,
                end: 0,
            },
        );
        let count = list_len(in a, p.projections);
        if count == 0 {
            continue;
        }
        let modes = list_len(in a, p.projection_passes);
        // No per-branch modes: every projection takes the parameter's.
        if modes != 0 && modes != count {
            return Projections {
                params,
                paths,
                syms,
                valid: false,
                mismatches: ChunkSeq::new[u32](),
            };
        }
        params.push(ProjParam {
            start: widen_u64(p.start),
            end: widen_u64(p.end),
            first: paths.len(),
            count,
        });
        for j in 0..count {
            let path = list_at(in a, p.projections, j);
            let len = list_len(in a, path);
            let pass = if modes == 0 {
                p.pass
            } else {
                wrapping_u8(list_at(in a, p.projection_passes, j))
            };
            paths.push(ProjPath { at: syms.len(), len, pass });
            for k in 0..len {
                let text = name_text(in a, list_at(in a, path, k));
                syms.push(ck.ctx.names.intern(in text.as_bytes()));
            }
        }
    }
    let mut proj = Projections {
        params,
        paths,
        syms,
        valid: true,
        mismatches: ChunkSeq::new[u32](),
    };
    for i in 0..a.args.len() {
        let arg = a.args.get_or(
            idx_from_raw[ArgNode](wrapping_u32(i)),
            ArgNode { pass: 0, explicit: false, expr: none(), projections: 0 },
        );
        if list_len(in a, arg.projections) != 0 {
            let v = expr_at(in a, arg.expr);
            let (place, call, position) = direct_argument(
                in ck,
                widen_u64(v.start),
                widen_u64(v.end),
                arg.pass,
            );
            if !arg.explicit || place == NONE32 {
                proj.valid = false;
                proj.mismatches.clear();
                break;
            }
            let pi = argument_projection(in ck, in proj, call, position);
            if !argument_matches(inout ck, in a, in proj, arg, pi) {
                proj.valid = false;
                proj.mismatches.push(place);
            }
        }
    }
    proj
}

pub fn projected_at(in proj: Projections, start: u64, end: u64) -> u64 {
    for i in 0..proj.params.len() {
        match proj.params.try_get(i) {
            Option::Some(p) => {
                if p.start == start && p.end == end {
                    return i;
                }
            },
            Option::None => {},
        }
    }
    NONE64
}

fn proj_param(in proj: Projections, i: u64) -> ProjParam {
    match proj.params.try_get(i) {
        Option::Some(p) => p,
        Option::None => ProjParam { start: 0, end: 0, first: 0, count: 0 },
    }
}

pub fn path_count(in proj: Projections, i: u64) -> u64 {
    proj_param(in proj, i).count
}

fn path_at(in proj: Projections, i: u64, k: u64) -> ProjPath {
    let first = proj_param(in proj, i).first;
    match proj.paths.try_get(first +% k) {
        Option::Some(p) => p,
        Option::None => ProjPath { at: 0, len: 0, pass: TyPass::Inout },
    }
}

pub fn path_pass(in proj: Projections, i: u64, k: u64) -> u8 {
    path_at(in proj, i, k).pass
}

pub fn declared_path(in proj: Projections, i: u64, k: u64) -> ChunkSeq[u32] {
    let path = path_at(in proj, i, k);
    let mut symbols: ChunkSeq[u32] = ChunkSeq::new[u32]();
    for j in 0..path.len {
        symbols.push(u32_at(in proj.syms, path.at +% j));
    }
    symbols
}

pub fn field_root(in ck: Ck, e: u32) -> u32 {
    let mut at = e;
    for guard in 0..ck.exs.len() {
        if widen_u64(at) >= ck.exs.len() {
            return NONE32;
        }
        let ex = ck.ex(at);
        if ex.kind == E_NAME && ex.y == 0 && ex_site(in ck, at) != NONE64 {
            return at;
        }
        if ex.kind != E_FIELD {
            return NONE32;
        }
        at = ex.x;
    }
    NONE32
}

pub fn argument_projection(in ck: Ck, in proj: Projections, call: u32, i: u64) -> u64 {
    let ex = ck.ex(call);
    let callee = ck.ex(ex.x);
    if callee.kind != E_NAME || ex_site(in ck, ex.x) != NONE64 {
        return NONE64;
    }
    let f = callee_fn(in ck, callee);
    if f == NONE32 {
        return NONE64;
    }
    let sig = ck.fsig(f);
    if sig.effect != NONE32 || sig.param_count != ex.n || i >= widen_u64(sig.param_count) {
        return NONE64;
    }
    let p = ck.param(widen_u64(sig.param_start) +% i);
    let arg = actual_arg(in ck, ex, i);
    if p.projections == 0 || (arg.explicit && arg.pass != p.pass) {
        return NONE64;
    }
    let pi = projected_at(in proj, p.start, p.end);
    if pi == NONE64 || path_count(in proj, pi) != widen_u64(p.projections) {
        return NONE64;
    }
    pi
}

fn direct_argument(in ck: Ck, start: u64, end: u64, pass: u8) -> (u32, u32, u64) {
    let mut found = NONE32;
    let mut call = NONE32;
    let mut position: u64 = 0;
    for id in 0..ck.exs.len() {
        let ex = ck.ex(wrapping_u32(id));
        if ex.kind != E_CALL || start < ex.start || end > ex.end {
            continue;
        }
        for i in 0..widen_u64(ex.n) {
            let arg = actual_arg(in ck, ex, i);
            let place = ck.ex(arg.expr);
            if place.start != start || place.end != end {
                continue;
            }
            let callee = ck.ex(ex.x);
            if found != NONE32
                || !arg.explicit
                || arg.pass != pass
                || field_root(in ck, arg.expr) == NONE32
                || callee.kind != E_NAME
                || callee.y != 0
                || ex_site(in ck, ex.x) != NONE64
            {
                return (NONE32, NONE32, 0);
            }
            let f = fn_index(in ck, callee.x);
            if f == NONE32 {
                return (NONE32, NONE32, 0);
            }
            let sig = ck.fsig(f);
            if sig.effect != NONE32
                || sig.param_count != ex.n
                || ck.param(widen_u64(sig.param_start) +% i).pass != pass
            {
                return (NONE32, NONE32, 0);
            }
            found = arg.expr;
            call = wrapping_u32(id);
            position = i;
        }
    }
    (found, call, position)
}

fn argument_matches(
    inout ck.{ctx.names}: Ck,
    in a: Ast,
    in proj: Projections,
    arg: ArgNode,
    pi: u64,
) -> bool {
    if pi == NONE64 {
        return false;
    }
    let count = path_count(in proj, pi);
    if list_len(in a, arg.projections) != (count *% PROJECTION_BRANCH_WORDS) {
        return false;
    }
    for k in 0..count {
        let declared = path_at(in proj, pi, k);
        if declared.pass != TyPass::In && declared.pass != TyPass::Inout {
            return false;
        }
        let mut hits: u64 = 0;
        for j in 0..count {
            let at = j *% PROJECTION_BRANCH_WORDS;
            let mode = list_at(in a, arg.projections, at);
            let path = list_at(in a, arg.projections, at +% PROJECTION_BRANCH_PATH);
            if mode != widen_u32(declared.pass) || list_len(in a, path) != declared.len {
                continue;
            }
            let mut same = true;
            for n in 0..declared.len {
                let field = name_text(in a, list_at(in a, path, n));
                let sym = ck.ctx.names.intern(in field.as_bytes());
                if sym != u32_at(in proj.syms, declared.at +% n) {
                    same = false;
                    break;
                }
            }
            if same {
                hits = hits +% 1;
            }
        }
        if hits != 1 {
            return false;
        }
    }
    true
}

copy struct MixedRead {
    operands: u64,
    first: u64,
}

pub struct ReadModes {
    reads: ChunkSeq[MixedRead],
    passes: ChunkSeq[u8],
}

fn first_mode(in modes: ReadModes, operands: u64) -> u64 {
    for i in 0..modes.reads.len() {
        if let Option::Some(row) = modes.reads.try_get(i) {
            if row.operands == operands {
                return row.first;
            }
        }
    }
    NONE64
}

fn multiple_projections(in ck: Ck) -> bool {
    for i in 0..ck.params.len() {
        if ck.param(i).projections > 1 {
            return true;
        }
    }
    false
}

fn projected_read(
    in p: Program,
    in nmap: Slice[u32],
    start: u64,
    end: u64,
    in proj: Projections,
    parameter: u64,
) -> u64 {
    let mut found = NONE64;
    for i in 0..p.insts.len() {
        let inst = p.inst(i);
        if inst.op != Op::Read || inst.s0 != start || inst.s1 != end {
            continue;
        }
        let count = path_count(in proj, parameter);
        if found != NONE64
            || p.op(add(inst.a, READ_PASS)) != widen_u64(TyPass::Inout)
            || p.op(add(inst.a, READ_COUNT)) != count
        {
            return NONE64;
        }
        for j in 0..count {
            let path = p.op(add(add(inst.a, READ_PROJECTIONS), j));
            let names = declared_path(in proj, parameter, j);
            if names.is_empty() || p.path(path).n != names.len() {
                return NONE64;
            }
            for k in 0..names.len() {
                let symbol = w(u32_at(in names, k));
                if nmap.try_get(symbol) != Option::Some(p.path_name(path, k)) {
                    return NONE64;
                }
            }
        }
        found = inst.a;
    }
    found
}

pub fn read_modes(inout ck: Ck, in a: Ast, in l: L) -> Option[ReadModes] {
    if l.skipped != 0 {
        return Option::None;
    }
    let mut modes = ReadModes { reads: ChunkSeq::new[MixedRead](), passes: ChunkSeq::new[u8]() };
    if !multiple_projections(in ck) {
        return Option::Some(modes);
    }
    let proj = projections_of(inout ck, in a);
    if !proj.valid {
        return Option::None;
    }
    for id in 0..ck.exs.len() {
        let call = ck.ex(n32(id));
        if call.kind != E_CALL {
            continue;
        }
        for i in 0..w(call.n) {
            let parameter = argument_projection(in ck, in proj, n32(id), i);
            if parameter == NONE64 {
                continue;
            }
            let count = path_count(in proj, parameter);
            let mut shared = false;
            let mut exclusive = false;
            for j in 0..count {
                let pass = path_pass(in proj, parameter, j);
                if pass == TyPass::In {
                    shared = true;
                } else if pass == TyPass::Inout {
                    exclusive = true;
                } else {
                    return Option::None;
                }
            }
            if !shared || !exclusive {
                continue;
            }
            let arg = ck.ex(actual_arg(in ck, call, i).expr);
            let at = projected_read(
                in l.program,
                in l.ctx.nmap.as_slice(),
                arg.start,
                arg.end,
                in proj,
                parameter,
            );
            if at == NONE64 || first_mode(in modes, at) != NONE64 {
                return Option::None;
            }
            modes.reads.push(MixedRead { operands: at, first: modes.passes.len() });
            for j in 0..count {
                modes.passes.push(path_pass(in proj, parameter, j));
            }
        }
    }
    Option::Some(modes)
}

```
