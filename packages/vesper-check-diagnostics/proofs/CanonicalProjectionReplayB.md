# Canonical projection proof replay B — independent fixtures

The second segment supplies bounded canonical source/checker/lowered rows,
and independent expected complete states. It follows A byte-for-byte.
See [CanonicalProjectionReplay.md](CanonicalProjectionReplay.md).

```vesper
// Fixture adapter supplies valid source/checker/IR rows. Span and branch
// order below are taken from the actual #12467 copy control. Symbols are
// fresh canonical integers and a deliberately nonidentity nmap; these
// tables are not compiler-output bytes or a proof of interning.
fn ex_row(kind: u8, s: u64, e: u64, x: u32, a: u32, n: u32) -> Ex {
    Ex { kind, start: s, end: e, a, n, b: 0, m: 0, x, y: 0, z: NONE32, neg: false, mag: 0, hi: 0 }
}
fn source_expr(s: u32, e: u32) -> ExprNode {
    ExprNode { kind: 5, start: s, end: e, a: 0, b: 0, c: 0, d: 0, e: 0 }
}
fn new_ctx() -> Ctx {
    Ctx { names: Names { unit: 0 }, nmap: ChunkSeq::new[u32]() }
}
fn new_ast() -> Ast {
    Ast {
        params: Arena { items: ChunkSeq::new[ParamNode]() },
        args: Arena { items: ChunkSeq::new[ArgNode]() },
        exprs: Arena { items: ChunkSeq::new[ExprNode]() },
        lists: Arena { items: ChunkSeq::new[ListRef]() },
        pool: ChunkSeq::new[u32](),
        name_syms: ChunkSeq::new[u32](),
    }
}
fn new_ck() -> Ck {
    Ck { ctx: new_ctx(), exs: ChunkSeq::new[Ex](), args: ChunkSeq::new[Arg](), fns: ChunkSeq::new[FnSig](),
        params: ChunkSeq::new[ParamSig](), fn_by_name: ChunkSeq::new[u32](), ex_sites: ChunkSeq::new[u64]() }
}
fn ast_list(inout a: Ast, sink words: ChunkSeq[u32]) -> u32 {
    let id = wrapping_u32(a.lists.items.len());
    a.lists.items.push(ListRef { first: wrapping_u32(a.pool.len()), len: wrapping_u32(words.len()) });
    a.pool.extend(in words.as_slice());
    id
}
fn read_inst(s: u64, e: u64, kind: u8, at: u64) -> InstRow {
    InstRow { dest: 7, ty: 0, s0: s, s1: e, has_token: 0, tin: 0, tout: 0,
        fallible: 0, op: kind, a: at, n: 7 }
}
fn new_l() -> L {
    L { ctx: new_ctx(), skipped: 0, program: Program { insts: ChunkSeq::new[InstRow](), ops: ChunkSeq::new[u64](),
        paths: ChunkSeq::new[PathRow](), path_syms: ChunkSeq::new[u32]() } }
}
fn fixture(case: u64) -> (Ast, Ck, L) {
    let mut a = new_ast();
    let mut ck = new_ck();
    let mut l = new_l();
    a.name_syms.resize(15, NONE32);
    for i in 0..5 { let _ = a.name_syms.try_set(10 +% i, wrapping_u32(100 +% i)); }
    let first = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(10u32); seq });
    let second = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(11u32); seq.push(12u32); seq });
    let guard = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(11u32); seq.push(13u32); seq });
    let prefix = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(11u32); seq });
    let wrong = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(14u32); seq });
    let empty = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32]();  seq });
    let declared = if case == 23 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(first); seq.push(first); seq.push(guard); seq }) }
        else if case == 25 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(first); seq.push(second); seq.push(empty); seq }) }
        else { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(first); seq.push(second); seq.push(guard); seq }) };
    let modes = if case == 20 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(1u32); seq.push(1u32); seq }) }
        else if case == 22 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(2u32); seq.push(0u32); seq }) }
        else if case == 24 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(1u32); seq }) }
        else { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(1u32); seq.push(0u32); seq }) };
    let written = if case == 1 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(first); seq.push(1); seq.push(second); seq.push(0); seq.push(guard); seq }) }
        else if case == 2 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(guard); seq.push(0); seq.push(second); seq.push(1); seq.push(first); seq }) }
        else if case == 3 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(guard); seq.push(1); seq.push(second); seq.push(1); seq.push(second); seq }) }
        else if case == 4 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(guard); seq.push(1); seq.push(second); seq }) }
        else if case == 5 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(guard); seq.push(1); seq.push(prefix); seq.push(1); seq.push(first); seq }) }
        else if case == 20 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(1u32); seq.push(guard); seq.push(1); seq.push(second); seq.push(1); seq.push(first); seq }) }
        else if case == 22 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(guard); seq.push(2); seq.push(second); seq.push(1); seq.push(first); seq }) }
        else if case == 23 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(guard); seq.push(1); seq.push(wrong); seq.push(1); seq.push(first); seq }) }
        else if case == 25 { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(empty); seq.push(1); seq.push(second); seq.push(1); seq.push(first); seq }) }
        else if case == 27 {
            let longer = ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(11); seq.push(12); seq.push(14); seq });
            ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0); seq.push(guard); seq.push(1); seq.push(longer); seq.push(1); seq.push(first); seq })
        }
        else if case == 26 { 0 }
        else { ast_list(inout a, sink { let mut seq: ChunkSeq[u32] = ChunkSeq::new[u32](); seq.push(0u32); seq.push(guard); seq.push(1); seq.push(second); seq.push(1); seq.push(first); seq }) };
    // AST list none, not list id0 (which is first path).
    let arg_projections = if case == 26 { NONE32 } else { written };
    a.params.items.push(ParamNode { name: 0, pass: TyPass::Inout, projections: declared,
        projection_passes: modes, ty: 0, start: 211, end: 267 });
    a.args.items.push(ArgNode { pass: TyPass::Inout, explicit: case != 6 && case != 26,
        expr: 0, projections: arg_projections });
    a.exprs.items.push(source_expr(469,470));
    ck.exs.push(ex_row(E_NAME,469,470,300,0,0));
    ck.exs.push(ex_row(E_NAME,464,468,11,0,0));
    ck.exs.push(ex_row(E_CALL,464,520,1,0,1));
    if case == 11 { ck.exs.push(ex_row(E_CALL,464,520,1,0,1)); }
    ck.ex_sites.push(if case == 8 { NONE64 } else { 397 });
    ck.ex_sites.push(if case == 7 { 200 } else { NONE64 });
    ck.ex_sites.push(NONE64);
    ck.args.push(Arg { pass: TyPass::Inout, explicit: case != 6 && case != 26, expr: 0 });
    ck.fns.push(FnSig { name: 11, generic_start: 0, generic_count: 0, param_start: 0,
        param_count: if case == 9 { 2 } else { 1 }, result: 0, effectful: false,
        constant: false, inferred: 0, inst_start: 0, inst_count: 0, effect: NONE32,
        row_tail: 0, private: false });
    ck.params.push(ParamSig { name: 0, pass: TyPass::Inout, ty: 0, projections: 3,
        start: if case == 10 { 210 } else { 211 }, end: 267 });
    ck.fn_by_name.resize(12, 0);
    let _ = ck.fn_by_name.try_set(11, 1);
    l.ctx.nmap.resize(105, NONE32);
    let _ = l.ctx.nmap.try_set(100, 201);
    let _ = l.ctx.nmap.try_set(101, 202);
    let _ = l.ctx.nmap.try_set(102, if case == 14 { 204 } else { 203 });
    let _ = l.ctx.nmap.try_set(103, 204);
    l.program.paths.push(PathRow { a: 0, n: 0 });
    l.program.paths.push(PathRow { a: 0, n: 1 });
    l.program.paths.push(PathRow { a: 1, n: 2 });
    l.program.paths.push(PathRow { a: 3, n: 2 });
    l.program.path_syms.push(201u32);
    l.program.path_syms.push(202);
    l.program.path_syms.push(203);
    l.program.path_syms.push(202);
    l.program.path_syms.push(204);
    let root = if case == 21 { 999u64 } else { 301 };
    l.program.ops.push(root);
    l.program.ops.push(0);
    l.program.ops.push(if case == 16 { 0 } else { 1 });
    l.program.ops.push(if case == 17 { 2 } else { 3 });
    l.program.ops.push(if case == 13 { 2 } else { 1 });
    l.program.ops.push(if case == 23 { 1 } else if case == 13 { 1 } else { 2 });
    l.program.ops.push(if case == 25 { 0 } else { 3 });
    l.program.insts.push(read_inst(if case == 12 { 470 } else { 469 },470,
        if case == 18 { Op::Call } else { Op::Read },0));
    if case == 15 { l.program.insts.push(read_inst(469,470,Op::Read,0)); }
    if case == 19 { l.skipped = 1; }
    (a,ck,l)
}
fn flag(b: bool) -> u64 { if b { 1 } else { 0 } }
// Actual output, not an independent expected-value oracle. All words
// derived from exact production helpers retained above.
fn observe(case: u64) -> ChunkSeq[u64] {
    let (a,ck0,l) = fixture(case);
    let mut ck = ck0;
    let p = projections_of(inout ck,in a);
    let mut words: ChunkSeq[u64] = ChunkSeq::new[u64]();
    words.push(flag(p.valid));
    words.push(p.mismatches.len());
    words.push(p.params.len());
    words.push(path_count(in p,0));
    for i in 0..path_count(in p,0) {
        words.push(widen_u64(path_pass(in p,0,i)));
        let path = declared_path(in p,0,i);
        words.push(path.len());
        for j in 0..path.len() { words.push(w(u32_at(in path,j))); }
    }
    let (root,call,pos) = direct_argument(in ck,469,470,TyPass::Inout);
    words.push(w(root)); words.push(w(call)); words.push(pos);
    words.push(argument_projection(in ck,in p,2,0));
    words.push(projected_read(in l.program,in l.ctx.nmap.as_slice(),469,470,in p,0));
    match read_modes(inout ck,in a,in l) {
        Option::None => { words.push(0); },
        Option::Some(m) => {
            words.push(1); words.push(m.reads.len());
            for i in 0..m.reads.len() {
                let row = m.reads.try_get(i).unwrap_or(MixedRead { operands: NONE64, first: NONE64 });
                words.push(row.operands); words.push(row.first);
            }
            words.push(m.passes.len());
            for i in 0..m.passes.len() { words.push(widen_u64(m.passes.try_get(i).unwrap_or(255))); }
        },
    }
    words
}
// Independent expected verdict/state vectors from the case constraints.
// No call into the production functions is used to construct an expected row.
fn expected(case: u64) -> ChunkSeq[u64] {
    let mut result_words: ChunkSeq[u64] = ChunkSeq::new[u64]();
    match case {
        0 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(1); result_words.push(1); result_words.push(0); result_words.push(0); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(0); },
        1 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(1); result_words.push(1); result_words.push(0); result_words.push(0); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(0); },
        2 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        3 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        4 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        5 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        6 => { result_words.push(0u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(4294967295); result_words.push(4294967295); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        7 => { result_words.push(0u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(4294967295); result_words.push(4294967295); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); result_words.push(0); },
        8 => { result_words.push(0u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(4294967295); result_words.push(4294967295); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        9 => { result_words.push(0u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(4294967295); result_words.push(4294967295); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); result_words.push(0); },
        10 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); result_words.push(0); },
        11 => { result_words.push(0u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(4294967295); result_words.push(4294967295); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        12 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        13 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        14 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        15 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        16 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        17 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        18 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        19 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        20 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(1); result_words.push(0); result_words.push(0); },
        21 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(1); result_words.push(1); result_words.push(0); result_words.push(0); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(0); },
        22 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(2); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        23 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(1); result_words.push(1); result_words.push(0); result_words.push(0); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(0); },
        24 => { result_words.push(0u64); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(18446744073709551615); result_words.push(18446744073709551615); result_words.push(0); },
        25 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(18446744073709551615); result_words.push(0); },
        26 => { result_words.push(1u64); result_words.push(0); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(4294967295); result_words.push(4294967295); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(1); result_words.push(1); result_words.push(0); result_words.push(0); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(0); },
        27 => { result_words.push(0u64); result_words.push(1); result_words.push(1); result_words.push(3); result_words.push(1); result_words.push(1); result_words.push(100); result_words.push(1); result_words.push(2); result_words.push(101); result_words.push(102); result_words.push(0); result_words.push(2); result_words.push(101); result_words.push(103); result_words.push(0); result_words.push(2); result_words.push(0); result_words.push(0); result_words.push(0); result_words.push(0); },
        _ => {},
    }
    result_words
}
fn main() -> u64 {
    for i in 0..28 {
        let got = observe(i);
        let want = expected(i);
        if got.len() != want.len() { return i +% 100; }
        for j in 0..got.len() { if got.try_get(j) != want.try_get(j) { return i +% 100; } }
    }
    42
}

```
