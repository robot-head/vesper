# CFG reach worklist and public source replay

Companion to [CFG state correspondence](CfgStateProof.md). The fixture combines the exact same six production source files/structs with actual `reachable_blocks` and `enqueue`. On well-formed function-relative target rows, compatible reached/pending sizes and in-bounds top, marking on enqueue prevents duplicate worklist entries. The native observations exercise actual jumps, duplicate/cyclic branches, match-arm targets, normalization and complete direct enqueue writes (including raw short pending capacity/top cases). Neither the full worklist emitter nor its mutable slice state is asserted kernel-extracted: pinned normal emission requires a pure CFG for iterative control flow. This does not prove general reachability, full liveness or arbitrary monadic extraction. Invalid raw targets and absent reached rows are deliberately observed and not asserted valid source.

Save the complete reach fixture below as `Main.ves` in scratch; expected check no diagnostics, evaluator/JIT/native return 42 with the pinned compiler named in the core proof.

## Independent production mutation controls

For each hunk replace the exact occurrence in the corresponding scratch fixture and select that case from the entry (42 success, 100 failure). The mutated actual entire observation must differ from the original expected state. For core mutations emit the actual mutated source normally and compare the whole observation with the changed array; then prove the negation of the original equality after rewriting with the changed equality. The worklist mutations are native/evaluator-only controls.

### Core source

- `header_sig_wrong`, case 1:
  - Before: `sig: fns.find(row.name),`
  - After: `sig: 0,`
- `header_param_name_wrong`, case 1:
  - Before: `func.params.push(PRow { name, pass, proj_start, proj_count, ty });`
  - After: `func.params.push(PRow { name: 0, pass, proj_start, proj_count, ty });`
- `header_param_pass_wrong`, case 1:
  - Before: `func.params.push(PRow { name, pass, proj_start, proj_count, ty });`
  - After: `func.params.push(PRow { name, pass: 0, proj_start, proj_count, ty });`
- `header_projection_start_wrong`, case 2:
  - Before: `func.params.push(PRow { name, pass, proj_start, proj_count, ty });`
  - After: `func.params.push(PRow { name, pass, proj_start: 0, proj_count, ty });`
- `header_projection_count_wrong`, case 2:
  - Before: `func.params.push(PRow { name, pass, proj_start, proj_count, ty });`
  - After: `func.params.push(PRow { name, pass, proj_start, proj_count: 0, ty });`
- `header_result_wrong`, case 2:
  - Before: `func.result = n32(program.op(at));`
  - After: `func.result = 0;`
- `header_effects_wrong`, case 2:
  - Before: `func.effects = n32(program.op(inc(at)));`
  - After: `func.effects = 0;`
- `header_value_id_wrong`, case 3:
  - Before: `func.value_ids.push(value);`
  - After: `func.value_ids.push(0);`
- `header_value_type_wrong`, case 3:
  - Before: `func.value_tys.push(value_ty);`
  - After: `func.value_tys.push(0);`
- `header_local_name_wrong`, case 2:
  - Before: `func.local_names.push(slot);`
  - After: `func.local_names.push(0);`
- `header_local_type_wrong`, case 2:
  - Before: `func.local_tys.push(slot_ty);`
  - After: `func.local_tys.push(0);`
- `header_set_bits_local_only`, case 1:
  - Before: `func.set_bits = add(local_count, value_count);`
  - After: `func.set_bits = local_count;`
- `header_set_words_floor`, case 7:
  - Before: `func.set_words = (func.set_bits +% 63) / 64;`
  - After: `func.set_words = func.set_bits / 64;`
- `slot_lookup_rank_wrong`, case 1:
  - Before: `return Option::Some(bit_index);`
  - After: `return Option::Some(inc(bit_index));`
- `value_search_upper_bound`, case 5:
  - Before: `if u64_at(in self.value_ids, mid) < value {`
  - After: `if u64_at(in self.value_ids, mid) <= value {`
- `value_rank_omits_local_offset`, case 1:
  - Before: `Option::Some(add(self.local_names.len(), lo))`
  - After: `Option::Some(lo)`
- `value_ty_wrong_rank`, case 1:
  - Before: `u32_at(in self.value_tys, bit_index -% self.local_names.len())`
  - After: `u32_at(in self.value_tys, bit_index)`
- `slot_ty_wrong_index`, case 2:
  - Before: `Option::Some(bit_index) => u32_at(in self.local_tys, bit_index),`
  - After: `Option::Some(bit_index) => u32_at(in self.local_tys, inc(bit_index)),`
- `bit_ty_boundary_wrong`, case 1:
  - Before: `if k < self.local_names.len() {`
  - After: `if k <= self.local_names.len() {`
- `param_missing_narrow_wrong`, case 0:
  - Before: `Option::None => PRow { name: 0, pass: 0, proj_start: 0, proj_count: 0, ty: 0 },`
  - After: `Option::None => PRow { name: 1, pass: 0, proj_start: 0, proj_count: 0, ty: 0 },`
- `pattern_bind_length_wrong`, case 10:
  - Before: `if kind == Pat::Bind {         inc(payload)`
  - After: `if kind == Pat::Bind {         payload`
- `pattern_literal_length_wrong`, case 12:
  - Before: `add(payload, LITERAL_BODY_WORDS)`
  - After: `add(payload, 1)`
- `pattern_range_length_wrong`, case 13:
  - Before: `add(payload, RANGE_BODY_WORDS)`
  - After: `add(payload, 1)`
- `pattern_tuple_head_wrong`, case 14:
  - Before: `let mut k = inc(payload);         for m in 0..count {             k = pattern_end(in program, k);`
  - After: `let mut k = payload;         for m in 0..count {             k = pattern_end(in program, k);`
- `pattern_slot_bind_ignored`, case 10:
  - Before: `set_add(inout slots, func.slot_bit(n32(program.op(payload))));`
  - After: `set_add(inout slots, Option::None);`
- `pattern_slot_tuple_ignored`, case 15:
  - Before: `pattern_slots(in program, in func, k, inout slots);`
  - After: `let z = k;`
- `pattern_slot_constructor_ignored`, case 17:
  - Before: `pattern_slots(in program, in func, inc(k), inout slots);`
  - After: `let z = k;`
- `set_new_initial_wrong`, case 66:
  - Before: `set.push(0);`
  - After: `set.push(1);`
- `bit_shift_wrong`, case 58:
  - Before: `wrapping_u32(k % 64)`
  - After: `wrapping_u32(k % 63)`
- `set_add_overwrites`, case 18:
  - Before: `let word = u64_at(in set, word_index) | bit(k);`
  - After: `let word = bit(k);`
- `set_add_word_index_wrong`, case 21:
  - Before: `let word_index = k / 64;         let word`
  - After: `let word_index = 0;         let word`
- `set_remove_does_not_clear`, case 57:
  - Before: `word & (bit(k) ^ 18446744073709551615)`
  - After: `word`
- `union_block_wrong_offset`, case 61:
  - Before: `add(block *% set_words, i)`
  - After: `i`
- `block_has_wrong_offset`, case 61:
  - Before: `add(block *% set_words, k / 64)`
  - After: `k / 64`
- `local_exit_owner_ignored`, case 37:
  - Before: `if last.op == Op::Exit && program.op(inc(last.a)) == w(self.row.name) {`
  - After: `if last.op == Op::Exit {`
- `local_exit_last_instruction_wrong`, case 36:
  - Before: `let last = program.inst(add(block.i0, block.ic -% 1));`
  - After: `let last = program.inst(block.i0);`
- `local_exit_count_not_reduced`, case 36:
  - Before: `block.ic = block.ic -% 1;`
  - After: `block.ic = block.ic;`
- `local_exit_return_operand_wrong`, case 36:
  - Before: `block.ta = last.a;`
  - After: `block.ta = inc(last.a);`
- `local_exit_return_count_wrong`, case 36:
  - Before: `block.tn = 1;`
  - After: `block.tn = 0;`
- `local_exit_term_not_return`, case 36:
  - Before: `block.term = Term::Return;`
  - After: `block.term = Term::Unreachable;`
- `local_block_offset_ignored`, case 41:
  - Before: `program.block(add(self.row.b0, k))`
  - After: `program.block(k)`
- `arm_pattern_index_wrong`, case 32:
  - Before: `arms.try_set(target, inc(first_inst.a))`
  - After: `arms.try_set(target, first_inst.a)`
- `arm_first_instruction_guard_ignored`, case 35:
  - Before: `if first_inst.op == Op::Bind {`
  - After: `if true {`
- `arm_default_wrong`, case 25:
  - Before: `arms.push(NONE64);`
  - After: `arms.push(0);`
- `arm_target_wrong`, case 32:
  - Before: `let target = program.op(at);                 at = inc(at);`
  - After: `let target = 0;                 at = inc(at);`
- `block_params_incoming_ignored`, case 42:
  - Before: `add(add(block.ha, 3), incoming_count *% 2)`
  - After: `add(block.ha, 3)`
- `argument_stride_wrong`, case 51:
  - Before: `add(inc(at), k *% ARG_WORDS)`
  - After: `add(inc(at), k *% 3)`
- `inout_root_mode_wrong`, case 46:
  - Before: `if program.op(arg) == TyPass::Inout && root != 0 {`
  - After: `if program.op(arg) != TyPass::Inout && root != 0 {`
- `inout_root_symbol_bias_wrong`, case 46:
  - Before: `func.slot_bit(n32(root -% 1))`
  - After: `func.slot_bit(n32(root))`
- `inout_root_def_missing`, case 46:
  - Before: `set_add(inout defs, slot);`
  - After: `set_add(inout defs, Option::None);`
- `inout_root_use_missing`, case 46:
  - Before: `set_add(inout uses, slot);`
  - After: `set_add(inout uses, Option::None);`
- `argument_value_offset_wrong`, case 46:
  - Before: `func.value_bit(program.op(inc(arg_at(at, k))))`
  - After: `func.value_bit(program.op(arg_at(at, k)))`
- `value_list_offset_wrong`, case 67:
  - Before: `func.value_bit(program.op(add(inc(at), k)))`
  - After: `func.value_bit(program.op(add(at, k)))`
- `pattern_constructor_field_skip_wrong`, case 17:
  - Before: `for m in 0..count {             k = pattern_end(in program, inc(k));`
  - After: `for m in 0..count {             k = pattern_end(in program, k);`
- `set_remove_false`, case 57:
  - Before: `let ok = set.try_set(word_index, word & (bit(k) ^ 18446744073709551615));     (word & bit(k)) != 0`
  - After: `let ok = set.try_set(word_index, word & (bit(k) ^ 18446744073709551615));     false`

### Worklist source

- `reach_enqueue_missing_entry`, case 1:
  - Before: `enqueue(inout reached.as_slice_mut(), inout pending.as_slice_mut(), inout top, 0);`
  - After: `let ignored = top;`
- `reach_jump_target_wrong`, case 3:
  - Before: `program.op(block.ta),             );`
  - After: `0,             );`
- `reach_branch_first_wrong`, case 4:
  - Before: `program.op(inc(block.ta)),             );`
  - After: `0,             );`
- `reach_branch_second_wrong`, case 4:
  - Before: `program.op(add(block.ta, 2)),             );`
  - After: `0,             );`
- `reach_match_pattern_skip_wrong`, case 8:
  - Before: `at = pattern_end(in program, at);                 enqueue(`
  - After: `at = inc(at);                 enqueue(`
- `reach_match_target_wrong`, case 8:
  - Before: `program.op(at),                 );`
  - After: `0,                 );`
- `enqueue_missing_index_default_false`, case 23:
  - Before: `if !reached.try_get(index).unwrap_or(true) {`
  - After: `if !reached.try_get(index).unwrap_or(false) {`
- `enqueue_mark_omitted`, case 21:
  - Before: `reached.try_set(index, true);`
  - After: `let ignored = index;`
- `enqueue_pending_wrong_index`, case 24:
  - Before: `pending.try_set(top, index);`
  - After: `pending.try_set(index, index);`
- `enqueue_top_not_incremented`, case 21:
  - Before: `top = inc(top);`
  - After: `top = top;`
- `enqueue_already_reached_not_filtered`, case 22:
  - Before: `if !reached.try_get(index).unwrap_or(true) {`
  - After: `if true {`

## Public source controls

Each positive source below is an independent source program; the first is the exact checked-in native tuple-pattern regression (`tests/vesper/backends/native_tuple_pattern.ves`, blob `f756493bc4f4a9ebd8181a254c0570c3dabaf5f1`). Expected check no diagnostics, evaluator/JIT/native 42, successful normal Lean emission. In each independent emitted module `PublicExtract.lean`, check the entry equality `Vesper.main = 42`. The loop case instead checks the actual generated `main$fuel` with `m:=Option`, named fuel 1800, and result `some 42`. The overlapping-argument negative case must be refused rather than inferred from return-state proof; expected diagnostic E0301. These public programs are concrete compiler controls, not arbitrary source correspondence.

### 0. checked-in tuple pattern

```vesper
// Converted from tests/backends.rs (`native_tuple_pattern`) by the extraction of `aspect maintenance convert-rust-tests`.
// Run with `vesper test --engines all` (tests/vesper/README.md).
// The Rust test computed the expected value with Rust arithmetic; it is the program result recorded at 72f569d (the Rust test passes there).

fn main() -> i64 {
    let (x, y) = (20, 22);
    wrapping_add(x, y)
}

test {
    @test
    fn native_tuple_pattern() -> bool { main() == 42 }
}

```

### 1. branch join and loop backedge

```vesper
fn count(n:u64)->u64 {
    let mut i:u64=0;
    let mut x:u64=0;
    while i<n {
        if i % 2 == 0 { x=x+%2; } else { x=x+%1; };
        i=i+%1;
    }
    x
}
fn main()->u64 {count(28)}

```

### 2. early local return through branch

```vesper
fn choose(v:u64)->u64 {
    if v==7 {return 42;}
    1
}
fn main()->u64 {choose(7)}

```

### 3. scalar match arms

```vesper
fn choose(v:u64)->u64 { match v { 0=>2, 9=>42, _=>0, } }
fn main()->u64 {choose(9)}

```

### 4. nested tuple match binding

```vesper
fn f(a:u64,b:u64,c:u64)->u64 {
    match (a,(b,c)) { (x,(y,z))=> x+%y+%z, }
}
fn main()->u64 {f(7,13,22)}

```

### 5. constructor match binding

```vesper
copy enum E { A(u64,u64), B }
fn f(e:E)->u64 {match e { E::A(x,y)=>x+%y, E::B=>0, }}
fn main()->u64 {f(E::A(20,22))}

```

### 6. inout argument root writeback

```vesper
fn change(inout x:u64, y:u64)->Unit {x=x+%y;}
fn main()->u64 {let mut a:u64=20; change(inout a,22); a}

```

### 7. inout overlapping argument refusal

```vesper
fn touch(inout a:u64,inout b:u64)->Unit {a=a+%1;b=b+%1;}
fn main()->u64{let mut x:u64=40;touch(inout x,inout x);x}

```

## Complete worklist source fixture

```vesper
pub const NONE32: u32 = 4294967295;

pub const NONE64: u64 = 18446744073709551615;

pub const ARG_WORDS: u64 = 4;

pub const ARG_ROOT: u64 = 2;

pub const ARG_PATH: u64 = 3;

pub const CONSTRUCTOR_COUNT_AT: u64 = 2;

pub const CONSTRUCTOR_FIELDS_AT: u64 = 3;

pub const PATTERN_HEAD_WORDS: u64 = 3;

pub const LITERAL_BODY_WORDS: u64 = 3;

pub const RANGE_BODY_WORDS: u64 = 1
    + PATTERN_HEAD_WORDS
    + LITERAL_BODY_WORDS
    + PATTERN_HEAD_WORDS
    + LITERAL_BODY_WORDS;

pub enum Pat: _ {
    Wild = 0,
    Bind = 1,
    Literal = 2,
    Tuple = 3,
    Constructor = 4,
    Range = 5,
}

pub enum Term: _ {
    Return = 0,
    Jump = 1,
    Branch = 2,
    Match = 3,
    Unreachable = 4,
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

pub enum TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn inc(value: u64) -> u64 {
    value +% 1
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

pub fn w(value: u32) -> u64 {
    widen_u64(value)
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
    pub fn function(in self, i: u64) -> FnRow {
        match self.fns.try_get(i) {
            Option::Some(x) => x,
            Option::None => FnRow { name: 0, ha: 0, hn: 0, b0: 0, bc: 0, ta: 0, tn: 0 },
        }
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

    pub fn op(in self, i: u64) -> u64 {
        u64_at(in self.ops, i)
    }
}

pub copy struct Sig {
    name: u32,
    source: bool,
    // generics: gens[ga..ga+gn]
    ga: u64,
    gn: u64,
    // parameters: params[param_start..param_start+param_count]
    param_start: u64,
    param_count: u64,
    effectful: bool,
}

pub copy struct Generic {
    name: u32,
    row: bool,
}

pub copy struct SigParam {
    pass: u8,
    // projections: paths[proj_start..proj_start+proj_count]
    proj_start: u64,
    proj_count: u64,
    ty: u32,
}

pub copy struct Path {
    // syms[a..a+n]
    a: u64,
    n: u64,
}

pub copy struct Call {
    s0: u64,
    s1: u64,
    // vars[a..a+n]
    a: u64,
    n: u64,
}

pub copy struct Var {
    name: u32,
    ty: u32,
}

pub copy struct SlotAlias {
    function: u32,
    slot: u64,
    label: u32,
}

pub copy struct Closure {
    owner: u32,
    dest: u64,
    lifted: u32,
    // captured slots: syms[a..a+n]
    a: u64,
    n: u64,
}

pub struct Fns {
    aliases: ChunkSeq[SlotAlias],
    sigs: ChunkSeq[Sig],
    gens: ChunkSeq[Generic],
    params: ChunkSeq[SigParam],
    paths: ChunkSeq[Path],
    syms: ChunkSeq[u32],
    calls: ChunkSeq[Call],
    vars: ChunkSeq[Var],
    closures: ChunkSeq[Closure],
    // symbol -> signature index + 1
    by_name: ChunkSeq[u32],
}

impl Fns {
    pub fn find(in self, name: u32) -> u32 {
        let entry = u32_at(in self.by_name, w(name));
        if entry == 0 { NONE32 } else { entry -% 1 }
    }
}

pub copy struct PRow {
    name: u32,
    pass: u64,
    // projection path indices: ops[proj_start..proj_start+proj_count]
    proj_start: u64,
    proj_count: u64,
    ty: u32,
}

pub struct Fun {
    row: FnRow,
    // the signature index in `Fns`
    sig: u32,
    params: ChunkSeq[PRow],
    result: u32,
    effects: u32,
    value_ids: ChunkSeq[u64],
    value_tys: ChunkSeq[u32],
    local_names: ChunkSeq[u32],
    local_tys: ChunkSeq[u32],
    // bits per set and words per set
    set_bits: u64,
    set_words: u64,
}

pub fn fun(in program: Program, in fns: Fns, func_index: u64) -> Fun {
    let row = program.function(func_index);
    let mut at = row.ha;
    let mut func = Fun {
        row,
        sig: fns.find(row.name),
        params: ChunkSeq::new[PRow](),
        result: 0,
        effects: 0,
        value_ids: ChunkSeq::new[u64](),
        value_tys: ChunkSeq::new[u32](),
        local_names: ChunkSeq::new[u32](),
        local_tys: ChunkSeq::new[u32](),
        set_bits: 0,
        set_words: 0,
    };
    let param_count = program.op(at);
    at = inc(at);
    for k in 0..param_count {
        let name = n32(program.op(at));
        let pass = program.op(inc(at));
        let proj_count = program.op(add(at, 2));
        let proj_start = add(at, 3);
        at = add(proj_start, proj_count);
        let ty = n32(program.op(at));
        // type, span start and end
        at = add(at, 3);
        func.params.push(PRow { name, pass, proj_start, proj_count, ty });
    }
    func.result = n32(program.op(at));
    func.effects = n32(program.op(inc(at)));
    at = add(at, 2);
    let bound_count = program.op(at);
    at = add(inc(at), bound_count *% 2);
    let name_count = program.op(at);
    at = add(inc(at), name_count);
    let value_count = program.op(at);
    at = inc(at);
    for k in 0..value_count {
        let value = program.op(at);
        let value_ty = n32(program.op(inc(at)));
        func.value_ids.push(value);
        func.value_tys.push(value_ty);
        at = add(at, 2);
    }
    let local_count = program.op(at);
    at = inc(at);
    for k in 0..local_count {
        let slot = n32(program.op(at));
        let slot_ty = n32(program.op(inc(at)));
        func.local_names.push(slot);
        func.local_tys.push(slot_ty);
        at = add(at, 2);
    }
    func.set_bits = add(local_count, value_count);
    func.set_words = (func.set_bits +% 63) / 64;
    func
}

impl Fun {
    pub fn nlocals(in self) -> u64 {
        self.local_names.len()
    }

    pub fn slot_bit(in self, sym: u32) -> Option[u64] {
        for bit_index in 0..self.local_names.len() {
            if u32_at(in self.local_names, bit_index) == sym {
                return Option::Some(bit_index);
            }
        }
        Option::None
    }

    pub fn value_bit(in self, value: u64) -> Option[u64] {
        let mut lo: u64 = 0;
        let mut hi = self.value_ids.len();
        loop {
            if lo >= hi {
                break;
            }
            let mid = add(lo, (hi -% lo) / 2);
            if u64_at(in self.value_ids, mid) < value {
                lo = inc(mid);
            } else {
                hi = mid;
            }
        }
        if lo < self.value_ids.len() && u64_at(in self.value_ids, lo) == value {
            Option::Some(add(self.local_names.len(), lo))
        } else {
            Option::None
        }
    }

    pub fn local_ty(in self, sym: u32) -> u32 {
        match self.slot_bit(sym) {
            Option::Some(bit_index) => u32_at(in self.local_tys, bit_index),
            Option::None => NONE32,
        }
    }

    pub fn value_ty(in self, value: u64) -> u32 {
        match self.value_bit(value) {
            Option::Some(bit_index) =>
                u32_at(in self.value_tys, bit_index -% self.local_names.len()),
            Option::None => NONE32,
        }
    }

    pub fn param(in self, k: u64) -> PRow {
        match self.params.try_get(k) {
            Option::Some(r) => r,
            Option::None => PRow { name: 0, pass: 0, proj_start: 0, proj_count: 0, ty: 0 },
        }
    }

    pub fn bit_ty(in self, k: u64) -> u32 {
        if k < self.local_names.len() {
            u32_at(in self.local_tys, k)
        } else {
            u32_at(in self.value_tys, k -% self.local_names.len())
        }
    }

    pub fn block(in self, in program: Program, k: u64) -> BlockRow {
        let mut block = program.block(add(self.row.b0, k));
        if block.term == Term::Unreachable && block.ic != 0 {
            let last = program.inst(add(block.i0, block.ic -% 1));
            if last.op == Op::Exit && program.op(inc(last.a)) == w(self.row.name) {
                block.ic = block.ic -% 1;
                block.term = Term::Return;
                block.ta = last.a;
                block.tn = 1;
            }
        }
        block
    }
}

pub fn set_new(set_words: u64) -> ChunkSeq[u64] {
    let mut set: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](set_words);
    for i in 0..set_words {
        set.push(0);
    }
    set
}

fn bit(k: u64) -> u64 {
    wrapping_shl_u64(1, wrapping_u32(k % 64))
}

pub fn set_add(inout set: ChunkSeq[u64], member: Option[u64]) {
    if let Option::Some(k) = member {
        let word_index = k / 64;
        let word = u64_at(in set, word_index) | bit(k);
        let ok = set.try_set(word_index, word);
    }
}

pub fn set_remove(inout set: ChunkSeq[u64], member: Option[u64]) -> bool {
    let Option::Some(k) = member else {
        return false;
    };
    let word_index = k / 64;
    let word = u64_at(in set, word_index);
    let ok = set.try_set(word_index, word & (bit(k) ^ 18446744073709551615));
    (word & bit(k)) != 0
}

fn union_block(inout set: ChunkSeq[u64], in all: ChunkSeq[u64], block: u64, set_words: u64) {
    for i in 0..set_words {
        let word = u64_at(in set, i) | u64_at(in all, add(block *% set_words, i));
        let ok = set.try_set(i, word);
    }
}

pub fn block_has(in all: ChunkSeq[u64], block: u64, set_words: u64, k: u64) -> bool {
    if k == NONE64 {
        return false;
    }
    let word = u64_at(in all, add(block *% set_words, k / 64));
    (word & bit(k)) != 0
}

pub fn pattern_end(in program: Program, at: u64) -> u64 {
    let kind = program.op(at);
    let payload = add(at, PATTERN_HEAD_WORDS);
    if kind == Pat::Bind {
        inc(payload)
    } else if kind == Pat::Literal {
        add(payload, LITERAL_BODY_WORDS)
    } else if kind == Pat::Tuple {
        let count = program.op(payload);
        let mut k = inc(payload);
        for m in 0..count {
            k = pattern_end(in program, k);
        }
        k
    } else if kind == Pat::Constructor {
        let count = program.op(add(payload, CONSTRUCTOR_COUNT_AT));
        let mut k = add(payload, CONSTRUCTOR_FIELDS_AT);
        for m in 0..count {
            k = pattern_end(in program, inc(k));
        }
        k
    } else if kind == Pat::Range {
        add(payload, RANGE_BODY_WORDS)
    } else {
        payload
    }
}

pub fn pattern_slots(in program: Program, in func: Fun, at: u64, inout slots: ChunkSeq[u64]) {
    let kind = program.op(at);
    let payload = add(at, PATTERN_HEAD_WORDS);
    if kind == Pat::Bind {
        set_add(inout slots, func.slot_bit(n32(program.op(payload))));
    } else if kind == Pat::Tuple {
        let count = program.op(payload);
        let mut k = inc(payload);
        for m in 0..count {
            pattern_slots(in program, in func, k, inout slots);
            k = pattern_end(in program, k);
        }
    } else if kind == Pat::Constructor {
        let count = program.op(add(payload, CONSTRUCTOR_COUNT_AT));
        let mut k = add(payload, CONSTRUCTOR_FIELDS_AT);
        for m in 0..count {
            pattern_slots(in program, in func, inc(k), inout slots);
            k = pattern_end(in program, inc(k));
        }
    }
}

pub fn arg_at(at: u64, k: u64) -> u64 {
    add(inc(at), k *% ARG_WORDS)
}

pub fn args_end(in program: Program, at: u64) -> u64 {
    arg_at(at, program.op(at))
}

pub fn arm_bindings(in program: Program, in func: Fun) -> ChunkSeq[u64] {
    let mut arms: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](func.row.bc);
    for block_index in 0..func.row.bc {
        arms.push(NONE64);
    }
    for block_index in 0..func.row.bc {
        let block = func.block(in program, block_index);
        if block.term == Term::Match {
            let arm_count = program.op(inc(block.ta));
            let mut at = add(block.ta, 2);
            for m in 0..arm_count {
                at = pattern_end(in program, at);
                let target = program.op(at);
                at = inc(at);
                let target_block = func.block(in program, target);
                if target_block.ic > 0 {
                    let first_inst = program.inst(target_block.i0);
                    if first_inst.op == Op::Bind {
                        // operands: value, then the pattern
                        let ok = arms.try_set(target, inc(first_inst.a));
                    }
                }
            }
        }
    }
    arms
}

fn inout_roots(
    in program: Program,
    in func: Fun,
    at: u64,
    inout uses: ChunkSeq[u64],
    inout defs: ChunkSeq[u64],
) {
    let arg_count = program.op(at);
    for k in 0..arg_count {
        let arg = arg_at(at, k);
        let root = program.op(add(arg, ARG_ROOT));
        if program.op(arg) == TyPass::Inout && root != 0 {
            let slot = func.slot_bit(n32(root -% 1));
            set_add(inout uses, slot);
            set_add(inout defs, slot);
        }
    }
}

fn arg_values(in program: Program, in func: Fun, at: u64, inout uses: ChunkSeq[u64]) {
    let arg_count = program.op(at);
    for k in 0..arg_count {
        set_add(inout uses, func.value_bit(program.op(inc(arg_at(at, k)))));
    }
}

fn value_list(in program: Program, in func: Fun, at: u64, inout uses: ChunkSeq[u64]) {
    let value_count = program.op(at);
    for k in 0..value_count {
        set_add(inout uses, func.value_bit(program.op(add(inc(at), k))));
    }
}

pub fn block_params(in program: Program, block: BlockRow) -> u64 {
    let incoming_count = program.op(inc(block.ha));
    add(add(block.ha, 3), incoming_count *% 2)
}
pub fn reachable_blocks(in program: Program, in func: Fun) -> ChunkSeq[bool] {
    // Mark on enqueue so each block occupies at most one slot, even
    // when several arms or a back edge lead to it.
    let count = func.row.bc;
    let mut reached = ChunkSeq::with_capacity[bool](count);
    reached.resize(count, false);
    let mut pending = ChunkSeq::with_capacity[u64](count);
    pending.resize(count, 0);
    let mut top: u64 = 0;
    enqueue(inout reached.as_slice_mut(), inout pending.as_slice_mut(), inout top, 0);
    while top != 0 {
        top = top -% 1;
        let index = u64_at(in pending, top);
        let block = func.block(in program, index);
        if block.term == Term::Jump {
            enqueue(
                inout reached.as_slice_mut(),
                inout pending.as_slice_mut(),
                inout top,
                program.op(block.ta),
            );
        } else if block.term == Term::Branch {
            enqueue(
                inout reached.as_slice_mut(),
                inout pending.as_slice_mut(),
                inout top,
                program.op(inc(block.ta)),
            );
            enqueue(
                inout reached.as_slice_mut(),
                inout pending.as_slice_mut(),
                inout top,
                program.op(add(block.ta, 2)),
            );
        } else if block.term == Term::Match {
            let arms = program.op(inc(block.ta));
            let mut at = add(block.ta, 2);
            for _arm in 0..arms {
                at = pattern_end(in program, at);
                enqueue(
                    inout reached.as_slice_mut(),
                    inout pending.as_slice_mut(),
                    inout top,
                    program.op(at),
                );
                at = inc(at);
            }
        }
    }
    reached
}

fn enqueue(inout reached: Slice[bool], inout pending: Slice[u64], inout top: u64, index: u64) {
    if !reached.try_get(index).unwrap_or(true) {
        reached.try_set(index, true);
        pending.try_set(top, index);
        top = inc(top);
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

const RAW_NONE:u64=18446744073709551615;
const BLOCK_WORDS:u64=7;
const INST_WORDS:u64=11;
fn obs_bool(b:bool)->u64 {if b {1}else{0}}
fn obs_opt(inout obs:ChunkSeq[u64],o:Option[u64]){
    match o {Option::Some(v)=>{obs.push(1);obs.push(v);},Option::None=>{obs.push(0);obs.push(0);},}
}
fn obs_words(inout obs:ChunkSeq[u64],in words:ChunkSeq[u64]){
    obs.push(words.len());
    for x in words {obs.push(x);}
}
fn obs_param(inout obs:ChunkSeq[u64],p:PRow){
    obs.push(widen_u64(p.name));obs.push(p.pass);obs.push(p.proj_start);obs.push(p.proj_count);obs.push(widen_u64(p.ty));
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i).unwrap_or(0)!=b.try_get(i).unwrap_or(0){return false;}}
    true
}
fn words(in raw:Slice[u64])->ChunkSeq[u64] {
    let mut r=ChunkSeq::new[u64]();
    for x in raw {r.push(x);}
    r
}
fn words32(in raw:Slice[u64])->ChunkSeq[u32] {
    let mut r=ChunkSeq::new[u32]();
    for x in raw {r.push(wrapping_u32(x));}
    r
}
fn fixture_fun(in loc:Slice[u64],in vids:Slice[u64],name:u64,b0:u64,bc:u64)->Fun {
    let count=loc.len()+%vids.len();
    Fun {row:FnRow{name:wrapping_u32(name),ha:0,hn:0,b0,bc,ta:0,tn:0},
        sig:0,params:ChunkSeq::new[PRow](),result:0,effects:0,value_ids:words(in vids),
        value_tys:ChunkSeq::new[u32](),local_names:words32(in loc),local_tys:ChunkSeq::new[u32](),
        set_bits:count,set_words:(count+%63)/64}
}
fn fixture_fns(in byname:Slice[u64])->Fns {
    Fns{aliases:ChunkSeq::new[SlotAlias](),sigs:ChunkSeq::new[Sig](),gens:ChunkSeq::new[Generic](),
        params:ChunkSeq::new[SigParam](),paths:ChunkSeq::new[Path](),syms:ChunkSeq::new[u32](),
        calls:ChunkSeq::new[Call](),vars:ChunkSeq::new[Var](),closures:ChunkSeq::new[Closure](),
        by_name:words32(in byname)}
}
fn fixture_program(in raw:Slice[u64],in blocks:Slice[u64],in insts:Slice[u64])->Program {
    let mut p=program_new();
    p.ops=words(in raw);
    for i in 0..(blocks.len()/BLOCK_WORDS){
        let a=i*%BLOCK_WORDS;
        p.blocks.push(BlockRow{ha:blocks.try_get(a).unwrap_or(0),hn:blocks.try_get(a+%1).unwrap_or(0),i0:blocks.try_get(a+%2).unwrap_or(0),ic:blocks.try_get(a+%3).unwrap_or(0),term:wrapping_u8(blocks.try_get(a+%4).unwrap_or(0)),ta:blocks.try_get(a+%5).unwrap_or(0),tn:blocks.try_get(a+%6).unwrap_or(0)});
    }
    for i in 0..(insts.len()/INST_WORDS){
        let a=i*%INST_WORDS;
        p.insts.push(InstRow{dest:wrapping_u32(insts.try_get(a).unwrap_or(0)),ty:wrapping_u32(insts.try_get(a+%1).unwrap_or(0)),s0:insts.try_get(a+%2).unwrap_or(0),s1:insts.try_get(a+%3).unwrap_or(0),has_token:insts.try_get(a+%4).unwrap_or(0),tin:insts.try_get(a+%5).unwrap_or(0),tout:insts.try_get(a+%6).unwrap_or(0),fallible:insts.try_get(a+%7).unwrap_or(0),op:wrapping_u8(insts.try_get(a+%8).unwrap_or(0)),a:insts.try_get(a+%9).unwrap_or(0),n:insts.try_get(a+%10).unwrap_or(0)});
    }
    p
}

fn observe_reach(in raw:Slice[u64],in blocks:Slice[u64],in insts:Slice[u64],name:u64,b0:u64,bc:u64)->ChunkSeq[u64] {
    let p=fixture_program(in raw,in blocks,in insts);
    let empty=ChunkSeq::new[u64]();
    let f=fixture_fun(in empty.as_slice(),in empty.as_slice(),name,b0,bc);
    let reached=reachable_blocks(in p,in f);
    let mut obs=ChunkSeq::new[u64]();obs.push(reached.len());
    for x in reached{obs.push(obs_bool(x));}
    obs
}
fn observe_enqueue(in flags:Slice[u64],in raw:Slice[u64],top:u64,in indices:Slice[u64])->ChunkSeq[u64] {
    let mut reached=ChunkSeq::new[bool]();
    for f in flags{reached.push(f!=0);}
    let mut pending=words(in raw);
    let mut t=top;
    for i in indices{enqueue(inout reached.as_slice_mut(),inout pending.as_slice_mut(),inout t,i);}
    let mut obs=ChunkSeq::new[u64]();obs.push(t);obs.push(reached.len());
    for f in reached{obs.push(obs_bool(f));}
    obs_words(inout obs,in pending);
    obs
}

// case 0: empty function block count
fn case_0()->bool {
    let raw=words_from_hex(in "");
    let blocks=words_from_hex(in "");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,0);
    let expected=words_from_hex(in "0000000000000000");
    same_words(in actual,in expected)
}

// case 1: single return
fn case_1()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 2: single self cycle
fn case_2()->bool {
    let raw=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 3: jump chain and unreachable tail
fn case_3()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000060000000000000004000000000000000000000000000000000000000000000001000000000000000a0000000000000002000000000000000c000000000000000400000000000000000000000000000000000000000000000000000000000000100000000000000001000000000000001100000000000000040000000000000000000000000000000000000000000000010000000000000015000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,4);
    let expected=words_from_hex(in "04000000000000000100000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: branch diamond shared successor
fn case_4()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a0000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000001000000000000000b0000000000000002000000000000000d000000000000000400000000000000000000000000000000000000000000000100000000000000110000000000000002000000000000001300000000000000040000000000000000000000000000000000000000000000000000000000000017000000000000000100000000000000180000000000000004000000000000000000000000000000000000000000000004000000000000001c000000000000000000000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,5);
    let expected=words_from_hex(in "050000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: branch duplicate edge
fn case_5()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 6: back edge cycle
fn case_6()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000060000000000000004000000000000000000000000000000000000000000000002000000000000000a0000000000000003000000000000000d000000000000000400000000000000000000000000000000000000000000000100000000000000110000000000000002000000000000001300000000000000040000000000000000000000000000000000000000000000000000000000000017000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,4);
    let expected=words_from_hex(in "04000000000000000100000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: out of range raw targets
fn case_7()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a000000000000000900000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 8: match nested pattern targets
fn case_8()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000500000000000000020000000000000003000000000000000000000000000000000000000000000002000000000000000100000000000000000000000000000000000000000000000300000000000000040000000000000000000000000000000000000000000000080000000000000001000000000000000100000000000000640000000000000001000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000030000000000000004000000000000001a000000000000001e00000000000000040000000000000000000000000000000200000000000000000000000000000027000000000000000100000000000000280000000000000004000000000000000200000000000000000000000000000000000000000000002c0000000000000001000000000000002d00000000000000040000000000000002000000000000000000000000000000000000000000000031000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000002200000000000000050000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000027000000000000000000000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,4);
    let expected=words_from_hex(in "04000000000000000100000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: unreachable match still records arm bind
fn case_9()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000003000000000000000000000000000000");
    let blocks=words_from_hex(in "000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000005000000000000000400000000000000000000000000000000000000000000000300000000000000090000000000000006000000000000000f00000000000000040000000000000000000000000000000100000000000000000000000000000018000000000000000100000000000000");
    let insts=words_from_hex(in "00000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000013000000000000000500000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,3);
    let expected=words_from_hex(in "0300000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: duplicate match arm targets
fn case_10()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000050000000000000002000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000080000000000000001000000000000000100000000000000640000000000000001000000000000000000000000000000000000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000100000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000030000000000000004000000000000001200000000000000160000000000000004000000000000000000000000000000010000000000000000000000000000001f0000000000000001000000000000002000000000000000040000000000000001000000000000000000000000000000000000000000000024000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000001a000000000000000500000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,3);
    let expected=words_from_hex(in "0300000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: arm target first nonbind remains absent
fn case_11()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000003000000000000000000000000000000");
    let blocks=words_from_hex(in "00000000000000000400000000000000000000000000000000000000000000000300000000000000040000000000000006000000000000000a00000000000000040000000000000000000000000000000200000000000000000000000000000013000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000e0000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000e000000000000000500000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 12: local exit converts unreachable to return
fn case_12()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a000000000000000700000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000200000000000000040000000000000006000000000000000000000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000004000000000000000200000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 13: foreign exit remains unreachable
fn case_13()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a000000000000000800000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000200000000000000040000000000000006000000000000000000000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000004000000000000000200000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 14: nonterminal exit remains unreachable when last instruction differs
fn case_14()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a000000000000000700000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000200000000000000040000000000000006000000000000000000000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000400000000000000020000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000006000000000000000000000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 15: ordinary return not rewritten
fn case_15()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a0000000000000007000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000100000000000000000000000000000006000000000000000100000000000000");
    let insts=words_from_hex(in "00000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000004000000000000000200000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 16: local exit arm with bind retained
fn case_16()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000003000000000000002a00000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "00000000000000000400000000000000000000000000000000000000000000000300000000000000040000000000000006000000000000000a000000000000000400000000000000000000000000000002000000000000000400000000000000150000000000000000000000000000001500000000000000040000000000000002000000000000000000000000000000000000000000000019000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000e00000000000000050000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000013000000000000000200000000000000");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,3);
    let expected=words_from_hex(in "0300000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: block base offset and relative targets
fn case_17()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    let blocks=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b0000000000000001000000000000000c00000000000000040000000000000000000000000000000000000000000000010000000000000010000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,2,3);
    let expected=words_from_hex(in "0300000000000000010000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 18: header incoming pairs and parameters
fn case_18()->bool {
    let raw=words_from_hex(in "0000000000000000020000000000000000000000000000000100000000000000090000000000000002000000000000000a000000000000000200000000000000050000000000000006000000000000000000000000000000");
    let blocks=words_from_hex(in "00000000000000000a000000000000000000000000000000000000000000000000000000000000000a000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "01000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 19: raw missing block row defaults unreachable
fn case_19()->bool {
    let raw=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_reach(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 20: empty enqueue refuses absent index
fn case_20()->bool {
    let flags=words_from_hex(in "");
    let raw=words_from_hex(in "");
    let indices=words_from_hex(in "0000000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),0,in indices.as_slice());
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: mark on enqueue and preserve repeated
fn case_21()->bool {
    let flags=words_from_hex(in "000000000000000000000000000000000000000000000000");
    let raw=words_from_hex(in "630000000000000063000000000000006300000000000000");
    let indices=words_from_hex(in "00000000000000000000000000000000010000000000000000000000000000000200000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),0,in indices.as_slice());
    let expected=words_from_hex(in "030000000000000003000000000000000100000000000000010000000000000001000000000000000300000000000000000000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 22: already reached ignored
fn case_22()->bool {
    let flags=words_from_hex(in "01000000000000000000000000000000");
    let raw=words_from_hex(in "07000000000000000800000000000000");
    let indices=words_from_hex(in "00000000000000000100000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),1,in indices.as_slice());
    let expected=words_from_hex(in "0200000000000000020000000000000001000000000000000100000000000000020000000000000007000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 23: out of range ignored before any state change
fn case_23()->bool {
    let flags=words_from_hex(in "00000000000000000000000000000000");
    let raw=words_from_hex(in "09000000000000000900000000000000");
    let indices=words_from_hex(in "020000000000000005000000000000000000000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),0,in indices.as_slice());
    let expected=words_from_hex(in "0100000000000000020000000000000001000000000000000000000000000000020000000000000000000000000000000900000000000000");
    same_words(in actual,in expected)
}

// case 24: pending order matches first discovery
fn case_24()->bool {
    let flags=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000");
    let raw=words_from_hex(in "0900000000000000090000000000000009000000000000000900000000000000");
    let indices=words_from_hex(in "0300000000000000010000000000000003000000000000000200000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),0,in indices.as_slice());
    let expected=words_from_hex(in "03000000000000000400000000000000000000000000000001000000000000000100000000000000010000000000000004000000000000000300000000000000010000000000000002000000000000000900000000000000");
    same_words(in actual,in expected)
}

// case 25: raw short pending marks reached and advances top
fn case_25()->bool {
    let flags=words_from_hex(in "00000000000000000000000000000000");
    let raw=words_from_hex(in "6300000000000000");
    let indices=words_from_hex(in "01000000000000000000000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),0,in indices.as_slice());
    let expected=words_from_hex(in "020000000000000002000000000000000100000000000000010000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 26: raw full top advances but no pending write
fn case_26()->bool {
    let flags=words_from_hex(in "0000000000000000");
    let raw=words_from_hex(in "6300000000000000");
    let indices=words_from_hex(in "0000000000000000");
    let actual=observe_enqueue(in flags.as_slice(),in raw.as_slice(),1,in indices.as_slice());
    let expected=words_from_hex(in "02000000000000000100000000000000010000000000000001000000000000006300000000000000");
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
    42
}

```
