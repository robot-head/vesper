# CFG extraction header, rank and block state correspondence

Chapter 1 item 9 (#7802). This standalone actual-source proof concerns the Vesper Lean extractor's function header table decode, slot/value rank, local exit normalization, bitsets, operand/pattern discovery and arm-binding metadata. It does not prove arbitrary source lowering, full CFG/liveness, monadic extraction correctness or a backend simulation. The companion [reach replay](CfgReachReplay.md) records a separate actual source worklist fixture, mutation controls and public source controls.

## Actual source closure

- `packages/vesper-lean-extract/src/cfg.ves` (`3bb556ab3cb3845fa63f201c4b45999b97fc74e5`)
- `packages/vesper-lean-extract/src/fn_input.ves` (`3995f931a10acda6a6414ce2bfa8a5f254c05e7d`)
- `packages/vesper-place-ir/src/lib.ves` (`2dfd7966f04bdb8c96cf72cea35e07a09c0e3814`)
- `packages/vesper-place-ir/src/codes.ves` (`03af8da6cb8447d87e71614c7be5ad04132e18d9`)
- `packages/vesper-check-data/src/types.ves` (`b3222345e83dff5ccdb1f3143fa49781048576cd`)
- `packages/vesper-check-data/src/util.ves` (`f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`)

The fixture combines exact production structs, accessors and helper bodies in a local module, with independently supplied raw Program/Fns/CFG rows and observations. The header observer exercises actual `fun` decoding and retained metadata; pattern, argument and block observers exercise actual `Fun` methods with supplied complete tables. Interpretation as valid source requires well-formed header and operand rows, complete sorted value IDs and in-range typed slots, nonwrapping ranges, correctly sized bitsets and known function/block relationships. The finite symbolic search certificates supply the actual rank-search interval and branch tests, and the block-union certificate supplies the exact iteration interval and word updates. These are not proofs that every lowering supplies a valid certificate, and do not derive sortedness from arbitrary source. Raw control cases intentionally demonstrate malformed behavior, including missing reads, truncated bitsets, duplicate raw names, wrapping/narrowing raw values, and the absence of a separate per-block bound check inside `block_has`. Such states are not admitted source programs.

`CfgStateProof.lean` proves exact emitted source-state operations: set update and bit test, placement/argument word offsets and Fns lookup, local/SSA bit type, local exit normalization (only nonempty unreachable block with its actual last Exit instruction targeting its own function), slot first-hit scan, value binary-search step and rank publication, block union update, and finite entry-to-result certificates for those scans/union under explicit premises. `CfgStateDirectProof.lean` compares the complete observed finite states of `fun` and its rank/metadata, nested pattern parsing and binding sets, normalized block and arm metadata, arguments/roots uses/defs, and bitset updates. The reachability worklist uses an actual mutable slice but is outside the pinned normal extraction boundary; its state controls are separate native/evaluator replay, not kernel proof.

## Replay

Use the official bootstrap-vesper-4 CLI pinned to source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Save the complete fixture below as `Main.ves` in a scratch directory. Expected: `vesper check Main.ves --json` no diagnostics, `vesper run Main.ves`, `vesper jit Main.ves`, and `vesper build Main.ves -o main.bin` followed by running the binary return 42. A different return value identifies the failed observation.

For compact kernel replay retain all definitions before the first `// case 0:` comment, plus the complete `case_0` function, and append `fn main()->u64 {if case_0(){42}else{100}}` in scratch `Compact.ves`. All production and observation definitions in its normal Lean output must be identical to those in full emission; only case selection and entry differ. Use:

```
vesper emit Compact.ves --emit lean -o CfgExtract.lean
lean -o CfgExtract.olean CfgExtract.lean
lean CfgStateProof.lean
lean CfgStateDirectProof.lean
```

Set the Lean module search path to the scratch directory. The theorem files must kernel-check, and an axiom audit may contain only the standard Lean logical axioms. Named fuel is a concrete/finite traversal bound, not a general monadic/extraction termination theorem.

## Complete core source fixture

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

fn observe_header(in raw:Slice[u64],name:u64,base:u64,in byname:Slice[u64],in sq:Slice[u64],in vq:Slice[u64],in pq:Slice[u64],in bq:Slice[u64])->ChunkSeq[u64] {
    let mut p=program_new();
    p.ops=words(in raw);
    p.fns.push(FnRow{name:wrapping_u32(name),ha:base,hn:raw.len()-%base,b0:0,bc:0,ta:0,tn:0});
    let fns=fixture_fns(in byname);
    let f=fun(in p,in fns,0);
    let mut obs=ChunkSeq::new[u64]();
    obs.push(widen_u64(f.row.name));obs.push(f.row.ha);obs.push(f.row.hn);obs.push(f.row.b0);obs.push(f.row.bc);obs.push(f.row.ta);obs.push(f.row.tn);
    obs.push(widen_u64(f.sig));obs.push(widen_u64(f.result));obs.push(widen_u64(f.effects));obs.push(f.set_bits);obs.push(f.set_words);
    obs.push(f.params.len());for i in 0..f.params.len(){obs_param(inout obs,f.param(i));}
    obs.push(f.value_ids.len());for i in 0..f.value_ids.len(){obs.push(f.value_ids.try_get(i).unwrap_or(0));obs.push(widen_u64(f.value_tys.try_get(i).unwrap_or(0)));}
    obs.push(f.nlocals());for i in 0..f.nlocals(){obs.push(widen_u64(f.local_names.try_get(i).unwrap_or(0)));obs.push(widen_u64(f.local_tys.try_get(i).unwrap_or(0)));}
    obs.push(sq.len());for q in sq {obs_opt(inout obs,f.slot_bit(wrapping_u32(q)));obs.push(widen_u64(f.local_ty(wrapping_u32(q))));}
    obs.push(vq.len());for q in vq {obs_opt(inout obs,f.value_bit(q));obs.push(widen_u64(f.value_ty(q)));}
    obs.push(pq.len());for q in pq {obs_param(inout obs,f.param(q));}
    obs.push(bq.len());for q in bq {obs.push(widen_u64(f.bit_ty(q)));}
    obs
}
fn observe_pattern(in raw:Slice[u64],in loc:Slice[u64],in initial:Slice[u64],at:u64)->ChunkSeq[u64]{
    let mut p=program_new();p.ops=words(in raw);
    let empty=ChunkSeq::new[u64]();
    let f=fixture_fun(in loc,in empty.as_slice(),0,0,0);
    let mut slots=words(in initial);
    let end=pattern_end(in p,at);
    pattern_slots(in p,in f,at,inout slots);
    let mut obs=ChunkSeq::new[u64]();obs.push(end);obs_words(inout obs,in slots);
    obs
}
fn observe_graph(in raw:Slice[u64],in blocks:Slice[u64],in insts:Slice[u64],name:u64,b0:u64,bc:u64)->ChunkSeq[u64]{
    let p=fixture_program(in raw,in blocks,in insts);
    let empty=ChunkSeq::new[u64]();
    let f=fixture_fun(in empty.as_slice(),in empty.as_slice(),name,b0,bc);
    let mut obs=ChunkSeq::new[u64]();obs.push(bc);
    for i in 0..bc{
        let b=f.block(in p,i);
        obs.push(b.ha);obs.push(b.hn);obs.push(b.i0);obs.push(b.ic);obs.push(widen_u64(b.term));obs.push(b.ta);obs.push(b.tn);obs.push(block_params(in p,b));
    }
    let arms=arm_bindings(in p,in f);
    obs_words(inout obs,in arms);
    obs
}
fn observe_args(in raw:Slice[u64],in loc:Slice[u64],in vids:Slice[u64],in init_u:Slice[u64],in init_d:Slice[u64],at:u64,list_at:u64)->ChunkSeq[u64]{
    let mut p=program_new();p.ops=words(in raw);
    let f=fixture_fun(in loc,in vids,0,0,0);
    let mut uses=words(in init_u);let mut defs=words(in init_d);
    arg_values(in p,in f,at,inout uses);
    inout_roots(in p,in f,at,inout uses,inout defs);
    let mut obs=ChunkSeq::new[u64]();obs.push(args_end(in p,at));
    obs_words(inout obs,in uses);obs_words(inout obs,in defs);
    value_list(in p,in f,list_at,inout uses);
    obs_words(inout obs,in uses);
    obs
}
fn observe_sets(n:u64,in initial:Slice[u64],in actions:Slice[u64],in flat:Slice[u64],block:u64,sw:u64,in queries:Slice[u64])->ChunkSeq[u64]{
    let mut set=set_new(n);
    for i in 0..initial.len(){let ok=set.try_set(i,initial.try_get(i).unwrap_or(0));}
    let mut removed=ChunkSeq::new[u64]();
    for i in 0..(actions.len()/2){let at=i*%2;let k=actions.try_get(at+%1).unwrap_or(RAW_NONE);
        let member=if k==RAW_NONE {Option::None}else{Option::Some(k)};
        if actions.try_get(at).unwrap_or(0)==0{set_add(inout set,member);}else{removed.push(obs_bool(set_remove(inout set,member)));}
    }
    let mut obs=ChunkSeq::new[u64]();obs_words(inout obs,in removed);obs_words(inout obs,in set);
    let all=words(in flat);
    union_block(inout set,in all,block,sw);
    obs_words(inout obs,in set);
    obs.push(queries.len()/2);
    for i in 0..(queries.len()/2){let at=i*%2;obs.push(obs_bool(block_has(in all,queries.try_get(at).unwrap_or(0),sw,queries.try_get(at+%1).unwrap_or(0))));}
    obs
}

// case 0: empty header and missing Fns entry
fn case_0()->bool {
    let raw=words_from_hex(in "000000000000000009000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "00000000000000000300000000000000");
    let vq=words_from_hex(in "00000000000000000100000000000000");
    let pq=words_from_hex(in "0000000000000000");
    let bq=words_from_hex(in "0000000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000009000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffff00000000020000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffff0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: single parameter and typed value/local ranks
fn case_1()->bool {
    let raw=words_from_hex(in "01000000000000000700000000000000010000000000000000000000000000000c000000000000000000000000000000000000000000000009000000000000000a0000000000000000000000000000000000000000000000010000000000000005000000000000000d00000000000000010000000000000007000000000000000c00000000000000");
    let byname=words_from_hex(in "0000000000000000000000000000000000000000000000000400000000000000");
    let sq=words_from_hex(in "07000000000000000900000000000000");
    let vq=words_from_hex(in "05000000000000000600000000000000");
    let pq=words_from_hex(in "00000000000000000100000000000000");
    let bq=words_from_hex(in "000000000000000001000000000000000200000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000009000000000000000a0000000000000002000000000000000100000000000000010000000000000007000000000000000100000000000000040000000000000000000000000000000c00000000000000010000000000000005000000000000000d00000000000000010000000000000007000000000000000c000000000000000200000000000000010000000000000000000000000000000c0000000000000000000000000000000000000000000000ffffffff000000000200000000000000010000000000000001000000000000000d0000000000000000000000000000000000000000000000ffffffff00000000020000000000000007000000000000000100000000000000040000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000c000000000000000d000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: projected argument count shifts subsequent rows
fn case_2()->bool {
    let raw=words_from_hex(in "6300000000000000630000000000000063000000000000000200000000000000070000000000000001000000000000000200000000000000040000000000000009000000000000000c0000000000000014000000000000001e0000000000000008000000000000000200000000000000010000000000000005000000000000000e000000000000002800000000000000320000000000000009000000000000000a0000000000000002000000000000000100000000000000020000000000000003000000000000000400000000000000030000000000000007000000000000000800000000000000090000000000000002000000000000000200000000000000160000000000000009000000000000001700000000000000020000000000000007000000000000000c0000000000000008000000000000000e00000000000000");
    let byname=words_from_hex(in "0000000000000000000000000000000000000000000000000100000000000000");
    let sq=words_from_hex(in "08000000000000000700000000000000");
    let vq=words_from_hex(in "020000000000000009000000000000000300000000000000");
    let pq=words_from_hex(in "000000000000000001000000000000000200000000000000");
    let bq=words_from_hex(in "00000000000000000100000000000000020000000000000003000000000000000400000000000000");
    let actual=observe_header(in raw.as_slice(),3,3,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000030000000000000025000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000a0000000000000004000000000000000100000000000000020000000000000007000000000000000100000000000000070000000000000002000000000000000c00000000000000080000000000000002000000000000000f0000000000000001000000000000000e0000000000000002000000000000000200000000000000160000000000000009000000000000001700000000000000020000000000000007000000000000000c0000000000000008000000000000000e000000000000000200000000000000010000000000000001000000000000000e00000000000000010000000000000000000000000000000c00000000000000030000000000000001000000000000000200000000000000160000000000000001000000000000000300000000000000170000000000000000000000000000000000000000000000ffffffff00000000030000000000000007000000000000000100000000000000070000000000000002000000000000000c00000000000000080000000000000002000000000000000f0000000000000001000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000c000000000000000e00000000000000160000000000000017000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: first and last values and absent between
fn case_3()->bool {
    let raw=words_from_hex(in "000000000000000009000000000000000a000000000000000000000000000000000000000000000005000000000000000000000000000000640000000000000004000000000000006500000000000000090000000000000066000000000000000f00000000000000670000000000000015000000000000006800000000000000020000000000000003000000000000000c0000000000000004000000000000000d00000000000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "030000000000000004000000000000000800000000000000");
    let vq=words_from_hex(in "000000000000000001000000000000000400000000000000080000000000000009000000000000000f0000000000000015000000000000001600000000000000");
    let pq=words_from_hex(in "");
    let bq=words_from_hex(in "00000000000000000100000000000000020000000000000006000000000000000700000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000009000000000000000a0000000000000007000000000000000100000000000000000000000000000005000000000000000000000000000000640000000000000004000000000000006500000000000000090000000000000066000000000000000f00000000000000670000000000000015000000000000006800000000000000020000000000000003000000000000000c0000000000000004000000000000000d000000000000000300000000000000010000000000000000000000000000000c00000000000000010000000000000001000000000000000d0000000000000000000000000000000000000000000000ffffffff00000000080000000000000001000000000000000200000000000000640000000000000000000000000000000000000000000000ffffffff0000000001000000000000000300000000000000650000000000000000000000000000000000000000000000ffffffff0000000001000000000000000400000000000000660000000000000001000000000000000500000000000000670000000000000001000000000000000600000000000000680000000000000000000000000000000000000000000000ffffffff00000000000000000000000005000000000000000c000000000000000d00000000000000640000000000000068000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: duplicate slot lookup returns first row
fn case_4()->bool {
    let raw=words_from_hex(in "000000000000000009000000000000000a0000000000000000000000000000000000000000000000010000000000000002000000000000000900000000000000030000000000000003000000000000000b0000000000000003000000000000000c0000000000000004000000000000000d00000000000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "03000000000000000400000000000000");
    let vq=words_from_hex(in "0200000000000000");
    let pq=words_from_hex(in "");
    let bq=words_from_hex(in "00000000000000000100000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "030000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000009000000000000000a00000000000000040000000000000001000000000000000000000000000000010000000000000002000000000000000900000000000000030000000000000003000000000000000b0000000000000003000000000000000c0000000000000004000000000000000d000000000000000200000000000000010000000000000000000000000000000b00000000000000010000000000000002000000000000000d000000000000000100000000000000010000000000000003000000000000000900000000000000000000000000000002000000000000000b000000000000000c00000000000000");
    same_words(in actual,in expected)
}

// case 5: duplicate ordered value lookup returns first row
fn case_5()->bool {
    let raw=words_from_hex(in "000000000000000009000000000000000a000000000000000000000000000000000000000000000003000000000000000200000000000000090000000000000002000000000000000a0000000000000003000000000000000b000000000000000000000000000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "");
    let vq=words_from_hex(in "020000000000000003000000000000000400000000000000");
    let pq=words_from_hex(in "");
    let bq=words_from_hex(in "000000000000000001000000000000000200000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "030000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000009000000000000000a0000000000000003000000000000000100000000000000000000000000000003000000000000000200000000000000090000000000000002000000000000000a0000000000000003000000000000000b00000000000000000000000000000000000000000000000300000000000000010000000000000000000000000000000900000000000000010000000000000002000000000000000b0000000000000000000000000000000000000000000000ffffffff000000000000000000000000030000000000000009000000000000000a000000000000000b00000000000000");
    same_words(in actual,in expected)
}

// case 6: register bits exact 64 words
fn case_6()->bool {
    let raw=words_from_hex(in "000000000000000009000000000000000a00000000000000000000000000000000000000000000000000000000000000400000000000000001000000000000006400000000000000020000000000000065000000000000000300000000000000660000000000000004000000000000006700000000000000050000000000000068000000000000000600000000000000690000000000000007000000000000006a0000000000000008000000000000006b0000000000000009000000000000006c000000000000000a000000000000006d000000000000000b000000000000006e000000000000000c000000000000006f000000000000000d0000000000000070000000000000000e0000000000000071000000000000000f0000000000000072000000000000001000000000000000730000000000000011000000000000007400000000000000120000000000000075000000000000001300000000000000760000000000000014000000000000007700000000000000150000000000000078000000000000001600000000000000790000000000000017000000000000007a0000000000000018000000000000007b0000000000000019000000000000007c000000000000001a000000000000007d000000000000001b000000000000007e000000000000001c000000000000007f000000000000001d0000000000000080000000000000001e0000000000000081000000000000001f0000000000000082000000000000002000000000000000830000000000000021000000000000008400000000000000220000000000000085000000000000002300000000000000860000000000000024000000000000008700000000000000250000000000000088000000000000002600000000000000890000000000000027000000000000008a0000000000000028000000000000008b0000000000000029000000000000008c000000000000002a000000000000008d000000000000002b000000000000008e000000000000002c000000000000008f000000000000002d0000000000000090000000000000002e0000000000000091000000000000002f0000000000000092000000000000003000000000000000930000000000000031000000000000009400000000000000320000000000000095000000000000003300000000000000960000000000000034000000000000009700000000000000350000000000000098000000000000003600000000000000990000000000000037000000000000009a0000000000000038000000000000009b0000000000000039000000000000009c000000000000003a000000000000009d000000000000003b000000000000009e000000000000003c000000000000009f000000000000003d00000000000000a0000000000000003e00000000000000a1000000000000003f00000000000000a2000000000000004000000000000000a300000000000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "010000000000000040000000000000004100000000000000");
    let vq=words_from_hex(in "0000000000000000");
    let pq=words_from_hex(in "");
    let bq=words_from_hex(in "00000000000000003f000000000000004000000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000000000000000000087000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000009000000000000000a000000000000004000000000000000010000000000000000000000000000000000000000000000400000000000000001000000000000006400000000000000020000000000000065000000000000000300000000000000660000000000000004000000000000006700000000000000050000000000000068000000000000000600000000000000690000000000000007000000000000006a0000000000000008000000000000006b0000000000000009000000000000006c000000000000000a000000000000006d000000000000000b000000000000006e000000000000000c000000000000006f000000000000000d0000000000000070000000000000000e0000000000000071000000000000000f0000000000000072000000000000001000000000000000730000000000000011000000000000007400000000000000120000000000000075000000000000001300000000000000760000000000000014000000000000007700000000000000150000000000000078000000000000001600000000000000790000000000000017000000000000007a0000000000000018000000000000007b0000000000000019000000000000007c000000000000001a000000000000007d000000000000001b000000000000007e000000000000001c000000000000007f000000000000001d0000000000000080000000000000001e0000000000000081000000000000001f0000000000000082000000000000002000000000000000830000000000000021000000000000008400000000000000220000000000000085000000000000002300000000000000860000000000000024000000000000008700000000000000250000000000000088000000000000002600000000000000890000000000000027000000000000008a0000000000000028000000000000008b0000000000000029000000000000008c000000000000002a000000000000008d000000000000002b000000000000008e000000000000002c000000000000008f000000000000002d0000000000000090000000000000002e0000000000000091000000000000002f0000000000000092000000000000003000000000000000930000000000000031000000000000009400000000000000320000000000000095000000000000003300000000000000960000000000000034000000000000009700000000000000350000000000000098000000000000003600000000000000990000000000000037000000000000009a0000000000000038000000000000009b0000000000000039000000000000009c000000000000003a000000000000009d000000000000003b000000000000009e000000000000003c000000000000009f000000000000003d00000000000000a0000000000000003e00000000000000a1000000000000003f00000000000000a2000000000000004000000000000000a300000000000000030000000000000001000000000000000000000000000000640000000000000001000000000000003f00000000000000a30000000000000000000000000000000000000000000000ffffffff00000000010000000000000000000000000000000000000000000000ffffffff00000000000000000000000003000000000000006400000000000000a3000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: 65 bits allocate second word
fn case_7()->bool {
    let raw=words_from_hex(in "000000000000000009000000000000000a0000000000000000000000000000000000000000000000020000000000000001000000000000001400000000000000070000000000000015000000000000003f0000000000000001000000000000006400000000000000020000000000000065000000000000000300000000000000660000000000000004000000000000006700000000000000050000000000000068000000000000000600000000000000690000000000000007000000000000006a0000000000000008000000000000006b0000000000000009000000000000006c000000000000000a000000000000006d000000000000000b000000000000006e000000000000000c000000000000006f000000000000000d0000000000000070000000000000000e0000000000000071000000000000000f0000000000000072000000000000001000000000000000730000000000000011000000000000007400000000000000120000000000000075000000000000001300000000000000760000000000000014000000000000007700000000000000150000000000000078000000000000001600000000000000790000000000000017000000000000007a0000000000000018000000000000007b0000000000000019000000000000007c000000000000001a000000000000007d000000000000001b000000000000007e000000000000001c000000000000007f000000000000001d0000000000000080000000000000001e0000000000000081000000000000001f0000000000000082000000000000002000000000000000830000000000000021000000000000008400000000000000220000000000000085000000000000002300000000000000860000000000000024000000000000008700000000000000250000000000000088000000000000002600000000000000890000000000000027000000000000008a0000000000000028000000000000008b0000000000000029000000000000008c000000000000002a000000000000008d000000000000002b000000000000008e000000000000002c000000000000008f000000000000002d0000000000000090000000000000002e0000000000000091000000000000002f0000000000000092000000000000003000000000000000930000000000000031000000000000009400000000000000320000000000000095000000000000003300000000000000960000000000000034000000000000009700000000000000350000000000000098000000000000003600000000000000990000000000000037000000000000009a0000000000000038000000000000009b0000000000000039000000000000009c000000000000003a000000000000009d000000000000003b000000000000009e000000000000003c000000000000009f000000000000003d00000000000000a0000000000000003e00000000000000a1000000000000003f00000000000000a200000000000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "3f00000000000000");
    let vq=words_from_hex(in "01000000000000000700000000000000");
    let pq=words_from_hex(in "");
    let bq=words_from_hex(in "3e000000000000003f0000000000000040000000000000004100000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000000000000000000089000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000009000000000000000a00000000000000410000000000000002000000000000000000000000000000020000000000000001000000000000001400000000000000070000000000000015000000000000003f0000000000000001000000000000006400000000000000020000000000000065000000000000000300000000000000660000000000000004000000000000006700000000000000050000000000000068000000000000000600000000000000690000000000000007000000000000006a0000000000000008000000000000006b0000000000000009000000000000006c000000000000000a000000000000006d000000000000000b000000000000006e000000000000000c000000000000006f000000000000000d0000000000000070000000000000000e0000000000000071000000000000000f0000000000000072000000000000001000000000000000730000000000000011000000000000007400000000000000120000000000000075000000000000001300000000000000760000000000000014000000000000007700000000000000150000000000000078000000000000001600000000000000790000000000000017000000000000007a0000000000000018000000000000007b0000000000000019000000000000007c000000000000001a000000000000007d000000000000001b000000000000007e000000000000001c000000000000007f000000000000001d0000000000000080000000000000001e0000000000000081000000000000001f0000000000000082000000000000002000000000000000830000000000000021000000000000008400000000000000220000000000000085000000000000002300000000000000860000000000000024000000000000008700000000000000250000000000000088000000000000002600000000000000890000000000000027000000000000008a0000000000000028000000000000008b0000000000000029000000000000008c000000000000002a000000000000008d000000000000002b000000000000008e000000000000002c000000000000008f000000000000002d0000000000000090000000000000002e0000000000000091000000000000002f0000000000000092000000000000003000000000000000930000000000000031000000000000009400000000000000320000000000000095000000000000003300000000000000960000000000000034000000000000009700000000000000350000000000000098000000000000003600000000000000990000000000000037000000000000009a0000000000000038000000000000009b0000000000000039000000000000009c000000000000003a000000000000009d000000000000003b000000000000009e000000000000003c000000000000009f000000000000003d00000000000000a0000000000000003e00000000000000a1000000000000003f00000000000000a200000000000000010000000000000001000000000000003e00000000000000a200000000000000020000000000000001000000000000003f00000000000000140000000000000001000000000000004000000000000000150000000000000000000000000000000400000000000000a200000000000000140000000000000015000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: full-width value IDs preserved and symbol narrows
fn case_8()->bool {
    let raw=words_from_hex(in "01000000000000000100000001000000030000000000000000000000000000000200000001000000000000000000000000000000000000000300000001000000040000000100000000000000000000000000000000000000020000000000000000000000000000000100000000000000ffffffffffffffff0100000001000000010000000000000001000000010000000200000001000000");
    let byname=words_from_hex(in "");
    let sq=words_from_hex(in "0100000000000000");
    let vq=words_from_hex(in "0000000000000000ffffffffffffffffffffffff00000000");
    let pq=words_from_hex(in "0000000000000000");
    let bq=words_from_hex(in "00000000000000000200000000000000");
    let actual=observe_header(in raw.as_slice(),3,0,in byname.as_slice(),in sq.as_slice(),in vq.as_slice(),in pq.as_slice(),in bq.as_slice());
    let expected=words_from_hex(in "0300000000000000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000300000000000000040000000000000003000000000000000100000000000000010000000000000001000000000000000300000000000000040000000000000000000000000000000200000000000000020000000000000000000000000000000100000000000000ffffffffffffffff01000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000000000000000000000200000000000000030000000000000001000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000000000000000000000000000000000000ffffffff00000000010000000000000001000000000000000300000000000000040000000000000000000000000000000200000000000000020000000000000002000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 9: wild pattern head only
fn case_9()->bool {
    let raw=words_from_hex(in "00000000000000000b000000000000001600000000000000");
    let loc=words_from_hex(in "0300000000000000");
    let initial=words_from_hex(in "1000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "030000000000000001000000000000001000000000000000");
    same_words(in actual,in expected)
}

// case 10: bind local symbol
fn case_10()->bool {
    let raw=words_from_hex(in "01000000000000000b0000000000000016000000000000000700000000000000");
    let loc=words_from_hex(in "07000000000000000800000000000000");
    let initial=words_from_hex(in "0000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "040000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 11: bind missing symbol ignored
fn case_11()->bool {
    let raw=words_from_hex(in "01000000000000000b0000000000000016000000000000006300000000000000");
    let loc=words_from_hex(in "07000000000000000800000000000000");
    let initial=words_from_hex(in "1000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "040000000000000001000000000000001000000000000000");
    same_words(in actual,in expected)
}

// case 12: literal body words
fn case_12()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000002000000000000000b00000000000000160000000000000000000000000000002a000000000000000000000000000000");
    let loc=words_from_hex(in "0300000000000000");
    let initial=words_from_hex(in "0200000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),2);
    let expected=words_from_hex(in "080000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 13: range body two literal patterns
fn case_13()->bool {
    let raw=words_from_hex(in "05000000000000000b000000000000001600000000000000010000000000000002000000000000000b00000000000000160000000000000000000000000000002a00000000000000000000000000000002000000000000000b00000000000000160000000000000000000000000000002a000000000000000000000000000000");
    let loc=words_from_hex(in "0300000000000000");
    let initial=words_from_hex(in "0200000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "100000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 14: empty tuple pattern
fn case_14()->bool {
    let raw=words_from_hex(in "03000000000000000b0000000000000016000000000000000000000000000000");
    let loc=words_from_hex(in "0100000000000000");
    let initial=words_from_hex(in "0000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "040000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: tuple with bind and wild
fn case_15()->bool {
    let raw=words_from_hex(in "03000000000000000b000000000000001600000000000000030000000000000001000000000000000b000000000000001600000000000000070000000000000000000000000000000b00000000000000160000000000000001000000000000000b0000000000000016000000000000000800000000000000");
    let loc=words_from_hex(in "070000000000000008000000000000000900000000000000");
    let initial=words_from_hex(in "0000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "0f0000000000000001000000000000000300000000000000");
    same_words(in actual,in expected)
}

// case 16: nested tuple binding order
fn case_16()->bool {
    let raw=words_from_hex(in "03000000000000000b000000000000001600000000000000030000000000000003000000000000000b000000000000001600000000000000020000000000000001000000000000000b000000000000001600000000000000080000000000000002000000000000000b00000000000000160000000000000000000000000000002a00000000000000000000000000000001000000000000000b000000000000001600000000000000070000000000000003000000000000000b0000000000000016000000000000000000000000000000");
    let loc=words_from_hex(in "070000000000000008000000000000000900000000000000");
    let initial=words_from_hex(in "0400000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "1a0000000000000001000000000000000700000000000000");
    same_words(in actual,in expected)
}

// case 17: constructor named field skip
fn case_17()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000004000000000000000b000000000000001600000000000000630000000000000003000000000000000300000000000000c80000000000000001000000000000000b0000000000000016000000000000000700000000000000c90000000000000001000000000000000b0000000000000016000000000000000900000000000000ca0000000000000000000000000000000b000000000000001600000000000000");
    let loc=words_from_hex(in "070000000000000008000000000000000900000000000000");
    let initial=words_from_hex(in "0200000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),2);
    let expected=words_from_hex(in "160000000000000001000000000000000700000000000000");
    same_words(in actual,in expected)
}

// case 18: nested constructor in tuple
fn case_18()->bool {
    let raw=words_from_hex(in "03000000000000000b000000000000001600000000000000030000000000000004000000000000000b000000000000001600000000000000630000000000000003000000000000000200000000000000c80000000000000001000000000000000b0000000000000016000000000000000800000000000000c90000000000000003000000000000000b000000000000001600000000000000020000000000000001000000000000000b000000000000001600000000000000090000000000000000000000000000000b00000000000000160000000000000005000000000000000b000000000000001600000000000000010000000000000002000000000000000b00000000000000160000000000000000000000000000002a00000000000000000000000000000002000000000000000b00000000000000160000000000000000000000000000002a00000000000000000000000000000001000000000000000b0000000000000016000000000000000700000000000000");
    let loc=words_from_hex(in "070000000000000008000000000000000900000000000000");
    let initial=words_from_hex(in "0000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "2f0000000000000001000000000000000700000000000000");
    same_words(in actual,in expected)
}

// case 19: duplicate binding names set once
fn case_19()->bool {
    let raw=words_from_hex(in "04000000000000000b000000000000001600000000000000630000000000000003000000000000000200000000000000c80000000000000001000000000000000b0000000000000016000000000000000700000000000000c90000000000000001000000000000000b0000000000000016000000000000000700000000000000");
    let loc=words_from_hex(in "07000000000000000800000000000000");
    let initial=words_from_hex(in "1000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "100000000000000001000000000000001100000000000000");
    same_words(in actual,in expected)
}

// case 20: unknown raw pattern kind head only
fn case_20()->bool {
    let raw=words_from_hex(in "63000000000000000b000000000000001600000000000000");
    let loc=words_from_hex(in "0700000000000000");
    let initial=words_from_hex(in "0100000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "030000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 21: second word bits and boundary
fn case_21()->bool {
    let raw=words_from_hex(in "03000000000000000b000000000000001600000000000000030000000000000001000000000000000b000000000000001600000000000000400000000000000001000000000000000b000000000000001600000000000000410000000000000001000000000000000b0000000000000016000000000000004600000000000000");
    let loc=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000020000000000000002100000000000000220000000000000023000000000000002400000000000000250000000000000026000000000000002700000000000000280000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f0000000000000030000000000000003100000000000000320000000000000033000000000000003400000000000000350000000000000036000000000000003700000000000000380000000000000039000000000000003a000000000000003b000000000000003c000000000000003d000000000000003e000000000000003f000000000000004000000000000000410000000000000042000000000000004300000000000000440000000000000045000000000000004600000000000000");
    let initial=words_from_hex(in "00000000000000000000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "1000000000000000020000000000000000000000000000802100000000000000");
    same_words(in actual,in expected)
}

// case 22: truncated destination bitset ignores out-of-range slot
fn case_22()->bool {
    let raw=words_from_hex(in "01000000000000000b0000000000000016000000000000004100000000000000");
    let loc=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000020000000000000002100000000000000220000000000000023000000000000002400000000000000250000000000000026000000000000002700000000000000280000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f0000000000000030000000000000003100000000000000320000000000000033000000000000003400000000000000350000000000000036000000000000003700000000000000380000000000000039000000000000003a000000000000003b000000000000003c000000000000003d000000000000003e000000000000003f0000000000000040000000000000004100000000000000");
    let initial=words_from_hex(in "0000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "040000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: raw absent bind payload defaults zero
fn case_23()->bool {
    let raw=words_from_hex(in "010000000000000000000000000000000000000000000000");
    let loc=words_from_hex(in "00000000000000000900000000000000");
    let initial=words_from_hex(in "0000000000000000");
    let actual=observe_pattern(in raw.as_slice(),in loc.as_slice(),in initial.as_slice(),0);
    let expected=words_from_hex(in "040000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 24: empty function block count
fn case_24()->bool {
    let raw=words_from_hex(in "");
    let blocks=words_from_hex(in "");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,0);
    let expected=words_from_hex(in "00000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 25: single return
fn case_25()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "0100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000003000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 26: single self cycle
fn case_26()->bool {
    let raw=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "0100000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000020000000000000003000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 27: jump chain and unreachable tail
fn case_27()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000060000000000000004000000000000000000000000000000000000000000000001000000000000000a0000000000000002000000000000000c000000000000000400000000000000000000000000000000000000000000000000000000000000100000000000000001000000000000001100000000000000040000000000000000000000000000000000000000000000010000000000000015000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,4);
    let expected=words_from_hex(in "040000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000040000000000000002000000000000000300000000000000060000000000000004000000000000000000000000000000000000000000000001000000000000000a00000000000000020000000000000009000000000000000c000000000000000400000000000000000000000000000000000000000000000000000000000000100000000000000001000000000000000f00000000000000110000000000000004000000000000000000000000000000000000000000000001000000000000001500000000000000020000000000000014000000000000000400000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 28: branch diamond shared successor
fn case_28()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a0000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000001000000000000000b0000000000000002000000000000000d000000000000000400000000000000000000000000000000000000000000000100000000000000110000000000000002000000000000001300000000000000040000000000000000000000000000000000000000000000000000000000000017000000000000000100000000000000180000000000000004000000000000000000000000000000000000000000000004000000000000001c000000000000000000000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,5);
    let expected=words_from_hex(in "050000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000040000000000000003000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000001000000000000000b0000000000000002000000000000000a000000000000000d00000000000000040000000000000000000000000000000000000000000000010000000000000011000000000000000200000000000000100000000000000013000000000000000400000000000000000000000000000000000000000000000000000000000000170000000000000001000000000000001600000000000000180000000000000004000000000000000000000000000000000000000000000004000000000000001c0000000000000000000000000000001b000000000000000500000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 29: branch duplicate edge
fn case_29()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000040000000000000003000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b0000000000000001000000000000000a000000000000000200000000000000ffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 30: back edge cycle
fn case_30()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000060000000000000004000000000000000000000000000000000000000000000002000000000000000a0000000000000003000000000000000d000000000000000400000000000000000000000000000000000000000000000100000000000000110000000000000002000000000000001300000000000000040000000000000000000000000000000000000000000000000000000000000017000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,4);
    let expected=words_from_hex(in "040000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000040000000000000002000000000000000300000000000000060000000000000004000000000000000000000000000000000000000000000002000000000000000a00000000000000030000000000000009000000000000000d000000000000000400000000000000000000000000000000000000000000000100000000000000110000000000000002000000000000001000000000000000130000000000000004000000000000000000000000000000000000000000000000000000000000001700000000000000010000000000000016000000000000000400000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 31: out of range raw targets
fn case_31()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a000000000000000900000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000040000000000000003000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b0000000000000001000000000000000a000000000000000200000000000000ffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 32: match nested pattern targets
fn case_32()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000500000000000000020000000000000003000000000000000000000000000000000000000000000002000000000000000100000000000000000000000000000000000000000000000300000000000000040000000000000000000000000000000000000000000000080000000000000001000000000000000100000000000000640000000000000001000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000030000000000000004000000000000001a000000000000001e00000000000000040000000000000000000000000000000200000000000000000000000000000027000000000000000100000000000000280000000000000004000000000000000200000000000000000000000000000000000000000000002c0000000000000001000000000000002d00000000000000040000000000000002000000000000000000000000000000000000000000000031000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000002200000000000000050000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000027000000000000000000000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,4);
    let expected=words_from_hex(in "04000000000000000000000000000000040000000000000000000000000000000000000000000000030000000000000004000000000000001a0000000000000003000000000000001e000000000000000400000000000000000000000000000002000000000000000000000000000000270000000000000001000000000000002100000000000000280000000000000004000000000000000200000000000000000000000000000000000000000000002c0000000000000001000000000000002b000000000000002d0000000000000004000000000000000200000000000000000000000000000000000000000000003100000000000000010000000000000030000000000000000400000000000000ffffffffffffffff2300000000000000ffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 33: unreachable match still records arm bind
fn case_33()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000003000000000000000000000000000000");
    let blocks=words_from_hex(in "000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000005000000000000000400000000000000000000000000000000000000000000000300000000000000090000000000000006000000000000000f00000000000000040000000000000000000000000000000100000000000000000000000000000018000000000000000100000000000000");
    let insts=words_from_hex(in "00000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000013000000000000000500000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,3);
    let expected=words_from_hex(in "030000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000300000000000000050000000000000004000000000000000000000000000000000000000000000003000000000000000900000000000000060000000000000008000000000000000f0000000000000004000000000000000000000000000000010000000000000000000000000000001800000000000000010000000000000012000000000000000300000000000000ffffffffffffffffffffffffffffffff1400000000000000");
    same_words(in actual,in expected)
}

// case 34: duplicate match arm targets
fn case_34()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000000000000000000000000000000000000050000000000000002000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000080000000000000001000000000000000100000000000000640000000000000001000000000000000000000000000000000000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000100000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000030000000000000004000000000000001200000000000000160000000000000004000000000000000000000000000000010000000000000000000000000000001f0000000000000001000000000000002000000000000000040000000000000001000000000000000000000000000000000000000000000024000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000001a000000000000000500000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,3);
    let expected=words_from_hex(in "030000000000000000000000000000000400000000000000000000000000000000000000000000000300000000000000040000000000000012000000000000000300000000000000160000000000000004000000000000000000000000000000010000000000000000000000000000001f0000000000000001000000000000001900000000000000200000000000000004000000000000000100000000000000000000000000000000000000000000002400000000000000010000000000000023000000000000000300000000000000ffffffffffffffff1b00000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 35: arm target first nonbind remains absent
fn case_35()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000003000000000000000000000000000000");
    let blocks=words_from_hex(in "00000000000000000400000000000000000000000000000000000000000000000300000000000000040000000000000006000000000000000a00000000000000040000000000000000000000000000000200000000000000000000000000000013000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000e0000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000e000000000000000500000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "0200000000000000000000000000000004000000000000000000000000000000000000000000000003000000000000000400000000000000060000000000000003000000000000000a000000000000000400000000000000000000000000000002000000000000000000000000000000130000000000000001000000000000000d000000000000000200000000000000ffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 36: local exit converts unreachable to return
fn case_36()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a000000000000000700000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000200000000000000040000000000000006000000000000000000000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000004000000000000000200000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "0100000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000400000000000000010000000000000003000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 37: foreign exit remains unreachable
fn case_37()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a000000000000000800000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000200000000000000040000000000000006000000000000000000000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000004000000000000000200000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "0100000000000000000000000000000004000000000000000000000000000000020000000000000004000000000000000600000000000000000000000000000003000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 38: nonterminal exit remains unreachable when last instruction differs
fn case_38()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a000000000000000700000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000200000000000000040000000000000006000000000000000000000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000400000000000000020000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000006000000000000000000000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "0100000000000000000000000000000004000000000000000000000000000000020000000000000004000000000000000600000000000000000000000000000003000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 39: ordinary return not rewritten
fn case_39()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000002a0000000000000007000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000100000000000000000000000000000006000000000000000100000000000000");
    let insts=words_from_hex(in "00000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000004000000000000000200000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "0100000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000600000000000000010000000000000003000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 40: local exit arm with bind retained
fn case_40()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000500000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000001000000000000000000000000000000000000000000000003000000000000002a00000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let blocks=words_from_hex(in "00000000000000000400000000000000000000000000000000000000000000000300000000000000040000000000000006000000000000000a000000000000000400000000000000000000000000000002000000000000000400000000000000150000000000000000000000000000001500000000000000040000000000000002000000000000000000000000000000000000000000000019000000000000000100000000000000");
    let insts=words_from_hex(in "0000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000e00000000000000050000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000013000000000000000200000000000000");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,3);
    let expected=words_from_hex(in "0300000000000000000000000000000004000000000000000000000000000000000000000000000003000000000000000400000000000000060000000000000003000000000000000a000000000000000400000000000000000000000000000001000000000000000000000000000000130000000000000001000000000000000d00000000000000150000000000000004000000000000000200000000000000000000000000000000000000000000001900000000000000010000000000000018000000000000000300000000000000ffffffffffffffff0f00000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 41: block base offset and relative targets
fn case_41()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000a000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    let blocks=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000004000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b0000000000000001000000000000000c00000000000000040000000000000000000000000000000000000000000000010000000000000010000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,2,3);
    let expected=words_from_hex(in "030000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000040000000000000003000000000000000300000000000000070000000000000004000000000000000000000000000000000000000000000000000000000000000b0000000000000001000000000000000a000000000000000c000000000000000400000000000000000000000000000000000000000000000100000000000000100000000000000002000000000000000f000000000000000300000000000000ffffffffffffffffffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 42: header incoming pairs and parameters
fn case_42()->bool {
    let raw=words_from_hex(in "0000000000000000020000000000000000000000000000000100000000000000090000000000000002000000000000000a000000000000000200000000000000050000000000000006000000000000000000000000000000");
    let blocks=words_from_hex(in "00000000000000000a000000000000000000000000000000000000000000000000000000000000000a000000000000000100000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,1);
    let expected=words_from_hex(in "010000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000a00000000000000010000000000000007000000000000000100000000000000ffffffffffffffff");
    same_words(in actual,in expected)
}

// case 43: raw missing block row defaults unreachable
fn case_43()->bool {
    let raw=words_from_hex(in "000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    let blocks=words_from_hex(in "0000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000200000000000000");
    let insts=words_from_hex(in "");
    let actual=observe_graph(in raw.as_slice(),in blocks.as_slice(),in insts.as_slice(),7,0,2);
    let expected=words_from_hex(in "020000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000040000000000000002000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000003000000000000000200000000000000ffffffffffffffffffffffffffffffff");
    same_words(in actual,in expected)
}

// case 44: empty arguments and value list
fn case_44()->bool {
    let raw=words_from_hex(in "00000000000000000000000000000000");
    let loc=words_from_hex(in "0300000000000000");
    let vids=words_from_hex(in "0100000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,1);
    let expected=words_from_hex(in "0100000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 45: copy argument uses value only
fn case_45()->bool {
    let raw=words_from_hex(in "010000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000004000000000000000100000000000000000000000000000001000000000000000400000000000000");
    same_words(in actual,in expected)
}

// case 46: inout place-root marks use and def
fn case_46()->bool {
    let raw=words_from_hex(in "010000000000000001000000000000000200000000000000040000000000000000000000000000000000000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000009000000000000000100000000000000010000000000000001000000000000000900000000000000");
    same_words(in actual,in expected)
}

// case 47: inout missing root is not a place
fn case_47()->bool {
    let raw=words_from_hex(in "010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000004000000000000000100000000000000000000000000000001000000000000000400000000000000");
    same_words(in actual,in expected)
}

// case 48: sink and out raw pass do not mark roots
fn case_48()->bool {
    let raw=words_from_hex(in "0200000000000000020000000000000001000000000000000400000000000000000000000000000003000000000000000200000000000000050000000000000000000000000000000000000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,9);
    let expected=words_from_hex(in "090000000000000001000000000000000c000000000000000100000000000000000000000000000001000000000000000c00000000000000");
    same_words(in actual,in expected)
}

// case 49: argument root symbol+one and missing value independent
fn case_49()->bool {
    let raw=words_from_hex(in "010000000000000001000000000000006300000000000000050000000000000007000000000000000000000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 50: unknown root ignored but argument value preserved
fn case_50()->bool {
    let raw=words_from_hex(in "010000000000000001000000000000000200000000000000630000000000000007000000000000000000000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000008000000000000000100000000000000000000000000000001000000000000000800000000000000");
    same_words(in actual,in expected)
}

// case 51: argument rows + value list union over existing state
fn case_51()->bool {
    let raw=words_from_hex(in "63000000000000006300000000000000630000000000000003000000000000000100000000000000020000000000000005000000000000000a00000000000000010000000000000007000000000000000400000000000000000000000000000000000000000000000100000000000000060000000000000000000000000000000300000000000000020000000000000007000000000000000900000000000000");
    let loc=words_from_hex(in "030000000000000004000000000000000500000000000000");
    let vids=words_from_hex(in "010000000000000002000000000000000700000000000000");
    let init_u=words_from_hex(in "0100000000000000");
    let init_d=words_from_hex(in "0400000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),3,16);
    let expected=words_from_hex(in "100000000000000001000000000000003b000000000000000100000000000000070000000000000001000000000000003b00000000000000");
    same_words(in actual,in expected)
}

// case 52: duplicate roots idempotent and zero count
fn case_52()->bool {
    let raw=words_from_hex(in "020000000000000001000000000000000100000000000000040000000000000000000000000000000100000000000000020000000000000004000000000000000900000000000000020000000000000001000000000000000100000000000000");
    let loc=words_from_hex(in "03000000000000000400000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,9);
    let expected=words_from_hex(in "090000000000000001000000000000000d000000000000000100000000000000010000000000000001000000000000000d00000000000000");
    same_words(in actual,in expected)
}

// case 53: root narrow from raw wide word
fn case_53()->bool {
    let raw=words_from_hex(in "010000000000000001000000000000000100000000000000020000000100000000000000000000000000000000000000");
    let loc=words_from_hex(in "0100000000000000");
    let vids=words_from_hex(in "0100000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000003000000000000000100000000000000010000000000000001000000000000000300000000000000");
    same_words(in actual,in expected)
}

// case 54: cross word argument and slot boundary
fn case_54()->bool {
    let raw=words_from_hex(in "0100000000000000010000000000000002000000000000004100000000000000000000000000000001000000000000000100000000000000");
    let loc=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000020000000000000002100000000000000220000000000000023000000000000002400000000000000250000000000000026000000000000002700000000000000280000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f0000000000000030000000000000003100000000000000320000000000000033000000000000003400000000000000350000000000000036000000000000003700000000000000380000000000000039000000000000003a000000000000003b000000000000003c000000000000003d000000000000003e000000000000003f000000000000004000000000000000");
    let vids=words_from_hex(in "01000000000000000200000000000000");
    let init_u=words_from_hex(in "00000000000000000000000000000000");
    let init_d=words_from_hex(in "00000000000000000000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000020000000000000000000000000000800200000000000000020000000000000000000000000000800000000000000000020000000000000000000000000000800300000000000000");
    same_words(in actual,in expected)
}

// case 55: truncated uses bitset ignore second word
fn case_55()->bool {
    let raw=words_from_hex(in "010000000000000001000000000000000100000000000000410000000000000000000000000000000000000000000000");
    let loc=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000010000000000000001100000000000000120000000000000013000000000000001400000000000000150000000000000016000000000000001700000000000000180000000000000019000000000000001a000000000000001b000000000000001c000000000000001d000000000000001e000000000000001f0000000000000020000000000000002100000000000000220000000000000023000000000000002400000000000000250000000000000026000000000000002700000000000000280000000000000029000000000000002a000000000000002b000000000000002c000000000000002d000000000000002e000000000000002f0000000000000030000000000000003100000000000000320000000000000033000000000000003400000000000000350000000000000036000000000000003700000000000000380000000000000039000000000000003a000000000000003b000000000000003c000000000000003d000000000000003e000000000000003f000000000000004000000000000000");
    let vids=words_from_hex(in "0100000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,5);
    let expected=words_from_hex(in "0500000000000000010000000000000000000000000000800100000000000000000000000000008001000000000000000000000000000080");
    same_words(in actual,in expected)
}

// case 56: empty set accepts no writes
fn case_56()->bool {
    let initial=words_from_hex(in "");
    let actions=words_from_hex(in "0000000000000000010000000000000001000000000000000100000000000000");
    let flat=words_from_hex(in "");
    let queries=words_from_hex(in "00000000000000000000000000000000");
    let actual=observe_sets(0,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,0,in queries.as_slice());
    let expected=words_from_hex(in "010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 57: one bit added, removed exactly once
fn case_57()->bool {
    let initial=words_from_hex(in "0000000000000000");
    let actions=words_from_hex(in "000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000");
    let flat=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_sets(1,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,1,in queries.as_slice());
    let expected=words_from_hex(in "02000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 58: bit63 and bit64 different words
fn case_58()->bool {
    let initial=words_from_hex(in "00000000000000000000000000000000");
    let actions=words_from_hex(in "00000000000000003f000000000000000000000000000000400000000000000001000000000000003f00000000000000");
    let flat=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_sets(2,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,2,in queries.as_slice());
    let expected=words_from_hex(in "010000000000000001000000000000000200000000000000000000000000000001000000000000000200000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 59: None membership leaves state
fn case_59()->bool {
    let initial=words_from_hex(in "0500000000000000");
    let actions=words_from_hex(in "0000000000000000ffffffffffffffff0100000000000000ffffffffffffffff");
    let flat=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_sets(1,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,1,in queries.as_slice());
    let expected=words_from_hex(in "0100000000000000000000000000000001000000000000000500000000000000010000000000000005000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 60: out of range add/removal leave state
fn case_60()->bool {
    let initial=words_from_hex(in "0500000000000000");
    let actions=words_from_hex(in "0000000000000000400000000000000001000000000000004000000000000000");
    let flat=words_from_hex(in "");
    let queries=words_from_hex(in "");
    let actual=observe_sets(1,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,1,in queries.as_slice());
    let expected=words_from_hex(in "0100000000000000000000000000000001000000000000000500000000000000010000000000000005000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 61: block union exact words and preserves existing bits
fn case_61()->bool {
    let initial=words_from_hex(in "01000000000000000200000000000000");
    let actions=words_from_hex(in "");
    let flat=words_from_hex(in "1000000000000000200000000000000004000000000000000800000000000000");
    let queries=words_from_hex(in "0000000000000000040000000000000000000000000000000500000000000000010000000000000002000000000000000100000000000000430000000000000001000000000000004400000000000000");
    let actual=observe_sets(2,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),1,2,in queries.as_slice());
    let expected=words_from_hex(in "0000000000000000020000000000000001000000000000000200000000000000020000000000000005000000000000000a00000000000000050000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 62: raw out of block member reaches following word
fn case_62()->bool {
    let initial=words_from_hex(in "0000000000000000");
    let actions=words_from_hex(in "");
    let flat=words_from_hex(in "00000000000000000100000000000000");
    let queries=words_from_hex(in "000000000000000040000000000000000100000000000000000000000000000000000000000000000000000000000000");
    let actual=observe_sets(1,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,1,in queries.as_slice());
    let expected=words_from_hex(in "000000000000000001000000000000000000000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 63: raw missing block union defaults zero
fn case_63()->bool {
    let initial=words_from_hex(in "01000000000000000200000000000000");
    let actions=words_from_hex(in "");
    let flat=words_from_hex(in "0400000000000000");
    let queries=words_from_hex(in "03000000000000000000000000000000");
    let actual=observe_sets(2,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),3,2,in queries.as_slice());
    let expected=words_from_hex(in "000000000000000002000000000000000100000000000000020000000000000002000000000000000100000000000000020000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 64: sentinel block membership never claimed
fn case_64()->bool {
    let initial=words_from_hex(in "0000000000000000");
    let actions=words_from_hex(in "");
    let flat=words_from_hex(in "ffffffffffffffff");
    let queries=words_from_hex(in "0000000000000000ffffffffffffffff00000000000000003f00000000000000");
    let actual=observe_sets(1,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,1,in queries.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000000000000000000000100000000000000ffffffffffffffff020000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 65: truncated union destination ignores extra words
fn case_65()->bool {
    let initial=words_from_hex(in "0100000000000000");
    let actions=words_from_hex(in "");
    let flat=words_from_hex(in "02000000000000000400000000000000");
    let queries=words_from_hex(in "00000000000000004100000000000000");
    let actual=observe_sets(1,in initial.as_slice(),in actions.as_slice(),in flat.as_slice(),0,2,in queries.as_slice());
    let expected=words_from_hex(in "0000000000000000010000000000000001000000000000000100000000000000030000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}
// case 66: set constructor clears every initially unfilled word
fn case_66()->bool {
    let empty=words_from_hex(in "");
    let actual=observe_sets(2,in empty.as_slice(),in empty.as_slice(),in empty.as_slice(),0,0,in empty.as_slice());
    let expected=words_from_hex(in "00000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 67: standalone value list uses its first value not count
fn case_67()->bool {
    let raw=words_from_hex(in "000000000000000001000000000000000700000000000000");
    let loc=words_from_hex(in "");
    let vids=words_from_hex(in "01000000000000000700000000000000");
    let init_u=words_from_hex(in "0000000000000000");
    let init_d=words_from_hex(in "0000000000000000");
    let actual=observe_args(in raw.as_slice(),in loc.as_slice(),in vids.as_slice(),in init_u.as_slice(),in init_d.as_slice(),0,1);
    let expected=words_from_hex(in "0100000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000200000000000000");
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
    42
}

```
