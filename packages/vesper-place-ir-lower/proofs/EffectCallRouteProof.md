# Source-linked effect-call argument lookup and native name routing (Chapter 1 items 9 and 13)

## Source projection and premises

The fixture retains the unchanged `call_vars` and `call_words` from
`packages/vesper-stage2/src/handler_rows.ves`, `CallRow` and `Pair`
from `packages/vesper-wasm-backend/src/ir.ves`, `Vars` operations
from `packages/vesper-check-data/src/types.ves`, and required numeric
and sequence access utilities from that package's `util.ves`.
The unchanged `call_row_starts`, `find_call_row`, `row_var`,
`enclosing_handler`, `handles_instance`, and `routes_by_name` come
from `packages/vesper-place-ir-lower/src/effect_args.ves`; the
unchanged full AST type and used record/constructor/accessor
definitions come from that package's `ast.ves`. The fixture's
`bytes_from_hex` utility comes from `packages/vesper-disasm/src/text.ves`.
The fixture supplies raw table words, resolved type IDs, effect IDs,
handler body spans and explicit query spans to these functions.

For the producer and reader to agree, require sorted rows by
lexicographic (start,end) span; representable, nonwrapping row
and pair offsets/counts; complete, valid pair arrays; and unique
variable keys within each selected row. Both binary searches select
the first matching span. `Vars.set` replaces the value for a key
when encountered again, whereas `row_var` returns the first matching
key. Missing pairs are skipped by `call_vars` but serialized as
sentinel key/value by `call_words`. Those are deliberate malformed
table controls, not a claim that arbitrary tables agree or that
malformed input becomes valid. The raw reader's `some NONE32` is
distinguished from absent; the test-only observation declines route
evaluation for missing or sentinel type IDs.

The routing seam receives already resolved closed type IDs (their
resolution and closedness are premises). An enclosing handler of
the same effect requires a present body containing both call-span
ends. The narrowest body wins, equal-width ties retaining the first
encountered row. Instance matching requires exact argument count and
ordered identity. With an enclosing handler the by-name decision
checks that handler; otherwise it requires every same-effect
handler to match (vacuously true if none), including same-effect
rows without a present body. Handler table indices and argument
ranges must be valid and representable; the interpretation of
width as a natural difference requires ordered nonwrapping spans.
The fixture uses actual AST constructors and lookup methods, not
an oracle for enclosing selection or type-ID equality.

The actual source `record_arguments` additionally resolves names,
chooses default types and checks closed types. Those steps, full
parser/Type/Names agreement, all continuation dispatch and general
native backend correctness are outside this proof. There is no
complete source-to-effect translation theorem here.

## Expected observations and kernel equations

`EffectCallRouteProof.lean` proves 13 equations on actual fuelled
definitions: row scan exhaustion and first hit, row-start append
and stride and completed scan, exact span check at the lower-bound
candidate, enclosing scan completion, instance arity refusal and
completed matching scan, nearest-instance delegation, fallback
completion and mismatched-instance refusal, actual Vars replacement
state and the producer continuation's use of that updated map. The nearest and
fallback statements explicitly supply the actual preceding emitted
decision where needed. These are finite local equations, not an
unbounded induction over malformed input or a universal AST
routing theorem.

`EffectCallRouteDirectProof.lean` specifies the complete output
arrays for 29 independently computed finite fixtures. In call
fixtures the output contains the serialized words and row starts
and then, per query, the row offset or NONE64, the actual variable
map length and key/value records, typed variable lookup, raw row
variable presence and value, nearest handler pool index or NONE64,
instance match and route decision (`2` means not evaluated).
Route-only fixtures record nearest handler, match or 2, and the
route verdict. The observations include the actual mutated Vars
state, not an alias-mutation assumption.

| Case | Expected distinction |
| --- | --- |
| 0 | empty call table and miss |
| 1 | one row exact single key and absent key |
| 2 | same start distinct ends |
| 3 | duplicate spans choose first row |
| 4 | noncontiguous pair slices and row offsets |
| 5 | duplicate variable first word vs last binding |
| 6 | missing pair serialized sentinel but lookup skips |
| 7 | all pairs out of range |
| 8 | zero variables and explicit zero key/value |
| 9 | sentinel value remains present in serialized row |
| 10 | extreme span comparison avoids signed order |
| 11 | many sorted rows and exact endpoints |
| 12 | actual row selects outer type but nested name route mismatches |
| 13 | actual row selects inner type and native name route agrees |
| 14 | outer span outside inner routes same closed type |
| 15 | outside all mixed instance handlers refuses name route |
| 16 | other effect ignores unrelated enclosing handlers |
| 17 | duplicate keys give distinct actual routing choices |
| 18 | absent generic has no route decision |
| 19 | no handler gives vacuous outside route |
| 20 | nested and inclusive span boundaries |
| 21 | equal width first wins |
| 22 | outside every same-effect handler agrees |
| 23 | wrong effect ignored |
| 24 | missing body skipped for enclosure but checked in fallback |
| 25 | zero width exact span and strict first tie |
| 26 | arity zero one two and argument order |
| 27 | adjacent equal-width spans shared endpoint |
| 28 | span at maximum endpoint |

## Replay

Save the exact fixture below as `Main.ves`. The repository's pinned
Vesper compiler should accept it; evaluator, JIT and Linux native
execution should return 42. Use `vesper emit Main.ves --emit lean -o
EffectCallRouteExtract.lean` (one command), compile the emitted module
with `lean -o EffectCallRouteExtract.olean EffectCallRouteExtract.lean`,
then check both proof files with the emitted module on LEAN_PATH.
The finite fuel is named in the direct proof and is not a
termination claim for arbitrary inputs. The audit should list no
axioms beyond propext, Classical.choice, Quot.sound.

The following controls modify one actual production expression
at a time; the named case must fail when replacing only that
expression. In each mutant, retain the production closure and the
target case with a main that returns 42 on success, 100 on failure.
The changed complete observation should differ from the original
expected array; the original corresponding theorem should be
rejected by the kernel.

| Mutant | Case |
| --- | --- |
| `vars_no_replace` | 5 |
| `vars_wrong_value` | 1 |
| `vars_wrong_get` | 1 |
| `vars_first_span_wrong_end` | 2 |
| `vars_wrong_pair_offset` | 4 |
| `vars_missing_pair_default` | 6 |
| `words_wrong_row_count` | 1 |
| `words_wrong_span_end` | 1 |
| `words_wrong_var_count` | 1 |
| `words_wrong_pair_ty` | 1 |
| `words_missing_sentinel` | 6 |
| `starts_wrong_initial` | 1 |
| `starts_wrong_stride` | 4 |
| `find_wrong_end_comparator` | 2 |
| `find_wrong_end_match` | 2 |
| `row_wrong_count` | 1 |
| `row_wrong_value` | 1 |
| `row_reverse_first` | 5 |
| `enclosing_wrong_effect` | 23 |
| `enclosing_exclusive` | 20 |
| `enclosing_tie_last` | 21 |
| `enclosing_outer_first` | 13 |
| `instance_count_ignored` | 26 |
| `instance_wrong_argument` | 26 |
| `route_ignore_instance` | 12 |
| `route_fallback_any` | 15 |
| `route_fallback_wrong_effect` | 23 |
| `route_vacuous_false` | 19 |

The public source checks also distinguish evaluator/JIT/native
support. The exact repository fixtures
`tests/fission_packages/effect_args_dispatch/src/main.ves` and
`tests/fission_packages/abort_effect_args/src/main.ves` respectively
expect outer-instance dispatch (42) and E0402 for a live linear
lease that an outer abort would discard. The first is an
evaluator/JIT source-language control; it does not assert pinned
native lowering supports cross-instance dispatch. The nested
same-type inline fixture should return 42. A helper-based generic
effect call is a separate source-language control, not a claim
that the native lowering hook accepts it.

## Exact fixture

```vesper
const NONE32: u32 = 4294967295;
const NONE64: u64 = 18446744073709551615;
const CALL_ROW_HEAD: u64 = 3;
const CALL_ROW_END: u64 = 1;
const CALL_ROW_VAR_COUNT: u64 = 2;
const CALL_VAR_WORDS: u64 = 2;
pub fn n32(value: u64) -> u32 {
    wrapping_u32(value)
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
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

pub copy struct CallRow {
    s0: u64,
    s1: u64,
    v0: u64,
    vn: u64,
}

pub copy struct Pair {
    name: u32,
    ty: u32,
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
pub fn is_empty(in self) -> bool {
        self.keys.is_empty()
    }
}

pub fn call_vars(in rows: Slice[CallRow], in pairs: Slice[Pair], s0: u64, s1: u64) -> Vars {
    let mut vars = vars_new();
    let mut lo: u64 = 0;
    let mut hi = rows.len();
    loop {
        if lo >= hi {
            break;
        }
        let mid = lo +% ((hi -% lo) / 2);
        let r = match rows.try_get(mid) {
            Option::Some(r) => r,
            Option::None => break,
        };
        if r.s0 < s0 || (r.s0 == s0 && r.s1 < s1) {
            lo = mid +% 1;
        } else {
            hi = mid;
        }
    }
    match rows.try_get(lo) {
        Option::Some(r) => {
            if r.s0 == s0 && r.s1 == s1 {
                for k in 0..r.vn {
                    match pairs.try_get(r.v0 +% k) {
                        Option::Some(p) => vars.set(p.name, p.ty),
                        Option::None => {},
                    }
                }
            }
        },
        Option::None => {},
    }
    vars
}

pub fn call_words(in rows: ChunkSeq[CallRow], in pairs: ChunkSeq[Pair]) -> ChunkSeq[u64] {
    let mut words = ChunkSeq::new[u64]();
    words.push(rows.len());
    for i in 0..rows.len() {
        let r = match rows.try_get(i) {
            Option::Some(r) => r,
            Option::None => continue,
        };
        words.push(r.s0);
        words.push(r.s1);
        words.push(r.vn);
        for k in 0..r.vn {
            match pairs.try_get(r.v0 +% k) {
                Option::Some(p) => {
                    words.push(w(p.name));
                    words.push(w(p.ty));
                },
                Option::None => {
                    words.push(w(NONE32));
                    words.push(w(NONE32));
                },
            }
        }
    }
    words
}

fn word(in words: Slice[u64], i: u64) -> u64 {
    words.try_get(i).unwrap_or(0)
}

fn call_row_starts(in calls: Slice[u64]) -> ChunkSeq[u64] {
    let mut starts = ChunkSeq::new[u64]();
    let count = word(in calls, 0);
    let mut at: u64 = 1;
    for _ in 0..count {
        starts.push(at);
        let vars = word(in calls, at +% CALL_ROW_VAR_COUNT);
        at = at +% CALL_ROW_HEAD +% vars *% CALL_VAR_WORDS;
    }
    starts
}

fn find_call_row(in calls: Slice[u64], in starts: Slice[u64], s0: u64, s1: u64) -> Option[u64] {
    let mut lo: u64 = 0;
    let mut hi = starts.len();
    loop {
        if lo >= hi {
            break;
        }
        let mid = lo +% (hi -% lo) / 2;
        let row = word(in starts, mid);
        let r0 = word(in calls, row);
        let r1 = word(in calls, row +% CALL_ROW_END);
        if r0 < s0 || (r0 == s0 && r1 < s1) {
            lo = mid +% 1;
        } else {
            hi = mid;
        }
    }
    if lo >= starts.len() {
        return Option::None;
    }
    let row = word(in starts, lo);
    if word(in calls, row) == s0 && word(in calls, row +% CALL_ROW_END) == s1 {
        Option::Some(row)
    } else {
        Option::None
    }
}

fn row_var(in calls: Slice[u64], row: u64, name: u32) -> Option[u32] {
    let count = word(in calls, row +% CALL_ROW_VAR_COUNT);
    for k in 0..count {
        let at = row +% CALL_ROW_HEAD +% k *% CALL_VAR_WORDS;
        if n32(word(in calls, at)) == name {
            return Option::Some(n32(word(in calls, at +% 1)));
        }
    }
    Option::None
}

pub copy struct RegionSpan {
    start: u64,
    stop: u64,
    shift: u64,
}

pub copy struct Ex {
    kind: u8,
    s0: u64,
    s1: u64,
    a: u64,
    b: u64,
    c: u64,
    n: u64,
    m: u64,
    x: u64,
}

pub copy struct Pt {
    kind: u8,
    s0: u64,
    s1: u64,
    a: u64,
    b: u64,
    c: u64,
    n: u64,
}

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

pub copy struct FnSpan {
    start: u64,
    end: u64,
    // The function's contiguous expressions before specialization.
    first: u64,
    past: u64,
    zero_alloc: bool,
    capped: bool,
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

pub copy struct PathR {
    a: u64,
    n: u64,
}

pub copy struct Gn {
    name: u32,
    bound: u8,
    is_row: bool,
    // Optional type or effect row, in declaration order. NONE32 means required.
    default_ty: u32,
}

pub copy struct Ef {
    name: u32,
    linear: bool,
    generic_start: u64,
    generic_count: u64,
    op_start: u64,
    op_count: u64,
}

pub copy struct Eop {
    name: u32,
    param_start: u64,
    param_count: u64,
    result: u32,
}

pub copy struct Hd {
    pool: u64,
    label: u32,
    eff_name: u32,
    arg_ty_start: u64,
    arg_ty_count: u64,
    has_state: bool,
    state_pattern: u64,
    state_expr: u64,
    body: u64,
    return_clause: u64,
    op_count: u64,
    outgoing: u32,
    lit_tys: u64,
    move_start: u64,
    move_count: u64,
}

pub copy struct Cl {
    name: u32,
    pattern_start: u64,
    pattern_count: u64,
    body: u64,
}

pub struct Ast {
    region_spans: ChunkSeq[RegionSpan],
    exs: ChunkSeq[Ex],
    xs: ChunkSeq[u64],
    pts: ChunkSeq[Pt],
    pxs: ChunkSeq[u64],
    fns: ChunkSeq[FnR],
    fn_spans: ChunkSeq[FnSpan],
    pms: ChunkSeq[Pm],
    projs: ChunkSeq[u64],
    paths: ChunkSeq[PathR],
    psyms: ChunkSeq[u32],
    gens: ChunkSeq[Gn],
    caps: ChunkSeq[u32],
    exts: ChunkSeq[u32],
    // symbol -> function index + 1
    fn_by_key: ChunkSeq[u32],
    effs: ChunkSeq[Ef],
    egens: ChunkSeq[u32],
    eops: ChunkSeq[Eop],
    // symbol -> effect index + 1
    eff_by_name: ChunkSeq[u32],
    hds: ChunkSeq[Hd],
    cls: ChunkSeq[Cl],
    // payload pool entries (closure and handler expressions)
    pub pool_count: u64,
}

pub fn ast_empty() -> Ast {
    Ast {
        region_spans: ChunkSeq::new[RegionSpan](),
        exs: ChunkSeq::new[Ex](),
        xs: ChunkSeq::new[u64](),
        pts: ChunkSeq::new[Pt](),
        pxs: ChunkSeq::new[u64](),
        fns: ChunkSeq::new[FnR](),
        fn_spans: ChunkSeq::new[FnSpan](),
        pms: ChunkSeq::new[Pm](),
        projs: ChunkSeq::new[u64](),
        paths: ChunkSeq::new[PathR](),
        psyms: ChunkSeq::new[u32](),
        gens: ChunkSeq::new[Gn](),
        caps: ChunkSeq::new[u32](),
        exts: ChunkSeq::new[u32](),
        fn_by_key: ChunkSeq::new[u32](),
        effs: ChunkSeq::new[Ef](),
        egens: ChunkSeq::new[u32](),
        eops: ChunkSeq::new[Eop](),
        eff_by_name: ChunkSeq::new[u32](),
        hds: ChunkSeq::new[Hd](),
        cls: ChunkSeq::new[Cl](),
        pool_count: 0,
    }
}

impl Ast {
pub fn handler(in self, i: u64) -> Hd {
        match self.hds.try_get(i) {
            Option::Some(row) => row,
            Option::None => Hd {
                pool: 0,
                label: 0,
                eff_name: 0,
                arg_ty_start: 0,
                arg_ty_count: 0,
                has_state: false,
                state_pattern: NONE64,
                state_expr: NONE64,
                body: NONE64,
                return_clause: 0,
                op_count: 0,
                outgoing: 0,
                lit_tys: NONE64,
                move_start: 0,
                move_count: 0,
            },
        }
    }
pub fn x(in self, i: u64) -> u64 {
        u64_at(in self.xs, i)
    }
}

fn enclosing_handler(in a: Ast, ef: Ef, s0: u64, s1: u64) -> Option[Hd] {
    let mut best: Option[Hd] = Option::None;
    let mut width = NONE64;
    for i in 0..a.hds.len() {
        let h = a.handler(i);
        if h.eff_name != ef.name {
            continue;
        }
        let body: Ex = match a.exs.try_get(h.body) {
            Option::Some(body) => body,
            Option::None => continue,
        };
        if body.s0 <= s0 && s1 <= body.s1 && body.s1 -% body.s0 < width {
            width = body.s1 -% body.s0;
            best = Option::Some(h);
        }
    }
    best
}

fn handles_instance(in a: Ast, h: Hd, in tys: Slice[u32]) -> bool {
    if h.arg_ty_count != tys.len() {
        return false;
    }
    for k in 0..tys.len() {
        if a.x(h.arg_ty_start +% k) != w(tys.try_get(k).unwrap_or(NONE32)) {
            return false;
        }
    }
    true
}

fn routes_by_name(in a: Ast, ef: Ef, e: Ex, in tys: Slice[u32]) -> bool {
    if let Option::Some(h) = enclosing_handler(in a, ef, e.s0, e.s1) {
        return handles_instance(in a, h, in tys);
    }
    for i in 0..a.hds.len() {
        let h = a.handler(i);
        if h.eff_name == ef.name && !handles_instance(in a, h, in tys) {
            return false;
        }
    }
    true
}
pub fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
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
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;

fn fixture_ast(in words:Slice[u64])->Ast {
    let mut a=ast_empty();
    for i in 0..(words.len()/7) {
        let j=i *% 7;
        let eff=n32(word(in words,j));
        let s0=word(in words,j +% 1);
        let s1=word(in words,j +% 2);
        let cnt=word(in words,j +% 3);
        let start=a.xs.len();
        for k in 0..cnt {a.xs.push(word(in words,j +% 4 +% k));}
        let body=if word(in words,j +% 6)!=0 {
            let id=a.exs.len();
            a.exs.push(Ex{kind:0,s0:s0,s1:s1,a:0,b:0,c:0,n:0,m:0,x:0});
            id
        } else {NONE64};
        a.hds.push(Hd{pool:i,label:0,eff_name:eff,arg_ty_start:start,arg_ty_count:cnt,has_state:false,state_pattern:NONE64,state_expr:NONE64,body:body,return_clause:0,op_count:0,outgoing:0,lit_tys:NONE64,move_start:0,move_count:0});
    }
    a
}
fn fixture_effect(name:u32)->Ef {
    Ef{name:name,linear:false,generic_start:0,generic_count:1,op_start:0,op_count:0}
}
fn fixture_call(s0:u64,s1:u64)->Ex {
    Ex{kind:0,s0:s0,s1:s1,a:0,b:0,c:0,n:0,m:0,x:0}
}
fn route_snapshot(inout out_words:ChunkSeq[u64],in a:Ast,ef:Ef,e:Ex,in tys:Slice[u32]) {
    match enclosing_handler(in a,ef,e.s0,e.s1) {
        Option::Some(h)=>{
            out_words.push(h.pool);
            out_words.push(if handles_instance(in a,h,in tys){1}else{0});
        },
        Option::None=>{out_words.push(NONE64);out_words.push(2);},
    }
    out_words.push(if routes_by_name(in a,ef,e,in tys){1}else{0});
}
fn observe_calls(in raw_rows:Slice[u64],in raw_pairs:Slice[u64],in queries:Slice[u64],in handlers:Slice[u64])->ChunkSeq[u64] {
    let mut rows=ChunkSeq::new[CallRow]();
    let mut pairs=ChunkSeq::new[Pair]();
    for i in 0..(raw_rows.len()/4) {
        let j=i *% 4;
        rows.push(CallRow{s0:word(in raw_rows,j),s1:word(in raw_rows,j +% 1),v0:word(in raw_rows,j +% 2),vn:word(in raw_rows,j +% 3)});
    }
    for i in 0..(raw_pairs.len()/2) {
        let j=i *% 2;
        pairs.push(Pair{name:n32(word(in raw_pairs,j)),ty:n32(word(in raw_pairs,j +% 1))});
    }
    let calls=call_words(in rows,in pairs);
    let starts=call_row_starts(in calls);
    let a=fixture_ast(in handlers);
    let mut out_words=ChunkSeq::new[u64]();
    out_words.push(calls.len());
    out_words.extend(in calls.as_slice());
    out_words.push(starts.len());
    out_words.extend(in starts.as_slice());
    for i in 0..(queries.len()/4) {
        let j=i *% 4;
        let s0=word(in queries,j);
        let s1=word(in queries,j +% 1);
        let key=n32(word(in queries,j +% 2));
        let ef=fixture_effect(n32(word(in queries,j +% 3)));
        let chosen=find_call_row(in calls,in starts,s0,s1);
        let vars=call_vars(in rows,in pairs,s0,s1);
        out_words.push(chosen.unwrap_or(NONE64));
        out_words.push(vars.keys.len());
        for k in 0..vars.keys.len(){
            out_words.push(w(u32_at(in vars.keys,k)));
            out_words.push(w(u32_at(in vars.vals,k)));
        }
        out_words.push(w(vars.get(key)));
        let found=match chosen {
            Option::Some(row)=>row_var(in calls,row,key),
            Option::None=>Option::None,
        };
        match found {
            Option::Some(ty)=>{
                out_words.push(1);
                out_words.push(w(ty));
                if ty!=NONE32 {
                    // Supplied resolved closed type for the route seam.
                    let mut tys=ChunkSeq::new[u32]();
                    tys.push(ty);
                    route_snapshot(inout out_words,in a,ef,fixture_call(s0,s1),in tys);
                } else {out_words.push(NONE64);out_words.push(2);out_words.push(2);}
            },
            Option::None=>{
                out_words.push(0);
                out_words.push(0);
                out_words.push(NONE64);
                out_words.push(2);
                out_words.push(2);
            },
        }
    }
    out_words
}
fn observe_routes(in handlers:Slice[u64],in requests:Slice[u64])->ChunkSeq[u64] {
    let a=fixture_ast(in handlers);
    let mut out_words=ChunkSeq::new[u64]();
    for i in 0..(requests.len()/6) {
        let j=i *% 6;
        let ef=fixture_effect(n32(word(in requests,j)));
        let e=fixture_call(word(in requests,j +% 1),word(in requests,j +% 2));
        let count=word(in requests,j +% 3);
        let mut tys=ChunkSeq::new[u32]();
        for k in 0..count {tys.push(n32(word(in requests,j +% 4 +% k)));}
        route_snapshot(inout out_words,in a,ef,e,in tys);
    }
    out_words
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}
fn same_words(in a:Slice[u64],in b:Slice[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if word(in a,i)!=word(in b,i){return false;}}
    true
}
// empty call table and miss
fn case_0()->bool {
    let raw_rows=words_from_hex(in "");
    let raw_pairs=words_from_hex(in "");
    let queries=words_from_hex(in "0000000000000000000000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "010000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// one row exact single key and absent key
fn case_1()->bool {
    let raw_rows=words_from_hex(in "0a00000000000000140000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a00000000000000");
    let queries=words_from_hex(in "0a000000000000001400000000000000010000000000000001000000000000000a000000000000001400000000000000020000000000000001000000000000000a000000000000001500000000000000010000000000000001000000000000000900000000000000140000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "060000000000000001000000000000000a000000000000001400000000000000010000000000000001000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000ffffffffffffffff020000000000000001000000000000000100000000000000010000000000000001000000000000000a00000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// same start distinct ends
fn case_2()->bool {
    let raw_rows=words_from_hex(in "0a000000000000001400000000000000000000000000000001000000000000000a000000000000001900000000000000010000000000000001000000000000001e000000000000001f0000000000000002000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a000000000000000100000000000000140000000000000001000000000000001e00000000000000");
    let queries=words_from_hex(in "0a000000000000001400000000000000010000000000000001000000000000000a000000000000001900000000000000010000000000000001000000000000000a000000000000001600000000000000010000000000000001000000000000001e000000000000001f0000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "100000000000000003000000000000000a000000000000001400000000000000010000000000000001000000000000000a000000000000000a0000000000000019000000000000000100000000000000010000000000000014000000000000001e000000000000001f00000000000000010000000000000001000000000000001e000000000000000300000000000000010000000000000006000000000000000b000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000ffffffffffffffff020000000000000001000000000000000600000000000000010000000000000001000000000000001400000000000000140000000000000001000000000000001400000000000000ffffffffffffffff02000000000000000100000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff020000000000000002000000000000000b00000000000000010000000000000001000000000000001e000000000000001e0000000000000001000000000000001e00000000000000ffffffffffffffff02000000000000000100000000000000");
    same_words(in rows,in expected)
}
// duplicate spans choose first row
fn case_3()->bool {
    let raw_rows=words_from_hex(in "0a000000000000001400000000000000000000000000000001000000000000000a000000000000001400000000000000010000000000000001000000000000001e00000000000000280000000000000002000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a000000000000000100000000000000140000000000000001000000000000001e00000000000000");
    let queries=words_from_hex(in "0a000000000000001400000000000000010000000000000001000000000000001e00000000000000280000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "100000000000000003000000000000000a000000000000001400000000000000010000000000000001000000000000000a000000000000000a0000000000000014000000000000000100000000000000010000000000000014000000000000001e000000000000002800000000000000010000000000000001000000000000001e000000000000000300000000000000010000000000000006000000000000000b000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000ffffffffffffffff020000000000000001000000000000000b00000000000000010000000000000001000000000000001e000000000000001e0000000000000001000000000000001e00000000000000ffffffffffffffff02000000000000000100000000000000");
    same_words(in rows,in expected)
}
// noncontiguous pair slices and row offsets
fn case_4()->bool {
    let raw_rows=words_from_hex(in "010000000000000002000000000000000300000000000000020000000000000005000000000000000900000000000000000000000000000002000000000000000a000000000000000b0000000000000002000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "02000000000000000800000000000000010000000000000009000000000000000400000000000000050000000000000001000000000000000a0000000000000003000000000000001400000000000000");
    let queries=words_from_hex(in "010000000000000002000000000000000300000000000000010000000000000005000000000000000900000000000000010000000000000001000000000000000a000000000000000b0000000000000004000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "1400000000000000030000000000000001000000000000000200000000000000020000000000000001000000000000000a000000000000000300000000000000140000000000000005000000000000000900000000000000020000000000000002000000000000000800000000000000010000000000000009000000000000000a000000000000000b000000000000000100000000000000040000000000000005000000000000000300000000000000010000000000000008000000000000000f000000000000000100000000000000020000000000000001000000000000000a0000000000000003000000000000001400000000000000140000000000000001000000000000001400000000000000ffffffffffffffff02000000000000000100000000000000080000000000000002000000000000000200000000000000080000000000000001000000000000000900000000000000090000000000000001000000000000000900000000000000ffffffffffffffff020000000000000001000000000000000f00000000000000010000000000000004000000000000000500000000000000050000000000000001000000000000000500000000000000ffffffffffffffff02000000000000000100000000000000");
    same_words(in rows,in expected)
}
// duplicate variable first word vs last binding
fn case_5()->bool {
    let raw_rows=words_from_hex(in "0100000000000000020000000000000000000000000000000300000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a000000000000000200000000000000140000000000000001000000000000001e00000000000000");
    let queries=words_from_hex(in "01000000000000000200000000000000010000000000000001000000000000000100000000000000020000000000000002000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0a00000000000000010000000000000001000000000000000200000000000000030000000000000001000000000000000a000000000000000200000000000000140000000000000001000000000000001e00000000000000010000000000000001000000000000000100000000000000020000000000000001000000000000001e00000000000000020000000000000014000000000000001e0000000000000001000000000000000a00000000000000ffffffffffffffff020000000000000001000000000000000100000000000000020000000000000001000000000000001e0000000000000002000000000000001400000000000000140000000000000001000000000000001400000000000000ffffffffffffffff02000000000000000100000000000000");
    same_words(in rows,in expected)
}
// missing pair serialized sentinel but lookup skips
fn case_6()->bool {
    let raw_rows=words_from_hex(in "0100000000000000020000000000000000000000000000000300000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a0000000000000002000000000000001400000000000000");
    let queries=words_from_hex(in "010000000000000002000000000000000100000000000000010000000000000001000000000000000200000000000000ffffffff0000000001000000000000000100000000000000020000000000000003000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0a00000000000000010000000000000001000000000000000200000000000000030000000000000001000000000000000a0000000000000002000000000000001400000000000000ffffffff00000000ffffffff00000000010000000000000001000000000000000100000000000000020000000000000001000000000000000a00000000000000020000000000000014000000000000000a0000000000000001000000000000000a00000000000000ffffffffffffffff020000000000000001000000000000000100000000000000020000000000000001000000000000000a0000000000000002000000000000001400000000000000ffffffff000000000100000000000000ffffffff00000000ffffffffffffffff020000000000000002000000000000000100000000000000020000000000000001000000000000000a0000000000000002000000000000001400000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// all pairs out of range
fn case_7()->bool {
    let raw_rows=words_from_hex(in "0100000000000000020000000000000008000000000000000200000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a00000000000000");
    let queries=words_from_hex(in "010000000000000002000000000000000100000000000000010000000000000001000000000000000200000000000000ffffffff000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "08000000000000000100000000000000010000000000000002000000000000000200000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000100000000000000010000000000000001000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0200000000000000020000000000000001000000000000000000000000000000ffffffff000000000100000000000000ffffffff00000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// zero variables and explicit zero key/value
fn case_8()->bool {
    let raw_rows=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000200000000000000030000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "00000000000000000000000000000000");
    let queries=words_from_hex(in "00000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000000000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "090000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000030000000000000001000000000000000000000000000000000000000000000002000000000000000100000000000000040000000000000001000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff020000000000000002000000000000000400000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000ffffffffffffffff02000000000000000100000000000000");
    same_words(in rows,in expected)
}
// sentinel value remains present in serialized row
fn case_9()->bool {
    let raw_rows=words_from_hex(in "0100000000000000030000000000000000000000000000000200000000000000");
    let raw_pairs=words_from_hex(in "0100000000000000ffffffff00000000ffffffff000000000500000000000000");
    let queries=words_from_hex(in "010000000000000003000000000000000100000000000000010000000000000001000000000000000300000000000000ffffffff0000000001000000000000000100000000000000030000000000000002000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "080000000000000001000000000000000100000000000000030000000000000002000000000000000100000000000000ffffffff00000000ffffffff00000000050000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000ffffffff00000000ffffffff000000000500000000000000ffffffff000000000100000000000000ffffffff00000000ffffffffffffffff02000000000000000200000000000000010000000000000002000000000000000100000000000000ffffffff00000000ffffffff000000000500000000000000050000000000000001000000000000000500000000000000ffffffffffffffff02000000000000000100000000000000010000000000000002000000000000000100000000000000ffffffff00000000ffffffff000000000500000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// extreme span comparison avoids signed order
fn case_10()->bool {
    let raw_rows=words_from_hex(in "0000000000000080010000000000008000000000000000000100000000000000feffffffffffffffffffffffffffffff01000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a0000000000000001000000000000001400000000000000");
    let queries=words_from_hex(in "0000000000000080010000000000008001000000000000000100000000000000feffffffffffffffffffffffffffffff010000000000000001000000000000000100000000000000020000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0b00000000000000020000000000000000000000000000800100000000000080010000000000000001000000000000000a00000000000000feffffffffffffffffffffffffffffff0100000000000000010000000000000014000000000000000200000000000000010000000000000006000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000ffffffffffffffff020000000000000001000000000000000600000000000000010000000000000001000000000000001400000000000000140000000000000001000000000000001400000000000000ffffffffffffffff02000000000000000100000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// many sorted rows and exact endpoints
fn case_11()->bool {
    let raw_rows=words_from_hex(in "00000000000000000200000000000000000000000000000001000000000000000300000000000000050000000000000001000000000000000100000000000000060000000000000008000000000000000200000000000000010000000000000009000000000000000b00000000000000030000000000000001000000000000000c000000000000000e00000000000000040000000000000001000000000000000f000000000000001100000000000000050000000000000001000000000000001200000000000000140000000000000006000000000000000100000000000000150000000000000017000000000000000700000000000000010000000000000018000000000000001a00000000000000080000000000000001000000000000001b000000000000001d00000000000000090000000000000001000000000000001e0000000000000020000000000000000a000000000000000100000000000000210000000000000023000000000000000b000000000000000100000000000000240000000000000026000000000000000c000000000000000100000000000000270000000000000029000000000000000d0000000000000001000000000000002a000000000000002c000000000000000e0000000000000001000000000000002d000000000000002f000000000000000f0000000000000001000000000000003000000000000000320000000000000010000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000100000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000400000000000000010000000000000005000000000000000100000000000000060000000000000001000000000000000700000000000000010000000000000008000000000000000100000000000000090000000000000001000000000000000a0000000000000001000000000000000b0000000000000001000000000000000c0000000000000001000000000000000d0000000000000001000000000000000e0000000000000001000000000000000f000000000000000100000000000000100000000000000001000000000000001100000000000000");
    let queries=words_from_hex(in "000000000000000002000000000000000100000000000000010000000000000018000000000000001a000000000000000100000000000000010000000000000030000000000000003200000000000000010000000000000001000000000000003100000000000000320000000000000001000000000000000100000000000000e703000000000000e80300000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "5600000000000000110000000000000000000000000000000200000000000000010000000000000001000000000000000100000000000000030000000000000005000000000000000100000000000000010000000000000002000000000000000600000000000000080000000000000001000000000000000100000000000000030000000000000009000000000000000b000000000000000100000000000000010000000000000004000000000000000c000000000000000e000000000000000100000000000000010000000000000005000000000000000f000000000000001100000000000000010000000000000001000000000000000600000000000000120000000000000014000000000000000100000000000000010000000000000007000000000000001500000000000000170000000000000001000000000000000100000000000000080000000000000018000000000000001a000000000000000100000000000000010000000000000009000000000000001b000000000000001d00000000000000010000000000000001000000000000000a000000000000001e000000000000002000000000000000010000000000000001000000000000000b0000000000000021000000000000002300000000000000010000000000000001000000000000000c0000000000000024000000000000002600000000000000010000000000000001000000000000000d0000000000000027000000000000002900000000000000010000000000000001000000000000000e000000000000002a000000000000002c00000000000000010000000000000001000000000000000f000000000000002d000000000000002f00000000000000010000000000000001000000000000001000000000000000300000000000000032000000000000000100000000000000010000000000000011000000000000001100000000000000010000000000000006000000000000000b00000000000000100000000000000015000000000000001a000000000000001f00000000000000240000000000000029000000000000002e00000000000000330000000000000038000000000000003d00000000000000420000000000000047000000000000004c0000000000000051000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000ffffffffffffffff020000000000000001000000000000002900000000000000010000000000000001000000000000000900000000000000090000000000000001000000000000000900000000000000ffffffffffffffff020000000000000001000000000000005100000000000000010000000000000001000000000000001100000000000000110000000000000001000000000000001100000000000000ffffffffffffffff02000000000000000100000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// actual row selects outer type but nested name route mismatches
fn case_12()->bool {
    let raw_rows=words_from_hex(in "2000000000000000230000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a00000000000000");
    let queries=words_from_hex(in "2000000000000000230000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0600000000000000010000000000000020000000000000002300000000000000010000000000000001000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000010000000000000000000000000000000000000000000000");
    same_words(in rows,in expected)
}
// actual row selects inner type and native name route agrees
fn case_13()->bool {
    let raw_rows=words_from_hex(in "2000000000000000230000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000001400000000000000");
    let queries=words_from_hex(in "2000000000000000230000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0600000000000000010000000000000020000000000000002300000000000000010000000000000001000000000000001400000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000001400000000000000140000000000000001000000000000001400000000000000010000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// outer span outside inner routes same closed type
fn case_14()->bool {
    let raw_rows=words_from_hex(in "0a000000000000000f0000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a00000000000000");
    let queries=words_from_hex(in "0a000000000000000f0000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "060000000000000001000000000000000a000000000000000f00000000000000010000000000000001000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000000000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// outside all mixed instance handlers refuses name route
fn case_15()->bool {
    let raw_rows=words_from_hex(in "6e00000000000000780000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a00000000000000");
    let queries=words_from_hex(in "6e00000000000000780000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "060000000000000001000000000000006e000000000000007800000000000000010000000000000001000000000000000a00000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000a000000000000000a0000000000000001000000000000000a00000000000000ffffffffffffffff02000000000000000000000000000000");
    same_words(in rows,in expected)
}
// other effect ignores unrelated enclosing handlers
fn case_16()->bool {
    let raw_rows=words_from_hex(in "2000000000000000230000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000900000000000000");
    let queries=words_from_hex(in "2000000000000000230000000000000001000000000000000200000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0600000000000000010000000000000020000000000000002300000000000000010000000000000001000000000000000900000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000900000000000000090000000000000001000000000000000900000000000000020000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// duplicate keys give distinct actual routing choices
fn case_17()->bool {
    let raw_rows=words_from_hex(in "2000000000000000230000000000000000000000000000000200000000000000");
    let raw_pairs=words_from_hex(in "01000000000000000a0000000000000001000000000000001400000000000000");
    let queries=words_from_hex(in "2000000000000000230000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0800000000000000010000000000000020000000000000002300000000000000020000000000000001000000000000000a0000000000000001000000000000001400000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000001400000000000000140000000000000001000000000000000a00000000000000010000000000000000000000000000000000000000000000");
    same_words(in rows,in expected)
}
// absent generic has no route decision
fn case_18()->bool {
    let raw_rows=words_from_hex(in "2000000000000000230000000000000000000000000000000100000000000000");
    let raw_pairs=words_from_hex(in "02000000000000001400000000000000");
    let queries=words_from_hex(in "2000000000000000230000000000000001000000000000000100000000000000");
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let rows=observe_calls(in raw_rows,in raw_pairs,in queries,in handlers);
    let expected=words_from_hex(in "0600000000000000010000000000000020000000000000002300000000000000010000000000000002000000000000001400000000000000010000000000000001000000000000000100000000000000010000000000000002000000000000001400000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff02000000000000000200000000000000");
    same_words(in rows,in expected)
}
// no handler gives vacuous outside route
fn case_19()->bool {
    let handlers=words_from_hex(in "");
    let requests=words_from_hex(in "01000000000000000100000000000000020000000000000001000000000000000a000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "ffffffffffffffff02000000000000000100000000000000");
    same_words(in rows,in expected)
}
// nested and inclusive span boundaries
fn case_20()->bool {
    let handlers=words_from_hex(in "01000000000000000000000000000000640000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000002000000000000001e0000000000000028000000000000000100000000000000090000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "010000000000000014000000000000003c00000000000000010000000000000014000000000000000000000000000000010000000000000014000000000000003c0000000000000001000000000000000a000000000000000000000000000000010000000000000013000000000000003c0000000000000001000000000000000a00000000000000000000000000000001000000000000000000000000000000640000000000000001000000000000000a00000000000000000000000000000001000000000000001e000000000000002800000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// equal width first wins
fn case_21()->bool {
    let handlers=words_from_hex(in "01000000000000000000000000000000140000000000000001000000000000000a00000000000000000000000000000001000000000000000100000000000000000000000000000014000000000000000100000000000000140000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000000400000000000000050000000000000001000000000000000a000000000000000000000000000000010000000000000004000000000000000500000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in rows,in expected)
}
// outside every same-effect handler agrees
fn case_22()->bool {
    let handlers=words_from_hex(in "01000000000000000000000000000000140000000000000001000000000000000a000000000000000000000000000000010000000000000001000000000000001e00000000000000320000000000000001000000000000000a0000000000000000000000000000000100000000000000020000000000000001000000000000005a000000000000000100000000000000140000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000006400000000000000650000000000000001000000000000000a000000000000000000000000000000010000000000000064000000000000006500000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "ffffffffffffffff02000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000");
    same_words(in rows,in expected)
}
// wrong effect ignored
fn case_23()->bool {
    let handlers=words_from_hex(in "02000000000000000000000000000000140000000000000001000000000000000a00000000000000000000000000000001000000000000000300000000000000020000000000000008000000000000000100000000000000140000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000000300000000000000050000000000000001000000000000006300000000000000000000000000000002000000000000000300000000000000050000000000000001000000000000000a000000000000000000000000000000030000000000000003000000000000000500000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "ffffffffffffffff02000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// missing body skipped for enclosure but checked in fallback
fn case_24()->bool {
    let handlers=words_from_hex(in "010000000000000000000000000000000a00000000000000010000000000000014000000000000000000000000000000000000000000000001000000000000000a00000000000000140000000000000001000000000000000a0000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000000b000000000000000c0000000000000001000000000000000a00000000000000000000000000000001000000000000000100000000000000020000000000000001000000000000000a000000000000000000000000000000010000000000000001000000000000000200000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000ffffffffffffffff02000000000000000000000000000000");
    same_words(in rows,in expected)
}
// zero width exact span and strict first tie
fn case_25()->bool {
    let handlers=words_from_hex(in "01000000000000000000000000000000140000000000000001000000000000000a0000000000000000000000000000000100000000000000010000000000000008000000000000000800000000000000010000000000000014000000000000000000000000000000010000000000000001000000000000000800000000000000080000000000000001000000000000001e0000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000000800000000000000080000000000000001000000000000001400000000000000000000000000000001000000000000000800000000000000080000000000000001000000000000000a00000000000000000000000000000001000000000000000800000000000000090000000000000001000000000000000a000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// arity zero one two and argument order
fn case_26()->bool {
    let handlers=words_from_hex(in "01000000000000000000000000000000140000000000000002000000000000000a00000000000000140000000000000001000000000000000200000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000000100000000000000020000000000000002000000000000000a000000000000001400000000000000010000000000000001000000000000000200000000000000020000000000000014000000000000000a0000000000000001000000000000000100000000000000020000000000000001000000000000000a00000000000000000000000000000002000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000100000000000000020000000000000001000000000000000a000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000");
    same_words(in rows,in expected)
}
// adjacent equal-width spans shared endpoint
fn case_27()->bool {
    let handlers=words_from_hex(in "010000000000000000000000000000000a0000000000000001000000000000000a000000000000000000000000000000010000000000000001000000000000000a0000000000000014000000000000000100000000000000140000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "01000000000000000a000000000000000a0000000000000001000000000000000a00000000000000000000000000000001000000000000000a000000000000000a0000000000000001000000000000001400000000000000000000000000000001000000000000000a000000000000000b00000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000");
    same_words(in rows,in expected)
}
// span at maximum endpoint
fn case_28()->bool {
    let handlers=words_from_hex(in "0100000000000000faffffffffffffffffffffffffffffff01000000000000000a0000000000000000000000000000000100000000000000");
    let requests=words_from_hex(in "0100000000000000feffffffffffffffffffffffffffffff01000000000000000a000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000014000000000000000000000000000000");
    let rows=observe_routes(in handlers,in requests);
    let expected=words_from_hex(in "000000000000000001000000000000000100000000000000ffffffffffffffff02000000000000000000000000000000");
    same_words(in rows,in expected)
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
    42
}
```

## Additional public controls

### same instance native-name route fixture

```vesper
effect Probe[T] {
    fn probe() -> T;
}
fn probes() -> u64 eff [Probe[u64]] {
    Probe::probe()
}
fn main() -> u64 {
    handle Probe[u64] in {
        let got = probes();
        1 +% got
    } with {
        return x => x,
        probe(k) => k(41),
    }
}
```

### same generic type two nested handler name route fixture

```vesper
effect Probe[T] {
    fn probe() -> T;
}
fn main() -> u64 {
    handle Probe[u64] in {
        let got: u64 = handle Probe[u64] in {
            Probe::probe()
        } with {
            return x => x,
            probe(k) => k(41),
        };
        1 +% got
    } with {
        return x => x,
        probe(k) => k(7),
    }
}
```

## Exact mutation replacements

For these independently staged controls, replace the single
matching old expression by the new expression in the exact
production closure above.

### vars_no_replace (case 5)

Old:

```vesper
let ok = self.vals.try_set(i, value);
```

New:

```vesper
let ok = self.vals.try_set(i, 0);
```

### vars_wrong_value (case 1)

Old:

```vesper
self.vals.push(value);
```

New:

```vesper
self.vals.push(key);
```

### vars_wrong_get (case 1)

Old:

```vesper
return u32_at(in self.vals, i);
```

New:

```vesper
return u32_at(in self.keys, i);
```

### vars_first_span_wrong_end (case 2)

Old:

```vesper
if r.s0 == s0 && r.s1 == s1 {
```

New:

```vesper
if r.s0 == s0 {
```

### vars_wrong_pair_offset (case 4)

Old:

```vesper
match pairs.try_get(r.v0 +% k) {
                        Option::Some(p) => vars.set(p.name, p.ty),
```

New:

```vesper
match pairs.try_get(k) {
                        Option::Some(p) => vars.set(p.name, p.ty),
```

### vars_missing_pair_default (case 6)

Old:

```vesper
Option::Some(p) => vars.set(p.name, p.ty),
                        Option::None => {},
```

New:

```vesper
Option::Some(p) => vars.set(p.name, p.ty),
                        Option::None => vars.set(NONE32,0),
```

### words_wrong_row_count (case 1)

Old:

```vesper
words.push(rows.len());
```

New:

```vesper
words.push(0);
```

### words_wrong_span_end (case 1)

Old:

```vesper
words.push(r.s1);
```

New:

```vesper
words.push(r.s0);
```

### words_wrong_var_count (case 1)

Old:

```vesper
words.push(r.vn);
```

New:

```vesper
words.push(0);
```

### words_wrong_pair_ty (case 1)

Old:

```vesper
words.push(w(p.ty));
```

New:

```vesper
words.push(w(p.name));
```

### words_missing_sentinel (case 6)

Old:

```vesper
words.push(w(NONE32));
                    words.push(w(NONE32));
```

New:

```vesper
words.push(0);
                    words.push(0);
```

### starts_wrong_initial (case 1)

Old:

```vesper
let mut at: u64 = 1;
    for _ in 0..count {
```

New:

```vesper
let mut at: u64 = 0;
    for _ in 0..count {
```

### starts_wrong_stride (case 4)

Old:

```vesper
at = at +% CALL_ROW_HEAD +% vars *% CALL_VAR_WORDS;
```

New:

```vesper
at = at +% CALL_ROW_HEAD +% vars;
```

### find_wrong_end_comparator (case 2)

Old:

```vesper
r0 < s0 || (r0 == s0 && r1 < s1)
```

New:

```vesper
r0 < s0
```

### find_wrong_end_match (case 2)

Old:

```vesper
word(in calls, row) == s0 && word(in calls, row +% CALL_ROW_END) == s1
```

New:

```vesper
word(in calls, row) == s0
```

### row_wrong_count (case 1)

Old:

```vesper
let count = word(in calls, row +% CALL_ROW_VAR_COUNT);
```

New:

```vesper
let count = 0;
```

### row_wrong_value (case 1)

Old:

```vesper
Option::Some(n32(word(in calls, at +% 1)))
```

New:

```vesper
Option::Some(n32(word(in calls, at)))
```

### row_reverse_first (case 5)

Old:

```vesper
let at = row +% CALL_ROW_HEAD +% k *% CALL_VAR_WORDS;
```

New:

```vesper
let at = row +% CALL_ROW_HEAD +% (count -% 1 -% k) *% CALL_VAR_WORDS;
```

### enclosing_wrong_effect (case 23)

Old:

```vesper
if h.eff_name != ef.name {
            continue;
        }
```

New:

```vesper
if false {
            continue;
        }
```

### enclosing_exclusive (case 20)

Old:

```vesper
body.s0 <= s0 && s1 <= body.s1
```

New:

```vesper
body.s0 < s0 && s1 < body.s1
```

### enclosing_tie_last (case 21)

Old:

```vesper
body.s1 -% body.s0 < width
```

New:

```vesper
body.s1 -% body.s0 <= width
```

### enclosing_outer_first (case 13)

Old:

```vesper
width = body.s1 -% body.s0;
```

New:

```vesper
width = 0;
```

### instance_count_ignored (case 26)

Old:

```vesper
if h.arg_ty_count != tys.len() {
```

New:

```vesper
if false {
```

### instance_wrong_argument (case 26)

Old:

```vesper
a.x(h.arg_ty_start +% k) != w(tys.try_get(k).unwrap_or(NONE32))
```

New:

```vesper
a.x(h.arg_ty_start) != w(tys.try_get(k).unwrap_or(NONE32))
```

### route_ignore_instance (case 12)

Old:

```vesper
return handles_instance(in a, h, in tys);
```

New:

```vesper
return true;
```

### route_fallback_any (case 15)

Old:

```vesper
if h.eff_name == ef.name && !handles_instance(in a, h, in tys) {
```

New:

```vesper
if false {
```

### route_fallback_wrong_effect (case 23)

Old:

```vesper
if h.eff_name == ef.name && !handles_instance(in a, h, in tys) {
```

New:

```vesper
if !handles_instance(in a, h, in tys) {
```

### route_vacuous_false (case 19)

Old:

```vesper
if h.eff_name == ef.name && !handles_instance(in a, h, in tys) {
            return false;
        }
    }
    true
```

New:

```vesper
if h.eff_name == ef.name && !handles_instance(in a, h, in tys) {
            return false;
        }
    }
    false
```
