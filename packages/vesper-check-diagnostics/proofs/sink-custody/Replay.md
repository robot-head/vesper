# Selected ordinary linear ownership source projection

Copy the first exact Vesper block to `Sink.ves`, preserving its final LF.
The original selected declaration bodies and projection boundaries are
documented in Proof.md. The source file is independent of other proof branches.

```vesper
const NONE32: u32 = 4294967295;
const NONE64: u64 = 18446744073709551615;
const E_OTHER: u8 = 0;
const E_NAME: u8 = 5;
const P_IN: u8 = 0;
const P_INOUT: u8 = 1;
const P_SINK: u8 = 2;
const LIN_NO: u8 = 0;
const LIN_YES: u8 = 1;
const LIN_UNKNOWN: u8 = 2;
const DROP_NO: u8 = 0;
const DROP_YES: u8 = 1;
const DROP_UNKNOWN: u8 = 2;
const MOVED_SEVERAL: u64 = 18446744073709551615;
pub const FINDING_MOVED: u8 = 1;
pub const FINDING_BORROWED_MOVE: u8 = 7;
const FILL_UNKNOWN: u64 = 0;

copy struct Bound {
    name: u32,
    ty: u32,
    lin: u8,
    drop: u8,
    // A local copy value, or a parameter of one passed by value or shared borrow.
    capture_copy: bool,
    owned: bool,
    consumed: bool,
    // The fields with a destructor moved out one at a time, one bit each.
    parts: u64,
    start: u64,
    end: u64,
    // The use that moved the binding (valid once `consumed`).
    moved_start: u64,
    moved_end: u64,
    // The bound on a sequence binding's elements (`@vesper/check-data::drain`).
    fill: u64,
}

pub copy struct FailUnwind {
    kind: u8,
    // The abortable effect's name (E0402), or NONE32 for `Fail`.
    effect: u32,
    start: u64,
    end: u64,
    name: u32,
    binding_start: u64,
    binding_end: u64,
    use_start: u64,
    use_end: u64,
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

pub copy struct ParamSig {
    pass: u8,
    name: u32,
    ty: u32,
    projections: u32,
    start: u64,
    end: u64,
}

pub enum TyMode: _ {
    Copy = 0,
    Affine = 1,
    Linear = 2,
}

// Explicit finite read-only metadata/loan-query adapters. Actual original
// mode/drop and enclosing-call name/loan scans are NOT extracted by this
// projection. Known Bound modes and empty handler frames avoid refreshing
// those metadata queries in the selected healthy branch.
struct Ck {
    exs:ChunkSeq[Ex],
    params:ChunkSeq[ParamSig],
    ex_types:ChunkSeq[u32],
    modes:ChunkSeq[u8],
    drops:ChunkSeq[u8],
    earlier:ChunkSeq[bool],
}
struct Proof {
    binds:ChunkSeq[Bound],
    unwinds:ChunkSeq[FailUnwind],
    scope:u64,
    scope_end:u64,
    ok:bool,
    loop_floor:u64,
    branches:u64,
    branch_floor:u64,
    frame_ids:ChunkSeq[u64],
    frame_floors:ChunkSeq[u64],
    frame_exact:ChunkSeq[bool],
    frame_moves:ChunkSeq[u64],
}
fn w(i:u32)->u64 {widen_u64(i)}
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
    pub fn param(in self, i: u64) -> ParamSig {
        match self.params.try_get(i) {
            Option::Some(x) => x,
            Option::None => ParamSig { pass: 0, name: 0, ty: 0, projections: 0, start: 0, end: 0 },
        }
    }
}
fn checked_mode_at(in ck:Ck,ty:u32,scope:u64)->u8 {
    ck.modes.try_get(widen_u64(ty)).unwrap_or(TyMode::Copy)
}
fn drop_of(inout ck:Ck,ty:u32)->u8 {
    ck.drops.try_get(widen_u64(ty)).unwrap_or(DROP_UNKNOWN)
}
fn earlier_in_call(in ck:Ck,e:u32,root:u32,bound_start:u64,bound_end:u64,scope:u64,scope_end:u64)->bool {
    ck.earlier.try_get(widen_u64(e)).unwrap_or(true)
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

fn bound_at(in st: Proof, i: u64) -> Bound {
    match st.binds.try_get(i) {
        Option::Some(b) => b,
        Option::None => Bound {
            name: NONE32,
            ty: NONE32,
            lin: LIN_UNKNOWN,
            drop: DROP_UNKNOWN,
            capture_copy: false,
            owned: true,
            consumed: false,
            parts: 0,
            start: 0,
            end: 0,
            moved_start: 0,
            moved_end: 0,
            fill: FILL_UNKNOWN,
        },
    }
}

fn set_bound(inout st.{binds}: Proof, i: u64, b: Bound) {
    let _ok = st.binds.try_set(i, b);
}

fn find(in st: Proof, name: u32) -> u64 {
    let len = st.binds.len();
    for k in 0..len {
        let i = (len -% 1) -% k;
        if bound_at(in st, i).name == name {
            return i;
        }
    }
    NONE64
}

fn owes(b: Bound) -> bool {
    b.owned && b.lin != LIN_NO && !b.consumed
}

fn lin_of(in ck: Ck, scope: u64, ty: u32) -> u8 {
    if ty == NONE32 {
        return LIN_UNKNOWN;
    }
    if mode_at(in ck, ty, scope) == TyMode::Linear {
        LIN_YES
    } else {
        LIN_NO
    }
}

pub fn ex_type(in ck: Ck, e: u32) -> u32 {
    if widen_u64(e) >= ck.ex_types.len() {
        return NONE32;
    }
    u32_at(in ck.ex_types, widen_u64(e))
}

pub fn mode_at(in ck: Ck, ty: u32, scope: u64) -> u8 {
    if ty == NONE32 {
        return TyMode::Copy;
    }
    checked_mode_at(in ck, ty, scope)
}

fn note_move(
    in ck: Ck,
    inout st.{frame_exact, frame_moves, frame_floors, frame_ids, scope}: Proof,
    i: u64,
    e: u32,
) {
    if st.frame_ids.is_empty() {
        return;
    }
    let ty = ex_type(in ck, e);
    if ty != NONE32 && mode_at(in ck, ty, st.scope) == TyMode::Copy {
        return;
    }
    let name = ck.ex(e).x;
    for k in 0..st.frame_ids.len() {
        if i >= u64_at(in st.frame_floors, k) {
            continue;
        }
        if ty == NONE32 {
            let _ok = st.frame_exact.try_set(k, false);
        } else {
            st.frame_moves.push(u64_at(in st.frame_ids, k));
            st.frame_moves.push(widen_u64(name));
        }
    }
}

fn use_name(inout ck: Ck, inout st: Proof, e: u32, own: bool) {
    let ex = ck.ex(e);
    if ex.y != 0 {
        return;
    }
    let i = find(in st, ex.x);
    if i == NONE64 {
        return;
    }
    let mut b = bound_at(in st, i);
    // The whole of a partly moved binding is not followed.
    if b.parts != 0 {
        st.ok = false;
        return;
    }
    if b.lin == LIN_UNKNOWN || (b.lin == LIN_NO && b.drop == DROP_UNKNOWN) {
        let ety = ex_type(in ck, e);
        if b.lin == LIN_UNKNOWN {
            b.lin = lin_of(in ck, st.scope, ety);
        }
        if b.drop == DROP_UNKNOWN {
            b.drop = drop_of(inout ck, ety);
        }
        if b.lin == LIN_UNKNOWN || (b.lin == LIN_NO && b.drop == DROP_UNKNOWN) {
            st.ok = false;
            return;
        }
        set_bound(inout st, i, b);
    }
    if own {
        note_move(in ck, inout st, i, e);
    }
    if b.lin == LIN_NO {
        if b.drop == DROP_YES && own && b.owned && !b.consumed {
            if earlier_in_call(in ck, e, ex.x, b.start, b.end, st.scope, st.scope_end) {
                st.ok = false;
                return;
            }
            b.consumed = true;
            b.moved_start = ex.start;
            b.moved_end = ex.end;
            set_bound(inout st, i, b);
        }
        return;
    }
    if b.consumed {
        // E0303: a moved place used again (the proof goes on, as Rust does).
        // Inside a branch Rust's join then disagrees about the binding, and
        // after a join of several causes the earlier uses are not tracked.
        // A binding spanning the whole function is a generated one (a lowered
        // generator's frame): Rust's spans for it differ.
        if (st.branches != 0 && i < st.branch_floor)
            || b.moved_start == MOVED_SEVERAL
            || b.start == st.scope
        {
            st.ok = false;
            return;
        }
        st.unwinds.push(FailUnwind {
            kind: FINDING_MOVED,
            effect: NONE32,
            start: ex.start,
            end: ex.end,
            name: b.name,
            binding_start: b.start,
            binding_end: b.end,
            use_start: b.moved_start,
            use_end: b.moved_end,
        });
        return;
    }
    if !own {
        return;
    }
    if !b.owned && st.loop_floor == NONE64 && st.branches == 0 && borrowed_parameter(in ck, b) {
        // E0305: the move is refused; Rust still records the place as moved,
        // but without a cause a later use cannot be named, so it declines.
        st.unwinds.push(FailUnwind {
            kind: FINDING_BORROWED_MOVE,
            effect: NONE32,
            start: ex.start,
            end: ex.end,
            name: b.name,
            binding_start: b.start,
            binding_end: b.end,
            use_start: ex.start,
            use_end: ex.end,
        });
        b.consumed = true;
        b.moved_start = MOVED_SEVERAL;
        set_bound(inout st, i, b);
        return;
    }
    if !b.owned || earlier_in_call(in ck, e, ex.x, b.start, b.end, st.scope, st.scope_end) {
        st.ok = false;
        return;
    }
    b.consumed = true;
    b.moved_start = ex.start;
    b.moved_end = ex.end;
    set_bound(inout st, i, b);
}

fn borrowed_parameter(in ck: Ck, b: Bound) -> bool {
    for i in 0..ck.params.len() {
        let p = ck.param(i);
        if p.start == b.start && p.name == b.name && p.pass != P_SINK {
            return true;
        }
    }
    false
}

// Selected call/walk path for a known ordinary direct callee and a name
// expression. Explicit pass overrides the resolved formal pass as in call;
// all non-name or unsupported cases decline this projection.
fn selected_name_argument(inout ck:Ck,inout st:Proof,e:u32,explicit:bool,spelled:u8,formal:u8) {
    if !st.ok {return;}
    if widen_u64(e)>=ck.exs.len() {st.ok=false;return;}
    if ck.ex(e).kind!=E_NAME {st.ok=false;return;}
    let pass=if explicit {spelled} else {formal};
    if pass!=P_IN && pass!=P_INOUT && pass!=P_SINK {st.ok=false;return;}
    use_name(inout ck,inout st,e,pass==P_SINK);
}
fn main()->i32 {42}
```

## Native finite controls

Remove precisely the terminal line `fn main()->i32 {42}` and its LF
from Sink.ves and append the following block, including its leading
blank line and final LF, to obtain SinkNative.ves. The source prefix
SHA-256 is `db0bc71755b41debf261933c89a8a87ac2037954106f5295fe4425abd0aaa103`;
the appended block SHA-256 is
`8eb351a9befb767d6b2ca9fbb35198a709f7f17ce0bb07a97a623762e4961561`.
This adds fixture functions only; no selected original source body changes.
Check and build this standalone source with the pinned compiler;
the native process must exit 42. The distinct non-42 codes identify
the eight control groups.

```vesper

fn fixture_bound(name:u32,lin:u8,drop:u8,owned:bool,start:u64)->Bound {
    Bound{name,ty:1,lin,drop,capture_copy:false,owned,consumed:false,parts:0,start,end:start +% 1,
      moved_start:0,moved_end:0,fill:0}
}
fn fixture_ck(earlier:bool,borrowed:bool)->Ck {
    let mut exs=ChunkSeq::new[Ex]();
    exs.push(Ex{kind:E_NAME,start:40,end:41,a:0,n:0,b:0,m:0,x:9,y:0,z:0,neg:false,mag:0,hi:0});
    exs.push(Ex{kind:E_NAME,start:60,end:61,a:0,n:0,b:0,m:0,x:9,y:0,z:0,neg:false,mag:0,hi:0});
    let mut params=ChunkSeq::new[ParamSig]();
    if borrowed {params.push(ParamSig{pass:P_IN,name:9,ty:1,projections:0,start:20,end:21});}
    let mut ex_types=ChunkSeq::new[u32]();
    ex_types.push(1);ex_types.push(1);
    let mut prior=ChunkSeq::new[bool]();
    prior.push(earlier);prior.push(false);
    Ck{exs,params,ex_types,modes:ChunkSeq::new[u8](),drops:ChunkSeq::new[u8](),earlier:prior}
}
fn fixture_state(lin:u8,drop:u8,owned:bool)->Proof {
    let mut binds=ChunkSeq::new[Bound]();
    binds.push(fixture_bound(9,LIN_YES,DROP_NO,true,10));
    binds.push(fixture_bound(8,LIN_YES,DROP_NO,true,15));
    binds.push(fixture_bound(9,lin,drop,owned,20));
    Proof{binds,unwinds:ChunkSeq::new[FailUnwind](),scope:0,scope_end:100,ok:true,
      loop_floor:NONE64,branches:0,branch_floor:0,frame_ids:ChunkSeq::new[u64](),
      frame_floors:ChunkSeq::new[u64](),frame_exact:ChunkSeq::new[bool](),frame_moves:ChunkSeq::new[u64]()}
}
fn old_unchanged(in st:Proof)->bool {
    let a=bound_at(in st,0);
    let b=bound_at(in st,1);
    st.binds.len()==3 && a.name==9 && a.start==10 && !a.consumed && a.moved_start==0
      && b.name==8 && b.start==15 && !b.consumed && b.moved_start==0
}
fn test_own(lin:u8,drop:u8,explicit:bool)->bool {
    let mut ck=fixture_ck(false,false);let mut st=fixture_state(lin,drop,true);
    selected_name_argument(inout ck,inout st,0,explicit,P_SINK,P_SINK);
    let b=bound_at(in st,2);
    if !st.ok || !old_unchanged(in st) || !b.consumed || b.moved_start!=40 || b.moved_end!=41
       || st.unwinds.len()!=0 || find(in st,9)!=2 {return false;}
    selected_name_argument(inout ck,inout st,1,explicit,P_SINK,P_SINK);
    let after=bound_at(in st,2);
    if !st.ok || !old_unchanged(in st) || !after.consumed || after.moved_start!=40 || after.moved_end!=41 {return false;}
    if lin==LIN_NO {return st.unwinds.len()==0;}
    let Option::Some(f)=st.unwinds.try_get(0) else{return false;};
    st.unwinds.len()==1 && f.kind==FINDING_MOVED && f.name==9 && f.start==60 && f.end==61
      && f.binding_start==20 && f.binding_end==21 && f.use_start==40 && f.use_end==41
}
fn test_borrow()->bool {
    let mut ck=fixture_ck(false,false);let mut st=fixture_state(LIN_YES,DROP_NO,true);
    selected_name_argument(inout ck,inout st,0,true,P_IN,P_SINK);
    st.ok && old_unchanged(in st) && !bound_at(in st,2).consumed && st.unwinds.len()==0
}
fn test_prior()->bool {
    let mut ck=fixture_ck(true,false);let mut st=fixture_state(LIN_YES,DROP_NO,true);
    selected_name_argument(inout ck,inout st,0,false,P_IN,P_SINK);
    !st.ok && old_unchanged(in st) && !bound_at(in st,2).consumed && st.unwinds.len()==0
}
fn test_borrowed_move()->bool {
    let mut ck=fixture_ck(false,true);let mut st=fixture_state(LIN_YES,DROP_NO,false);
    selected_name_argument(inout ck,inout st,0,true,P_SINK,P_IN);
    let b=bound_at(in st,2);
    let Option::Some(f)=st.unwinds.try_get(0) else{return false;};
    st.ok && old_unchanged(in st) && b.consumed && b.moved_start==MOVED_SEVERAL && b.moved_end==0
      && st.unwinds.len()==1 && f.kind==FINDING_BORROWED_MOVE && f.start==40 && f.end==41
      && f.name==9 && f.binding_start==20 && f.binding_end==21 && f.use_start==40 && f.use_end==41
}
fn test_nonowner()->bool {
    let mut ck=fixture_ck(false,false);let mut st=fixture_state(LIN_YES,DROP_NO,false);
    selected_name_argument(inout ck,inout st,0,true,P_SINK,P_IN);
    !st.ok && old_unchanged(in st) && !bound_at(in st,2).consumed && st.unwinds.len()==0
}
fn main()->i32 {
    if !test_own(LIN_YES,DROP_NO,true) {return 11;}
    if !test_own(LIN_YES,DROP_NO,false) {return 12;}
    if !test_own(LIN_NO,DROP_YES,true) {return 13;}
    if !test_own(LIN_NO,DROP_YES,false) {return 14;}
    if !test_borrow() {return 15;}
    if !test_prior() {return 16;}
    if !test_borrowed_move() {return 17;}
    if !test_nonowner() {return 18;}
    42
}
```

## Public source controls

The positive and later moved-place negative reproduce the exact
linear Sink source controls from CallSummaryPublicReplay.md. All bytes
are included here, independent of other proof branches. The borrowed
negative separately exercises actual public E0305. These public controls
establish observable acceptance and diagnostics, not a captured Bound table.

### PublicSink.ves

```vesper
linear struct Token { value: u8 } fn consume(sink x: Token) -> u8 { let Token { value } = x; value } fn relay(sink t: Token) -> u8 { consume(sink t) } fn main() -> i32 { let t = Token { value: 42 }; wrapping_i32(relay(sink t)) }
```

### PublicMoved.ves

```vesper
linear struct Token { value: u8 } fn consume(sink x: Token) -> u8 { let Token { value } = x; value } fn main() -> i32 { let t = Token { value: 42 }; let a = consume(sink t); wrapping_i32(a +% consume(sink t)) }
```

### PublicBorrowed.ves

```vesper
linear struct Token { value: u8 } fn consume(sink x: Token) -> u8 { let Token { value } = x; value } fn bad(in x: Token) -> u8 { consume(sink x) } fn main() -> i32 { let t = Token { value: 42 }; let a = bad(in t); let b = consume(sink t); wrapping_i32(a +% b) }
```
