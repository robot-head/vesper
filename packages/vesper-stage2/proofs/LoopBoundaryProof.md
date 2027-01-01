# Actual loop-edge ownership and custody transfer

This proof follows the actual Stage 2 [linear checker](../src/linear.ves)
`leave_loop` and `check_live` source. A dead path is left unchanged.
An active path pops the innermost loop frame; a first break installs
the current ownership snapshot as its exit, and a later break joins
the current snapshot into that exit. The frame is pushed back and
the path is marked dead. Exhaustive stream exits use a separate
first-fault reporter.

On a back edge the source examines the current child rows. It retains
nonpending live children in the head custody table. A newly attached
non-Scope child requests a revisit; an unchanged table or Scope child
does not set a new revisit flag. A loop that may skip also attaches
those children to its exit custody. The source then compares the
tracked outer binding entry and current packed ownership states:
a moved or split exit following a distinct known entry is a reuse
diagnostic for a required binding and a moved-place diagnostic for a
nonrequired binding.

The local debt checker scans child escapes before local linear
obligations. An escaping child's pending origin is the captured
binding, whereas an ordinary live child uses its owner. A required
local whose actual state still owes a value reports a leaked binding.
Existing diagnostics are preserved by the source reporter.

## Scope and premises

* The actual Lc, NurseryLoans and Ex storage-field projections retain
  every field observed by these functions, with actual Lp, Lb,
  Snapshot, ChildLoan, Part and LinearFault rows. The caller supplies
  aligned valid lexical slots, corresponding loop frame head/exit
  state, resolved child owner/capture identities, valid part rows and
  a correct live/dead path flag. The selected top frame and the supplied
  snapshots concern this checker state, not a proof of the complete CFG.
* Ownership state and sequence fill codes have their actual packed
  representation. The array sizes, scanned offsets and row counts
  fit word lengths; interpreting a changed child count as an attachment
  requires that actual attachment's result. The head attachment theorem
  quantifies the actual completed fuelled `attach_child` result; the
  revisit and may-skip continuation theorems characterize the actual
  following source blocks. Part-chain traversal and arbitrary
  attachment completion remain separate premises.
* The back-edge block theorems characterize actual moved/split
  diagnostic selection, required/nonrequired report routing and finite
  index advance/finish. The local scan theorems describe its actual
  advance, debt report and origin selection after the source escape
  decision. Finite replay controls exercise the other actual entry,
  gate and refusal cases. They do not prove arbitrary full-loop
  iteration, termination, all source path alignment, or complete
  ownership checking.
* The four separate proof modules use the identical production
  declarations and different observation entry points. No theorem
  of complete `walk_loop`, scheduler interleavings, control-flow
  construction or arbitrary memory safety is claimed.

## Exact source closure

Copy these unchanged production declarations in order.

1. From linear.ves: `NONE32`, `NONE64`; from
   [drain.ves](../../vesper-check-data/src/drain.ves):
   `FILL_UNKNOWN`, `FILL_EMPTY`, `FILL_LIMIT`,
   `FILL_SHIFT`, `STATE_MASK`.
2. From [linear_transfer.ves](../src/linear_transfer.ves): `Own`;
   from [cut_transfer.ves](../src/cut_transfer.ves): `ArgumentLoan`;
   from linear.ves: `BindingKind`, `Lb`, `ChildLoan`,
   `LinearCode`, `LinearFault`, `Snapshot`.
3. Define the NurseryLoans projection below. From linear.ves:
   `Part`, `ChildAccess`, `Lp`; define the Ex and Lc
   projections as below.
4. From linear.ves: `no_fault`, `binding`, `report`;
   from drain.ves: `pack_fill`, `packed_state`, `packed_fill`,
   `join_fill`; from linear_transfer.ves: `join_states`;
   from linear.ves: `attach_child`, `snapshot`, `restore`,
   `join_into`, `join_paths`, `merge`.
5. From linear_transfer.ves: `state_debt`; from linear.ves:
   `owed`, `field_state`, `child_live`, `check_live`,
   `report_stream_control`, `leave_loop`.

```vesper
struct NurseryLoans { active: ChunkSeq[ChildLoan] }

copy struct Ex { s0: u64, s1: u64 }

struct Lc {
    loops: ChunkSeq[Lp],
    parts: ChunkSeq[Part],
    env: ChunkSeq[Lb],
    nursery: NurseryLoans,
    fault: LinearFault,
    func: u32,
    sequence_probe: bool,
    dead: bool,
}
```

| Source | Blob SHA |
| --- | --- |
| linear.ves | dcf4a44ff3a11017c41a5269554b1f66cc59a763 |
| drain.ves | e074062fb49fe9a4553cd19806911335c0297614 |
| linear_transfer.ves | 99f33982c0af48986205563240ff1ef87d719618 |
| cut_transfer.ves | 2420d713e721b5c72972be30aab76200289b7f2a |

Append the executable fixture below. Expected: the source checks and
returns 42 in the evaluator, JIT and Linux native executable.

```vesper
const EXIT_CASES:u64=10;
const BACK_CASES:u64=9;
const CUSTODY_CASES:u64=9;
const LIVE_CASES:u64=8;

fn lb(name:u32,state:u64,required:bool,tracked:bool)->Lb {
    Lb {name,owner_type:44,continuation:false,tracked,stream:false,strict_linear:false,required,region:false,ty:7,kind:BindingKind::Owned,lent:false,state,fill:2,s0:widen_u64(name),s1:widen_u64(name)+%1}
}
fn loan(owner:u64,pending:u64,capture:u64,member:u32,kind:u8)->ChildLoan {
    ChildLoan {owner,pending,member,loan:ArgumentLoan{binding:capture,start:9,count:2,exclusive:true,kind}}
}
fn shell()->Lc {
    let mut lc=Lc{env:ChunkSeq::new[Lb](),parts:ChunkSeq::new[Part](),loops:ChunkSeq::new[Lp](),nursery:NurseryLoans{active:ChunkSeq::new[ChildLoan]()},fault:no_fault(),func:77,sequence_probe:false,dead:false};
    lc.env.push(lb(10,Own::Live,true,true));lc.env.push(lb(11,Own::Live,false,true));lc.env.push(lb(12,Own::Moved,true,true));lc
}
fn blank()->Snapshot {Snapshot{states:ChunkSeq::new[u64](),children:ChunkSeq::new[ChildLoan]()}}
fn loop_frame(outer:u64,entry:u64,initial_exit:u64,has:bool,may:bool,must:bool)->Lp {
    let mut h=blank();let mut e=blank();
    h.states.push(pack_fill(entry,2));e.states.push(pack_fill(initial_exit,4));
    if outer>1 {h.states.push(pack_fill(Own::Live,2));e.states.push(pack_fill(Own::Live,4));}
    Lp{outer,head:h,exit:e,has_exit:has,may_skip:may,revisit:false,must_exhaust:must}
}
fn first_state(in s:Snapshot)->u64 {packed_state(s.states.try_get(0).unwrap_or(Own::Unknown))}
fn child_owner(in s:Snapshot)->u64 {
    match s.children.try_get(0) {Some(item)=>item.owner,None=>NONE64}
}
fn exit_observe(c:u64)->bool {
    let mut lc=shell();
    let at=Ex{s0:100,s1:110};
    if c==0 {lc.dead=true;}
    if c==1 {leave_loop(inout lc,true,at);return lc.dead&&lc.loops.len()==0;}
    if c==2 {let _=lc.env.try_set(2,lb(12,Own::Live,true,true));}
    if c==5 {let _=lc.env.try_set(0,lb(10,Own::Moved,true,true));}
    if c==7 {lc.fault=LinearFault{code:LinearCode::GuardAccess,name:99,owner_type:0,s0:300,s1:310,func:88};}
    if c==6 {let lower=loop_frame(1,Own::Live,Own::Live,false,false,false);lc.loops.push(sink lower);}
    if c==8 {lc.sequence_probe=true;}
    if c==9 {lc.nursery.active.push(loan(0,0,1,NONE32,ChildAccess::Read));}
    let frame=loop_frame(2,Own::Live,Own::Live,c==4||c==5,false,c==2||c==7||c==8);
    lc.loops.push(sink frame);
    leave_loop(inout lc,true,at);
    let Some(found)=lc.loops.pop() else{return false;};
    if c==0 {return lc.dead&&!found.has_exit&&lc.fault.code==LinearCode::None;}
    if c==2 {return lc.dead&&found.has_exit&&lc.fault.code==LinearCode::StreamExit&&lc.fault.name==NONE32&&lc.fault.s0==100&&lc.fault.s1==110;}
    if c==3 {return lc.dead&&found.has_exit&&first_state(in found.exit)==Own::Live&&packed_fill(found.exit.states.try_get(0).unwrap_or(0))==2;}
    if c==4 {return lc.dead&&found.has_exit&&packed_fill(found.exit.states.try_get(0).unwrap_or(0))==4;}
    if c==5 {return lc.dead&&lc.fault.code==LinearCode::Merged&&first_state(in found.exit)==Own::Unknown;}
    if c==6 {let Some(bottom)=lc.loops.pop() else{return false;};return lc.dead&&found.outer==2&&bottom.outer==1;}
    if c==8 {return lc.fault.code==LinearCode::StreamExit&&lc.fault.s0==100;}
    if c==9 {return found.has_exit&&found.exit.children.len()==1&&child_owner(in found.exit)==0;}
    lc.fault.code==LinearCode::GuardAccess&&lc.fault.name==99&&lc.fault.s0==300
}
fn back_observe(c:u64)->bool {
    let mut lc=shell();
    let current:u64=if c==4 {Own::Unknown}else if c==5 {Own::Live}else if c==6 {Own::FirstSplit}else{Own::Moved};
    let required=c!=1;
    let tracked=c!=3;
    let _=lc.env.try_set(0,lb(10,current,required,tracked));
    if c==7 {lc.sequence_probe=true;}
    if c==8 {let _=lc.env.try_set(2,lb(12,Own::Live,true,true));}
    let frame=loop_frame(2,if c==2 {Own::Unknown}else{Own::Live},Own::Live,false,false,false);
    lc.loops.push(sink frame);
    leave_loop(inout lc,false,Ex{s0:200,s1:210});
    let Some(found)=lc.loops.pop() else{return false;};
    if !lc.dead||found.has_exit||found.revisit{return false;}
    let expected:u8=if c==0||c==6 {LinearCode::Reused}else if c==1 {LinearCode::MovedPlace}else if c==8 {LinearCode::Leaked}else{LinearCode::None};
    if lc.fault.code!=expected{return false;}
    if c==0||c==1||c==6 {return lc.fault.name==10&&lc.fault.owner_type==44&&lc.fault.s0==10&&lc.fault.s1==11;}
    if c==8 {return lc.fault.name==12;}
    true
}
fn custody_observe(c:u64)->bool {
    let mut lc=shell();
    if c==4 {let _=lc.env.try_set(0,lb(10,Own::Moved,true,true));}
    if c==5||c==6 {
        let _=lc.env.try_set(0,lb(10,Own::FirstSplit,true,true));
        lc.parts.push(Part{name:7,child:if c==5 {Own::Moved}else{Own::Live},tail:Own::Moved,owed:true});
    }
    let item=loan(0,if c==3 {3}else{0},1,if c==5||c==6 {7}else{NONE32},if c==1||c==8 {ChildAccess::Scope}else{ChildAccess::Write});
    lc.nursery.active.push(item);
    let mut frame=loop_frame(2,if c==4 {Own::Moved}else if c==5||c==6 {Own::FirstSplit}else{Own::Live},Own::Live,false,c==0||c==1||c==2||c==7,false);
    if c==2 {frame.head.children.push(item);}
    if c==8 {frame.revisit=true;}
    lc.loops.push(sink frame);
    leave_loop(inout lc,false,Ex{s0:300,s1:310});
    let Some(found)=lc.loops.pop() else{return false;};
    if !lc.dead||lc.fault.code!=LinearCode::None{return false;}
    let added=c==0||c==1||c==2||c==6||c==7||c==8;
    let revisit=c==0||c==6||c==7||c==8;
    let exit_added=c==0||c==1||c==2||c==7;
    if (found.head.children.len()==1)!=added||found.revisit!=revisit||(found.exit.children.len()==1)!=exit_added{return false;}
    if added&&child_owner(in found.head)!=0{return false;}
    if exit_added&&child_owner(in found.exit)!=0{return false;}
    true
}
fn live_observe(c:u64)->bool {
    let mut lc=shell();
    if c==0||c==1||c==2||c==6 {let _=lc.env.try_set(2,lb(12,Own::Live,true,true));}
    if c==1 {lc.nursery.active.push(loan(0,0,2,NONE32,ChildAccess::Write));}
    if c==2 {lc.nursery.active.push(loan(99,3,2,NONE32,ChildAccess::Read));}
    if c==3 {lc.nursery.active.push(loan(2,0,2,NONE32,ChildAccess::Read));}
    if c==4 {let _=lc.env.try_set(0,lb(10,Own::Moved,true,true));lc.nursery.active.push(loan(0,0,2,NONE32,ChildAccess::Read));}
    if c==5 {let _=lc.env.try_set(2,lb(12,Own::Live,false,true));}
    if c==6 {lc.fault=LinearFault{code:LinearCode::GuardAccess,name:99,owner_type:0,s0:300,s1:310,func:88};}
    if c==7 {let _=lc.env.try_set(2,lb(12,Own::FirstSplit,true,true));lc.parts.push(Part{name:7,child:Own::Moved,tail:Own::Moved,owed:false});}
    check_live(inout lc,2);
    let expected:u8=if c==0 {LinearCode::Leaked}else if c==1||c==2 {LinearCode::ChildEscape}else if c==6 {LinearCode::GuardAccess}else{LinearCode::None};
    if lc.fault.code!=expected{return false;}
    if c==0||c==2 {return lc.fault.name==12&&lc.fault.s0==12;}
    if c==1 {return lc.fault.name==10&&lc.fault.s0==10;}
    if c==6 {return lc.fault.name==99&&lc.fault.s0==300;}
    true
}
fn main()->i32 {
    for c in 0..EXIT_CASES {if !exit_observe(c){return wrapping_i32(c+%1);}}
    for c in 0..BACK_CASES {if !back_observe(c){return wrapping_i32(c+%15);}}
    for c in 0..CUSTODY_CASES {if !custody_observe(c){return wrapping_i32(c+%30);}}
    for c in 0..LIVE_CASES {if !live_observe(c){return wrapping_i32(c+%50);}}
    42
}
```

## Separate kernel fixtures

For each independent source module retain the same exact source
closure and fixture helper declarations. Keep only the indicated
observation function and its loop in main; remove the other three
observation functions and their loops. Each standalone source must
check and return 42 in evaluator, JIT and native execution. Emit
the exact Lean module under the indicated name, compile it with pinned
Lean and check the corresponding proof on its module search path.
Do not import the four modules simultaneously, since their emitted
Vesper names coincide. The named replay fuel applies to finite
observations; source-step statements quantify remaining fuel.
All axiom inspections must report only standard Lean axioms.

| Retain observation | Emitted module | Proof |
| --- | --- | --- |
| exit_observe | LoopExitExtract.lean | [LoopExitProof.lean](LoopExitProof.lean) |
| back_observe | LoopBackExtract.lean | [LoopBackEdgeProof.lean](LoopBackEdgeProof.lean) |
| custody_observe | LoopCustodyExtract.lean | [LoopCustodyProof.lean](LoopCustodyProof.lean) |
| live_observe | LoopLiveExtract.lean | [LoopScopeDebtProof.lean](LoopScopeDebtProof.lean) |

## Actual source mutation controls

The rows below independently change actual production declarations.
Each must fail the full native fixture with its indicated status. For
the kernel replay subset (dead gate, join existing, required code), emit the independently mutated corresponding
split source and verify that the indicated finite observation becomes
some false rather than some true at the named replay fuel.

| Mutation | Observation | Case | Expected full native exit |
| --- | --- | ---: | ---: |
| dead gate | `exit_observe` | 0 | 1 |
| mark dead | `exit_observe` | 1 | 2 |
| must exhaust | `exit_observe` | 2 | 3 |
| skip check live | `back_observe` | 8 | 23 |
| first exit | `exit_observe` | 3 | 3 |
| join existing | `exit_observe` | 4 | 5 |
| pending gate | `custody_observe` | 3 | 33 |
| live gate | `custody_observe` | 4 | 34 |
| duplicate revisit | `custody_observe` | 2 | 32 |
| scope revisit | `custody_observe` | 1 | 31 |
| may skip | `custody_observe` | 6 | 36 |
| tracked gate | `back_observe` | 3 | 18 |
| unknown entry | `back_observe` | 2 | 17 |
| exit move | `back_observe` | 4 | 19 |
| split move | `back_observe` | 6 | 21 |
| required code | `back_observe` | 0 | 15 |
| escape origin | `live_observe` | 1 | 51 |
| escape pending | `live_observe` | 1 | 51 |
| local debt | `live_observe` | 0 | 23 |
| stream first fault | `exit_observe` | 7 | 8 |
| stream span | `exit_observe` | 2 | 3 |

* **dead gate**: replace `if lc.dead { return; } match lc.loops.pop()` with `if false { return; } match lc.loops.pop()` (whitespace normalized).
* **mark dead**: replace ` lc.dead = true; }` with ` lc.dead = false; }` (whitespace normalized).
* **must exhaust**: replace `if to_exit && frame.must_exhaust` with `if false` (whitespace normalized).
* **skip check live**: replace `check_live(inout lc, frame.outer);` with `let ignored = frame.outer;` (whitespace normalized).
* **first exit**: replace `frame.has_exit = true;` with `frame.has_exit = false;` (whitespace normalized).
* **join existing**: replace `if frame.has_exit {` with `if false {` (whitespace normalized).
* **pending gate**: replace `if child.pending == 0 && child_live(in lc, child)` with `if child_live(in lc, child)` (whitespace normalized).
* **live gate**: replace `if child.pending == 0 && child_live(in lc, child)` with `if child.pending == 0` (whitespace normalized).
* **duplicate revisit**: replace `if count != frame.head.children.len() && child.loan.kind != ChildAccess::Scope` with `if child.loan.kind != ChildAccess::Scope` (whitespace normalized).
* **scope revisit**: replace `&& child.loan.kind != ChildAccess::Scope` with `&& true` (whitespace normalized).
* **may skip**: replace `if frame.may_skip {` with `if true {` (whitespace normalized).
* **tracked gate**: replace `if b.tracked && entry != exit` with `if entry != exit` (whitespace normalized).
* **unknown entry**: replace `&& entry != Own::Unknown` with `&& true` (whitespace normalized).
* **exit move**: replace `&& (exit == Own::Moved || exit >= Own::FirstSplit)` with `&& true` (whitespace normalized).
* **split move**: replace `(exit == Own::Moved || exit >= Own::FirstSplit)` with `(exit == Own::Moved)` (whitespace normalized).
* **required code**: replace `if b.required { LinearCode::Reused` with `if false { LinearCode::Reused` (whitespace normalized).
* **escape origin**: replace `if item.pending == 0 { item.owner` with `if false { item.owner` (whitespace normalized).
* **escape pending**: replace `(item.pending != 0 || (item.owner < from && child_live(in lc, item)))` with `(item.pending != 0 && (item.owner < from && child_live(in lc, item)))` (whitespace normalized).
* **local debt**: replace `if b.required && owed(in lc, b.state)` with `if false` (whitespace normalized).
* **stream first fault**: replace `if lc.fault.code == LinearCode::None { lc.fault = LinearFault { code, name: NONE32,` with `if true { lc.fault = LinearFault { code, name: NONE32,` (whitespace normalized).
* **stream span**: replace `s0: at.s0, s1: at.s1,` with `s0: at.s1, s1: at.s0,` (whitespace normalized).

## Public source controls

The valid consumed-break and consumed-continue programs should
return 42; a local leaked at either jump should be rejected with
E0302, and an outer linear binding moved on a repeating edge with
E0312 and the associated E0302 exhaustion diagnostic. These are
separate public checker controls, not universal theorems about
source loops.

### break consumed

Expected: 42.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
pub fn main()->u64 {
    let mut result=0u64;
    loop { let t=Ticket{id:42}; result=redeem(sink t); break; }
    result
}
```

### continue consumed

Expected: 42.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
pub fn main()->u64 {
    let mut result=0u64;
    for i in 0..2 { let t=Ticket{id:21}; result=result+%redeem(sink t); continue; }
    result
}
```

### break leak

Expected: E0302.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
pub fn main()->u64 {
    loop {let t=Ticket{id:42}; break;}
    42
}
```

### backedge move

Expected: E0312 and E0302.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
pub fn main()->u64 {
    let t=Ticket{id:21};let mut result=0u64;
    for i in 0..2 {result=result+%redeem(sink t);}
    result
}
```

### continue leak

Expected: E0302.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
pub fn main()->u64 {
    for i in 0..2 {let t=Ticket{id:21};continue;}
    42
}
```
