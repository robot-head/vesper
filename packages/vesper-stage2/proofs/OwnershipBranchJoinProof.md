# Actual ownership snapshot and branch-state joins

The Stage 2 [linear ownership checker](../src/linear.ves) takes an
ownership snapshot over a lexical prefix. It stores each binding's
packed ownership state and sequence-fill bound, plus pending child
loans and child loans whose owner is inside the prefix. Restoring a
snapshot replaces the active child table, applies the saved packed
words to existing binding rows, and preserves the other row fields.
The emitted restore step uses the actual bounds-checked array update;
a missing destination is not inserted.

The branch join combines child custody using the actual attachment
primitive. For unequal packed words it computes the ownership decision
from the row's required, stream and tracked properties and combines
the fill bounds. Unknown fill absorbs a known bound; two known bounds
combine by maximum. A required mismatch between two known distinct
states reports a diagnostic. Same states, unknown state participation,
stream moves and tracked nonrequired moves have distinct rules. The
report function preserves the first fault and suppresses noniteration
faults during the sequence probe.

The merge wrapper discards noncontinuing paths: two dead arms remain
dead, a surviving second arm is retained, a surviving first arm is
restored, and two continuing arms use actual snapshot, join and
restore operations. The proof relates these actual source decisions
to their emitted Lean terms; it does not alter the checker.

## Scope and premises

* The actual storage layout retained below is a projection of Lc and
  NurseryLoans; the source bodies and the retained row definitions
  are unchanged. Binding indexes, child owner IDs and lexical prefix
  bounds are supplied by the caller. Ordinary pure loop representations
  can be partial; the concrete observations and source-step theorems
  use the extracted finite fuel representation.
* Ownership states are the actual source codes or valid split-state
  indexes, represented within the low 48 bits of a word. Fill codes
  are valid sequence bounds (unknown or the encoded upper bound),
  within the high 16 bits. The proof provides exact emitted packing
  and extraction expressions and finite packed roundtrip controls,
  not an arbitrary source partition or universal sequence length
  theorem. Array lengths and advanced indexes fit in words.
* The snapshot and restore loop-step statements describe the actual
  emitted append, termination and bounds-checked row update under
  explicit row and fuel premises. The join-state and report statements
  cover the actual per-row decision and the actual join-loop terminal
  block. The join's child union and row-scan composition are exercised
  by finite concrete source controls. No universal full-table join,
  arbitrary scheduler interleaving or complete source CFG theorem is
  implied.
* The merge wrapper equations characterize the four combinations
  of dead/live flags using the actual source operations; they do not
  establish how arbitrary source expressions compute the flags,
  whether all executions reach a branch join, or complete alias,
  ownership or scheduler soundness.

## Exact source closure

Copy these production declarations in the given order.

1. From linear.ves: `NONE32`, `NONE64`.
2. From [drain.ves](../../vesper-check-data/src/drain.ves):
   `FILL_UNKNOWN`, `FILL_EMPTY`, `FILL_LIMIT`,
   `FILL_SHIFT`, `STATE_MASK`.
3. From [linear_transfer.ves](../src/linear_transfer.ves):
   `Own`; from [cut_transfer.ves](../src/cut_transfer.ves):
   `ArgumentLoan`; from linear.ves: `BindingKind`, `Lb`,
   `ChildLoan`, `LinearCode`, `LinearFault`, `Snapshot`.
4. Use the following storage-field projections.
5. From linear.ves: `no_fault`, `binding`, `report`;
   from drain.ves: `pack_fill`, `packed_state`, `packed_fill`,
   `join_fill`; from linear_transfer.ves: `join_states`;
   from linear.ves: `attach_child`, `snapshot`, `restore`,
   `join_into`, `join_paths`, `merge`.

```vesper
struct NurseryLoans { active: ChunkSeq[ChildLoan] }

struct Lc {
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

Append the following executable observations. The complete native
fixture must check and return 42 in the evaluator, JIT and native
executable.

```vesper
const PACK_CASES:u64=7;
const SNAP_CASES:u64=7;
const JOIN_CASES:u64=16;
const MERGE_CASES:u64=7;

fn b(name:u32,state:u64,fill:u64,required:bool,stream:bool,tracked:bool)->Lb {
    Lb {name,owner_type:44,continuation:false,tracked,stream,strict_linear:false,required,region:false,ty:7,kind:BindingKind::Owned,lent:false,state,fill,s0:widen_u64(name),s1:widen_u64(name)+%1}
}
fn child(owner:u64,pending:u64)->ChildLoan {
    ChildLoan {owner,member:NONE32,pending,loan:ArgumentLoan{binding:8,start:9,count:2,exclusive:true,kind:1}}
}
fn shell()->Lc {
    let mut lc=Lc{env:ChunkSeq::new[Lb](),nursery:NurseryLoans{active:ChunkSeq::new[ChildLoan]()},fault:no_fault(),func:77,sequence_probe:false,dead:false};
    lc.env.push(b(10,Own::Live,2,true,false,true));
    lc.env.push(b(11,Own::Moved,4,true,false,true));
    lc.env.push(b(12,Own::FirstSplit,3,false,false,true));
    lc
}
fn empty_snapshot()->Snapshot {
    Snapshot {states:ChunkSeq::new[u64](),children:ChunkSeq::new[ChildLoan]()}
}
fn word(in s:Snapshot,i:u64)->u64 {s.states.try_get(i).unwrap_or(NONE64)}
fn owner(in items:ChunkSeq[ChildLoan],i:u64)->u64 {
    match items.try_get(i) {Some(row)=>row.owner,None=>NONE64}
}
fn pack_observe(c:u64)->bool {
    if c==0 { return packed_state(pack_fill(Own::FirstSplit,7))==Own::FirstSplit; }
    if c==1 { return packed_fill(pack_fill(Own::Moved,31))==31; }
    if c==2 { return packed_state(pack_fill(STATE_MASK,65535))==STATE_MASK && packed_fill(pack_fill(STATE_MASK,65535))==65535; }
    if c==3 { return join_fill(0,5)==0 && join_fill(5,0)==0; }
    if c==4 { return join_fill(2,5)==5 && join_fill(5,2)==5; }
    if c==5 { return join_fill(4,4)==4; }
    packed_state(pack_fill(NONE64,2))==STATE_MASK && packed_fill(pack_fill(NONE64,2))==2 && packed_fill(pack_fill(Own::Live,65536))==0
}
fn snap_observe(c:u64)->bool {
    let mut lc=shell();
    lc.nursery.active.push(child(0,0)); lc.nursery.active.push(child(1,0)); lc.nursery.active.push(child(2,0)); lc.nursery.active.push(child(99,3));
    let n:u64=if c==2 {0}else if c==3 {4}else {2};
    let snap=snapshot(in lc,n);
    if c==0 {return snap.states.len()==2 && word(in snap,0)==pack_fill(Own::Live,2) && word(in snap,1)==pack_fill(Own::Moved,4);}
    if c==1 {return snap.children.len()==3 && owner(in snap.children,0)==0 && owner(in snap.children,1)==1 && owner(in snap.children,2)==99;}
    if c==2 {return snap.states.len()==0 && snap.children.len()==1 && owner(in snap.children,0)==99;}
    if c==3 {return snap.states.len()==4 && word(in snap,3)==pack_fill(Own::Unknown,FILL_UNKNOWN);}
    let mut saved=empty_snapshot();
    saved.states.push(pack_fill(Own::Moved,5)); saved.states.push(pack_fill(Own::Live,1));
    saved.children.push(child(7,1));
    if c==6 { saved.states.push(pack_fill(Own::Unknown,0));saved.states.push(pack_fill(Own::Live,7)); }
    restore(inout lc,in saved);
    if c==4 {let v=binding(in lc,0);let w=binding(in lc,1);return v.state==Own::Moved && v.fill==5 && w.state==Own::Live && w.fill==1 && v.name==10 && v.owner_type==44 && v.s0==10 && binding(in lc,2).state==Own::FirstSplit;}
    if c==5 {return lc.nursery.active.len()==1 && owner(in lc.nursery.active,0)==7;}
    lc.env.len()==3 && binding(in lc,2).state==Own::Unknown
}
fn join_observe(c:u64)->bool {
    let mut lc=shell();
    let mut left=empty_snapshot(); let mut right=empty_snapshot();
    let a:u64=if c==4||c==5 {Own::Unknown}else{Own::Live};
    let z:u64=if c==0||c==1||c==2||c==12||c==13 {a}else{Own::Moved};
    let af:u64=if c==2 {0}else{2};
    let bf:u64=if c==0||c==12||c==13 {2}else{5};
    let req=c!=5 && c!=6 && c!=7;
    let _=lc.env.try_set(0,b(10,a,af,req,c==5,c!=7));
    left.states.push(pack_fill(a,af));
    if c!=8 {right.states.push(pack_fill(z,bf));}
    if c==9||c==15 {lc.sequence_probe=true;}
    if c==10 {let prior=binding(in lc,1);report(inout lc,LinearCode::Leaked,prior);}
    if c==11 {left.states.push(pack_fill(Own::Live,2));right.states.push(pack_fill(Own::Moved,3));}
    if c==12 || c==13 {left.children.push(child(0,0));right.children.push(child(0,0));right.children.push(child(1,0));}
    if c==13 {right.children.push(child(1,1));}
    if c==10||c==14 {join_paths(inout lc,inout left,in right,LinearCode::Reused);}
    else if c==15 {join_paths(inout lc,inout left,in right,LinearCode::IterationLoan);}
    else {join_into(inout lc,inout left,in right);}
    let row=word(in left,0);
    let expected_state:u64=if c==0||c==1||c==2||c==12||c==13 {a}
        else if c==5||c==6 {Own::Moved}else{Own::Unknown};
    let expected_fill:u64=if c==2||c==8 {0}else if c==0||c==12||c==13 {2}else{5};
    let expected_fault:u8=if c==3||c==11 {LinearCode::Merged}else if c==10 {LinearCode::Leaked}else if c==14 {LinearCode::Reused}else if c==15 {LinearCode::IterationLoan}else{LinearCode::None};
    if packed_state(row)!=expected_state||packed_fill(row)!=expected_fill||lc.fault.code!=expected_fault{return false;}
    if c==3||c==11||c==14||c==15 {if lc.fault.name!=10||lc.fault.owner_type!=44||lc.fault.s0!=10||lc.fault.s1!=11||lc.fault.func!=77{return false;}}
    if c==10&&lc.fault.name!=11{return false;}
    if c==11&&packed_state(word(in left,1))!=Own::Unknown{return false;}
    if c==12 {return left.children.len()==2&&owner(in left.children,0)==0&&owner(in left.children,1)==1;}
    if c==13 {return left.children.len()==3&&owner(in left.children,2)==1;}
    binding(in lc,0).state==a
}
fn merge_observe(c:u64)->bool {
    let mut lc=shell();
    let mut prior=empty_snapshot();
    prior.states.push(pack_fill(if c==4 {Own::Moved}else{Own::Live},4));
    prior.states.push(pack_fill(Own::Moved,2));
    prior.children.push(child(0,0));
    lc.nursery.active.push(child(1,0));
    if c==0||c==2 {lc.dead=true;}
    let first_dead=c==0||c==1;
    merge(inout lc,inout prior,first_dead,2);
    if c==0 {return lc.dead && binding(in lc,0).fill==2&&owner(in lc.nursery.active,0)==1;}
    if c==1 {return !lc.dead && binding(in lc,0).fill==2&&owner(in lc.nursery.active,0)==1;}
    if c==2 {return !lc.dead && binding(in lc,0).fill==4&&owner(in lc.nursery.active,0)==0;}
    if c==4 {return lc.fault.code==LinearCode::Merged && binding(in lc,0).state==Own::Unknown;}
    if c==5 {return lc.nursery.active.len()==2&&owner(in lc.nursery.active,0)==0&&owner(in lc.nursery.active,1)==1;}
    if c==6 {return binding(in lc,2).state==Own::FirstSplit&&binding(in lc,2).fill==3;}
    !lc.dead&&binding(in lc,0).fill==4&&binding(in lc,1).fill==4&&packed_fill(word(in prior,0))==4
}
fn main()->i32 {
    for c in 0..PACK_CASES {if !pack_observe(c){return wrapping_i32(c+%1);}}
    for c in 0..SNAP_CASES {if !snap_observe(c){return wrapping_i32(c+%10);}}
    for c in 0..JOIN_CASES {if !join_observe(c){return wrapping_i32(c+%20);}}
    for c in 0..MERGE_CASES {if !merge_observe(c){return wrapping_i32(c+%60);}}
    42
}
```

## Independent kernel projections

Use the same production closure and common fixture helper declarations
for each of the following separate source modules. Only remove the
listed observation functions and their corresponding main loops.
The three fixtures must check and return 42 in the evaluator, JIT
and native executable. Each emitted Lean module is unchanged; compile
and check its corresponding proof separately (not as simultaneous
imports, since the emitter uses the same Vesper namespace).
The named replay fuel applies to the finite observations; source
step theorems quantify their remaining fuel. All axiom inspections
must contain only standard Lean axioms, never sorryAx.

| Keep observations | Remove observations | Emitted module | Proof |
| --- | --- | --- | --- |
| pack, snap | join, merge | OwnershipSnapshotExtract.lean | [OwnershipSnapshotProof.lean](OwnershipSnapshotProof.lean) |
| join | pack, snap, merge | OwnershipJoinOnlyExtract.lean | [OwnershipBranchJoinProof.lean](OwnershipBranchJoinProof.lean) |
| merge | pack, snap, join | OwnershipMergeOnlyExtract.lean | [OwnershipMergeProof.lean](OwnershipMergeProof.lean) |

## Actual source mutation controls

Apply each change separately to the actual production declaration
before extraction. All mutants must fail the complete native fixture
with the indicated status. The kernel replay subset (pack mask, fill unknown, snapshot pending, restore fill, join equal state, require mismatch, first fault, probe gate, skip children, both dead, first dead, restore survivor, restore join) also changes its corresponding observation in the separate source emission:
for pack observations the actual result changes from true to false;
for finite snapshot, join and merge observations it changes from
some true to some false at the named replay fuel.

| Mutation | Observation | Case | Expected native exit |
| --- | --- | ---: | ---: |
| pack mask | `pack_observe` | 6 | 7 |
| fill unknown | `pack_observe` | 3 | 4 |
| fill max | `pack_observe` | 4 | 5 |
| snapshot fill | `snap_observe` | 0 | 10 |
| snapshot pending | `snap_observe` | 1 | 11 |
| snapshot edge | `snap_observe` | 1 | 11 |
| restore children | `snap_observe` | 5 | 15 |
| restore fill | `snap_observe` | 4 | 14 |
| join equal state | `join_observe` | 1 | 21 |
| require mismatch | `join_observe` | 3 | 23 |
| stream moved | `join_observe` | 5 | 25 |
| tracked join | `join_observe` | 6 | 26 |
| first fault | `join_observe` | 10 | 30 |
| probe gate | `join_observe` | 9 | 29 |
| fault span | `join_observe` | 3 | 23 |
| skip children | `join_observe` | 12 | 32 |
| both dead | `merge_observe` | 0 | 60 |
| first dead | `merge_observe` | 1 | 61 |
| restore survivor | `merge_observe` | 2 | 62 |
| restore join | `merge_observe` | 3 | 63 |

* **pack mask**: replace `(state & STATE_MASK) | wrapping_shl_u64(fill, FILL_SHIFT)` with `state | wrapping_shl_u64(fill, FILL_SHIFT)` (whitespace normalized).
* **fill unknown**: replace `a == FILL_UNKNOWN || b == FILL_UNKNOWN` with `a == FILL_UNKNOWN && b == FILL_UNKNOWN` (whitespace normalized).
* **fill max**: replace `} else if a > b {` with `} else if a < b {` (whitespace normalized).
* **snapshot fill**: replace `states.push(pack_fill(b.state, b.fill));` with `states.push(pack_fill(b.state, 0));` (whitespace normalized).
* **snapshot pending**: replace `item.pending != 0 || item.owner < n` with `item.pending != 0 && item.owner < n` (whitespace normalized).
* **snapshot edge**: replace `item.owner < n` with `item.owner <= n` (whitespace normalized).
* **restore children**: replace ` lc.nursery.active.clear(); lc.nursery.active.extend` with ` lc.nursery.active.extend` (whitespace normalized).
* **restore fill**: replace `b.fill = packed_fill(word);` with `b.fill = 0;` (whitespace normalized).
* **join equal state**: replace `if a == b { continue;` with `if packed_state(a) == packed_state(b) { continue;` (whitespace normalized).
* **require mismatch**: replace `(Own::Unknown, a != Own::Unknown && b != Own::Unknown)` with `(Own::Unknown, false)` (whitespace normalized).
* **stream moved**: replace `else if stream && (a == Own::Moved || b == Own::Moved)` with `else if false` (whitespace normalized).
* **tracked join**: replace `else if tracked && a != Own::Unknown && b != Own::Unknown` with `else if false` (whitespace normalized).
* **first fault**: replace `if lc.fault.code == LinearCode::None {` with `if true {` (whitespace normalized).
* **probe gate**: replace `if lc.sequence_probe && code != LinearCode::IterationLoan {` with `if false {` (whitespace normalized).
* **fault span**: replace `s0: b.s0, s1: b.s1,` with `s0: b.s1, s1: b.s0,` (whitespace normalized).
* **skip children**: replace `attach_child(inout into.children, item);` with `let ignored = item;` (whitespace normalized).
* **both dead**: replace `if second_dead && first_dead {` with `if false {` (whitespace normalized).
* **first dead**: replace `if !first_dead { let now` with `if true { let now` (whitespace normalized).
* **restore survivor**: replace `restore(inout lc, in joined); lc.dead = false;` with `lc.dead = false;` (whitespace normalized).
* **restore join**: replace `join_into(inout lc, inout joined, in now); restore(inout lc, in joined);` with `join_into(inout lc, inout joined, in now);` (whitespace normalized).

## Public source controls

The valid two-branch consumption, surviving path and drained sequence
programs should return 42; the one-arm linear consumption and possible
undrained branch should produce E0309 and E0402 respectively. These
are public checker controls, not universal theorems about source
programs or the entire checking pipeline.

### branch drain

Expected: 42.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
fn use_ticket(in choose:bool)->u64 {let t=Ticket{id:42}; if choose {redeem(sink t)}else{redeem(sink t)}}
pub fn main()->u64 {use_ticket(true)}
```

### dead survivor

Expected: 42.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
fn use_ticket(in choose:bool)->u64 {let t=Ticket{id:42}; if choose {return redeem(sink t);} redeem(sink t)}
pub fn main()->u64 {use_ticket(false)}
```

### one arm

Expected: E0309.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
fn use_ticket(in choose:bool)->u64 {let t=Ticket{id:42}; if choose {redeem(sink t)}else{0}}
pub fn main()->u64 {use_ticket(true)}
```

### fill both drained

Expected: 42.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
fn work(in choose:bool)->u64 eff [Fail[RuntimeError]] {
    let mut q=ChunkSeq::new[Ticket]();
    let n=if choose {q.push(Ticket{id:42}); match q.pop() {Some(t)=>redeem(sink t),None=>0}}else{42};
    ChunkSeq::finish(sink q);
    n
}
pub fn main()->u64 { handle Fail[RuntimeError] in {work(true)} with {return x=>x,raise(e,k)=>0} }
```

### fill undrained arm

Expected: E0402.

```vesper
linear struct Ticket {id:u64}
fn redeem(sink t:Ticket)->u64 {let Ticket{id}=t; id}
fn work(in choose:bool)->u64 eff [Fail[RuntimeError]] {
    let mut q=ChunkSeq::new[Ticket]();
    if choose {q.push(Ticket{id:42});}
    ChunkSeq::finish(sink q);
    42
}
pub fn main()->u64 { handle Fail[RuntimeError] in {work(false)} with {return x=>x,raise(e,k)=>0} }
```
