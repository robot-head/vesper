# Source-linked region mark retirement and stale rows (Chapter 1)

`RewindMarkProof.lean` imports the normal Lean extraction of the exact compact
production source closure below, plus observation-only functions. The production
definitions are from:

- `packages/vesper-check-lower-input/src/rewind.ves`: `Mark`, `Allocated`,
  `Discarded`, `BlockFlow`, `clear_dead`, `shadow`, `same_name`, and `close_mark`.
- `packages/vesper-place-ir-lower/src/ast.ves`: `Ex`.
- `packages/vesper-check-data/src/util.ves`: `inc`.

Use the pinned Vesper compiler to check the Vesper fixture and emit the Lean
module `RewindMarkExtract.lean` (`vesper emit main.ves --emit lean -o
RewindMarkExtract.lean`), compile that module using Lean 4.37.1
(`lean -o RewindMarkExtract.olean RewindMarkExtract.lean`), and load
`RewindMarkProof.lean` with the emitted module on Lean's search path. The
observation entry point should return 42 under the evaluator, JIT, and native
execution. `#print axioms` should report only the ordinary Lean axioms. The
symbolic theorems use arbitrary fuel suffixes, and the concrete controls use
the named `replayFuel`.

## Scope and premises

The proof states actual emitted finite-fuel block equations, not a model that
replaces the implementation. Name equality requires two present equal names:
absent and present zero are distinct. The clear/shadow row equations apply to
the row supplied by the surrounding scan at its valid index. In normal use,
the arrays are valid representations of the `ChunkSeq` tables, lengths and
indices fit in 64 bits, the live count represents the number of live stale
rows, and the decrement (increment) operates on a nonzero (nonmaximum) count.
The equations state the actual modular decrement/increment. They do not
independently prove whole-table count coherence.

The mark scan selects the first live matching name; missing names and
exhausted scans return None without modifying state. The selected-row
commit equation changes only the mark's live bit at its index and returns
None; no allocation or stale-row retirement is performed. The selected-row
rewind equation clears that same mark's live bit and starts the allocation
scan. Only live allocations whose stored mark index equals that selected
column enter the discard branch. Given completion of the actual clear-dead
call, the emitted append block preserves the mark and allocation arrays,
takes the updated stale table and count, appends the exact current source
span/name with live=true, increments the count, and continues. The
exhausted allocation scan returns the selected mark and the resulting flow.
Shadow retirement clears the matching live mark and allocation rows in their
respective scans without changing their remaining fields. The separate
concrete controls check count coherence, duplicated stale-name replacement,
source spans, unaffected mark columns, absent/already-closed marks, and
repeated operations against the actual loops.

The normal lexical context supplies the correct resolved name and mark
indices; the repeated live-name fixture is deliberately a table stress case,
not a claim about well-scoped source. The commit controls use the newest
live checkpoint of their region. These equations do not prove
`mark_argument`, `check_order`, `check_writes`, arbitrary whole-scan
termination, allocator memory safety, or agreement of older-mark commit
semantics with a language-level LIFO rule. Neither the actual source
checker nor runtime behavior is changed.

## Reproducible controls

Create the standalone Vesper source below as `main.ves`. The full closure
contains the original source definitions without adapters. The observation
functions are proof fixtures only.

```vesper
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

copy struct Mark {
    name: u32,
    region: u32,
    after: u64,
    live: bool,
}

copy struct Allocated {
    name: u32,
    mark: u64,
    live: bool,
}

copy struct Discarded {
    name: u32,
    rewind: Ex,
    live: bool,
}

struct BlockFlow {
    marks: ChunkSeq[Mark],
    boxes: ChunkSeq[Allocated],
    dead: ChunkSeq[Discarded],
    live_dead: u64,
}

pub fn inc(value: u64) -> u64 {
    value +% 1
}

fn clear_dead(inout flow.{dead, live_dead}: BlockFlow, name: u32) {
    for i in 0..flow.dead.len() {
        let mut dead = match flow.dead.try_get(i) {
            Option::Some(row) => row,
            Option::None => continue,
        };
        if dead.live && dead.name == name {
            dead.live = false;
            let _ = flow.dead.try_set(i, dead);
            flow.live_dead = flow.live_dead -% 1;
        }
    }
}

fn shadow(inout flow: BlockFlow, name: u32) {
    clear_dead(inout flow, name);
    for i in 0..flow.marks.len() {
        let mut mark = match flow.marks.try_get(i) {
            Option::Some(row) => row,
            Option::None => continue,
        };
        if mark.live && mark.name == name {
            mark.live = false;
            let _ = flow.marks.try_set(i, mark);
        }
    }
    for i in 0..flow.boxes.len() {
        let mut tracked = match flow.boxes.try_get(i) {
            Option::Some(row) => row,
            Option::None => continue,
        };
        if tracked.live && tracked.name == name {
            tracked.live = false;
            let _ = flow.boxes.try_set(i, tracked);
        }
    }
}

fn same_name(a: Option[u32], b: Option[u32]) -> bool {
    a.is_some() && b.is_some() && a.unwrap_or(0) == b.unwrap_or(0)
}

fn close_mark(
    inout flow.{dead, live_dead, marks, boxes}: BlockFlow,
    value: Ex,
    name: Option[u32],
    discard: bool,
) -> Option[Mark] {
    let name = name?;
    for i in 0..flow.marks.len() {
        let mut mark = match flow.marks.try_get(i) {
            Option::Some(row) => row,
            Option::None => continue,
        };
        if mark.live && mark.name == name {
            mark.live = false;
            let _ = flow.marks.try_set(i, mark);
            // Committing retires the column without invalidating any handle.
            if !discard {
                return Option::None;
            }
            for j in 0..flow.boxes.len() {
                let tracked = match flow.boxes.try_get(j) {
                    Option::Some(row) => row,
                    Option::None => continue,
                };
                if tracked.live && tracked.mark == i {
                    clear_dead(inout flow, tracked.name);
                    flow.dead.push(Discarded { name: tracked.name, rewind: value, live: true });
                    flow.live_dead = inc(flow.live_dead);
                }
            }
            return Option::Some(mark);
        }
    }
    Option::None
}

const NAME_CASES:u64=5;
const SHADOW_CASES:u64=9;
const CLOSE_CASES:u64=15;
fn site(start:u64,stop:u64)->Ex {Ex{kind:11,s0:start,s1:stop,a:0,b:0,c:0,n:1,m:0,x:0}}
fn mark(name:u32,region:u32,after:u64,live:bool)->Mark {Mark{name,region,after,live}}
fn allocated(name:u32,idx:u64,live:bool)->Allocated {Allocated{name,mark:idx,live}}
fn dead_row(name:u32,start:u64,live:bool)->Discarded {Discarded{name,rewind:site(start,start+%1),live}}
fn add_marks(inout flow:BlockFlow) {
    flow.marks.push(mark(7,1,2,true));flow.marks.push(mark(8,3,4,true));flow.marks.push(mark(7,2,1,false));
    flow.marks.push(mark(9,4,5,true));flow.marks.push(mark(7,2,6,true));flow.marks.push(mark(11,2,7,false));
}
fn add_allocations(inout flow:BlockFlow) {
    flow.boxes.push(allocated(20,0,true));flow.boxes.push(allocated(21,1,true));flow.boxes.push(allocated(20,0,true));flow.boxes.push(allocated(22,0,false));
    flow.boxes.push(allocated(23,2,true));flow.boxes.push(allocated(24,4,true));flow.boxes.push(allocated(25,0,true));
}
fn add_dead_rows(inout flow:BlockFlow) {
    flow.dead.push(dead_row(20,10,true));flow.dead.push(dead_row(20,11,false));flow.dead.push(dead_row(30,12,true));flow.dead.push(dead_row(20,13,true));
}
fn shell()->BlockFlow {
    let mut flow=BlockFlow{marks:ChunkSeq::new[Mark](),boxes:ChunkSeq::new[Allocated](),dead:ChunkSeq::new[Discarded](),live_dead:3};
    add_marks(inout flow);add_allocations(inout flow);add_dead_rows(inout flow);flow
}
fn mrow(in flow:BlockFlow,i:u64)->Mark {flow.marks.try_get(i).unwrap_or(mark(0,0,0,false))}
fn boxrow(in flow:BlockFlow,i:u64)->Allocated {flow.boxes.try_get(i).unwrap_or(allocated(0,0,false))}
fn drow(in flow:BlockFlow,i:u64)->Discarded {flow.dead.try_get(i).unwrap_or(dead_row(0,0,false))}
fn count_live(in flow:BlockFlow)->u64 {
    let mut count:u64=0;
    for row in flow.dead {if row.live {count=count+%1;}}
    count
}
fn name_observe(c:u64)->bool {
    if c==0 {return same_name(Some(0u32),Some(0u32));}
    if c==1 {return !same_name(None,Some(0u32));}
    if c==2 {return !same_name(Some(0u32),None);}
    if c==3 {return !same_name(None,None);}
    !same_name(Some(7u32),Some(8u32))
}
fn shadow_observe(c:u64)->bool {
    let mut flow=shell();
    if c==0||c==3 {clear_dead(inout flow,20);}
    else if c==1 {clear_dead(inout flow,99);}
    else if c==2 {clear_dead(inout flow,30);}
    else if c==4 {shadow(inout flow,7);}
    else if c==5 {shadow(inout flow,20);}
    else if c==6 {shadow(inout flow,21);}
    else if c==7 {shadow(inout flow,99);}
    else {shadow(inout flow,30);}
    if c==3 {clear_dead(inout flow,20);}
    if count_live(in flow)!=flow.live_dead||flow.dead.len()!=4||flow.marks.len()!=6||flow.boxes.len()!=7{return false;}
    if c==0||c==3||c==5 {
        if flow.live_dead!=1||drow(in flow,0).live||drow(in flow,1).live||drow(in flow,3).live||!drow(in flow,2).live{return false;}
        if drow(in flow,0).rewind.s0!=10||drow(in flow,3).rewind.s0!=13{return false;}
    } else if c==2||c==8 {if flow.live_dead!=2||drow(in flow,2).live||!drow(in flow,0).live{return false;}}
    else if flow.live_dead!=3 {return false;}
    if c==4 {
        let m=mrow(in flow,0);let other=mrow(in flow,4);
        if m.live||other.live||!mrow(in flow,1).live||!mrow(in flow,3).live||m.after!=2||other.after!=6||m.region!=1||other.region!=2{return false;}
    } else if !mrow(in flow,0).live||!mrow(in flow,4).live {return false;}
    if c==5 {return !boxrow(in flow,0).live&&!boxrow(in flow,2).live&&boxrow(in flow,1).live&&boxrow(in flow,0).mark==0;}
    if c==6 {return !boxrow(in flow,1).live&&boxrow(in flow,0).live;}
    boxrow(in flow,0).live&&boxrow(in flow,1).live&&boxrow(in flow,2).live&&!boxrow(in flow,3).live
}
fn close_observe(c:u64)->bool {
    let mut flow=shell();
    let name:Option[u32]=if c==0 {None}else if c==1 {Some(99u32)}else if c==2 {Some(11u32)}
        else if c==3||c==7||c==10||c==11 {Some(8u32)}else if c==8 {Some(9u32)}else{Some(7u32)};
    let discard=c!=3&&c!=11;
    let result=close_mark(inout flow,site(100,110),name,discard);
    if count_live(in flow)!=flow.live_dead||flow.marks.len()!=6||flow.boxes.len()!=7{return false;}
    if c<=2 {return result.is_none()&&flow.dead.len()==4&&flow.live_dead==3&&mrow(in flow,0).live;}
    if c==3||c==11 {
        if !result.is_none()||!mrow(in flow,0).live||mrow(in flow,1).live||flow.dead.len()!=4||flow.live_dead!=3||!drow(in flow,0).live||!boxrow(in flow,1).live{return false;}
        if c==11 {let next=close_mark(inout flow,site(120,130),Some(8u32),true);return next.is_none()&&flow.dead.len()==4&&flow.live_dead==3;}
        return true;
    }
    let Some(selected)=result else{return false;};
    if selected.live {return false;}
    if c==7||c==10 {
        if selected.name!=8||selected.region!=3||selected.after!=4||mrow(in flow,1).live||!mrow(in flow,0).live||flow.dead.len()!=5||flow.live_dead!=4||drow(in flow,4).name!=21||!drow(in flow,4).live{return false;}
        if c==10 {
            let next=close_mark(inout flow,site(120,130),Some(8u32),true);
            return next.is_none()&&flow.dead.len()==5&&flow.live_dead==4;
        }
        return true;
    }
    if c==8 {return selected.name==9&&!mrow(in flow,3).live&&flow.dead.len()==4&&flow.live_dead==3;}
    if selected.name!=7||selected.region!=1||selected.after!=2||mrow(in flow,0).live||!mrow(in flow,4).live{return false;}
    if flow.dead.len()!=7||flow.live_dead!=3{return false;}
    if c==4 {return !drow(in flow,0).live&&!drow(in flow,3).live&&!drow(in flow,4).live&&drow(in flow,5).live&&drow(in flow,5).name==20&&drow(in flow,6).live&&drow(in flow,6).name==25;}
    if c==5 {let a=drow(in flow,5);let b=drow(in flow,6);return a.rewind.s0==100&&a.rewind.s1==110&&b.rewind.s0==100&&b.rewind.s1==110;}
    if c==6 {return boxrow(in flow,0).live&&boxrow(in flow,1).live&&boxrow(in flow,2).live&&!boxrow(in flow,3).live&&boxrow(in flow,5).live&&drow(in flow,2).name==30&&drow(in flow,2).live;}
    if c==9 {let next=close_mark(inout flow,site(120,130),Some(7u32),true);let Some(found)=next else{return false;};return found.region==2&&found.after==6&&!mrow(in flow,4).live&&flow.dead.len()==8&&drow(in flow,7).name==24&&flow.live_dead==4;}
    if c==12 {shadow(inout flow,20);return flow.live_dead==2&&!drow(in flow,5).live&&!boxrow(in flow,0).live&&!boxrow(in flow,2).live;}
    if c==13 {clear_dead(inout flow,25);return flow.live_dead==2&&!drow(in flow,6).live&&boxrow(in flow,6).live;}
    let next=close_mark(inout flow,site(120,130),Some(7u32),false);
    next.is_none()&&!mrow(in flow,4).live&&flow.dead.len()==7&&flow.live_dead==3
}
fn main()->i32 {
    for c in 0..NAME_CASES {if !name_observe(c){return wrapping_i32(c+%1);}}
    for c in 0..SHADOW_CASES {if !shadow_observe(c){return wrapping_i32(c+%10);}}
    for c in 0..CLOSE_CASES {if !close_observe(c){return wrapping_i32(c+%20);}}
    42
}
```

## Mutation expectations

In an independent copy of the fixture, apply each production-source mutation
below individually. The named observation should change from true to false.
Re-emit the mutated source rather than modifying a Lean extraction or a
reference model. The original corresponding observation theorem should
be rejected by Lean; the opposite concrete equation should hold. For
`name_observe` the equation is a pure Bool, and the other two observers
return `some false` under `Option` with the same named replay fuel.

- `name_left`: `name_observe(1)`.
  Replace the production fragment:
  ```vesper
  a.is_some() && b.is_some() && a.unwrap_or(0) == b.unwrap_or(0)
  ```
  with:
  ```vesper
  b.is_some() && a.unwrap_or(0) == b.unwrap_or(0)
  ```

- `name_right`: `name_observe(2)`.
  Replace the production fragment:
  ```vesper
  a.is_some() && b.is_some() && a.unwrap_or(0) == b.unwrap_or(0)
  ```
  with:
  ```vesper
  a.is_some() && a.unwrap_or(0) == b.unwrap_or(0)
  ```

- `clear_inactive`: `shadow_observe(0)`.
  Replace the production fragment:
  ```vesper
  dead.live && dead.name == name
  ```
  with:
  ```vesper
  dead.name == name
  ```

- `clear_other`: `shadow_observe(0)`.
  Replace the production fragment:
  ```vesper
  dead.live && dead.name == name
  ```
  with:
  ```vesper
  dead.live
  ```

- `clear_count`: `shadow_observe(0)`.
  Replace the production fragment:
  ```vesper
  flow.live_dead = flow.live_dead -% 1;
  ```
  with:
  ```vesper
  flow.live_dead = flow.live_dead;
  ```

- `shadow_dead`: `shadow_observe(5)`.
  Replace the production fragment:
  ```vesper
  fn shadow(inout flow: BlockFlow, name: u32) {
      clear_dead(inout flow, name);
  ```
  with:
  ```vesper
  fn shadow(inout flow: BlockFlow, name: u32) {
  ```

- `shadow_mark`: `shadow_observe(4)`.
  Replace the production fragment:
  ```vesper
  if mark.live && mark.name == name {
              mark.live = false;
              let _ = flow.marks.try_set(i, mark);
          }
  ```
  with:
  ```vesper
  if mark.live {
              mark.live = false;
              let _ = flow.marks.try_set(i, mark);
          }
  ```

- `shadow_box`: `shadow_observe(5)`.
  Replace the production fragment:
  ```vesper
  if tracked.live && tracked.name == name
  ```
  with:
  ```vesper
  if tracked.live
  ```

- `absent_name`: `close_observe(0)`.
  Replace the production fragment:
  ```vesper
  let name = name?;
  ```
  with:
  ```vesper
  let name = name.unwrap_or(7);
  ```

- `closed_mark`: `close_observe(2)`.
  Replace the production fragment:
  ```vesper
  if mark.live && mark.name == name {
              mark.live = false;
              let _ = flow.marks.try_set(i, mark);
              // Committing
  ```
  with:
  ```vesper
  if mark.name == name {
              mark.live = false;
              let _ = flow.marks.try_set(i, mark);
              // Committing
  ```

- `retire_mark`: `close_observe(3)`.
  Replace the production fragment:
  ```vesper
  mark.live = false;
              let _ = flow.marks.try_set(i, mark);
              // Committing
  ```
  with:
  ```vesper
  mark.live = true;
              let _ = flow.marks.try_set(i, mark);
              // Committing
  ```

- `commit_discard`: `close_observe(3)`.
  Replace the production fragment:
  ```vesper
  if !discard {
                  return Option::None;
  ```
  with:
  ```vesper
  if discard {
                  return Option::None;
  ```

- `wrong_column`: `close_observe(4)`.
  Replace the production fragment:
  ```vesper
  tracked.live && tracked.mark == i
  ```
  with:
  ```vesper
  tracked.live && tracked.mark != i
  ```

- `inactive_alloc`: `close_observe(4)`.
  Replace the production fragment:
  ```vesper
  tracked.live && tracked.mark == i
  ```
  with:
  ```vesper
  tracked.mark == i
  ```

- `stale_dedup`: `close_observe(4)`.
  Replace the production fragment:
  ```vesper
  clear_dead(inout flow, tracked.name);
  ```
  with:
  ```vesper
  let ignored = tracked.name;
  ```

- `discard_count`: `close_observe(4)`.
  Replace the production fragment:
  ```vesper
  flow.live_dead = inc(flow.live_dead);
  ```
  with:
  ```vesper
  flow.live_dead = flow.live_dead;
  ```

- `discard_span`: `close_observe(5)`.
  Replace the production fragment:
  ```vesper
  rewind: value, live: true
  ```
  with:
  ```vesper
  rewind: Ex {kind:0,s0:0,s1:0,a:0,b:0,c:0,n:0,m:0,x:0}, live: true
  ```

- `skip_first_mark`: `close_observe(4)`.
  Replace the production fragment:
  ```vesper
  if mark.live && mark.name == name {
              mark.live = false;
              let _ = flow.marks.try_set(i, mark);
              // Committing
  ```
  with:
  ```vesper
  if mark.live && mark.name == name && i != 0 {
              mark.live = false;
              let _ = flow.marks.try_set(i, mark);
              // Committing
  ```

- `rewind_result`: `close_observe(4)`.
  Replace the production fragment:
  ```vesper
  return Option::Some(mark);
  ```
  with:
  ```vesper
  return Option::None;
  ```

## Public source controls

These distinct source programs exercise the ordinary checker interface.
The expected success controls produce 42 under the evaluator, JIT, and
native execution; the refusal controls must include the named diagnostic
(`out_of_order_rewind` may also report a subsequent stale use). They are
not a theorem about all source programs and do not test older-mark commit.

### commit_keeps: 42

```vesper
pub fn main()->u64 {region r {let m=r.checkpoint();let v=r.box(42u64);r.commit(sink m);r.get(v)}}
```

### rewind_old: 42

```vesper
pub fn main()->u64 {region r {let keep=r.box(42u64);let m=r.checkpoint();let young=r.box(9u64);r.rewind(sink m);r.get(keep)}}
```

### moved_mark: 42

```vesper
pub fn main()->u64 {region r {let keep=r.box(42u64);let mark=r.checkpoint();let m=mark;let young=r.box(9u64);r.rewind(sink m);r.get(keep)}}
```

### shadow_stale: 42

```vesper
pub fn main()->u64 {region r {let keep=r.box(20u64);let m=r.checkpoint();let young=r.box(9u64);r.rewind(sink m);let young=22u64;r.get(keep)+%young}}
```

### stale_read: E0796

```vesper
pub fn main()->u64 {region r {let m=r.checkpoint();let young=r.box(42u64);r.rewind(sink m);r.get(young)}}
```

### nested_commit_stale: E0796

```vesper
pub fn main()->u64 {region r {let m=r.checkpoint();let inner=r.checkpoint();let young=r.box(42u64);r.commit(sink inner);r.rewind(sink m);r.get(young)}}
```

### out_of_order_rewind: E0315

```vesper
pub fn main()->u64 {region r {let first=r.checkpoint();let second=r.checkpoint();r.rewind(sink first);r.commit(sink second);42}}
```
