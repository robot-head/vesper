import ContinuationExtract
namespace Vesper.ContinuationTableProof
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def positionScan (t : Continuations) (id i : UInt64) : Nat → UInt64
  | 0 => Nat.toUInt64 t.owned.size
  | n+1 => if (entry_of t i).live && (entry_of t i).fiber_id == id then i
           else positionScan t id (i+1) n

theorem position_scan (t : Continuations) (id i bound : UInt64) (n extra : Nat)
    (h : i.toNat + n = bound.toNat) :
    «$block_position_1$fuel» (m := Option) (extra+3+7*n) i bound id t =
      some (positionScan t id i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [positionScan, «$block_position_1$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hf : extra+3+7*(n+1) = (extra+3+7*n)+7 := by omega
    rw [hf]
    simp only [«$block_position_1$fuel», «$block_position_2$fuel», «$block_position_4$fuel»,
      «$block_position_5$fuel», «$block_position_6$fuel», «$block_position_7$fuel»,
      «$block_position_8$fuel», «$block_position_9$fuel», «$block_position_11$fuel»,
      hlt, decide_true, ite_true, positionScan]
    by_cases hl : (entry_of t i).live = true
    · simp only [hl, ite_true, Bool.true_and]
      split
      · rfl
      · exact ih (i+1) (by rw [hadd]; omega)
    · have hfalse : (entry_of t i).live = false := by simpa using hl
      simp only [hfalse, Bool.false_eq_true, ite_false, Bool.false_and]
      exact ih (i+1) (by rw [hadd]; omega)

theorem position_entry (t : Continuations) (id : UInt64) (extra : Nat)
    (hs : t.owned.size < 18446744073709551616) :
    «position$fuel» (m := Option) (extra+5+7*t.owned.size) t id =
      some (positionScan t id 0 t.owned.size) := by
  have hcast : (Nat.toUInt64 t.owned.size).toNat = t.owned.size := by simp [Nat.toUInt64,Nat.mod_eq_of_lt hs]
  have hf : extra+5+7*t.owned.size = (extra+3+7*t.owned.size)+2 := by omega
  rw [hf]
  simp only [«position$fuel», «$block_position_0$fuel»]
  exact position_scan t id 0 (Nat.toUInt64 t.owned.size) t.owned.size extra (by simp [hcast])

def locate (t : Continuations) (id : UInt64) := positionScan t id 0 t.owned.size

def checkModel (t : Continuations) (f : Fibers) (token : Continuation) : UInt64 :=
  let ix := locate t token.fiber_id
  if ix ≥ Nat.toUInt64 t.owned.size then 1
  else if fiber_word f (entry_of t ix).handle 0 ≠ 2 then 1
  else if fiber_word f (entry_of t ix).handle 2 ≠ token.generation then 2
  else 0

theorem check_entry (t : Continuations) (f : Fibers) (token : Continuation) (extra : Nat)
    (hs : t.owned.size < 18446744073709551616) :
    «continuation_check$fuel» (m := Option) (extra+12+7*t.owned.size) t f token =
      some (checkModel t f token) := by
  have hf : extra+12+7*t.owned.size = (extra+10+7*t.owned.size)+2 := by omega
  rw [hf]
  simp only [«continuation_check$fuel», «$block_continuation_check_0$fuel»]
  have hp := position_entry t token.fiber_id (extra+5) hs
  have hx : extra+10+7*t.owned.size = extra+5+5+7*t.owned.size := by omega
  rw [hx,hp]
  rw [show extra+5+5+7*t.owned.size = (extra+7*t.owned.size)+10 by omega]
  simp only [Bind.bind,Option.bind,checkModel,locate,
    «$block_continuation_check_1$fuel», «$block_continuation_check_2$fuel»,
    «$block_continuation_check_3$fuel», «$block_continuation_check_5$fuel»,
    «$block_continuation_check_6$fuel», «$block_continuation_check_7$fuel»,
    «$block_continuation_check_8$fuel», «$block_continuation_check_9$fuel»,
    «$block_continuation_check_10$fuel», bne_iff_ne]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

def resumeModel (t : Continuations) (f : Fibers) (token : Continuation) (kind value depth : UInt64) :
    Resumed × Continuations × Fibers :=
  let status := checkModel t f token
  if status ≠ 0 then (⟨status,3⟩, t, f)
  else
    let ix := locate t token.fiber_id
    let e := entry_of t ix
    let (next,f') := fiber_resume f e.handle kind value depth
    if next = 3 then (⟨3,next⟩,t,f')
    else (⟨0,next⟩,if e.cancelled && next == 1 then t else (remove t ix).2,f')

theorem resume_entry (t : Continuations) (f : Fibers) (token : Continuation) (kind value depth : UInt64)
    (extra : Nat) (hs : t.owned.size < 18446744073709551616) :
    «continuation_resume$fuel» (m := Option) (extra+24+7*t.owned.size) t f token kind value depth =
      some (resumeModel t f token kind value depth) := by
  have hf : extra+24+7*t.owned.size = (extra+22+7*t.owned.size)+2 := by omega
  rw [hf]
  simp only [«continuation_resume$fuel», «$block_continuation_resume_0$fuel»]
  have hc := check_entry t f token (extra+10) hs
  have hx : extra+22+7*t.owned.size = extra+10+12+7*t.owned.size := by omega
  rw [hx,hc]
  simp only [Bind.bind,Option.bind,resumeModel,bne_iff_ne]
  split
  · rw [show extra+10+12+7*t.owned.size = (extra+7*t.owned.size)+22 by omega]
    rfl
  · simp only [«$block_continuation_resume_2$fuel», «$block_continuation_resume_3$fuel»]
    have hp := position_entry t token.fiber_id (extra+15) hs
    have hpos : extra+10+12+7*t.owned.size-2 = extra+15+5+7*t.owned.size := by omega
    -- The two continuation blocks consume two fuel units.
    rw [show extra+10+12+7*t.owned.size = (extra+15+5+7*t.owned.size)+2 by omega] at *
    simp only [hp,Bind.bind,Option.bind,locate]
    rw [show extra+15+5+7*t.owned.size = (extra+7*t.owned.size)+20 by omega]
    simp only [ «$block_continuation_resume_5$fuel», «$block_continuation_resume_6$fuel»,
        «$block_continuation_resume_7$fuel», «$block_continuation_resume_9$fuel»,
        «$block_continuation_resume_10$fuel», «$block_continuation_resume_11$fuel»,
        «$block_continuation_resume_12$fuel», «$block_continuation_resume_13$fuel»,
        «$block_continuation_resume_14$fuel», beq_iff_eq]
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all

def cancelScan (t : Continuations) (f : Fibers) (exited : Array UInt64)
    (reparked : Array Continuation) (i : UInt64) :
    Nat → Unit × Continuations × Fibers × Array UInt64 × Array Continuation
  | 0 => ((),t,f,exited,reparked)
  | n+1 =>
    let e := entry_of t i
    if e.live && !e.cancelled then
      let (next,f') := fiber_cancel f e.handle
      if next = 2 then cancelScan (remove t i).2 f' (exited.push e.handle) reparked (i+1) n
      else if next = 1 then
        cancelScan {t with owned := t.owned.setIfInBounds i.toNat {e with cancelled := true}}
          f' exited (reparked.push (token_of f' e.handle)) (i+1) n
      else cancelScan t f' exited reparked (i+1) n
    else cancelScan t f exited reparked (i+1) n

theorem cancel_scan (t : Continuations) (f : Fibers) (exited : Array UInt64)
    (reparked : Array Continuation) (i bound : UInt64) (n extra : Nat)
    (h : i.toNat+n = bound.toNat) :
    «$block_continuation_cancel_all_1$fuel» (m := Option) (extra+3+11*n) i bound exited f reparked t =
      some (cancelScan t f exited reparked i n) := by
  induction n generalizing t f exited reparked i extra with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_continuation_cancel_all_1$fuel», hnot, cancelScan, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hnext : (i+1).toNat+n = bound.toNat := by rw [hadd]; omega
    have hf : extra+3+11*(n+1) = (extra+3+11*n)+11 := by omega
    rw [hf,«$block_continuation_cancel_all_1$fuel»]
    simp only [hlt, decide_true, ite_true, cancelScan,
      «$block_continuation_cancel_all_2$fuel», «$block_continuation_cancel_all_4$fuel»,
      «$block_continuation_cancel_all_5$fuel», «$block_continuation_cancel_all_6$fuel»]
    by_cases hl : (entry_of t i).live = true
    · simp only [hl, ite_true, Bool.true_and]
      by_cases hc : (entry_of t i).cancelled = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false,
          «$block_continuation_cancel_all_8$fuel», «$block_continuation_cancel_all_9$fuel»,
          «$block_continuation_cancel_all_16$fuel»]
        rw [show extra+3+11*n+4 = extra+4+3+11*n by omega]
        exact ih t f exited reparked (i+1) (extra+4) hnext
      · have hc0 : (entry_of t i).cancelled = false := by simpa using hc
        simp only [hc0, Bool.not_false, ite_true, «$block_continuation_cancel_all_7$fuel»,
          beq_iff_eq]
        by_cases he : (fiber_cancel f (entry_of t i).handle).1 = 2
        · simp only [he, ite_true, «$block_continuation_cancel_all_10$fuel»,
            «$block_continuation_cancel_all_12$fuel», «$block_continuation_cancel_all_9$fuel»,
            «$block_continuation_cancel_all_16$fuel»]
          rw [show extra+3+11*n+2 = extra+2+3+11*n by omega]
          exact ih (remove t i).2 (fiber_cancel f (entry_of t i).handle).2
            (exited.push (entry_of t i).handle) reparked (i+1) (extra+2) hnext
        · simp only [he, ite_false, «$block_continuation_cancel_all_11$fuel», beq_iff_eq]
          by_cases hp : (fiber_cancel f (entry_of t i).handle).1 = 1
          · simp only [hp, ite_true, «$block_continuation_cancel_all_13$fuel»,
              «$block_continuation_cancel_all_15$fuel», «$block_continuation_cancel_all_12$fuel»,
              «$block_continuation_cancel_all_9$fuel», «$block_continuation_cancel_all_16$fuel»]
            simpa only [hl] using ih {t with owned := t.owned.setIfInBounds i.toNat {entry_of t i with cancelled := true}}
              (fiber_cancel f (entry_of t i).handle).2 exited
              (reparked.push (token_of (fiber_cancel f (entry_of t i).handle).2 (entry_of t i).handle))
              (i+1) extra hnext
          · simp only [hp, ite_false, «$block_continuation_cancel_all_14$fuel»,
              «$block_continuation_cancel_all_15$fuel», «$block_continuation_cancel_all_12$fuel»,
              «$block_continuation_cancel_all_9$fuel», «$block_continuation_cancel_all_16$fuel»]
            exact ih t (fiber_cancel f (entry_of t i).handle).2 exited reparked (i+1) extra hnext
    · have hfalse : (entry_of t i).live = false := by simpa using hl
      simp only [hfalse, Bool.false_eq_true, ite_false, Bool.false_and,
        «$block_continuation_cancel_all_8$fuel», «$block_continuation_cancel_all_9$fuel»,
        «$block_continuation_cancel_all_16$fuel»]
      rw [show extra+3+11*n+4 = extra+4+3+11*n by omega]
      exact ih t f exited reparked (i+1) (extra+4) hnext

theorem cancel_entry (t : Continuations) (f : Fibers) (exited : Array UInt64)
    (reparked : Array Continuation) (extra : Nat) (hs : t.owned.size < 18446744073709551616) :
    «continuation_cancel_all$fuel» (m := Option) (extra+5+11*t.owned.size) t f exited reparked =
      some (cancelScan t f exited reparked 0 t.owned.size) := by
  have hcast : (Nat.toUInt64 t.owned.size).toNat = t.owned.size := by simp [Nat.toUInt64,Nat.mod_eq_of_lt hs]
  rw [show extra+5+11*t.owned.size = (extra+3+11*t.owned.size)+2 by omega]
  simp only [«continuation_cancel_all$fuel», «$block_continuation_cancel_all_0$fuel»]
  exact cancel_scan t f exited reparked 0 (Nat.toUInt64 t.owned.size) t.owned.size extra (by simp [hcast])

#print axioms cancel_scan
#print axioms cancel_entry

def placeScan (t : Continuations) (added : Owned) (i : UInt64) : Nat → Continuations
  | 0 => {t with owned := t.owned.push added}
  | n+1 => if (entry_of t i).live then placeScan t added (i+1) n
           else {t with owned := t.owned.setIfInBounds i.toNat added}

theorem place_scan (t : Continuations) (added : Owned) (i bound : UInt64) (n extra : Nat)
    (h : i.toNat+n = bound.toNat) :
    «$block_place_1$fuel» (m := Option) (extra+3+5*n) i bound added t =
      some ((),placeScan t added i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_place_1$fuel», hnot, placeScan, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    rw [show extra+3+5*(n+1) = (extra+3+5*n)+5 by omega]
    simp only [«$block_place_1$fuel», «$block_place_2$fuel», «$block_place_4$fuel»,
      «$block_place_5$fuel», «$block_place_6$fuel», «$block_place_8$fuel»,
      hlt, decide_true, ite_true, placeScan]
    by_cases hl : (entry_of t i).live = true
    · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      exact ih (i+1) (by rw [hadd]; omega)
    · have hfalse : (entry_of t i).live = false := by simpa using hl
      simp [hfalse, pure]

theorem place_entry (t : Continuations) (added : Owned) (extra : Nat)
    (hs : t.owned.size < 18446744073709551616) :
    «place$fuel» (m := Option) (extra+5+5*t.owned.size) t added =
      some ((),placeScan t added 0 t.owned.size) := by
  have hcast : (Nat.toUInt64 t.owned.size).toNat = t.owned.size := by simp [Nat.toUInt64,Nat.mod_eq_of_lt hs]
  rw [show extra+5+5*t.owned.size = (extra+3+5*t.owned.size)+2 by omega]
  simp only [«place$fuel», «$block_place_0$fuel»]
  exact place_scan t added 0 (Nat.toUInt64 t.owned.size) t.owned.size extra (by simp [hcast])

def insertModel (t : Continuations) (f : Fibers) (handle : UInt64) : Continuation × Continuations :=
  if fiber_word f handle 0 ≠ 2 then (⟨0,0⟩,t)
  else
    let token := token_of f handle
    if locate t token.fiber_id ≥ Nat.toUInt64 t.owned.size then
      (token,placeScan t ⟨handle,token.fiber_id,false,true⟩ 0 t.owned.size)
    else (token,t)

theorem insert_entry (t : Continuations) (f : Fibers) (handle : UInt64) (extra : Nat)
    (hs : t.owned.size < 18446744073709551616) :
    «continuation_insert$fuel» (m := Option) (extra+18+7*t.owned.size) t f handle =
      some (insertModel t f handle) := by
  rw [show extra+18+7*t.owned.size = (extra+7*t.owned.size)+18 by omega]
  simp only [«continuation_insert$fuel», «$block_continuation_insert_0$fuel», insertModel,bne_iff_ne]
  split
  · rfl
  · simp only [«$block_continuation_insert_2$fuel», «$block_continuation_insert_3$fuel»]
    have hp := position_entry t (token_of f handle).fiber_id (extra+9) hs
    rw [show extra+7*t.owned.size+14 = extra+9+5+7*t.owned.size by omega,hp]
    simp only [Bind.bind,Option.bind,locate]
    split
    · rw [show extra+9+5+7*t.owned.size = (extra+7*t.owned.size)+14 by omega]
      simp only [«$block_continuation_insert_5$fuel»]
      have hf := place_entry t ⟨handle,(token_of f handle).fiber_id,false,true⟩
        (extra+2*t.owned.size+8) hs
      rw [show extra+7*t.owned.size+13 = extra+2*t.owned.size+8+5+5*t.owned.size by omega,hf]
      rw [show extra+2*t.owned.size+8+5+5*t.owned.size = (extra+7*t.owned.size)+13 by omega]
      simp_all [Bind.bind,Option.bind,«$block_continuation_insert_7$fuel»,pure]
    · rw [show extra+9+5+7*t.owned.size = (extra+7*t.owned.size)+14 by omega]
      simp_all [«$block_continuation_insert_6$fuel»,«$block_continuation_insert_7$fuel»,pure]
      intro h
      exfalso
      simp_all only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      omega

theorem take_entry (t : Continuations) (f : Fibers) (token : Continuation) (extra : Nat)
    (hs : t.owned.size < 18446744073709551616) :
    «continuation_take$fuel» (m := Option) (extra+24+7*t.owned.size) t f token =
      some (if checkModel t f token ≠ 0 then (0,t)
        else ((entry_of t (locate t token.fiber_id)).handle,(remove t (locate t token.fiber_id)).2)) := by
  rw [show extra+24+7*t.owned.size = (extra+10+12+7*t.owned.size)+2 by omega]
  simp only [«continuation_take$fuel», «$block_continuation_take_0$fuel»]
  rw [check_entry t f token (extra+10) hs]
  simp only [Bind.bind,Option.bind,bne_iff_ne]
  split
  · rw [show extra+10+12+7*t.owned.size = (extra+7*t.owned.size)+22 by omega]
    rfl
  · rw [show extra+10+12+7*t.owned.size = (extra+7*t.owned.size)+22 by omega]
    simp only [«$block_continuation_take_2$fuel», «$block_continuation_take_3$fuel»]
    rw [show extra+7*t.owned.size+20 = extra+15+5+7*t.owned.size by omega,
        position_entry t token.fiber_id (extra+15) hs]
    simp [Bind.bind,Option.bind,locate,pure]

#print axioms place_scan
#print axioms place_entry
#print axioms insert_entry
#print axioms take_entry

#print axioms position_scan
#print axioms position_entry
#print axioms check_entry
#print axioms resume_entry
def row (id gen state rk ck next : UInt64) : FiberRow := ⟨id,gen,state,rk,ck,next⟩
def world : Fibers :=
  ⟨#[row 0 0 0 3 3 0,row 11 1 2 1 1 2,row 22 4 2 2 2 5,row 33 7 2 3 3 8],#[]⟩
def table : Continuations := ⟨#[⟨1,11,false,true⟩,⟨2,22,false,true⟩,⟨3,33,false,true⟩]⟩
def t1 : Continuation := ⟨11,1⟩
def t2 : Continuation := ⟨22,4⟩
def t3 : Continuation := ⟨33,7⟩
def wrong : Continuation := ⟨11,0⟩
def fresh : Continuation := ⟨11,2⟩
def view (t : Continuations) :=
  t.owned.map (fun (e : Owned) => #[e.handle,e.fiber_id,if e.cancelled then 1 else 0,if e.live then 1 else 0])
def tokens (ts : Array Continuation) := ts.map (fun (t : Continuation) => (t.fiber_id,t.generation))
def requests (f : Fibers) := f.requests.map (fun (r : Request) => #[r.handle,r.kind,r.value,r.depth,if r.cancel then 1 else 0])
def states (f : Fibers) := f.rows.map (fun (r : FiberRow) => (r.state,r.generation))
def inserted (t : Continuations) (f : Fibers) (handle : UInt64) :=
  («continuation_insert$fuel» (m := Option) 600 t f handle).map (fun (tok,t) => (tok.fiber_id,tok.generation,view t))
def checked (t : Continuations) (f : Fibers) (tok : Continuation) :=
  «continuation_check$fuel» (m := Option) 600 t f tok
def resumed (t : Continuations) (f : Fibers) (tok : Continuation) :=
  «continuation_resume$fuel» (m := Option) 600 t f tok 0 123 7
def resumedView (t : Continuations) (f : Fibers) (tok : Continuation) :=
  (resumed t f tok).map (fun (r,t,f) => ((r.status,r.kind),view t,requests f,states f))
def taken (t : Continuations) (f : Fibers) (tok : Continuation) :=
  («continuation_take$fuel» (m := Option) 600 t f tok).map (fun (h,t) => (h,view t))
def cancel (t : Continuations) (f : Fibers) (exited : Array UInt64 := #[]) (reparked : Array Continuation := #[]) :=
  «continuation_cancel_all$fuel» (m := Option) 600 t f exited reparked
def cancelledView (t : Continuations) (f : Fibers) (exited : Array UInt64 := #[]) (reparked : Array Continuation := #[]) :=
  (cancel t f exited reparked).map (fun (_,t,f,e,r) => (view t,requests f,(e,tokens r)))
def afterCancel : Continuations × Fibers :=
  ((cancel table world).map (fun (_,t,f,_,_) => (t,f))).getD (table,world)
def afterResume : Continuations × Fibers :=
  ((resumed afterCancel.1 {afterCancel.2 with rows := afterCancel.2.rows.setIfInBounds 1 (row 11 2 2 1 1 3)} fresh).map
    (fun (_,t,f) => (t,f))).getD (table,world)
def removed : Continuations := ((«continuation_take$fuel» (m := Option) 600 table world t1).map Prod.snd).getD table

theorem duplicate_insert : inserted table world 1 = some (11,1,view table) := by decide +kernel
theorem nonpark_insert : inserted table world 0 = some (0,0,view table) := by decide +kernel
theorem reuse_hole : inserted removed world 1 = some (11,1,view table) := by decide +kernel
theorem append_new : inserted ⟨#[]⟩ world 2 = some (22,4,#[#[2,22,0,1]]) := by decide +kernel
theorem fresh_ok : checked table world t1 = some 0 := by decide +kernel
theorem stale_refused : checked table world wrong = some 2 := by decide +kernel
theorem unknown_refused : checked table world ⟨99,1⟩ = some 1 := by decide +kernel
theorem not_parked_refused : checked table {world with rows := world.rows.setIfInBounds 1 (row 11 1 3 1 1 2)} t1 = some 1 := by decide +kernel
theorem stale_no_request : resumedView table world wrong = some ((2,3),view table,#[],states world) := by decide +kernel
theorem unknown_no_request : resumedView table world ⟨99,1⟩ = some ((1,3),view table,#[],states world) := by decide +kernel
theorem fault_keeps : resumedView table world t3 = some ((3,3),view table,#[#[3,0,123,7,0]],states world) := by decide +kernel
theorem uncancelled_repark_removes :
    (resumedView table world t1).map (fun (r,t,req,_) => (r,t,req)) =
      some ((0,1),#[#[1,11,0,0],#[2,22,0,1],#[3,33,0,1]],#[#[1,0,123,7,0]]) := by decide +kernel
theorem exit_removes :
    (resumedView table world t2).map (fun (r,t,req,_) => (r,t,req)) =
      some ((0,2),#[#[1,11,0,1],#[2,22,0,0],#[3,33,0,1]],#[#[2,0,123,7,0]]) := by decide +kernel
theorem take_once : taken table world t1 = some (1,#[#[1,11,0,0],#[2,22,0,1],#[3,33,0,1]]) ∧
    taken removed world t1 = some (0,view removed) := by decide +kernel
theorem cancel_mixed : cancelledView table world #[99] #[⟨88,8⟩] =
    some (#[#[1,11,1,1],#[2,22,0,0],#[3,33,0,1]],
      #[#[1,0,0,0,1],#[2,0,0,0,1],#[3,0,0,0,1]],(#[99,2],#[(88,8),(11,2)])) := by decide +kernel
theorem cancelled_repark_stale : checked afterCancel.1 afterCancel.2 t1 = some 2 ∧
    checked afterCancel.1 afterCancel.2 fresh = some 0 := by decide +kernel
theorem repeated_cancel_fault_only :
    cancelledView afterCancel.1 afterCancel.2 =
      some (view afterCancel.1,#[#[1,0,0,0,1],#[2,0,0,0,1],#[3,0,0,0,1],#[3,0,0,0,1]],(#[],#[])) := by decide +kernel
theorem cleanup_repark_retains : view afterResume.1 = view afterCancel.1 ∧
    checked afterResume.1 afterResume.2 fresh = some 2 ∧
    checked afterResume.1 afterResume.2 ⟨11,3⟩ = some 0 := by decide +kernel
theorem cleanup_exit_removes :
    (resumedView afterResume.1 {afterResume.2 with rows := afterResume.2.rows.setIfInBounds 1 (row 11 3 2 2 1 4)} ⟨11,3⟩).map
      (fun (r,t,_,_) => (r,t)) =
      some ((0,2),#[#[1,11,1,0],#[2,22,0,0],#[3,33,0,1]]) := by decide +kernel

#print axioms duplicate_insert
#print axioms nonpark_insert
#print axioms reuse_hole
#print axioms append_new
#print axioms fresh_ok
#print axioms stale_refused
#print axioms unknown_refused
#print axioms not_parked_refused
#print axioms stale_no_request
#print axioms unknown_no_request
#print axioms fault_keeps
#print axioms uncancelled_repark_removes
#print axioms exit_removes
#print axioms take_once
#print axioms cancel_mixed
#print axioms cancelled_repark_stale
#print axioms repeated_cancel_fault_only
#print axioms cleanup_repark_retains
#print axioms cleanup_exit_removes
end Vesper.ContinuationTableProof
