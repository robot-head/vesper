namespace Resumption.Vesper.Session
open Transfer ResumeEquations

def choose (c : ParkCalls) (r : Request) (x : Value) (d : Destinations) : SessionBuilder :=
  let v := advance c d.builder x responseValue d.value d.rest
  let e := advance c v x responseError d.error d.finalTest
  turn c e x responseCancel d.cancel r.violation d.value

noncomputable def chooseFuel (k : Nat) (r : Request) (x : Value) (d : Destinations) :
    Option SessionBuilder := do
  let v ← advanceFuel k d.builder x responseValue d.value d.rest
  let e ← advanceFuel k v x responseError d.error d.finalTest
  turnFuel k e x responseCancel d.cancel r.violation d.value

def deliver (c : ParkCalls) (r : Request) (signal : Signal) (d : Destinations)
    (ready : SessionBuilder) : Issued :=
  if r.buffer then
    let stage := c.plus ready signal.base r.staging
    (⟨signal.value,signal.base,d.error,d.cancel,d.join,true,stage.1⟩,stage.2)
  else (⟨signal.value,signal.base,d.error,d.cancel,d.join,false,value_of_word 0⟩,ready)

noncomputable def deliverFuel (k : Nat) (r : Request) (signal : Signal) (d : Destinations)
    (ready : SessionBuilder) : Option Issued := do
  if r.buffer then
    let stage ← «ins_iadd_imm$fuel» k ready signal.base r.staging
    return (⟨signal.value,signal.base,d.error,d.cancel,d.join,true,stage.1⟩,stage.2)
  else return (⟨signal.value,signal.base,d.error,d.cancel,d.join,false,value_of_word 0⟩,ready)

theorem route_calls (c : ParkCalls) (r : Request) (signal : Signal) :
    route c r signal =
      let d := allocate c.fresh signal.builder
      deliver c r signal d (choose c r signal.kind d) := by
  rfl

theorem route_path (k : Nat) (r : Request) (signal : Signal) :
    routeFuel k r signal =
      (do let d ← allocateFuel k signal.builder
          let b ← chooseFuel k r signal.kind d
          deliverFuel k r signal d b) := by
  simp only [routeFuel,allocateFuel,chooseFuel,advanceFuel,turnFuel,deliverFuel,
    Option.bind_eq_bind,Option.bind_assoc,Option.pure_def,Option.bind_some,switch]

theorem delivery_exact (s : ParkSeeds) (r : Request) (signal : Signal) (d : Destinations)
    (b : SessionBuilder) (ok : Headroom b.raw r.ctx.id 1)
    (live : InRange signal.base.id b.raw.f.vals.size) :
    ∃ out, Stable (fun k => deliver (parkOps s k) r signal d b)
      (fun k => deliverFuel k r signal d b) out := by
  obtain ⟨q,run⟩ := (add_exact s.arithmetic b r.ctx 0 signal.base r.staging ok.capacity live).1
  refine ⟨deliver (parkOps s q) r signal d b,q,?_⟩
  intro k h
  have exec (m : Nat) (hm : m ≥ q) :
      (parkOps s m).plus b signal.base r.staging = added b signal.base r.staging := (run m hm).1
  simp only [deliver,deliverFuel,exec q (Nat.le_refl _),exec k h,(run k h).2,
    Option.bind_eq_bind,Option.bind_some]
  split <;> exact ⟨trivial,rfl⟩


abbrev compareBranchSlots : Nat := 2
abbrev dispatchSlots : Nat := 3 * compareBranchSlots + 1

structure Entries (r : Request) (signal : Signal) (d : Destinations) : Prop where
  room : Headroom d.builder.raw r.ctx.id dispatchSlots
  live : InRange signal.kind.id d.builder.raw.f.vals.size
  base : InRange signal.base.id d.builder.raw.f.vals.size
  value : Target d.builder.raw d.value.id
  rest : Target d.builder.raw d.rest.id
  finalTest : Target d.builder.raw d.finalTest.id
  error : InRange d.error.id d.builder.raw.f.blocks.size
  cancel : InRange d.cancel.id d.builder.raw.f.blocks.size
  bad : InRange r.violation.id d.builder.raw.f.blocks.size
  restWait : Waiting d.builder.raw.ssa d.rest.id
  finalWait : Waiting d.builder.raw.ssa d.finalTest.id
  diff : d.finalTest.id ≠ d.rest.id
  first : d.value.id ≠ d.rest.id
  second : d.value.id ≠ d.finalTest.id

theorem entries_ready (r : Request) (signal : Signal) (d : Destinations)
    (ok : Decoded r (dispatchSlots+routeBlocks) signal)
    (h : Allocated signal.builder.raw r.ctx.id dispatchSlots d) :
    Entries r signal d := by
  have count := h.count
  have inside := h.pos
  have bound := h.limit
  have width := h.room.rows.fits
  have value := h.value
  have rest := h.rest
  have last := h.finalTest
  have error := h.error
  have cancel := h.cancel
  unfold routeBlocks finalTestOffset restOffset joinOffset cancelOffset errorOffset at count
  unfold finalTestOffset restOffset joinOffset cancelOffset errorOffset at last
  unfold restOffset joinOffset cancelOffset errorOffset at rest
  unfold cancelOffset errorOffset at cancel
  unfold errorOffset at error
  have valid (id : UInt32) (lt : id.toNat < d.builder.raw.f.blocks.size) :
      InRange id d.builder.raw.f.blocks.size := ⟨fun e => by rw [e] at lt; omega,lt⟩
  have target (id : UInt32) (lo : signal.builder.raw.f.blocks.size ≤ id.toNat)
      (hi : id.toNat < d.builder.raw.f.blocks.size) : Target d.builder.raw id := by
    refine ⟨h.room.rows.toAligned,h.room.status,valid id hi,?_,?_⟩
    · intro e
      rw [e] at lo
      omega
    unfold Available
    rw [Array.getElem?_eq_none (by omega)]
    simp
  refine ⟨h.room,?_,?_,target _ (by omega) (by omega),target _ (by omega) (by omega),
    target _ (by omega) (by omega),valid _ (by omega),valid _ (by omega),
    valid _ (by have := ok.target.2; omega),h.restWait,h.finalWait,?_,?_,?_⟩
  · rw [h.values]; exact ok.kind
  · rw [h.values]; exact ok.base
  all_goals intro e; have := congrArg UInt32.toNat e; omega

theorem following_target {b t : Builder} {ctx id : UInt32} {n : Nat} (h : ClosedTurn b t ctx n id)
    {x : UInt32} (old : Target b x) (ne : x ≠ id) : Target t x :=
  ⟨h.room.rows.toAligned,h.room.status,by rw [h.blocks]; exact old.inside,
    by rw [h.position]; exact ne,h.available x old.openSlot old.other⟩


theorem choice_ready (s : ParkSeeds) (tail : EffectTail) (r : Request) (signal : Signal)
    (d : Destinations) (h : Entries r signal d) :
    ∃ b : SessionBuilder, Headroom b.raw r.ctx.id 1 ∧ InRange signal.base.id b.raw.f.vals.size ∧
      Stable (fun k => choose (parkOps (withEffects s tail) k) r signal.kind d)
        (fun k => chooseFuel k r signal.kind d) b := by
  obtain ⟨v,hv,p,testV⟩ := advance_ready s tail d.builder r.ctx signal.kind
    responseValue d.value d.rest (2*compareBranchSlots+1) h.room h.live h.value.inside h.rest h.restWait
  obtain ⟨e,he,q,testE⟩ := advance_ready s tail v r.ctx signal.kind
    responseError d.error d.finalTest (compareBranchSlots+1) hv.room (hv.values h.live)
    (by rw [hv.blocks]; exact h.error) (following_target hv h.finalTest h.diff)
    (hv.pending _ h.diff h.finalWait)
  have target := following_target he (following_target hv h.value h.first) h.second
  obtain ⟨b,hb,u,testX⟩ := turn_ready (withEffects s tail) e r.ctx signal.kind
    responseCancel d.cancel r.violation d.value 1 he.room (he.values (hv.values h.live))
    (by rw [he.blocks,hv.blocks]; exact h.cancel) (by rw [he.blocks,hv.blocks]; exact h.bad) target
  refine ⟨b,hb.room,hb.values (he.values (hv.values h.base)),p+q+u,?_⟩
  intro k hk
  simp only [choose,chooseFuel,(testV k (by omega)).1,(testV k (by omega)).2,
    (testE k (by omega)).1,(testE k (by omega)).2,(testX k (by omega)).1,
    (testX k (by omega)).2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨trivial,trivial⟩

abbrev routeSpace : Nat := dispatchSlots + routeBlocks

theorem route_ready (s : ParkSeeds) (tail : EffectTail) (r : Request) (signal : Signal)
    (h : Decoded r routeSpace signal) :
    ∃ out, Stable (fun k => route (parkOps (withEffects s tail) k) r signal)
      (fun k => routeFuel k r signal) out := by
  obtain ⟨d,hd,p,new⟩ := allocate_ready (withEffects s tail) signal.builder r.ctx.id dispatchSlots h.space
  obtain ⟨b,hb,base,q,path⟩ := choice_ready s tail r signal d (entries_ready r signal d h hd)
  obtain ⟨out,u,finish⟩ := delivery_exact (withEffects s tail) r signal d b hb base
  refine ⟨out,p+q+u,?_⟩
  intro k hk
  simp only [route_calls,route_path,(new k (by omega)).1,(new k (by omega)).2,
    (path k (by omega)).1,(path k (by omega)).2,(finish k (by omega)).1,
    (finish k (by omega)).2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨trivial,trivial⟩

abbrev parkSpace : Nat := routeSpace + signalSpace + requestSpace

theorem park_ready (s : ParkSeeds) (tail : EffectTail) (r : Request) (b : SessionBuilder)
    (ty : UInt32) (ok : Headroom b.raw r.ctx.id parkSpace)
    (ev : InRange r.evidence.id b.raw.f.vals.size) (bad : InRange r.violation.id b.raw.f.blocks.size)
    (abi : ParkSignature b.raw r.ctx r.callee ty) :
    ∃ out, Stable (fun k => emitPark (parkOps (withEffects s tail) k) r b)
      (fun k => parkFuel k r b) out := by
  obtain ⟨signal,p,h,decode⟩ := through_response s tail r b ty routeSpace ok ev bad abi
  obtain ⟨out,q,dispatch⟩ := route_ready s tail r signal h
  refine ⟨out,p+q+3,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  simp only [park_calls,(decode m (by omega)).1,(decode m (by omega)).2]
  exact ⟨(dispatch (m+3) (by omega)).1,(dispatch m (by omega)).2⟩

end Resumption.Vesper.Session
