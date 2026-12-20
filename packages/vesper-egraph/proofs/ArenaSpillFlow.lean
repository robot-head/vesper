namespace Resumption.Vesper.Session
open Transfer ResumeEquations Scalar Temporaries

structure SpillFrame (b c : Builder) : Prop where
  ssa : c.ssa = b.ssa
  names : c.var_types = b.var_types
  values : ∀ id, InRange id b.f.vals.size →
    InRange id c.f.vals.size ∧ «Func::value_type» c.f id = «Func::value_type» b.f id

theorem generated_frame (b : Builder) (d : InstData) (ty : UInt32) (args : I) :
    let out := oneAnswer (builtArgs b d args ty)
    Generated b d args ty out → SpillFrame b out.2 := by
  intro out gen
  refine ⟨gen.preserves.ssa,emitted_names _ _ _ _,?_⟩
  intro id valid
  have kept : «Func::val» out.2.f id = «Func::val» b.f id := by
    simp only [«Func::val»,«$block_Func::val_0»,widen,gen.values,Array.getElem?_push_lt valid.2,
      Array.getElem?_eq_getElem valid.2]
  refine ⟨⟨valid.1,?_⟩,?_⟩
  · rw [gen.values,Array.size_push]; exact Nat.lt_succ_of_lt valid.2
  · simp only [«Func::value_type»,«$block_Func::value_type_0»,kept]

theorem store_frame (b : SessionBuilder) (ptr v : Value) (off : Int32)
    (room : Room b.raw storeOperands) :
    SpillFrame b.raw (written b ptr v off plainFlags).2.raw := by
  let state := (written b ptr v off plainFlags).2.raw
  have same : state.f.vals = b.raw.f.vals :=
    (record b.raw (storeRow off plainFlags) #[v.id,ptr.id] room).unchanged
  refine ⟨(store_state b.raw v.id ptr.id off room plainFlags).1,
    (ensured_types (withArgs b.raw #[v.id,ptr.id])).1,?_⟩
  intro id valid
  change InRange id state.f.vals.size ∧ «Func::value_type» state.f id = _
  simp only [«Func::value_type»,«$block_Func::value_type_0»,«Func::val»,«$block_Func::val_0»,same]
  exact ⟨valid,trivial⟩

theorem SpillFrame.transport {b c : SessionBuilder} {x ptr : Value} {n m : Nat}
    (frame : SpillFrame b.raw c.raw) (ok : SpillInput ptr n (x,b))
    (cap : Capacity c.raw ptr.id m) : SpillInput ptr m (x,c) := by
  obtain ⟨live,typed⟩ := frame.values x.id ok.value.valid
  refine ⟨cap,?_,⟨live,?_⟩,?_,?_⟩ <;> dsimp only
  · rw [(frame.values ptr.id ok.space.context).2]; exact ok.pointer
  · rw [typed]; exact ok.value.type
  · rw [frame.ssa]; exact ok.table
  · rw [frame.names]; exact ok.names

theorem clear_input (s : ParkSeeds) (b : SessionBuilder) (ptr x : Value) (offset : UInt32)
    (n spare : Nat) (ok : SpillInput ptr (spare+n*clearCost) (x,b)) :
    SpillInput ptr spare (x,zeroStores ptr n offset b) := by
  induction n generalizing offset b with
  | zero => exact ok.weaken (Nat.le_add_right _ _)
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at ok
    let zero := made b ty_i64 0
    obtain ⟨_,_,rfl,space,_,_,_⟩ :=
      make_constant s b ptr (spare+n*clearCost+storeOperands) ty_i64 0 ok.space
    have room : Room b.raw 0 := {ok.space.space.toRoom with args := by have h := ok.space.args; dsimp only at h; omega}
    have first : SpillFrame b.raw zero.2.raw :=
      generated_frame b.raw _ _ _ (typed_one b.raw (constantRow ty_i64 0) ty_i64.code #[] room)
    have next : Room zero.2.raw storeOperands :=
      {space.space.toRoom with args := by have := space.args; unfold zero; omega}
    have second := store_frame zero.2 ptr zero.1 (Int32.ofInt (Int.ofNat offset.toNat)) next
    have mid := SpillFrame.transport (c := zero.2) first ok space
    have final := (zero_store s b ptr offset (spare+n*clearCost) ok.space).1
    exact ih (zeroStore b ptr offset) _ (SpillFrame.transport second mid final)

theorem slot_input (b : SessionBuilder) (x : Value) (n : Nat)
    (ok : SpillInput x n (x,b)) (slots : b.raw.f.slots.size < invalid.toNat) :
    let plan := planSlot b x
    plan.2.1.id ≠ invalid ∧
      plan.2.2.raw.f.slots[plan.2.1.id.toNat]? = some ⟨plan.1,spillAlignShift⟩ ∧
      SpillInput x n (x,plan.2.2) := by
  have good : «Builder::ok» b.raw = true := no_error _ ok.space.ready
  let ty := Ty.mk («Func::value_type» b.raw.f x.id)
  have alloc := spill_allocation b ty good slots
  simp only [planSlot,spill_type b x x n ok,commitRaw,slot_create,good,ite_true]
  simp only [slot_create,good,ite_true] at alloc
  have cap := ok.space
  exact ⟨alloc.1,alloc.2.2.1,
    ⟨⟨⟨cap.ready.1,cap.ready.2⟩,⟨cap.writable.position,cap.writable.openBlock,cap.writable.fits⟩,
      cap.inside,cap.context,cap.insts,cap.args,cap.vals,cap.results⟩,
      ok.pointer,⟨ok.value.valid,ok.value.type⟩,ok.table,ok.names⟩⟩

theorem address_input (s : Scalar.Seeds) (b : SessionBuilder) (x : Value) (ty : Ty)
    (slot : Slot) (n : Nat) (ok : SpillInput x (n+1) (x,b)) (valid : ty.code ≠ invalid) :
    ∃ ptr next, SpillInput ptr n (x,next) ∧ commitRaw b next = next ∧
      next.raw.f.slots = b.raw.f.slots ∧
      ∃ bound, ∀ k ≥ bound,
        «ins_stack_addr$fuel» (m := Option) k b ty slot 0 = some (ptr,next) := by
  have room : Room b.raw 0 := by
    have h := ok.space.args
    dsimp only at h
    exact {ok.space.space.toRoom with args := by omega}
  obtain ⟨gen,q,run⟩ := address_generated s b ty slot 0 room
  let d := addressRow ty slot 0
  let out := oneAnswer (builtArgs b.raw d #[] ty.code)
  have frame := generated_frame b.raw d ty.code #[] gen
  have cap := address_capacity b.raw d ty.code x.id n out ok.space gen
  obtain ⟨live,typed⟩ := frame.values x.id ok.value.valid
  refine ⟨(combine b out).1,(combine b out).2,⟨cap.1,?_,⟨live,?_⟩,?_,?_⟩,rfl,emitted_slots b.raw d #[] ty.code,q,
    fun k hk => (run k hk).2⟩
  · change «Func::value_type» out.2.f out.1 ≠ invalid
    rw [gen.kind]; exact valid
  · change «Func::value_type» out.2.f x.id ≠ invalid
    rw [typed]; exact ok.value.type
  · change ReadyTable out.2.ssa
    rw [frame.ssa]; exact ok.table
  · change out.2.var_types.size < invalid.toNat
    rw [frame.names]; exact ok.names

abbrev spillTailCost := storeOperands + spillConversionCost

def spillCost (b : SessionBuilder) (x : Value) := spillTailCost + spillWords b x * clearCost + 1

theorem planned_slots (b : SessionBuilder) (x : Value) (n : Nat)
    (ok : SpillInput x n (x,b)) :
    (planSlot b x).2.2.raw.f.slots =
      b.raw.f.slots.push ⟨spillWidth (value_type b x).1,spillAlignShift⟩ := by
  have good : «Builder::ok» b.raw = true := no_error _ ok.space.ready
  simp only [planSlot,spill_type b x x n ok,commitRaw,slot_create,good,ite_true]
  rfl

theorem local_spill_slots (s : ParkSeeds) (seed : Scalar.Seeds) (body : Body) (b : SessionBuilder)
    (ty : Ty) (key : UInt64) (x : Value) (valid : key.toNat < body.addresses.size)
    (source : LocalName b.raw (var_at body.locals key).id x.id) (typed : ty.code ≠ invalid) :
    let ready := commitRaw b (afterUse b)
    SpillInput x (spillCost ready x) (x,ready) → ready.raw.f.slots.size < invalid.toNat →
    ∃ (state : SessionBuilder) (address : Var), address.id ≠ invalid ∧
      (spillAddress body key address).addresses[key.toNat]? = some address.id ∧
      state.raw.f.slots = b.raw.f.slots.push ⟨spillWidth (value_type ready x).1,spillAlignShift⟩ ∧
      ∃ bound, ∀ k ≥ bound, «Body::spill$fuel» (m := Option) k body b ty key =
        some ((),spillAddress body key address,state) := by
  intro ready input slots
  let plan := planSlot ready x
  let words := spillWords ready x
  obtain ⟨u,read⟩ := use_local seed.resolver b (var_at body.locals key) x source
  obtain ⟨_,_,allocated⟩ := slot_input ready x _ input slots
  obtain ⟨ptr,next,start,same,slotsAfter,p,addr⟩ := address_input seed plan.2.2 x ty plan.2.1
    (spillTailCost+words*clearCost) allocated typed
  let cleared := zeroStores ptr words 0 next
  obtain ⟨_,_,q,clear⟩ := zero_stores s next ptr 0 words spillTailCost start.space
  have enough := clear_input s next ptr x 0 words spillTailCost start
  obtain ⟨out,ok,convertedSlots⟩ := conversion_ready seed.emit body key cleared ptr x enough
  obtain ⟨r,convert⟩ := ok.converted
  obtain ⟨saved,_,t,publish⟩ := spill_published s seed.tables body cleared ptr x out.1 key out.2 valid
    ok.space ok.live ok.pointer ok.table ok.names
  let state := (written (commitRaw cleared out.2) ptr out.1 0 plainFlags).2
  let bound := max (max u p) (max q (max r t))
  have done (j : Nat) (hj : j ≥ bound) :=
    publish (j+8) (by unfold bound at hj; omega)
      (by rw [spill_conversion]; exact convert j (by unfold bound at hj; omega))
  obtain ⟨_,stored,fresh⟩ := done bound (Nat.le_refl _)
  refine ⟨writeTemp state ptr saved,⟨nextVar state.raw⟩,fresh,stored,?_,
    spillBudget (bound+8) ready x + 4,?_⟩
  · change state.raw.f.slots = _
    refine Eq.trans ((written_slots (commitRaw cleared out.2) ptr out.1 0).trans
      (convertedSlots.trans ((cleared_slots ptr words 0 next).trans slotsAfter))) ?_
    rw [show plan.2.2.raw.f.slots = _ from planned_slots ready x _ input]
    exact congrArg (fun slots => slots.push ⟨spillWidth (value_type ready x).1,spillAlignShift⟩)
      (ensured_slots b.raw)
  intro k hk
  obtain ⟨j,hj,rfl⟩ : ∃ j ≥ bound, k = spillBudget (j+8) ready x + 4 := by
    unfold spillBudget at *
    exact ⟨k - (8 + 1 + clearDepth (spillWords ready x) + 4),by omega,by omega⟩
  have fuel : bound ≤ spillBudget (j+8) ready x := by unfold spillBudget; omega
  have finish := done j hj
  unfold bound at hj fuel
  rw [spill_execution (j+8) body b ty key x ptr (afterUse b) next
    (read (spillBudget (j+8) ready x+2) (by omega)).2
    (addr (spillBudget (j+8) ready x) (by omega))]
  rw [same,clear (j+8+1) (by omega),Option.bind_some]
  exact finish.1

theorem local_spill_ready (s : ParkSeeds) (seed : Scalar.Seeds) (body : Body) (b : SessionBuilder)
    (ty : Ty) (key : UInt64) (x : Value) (valid : key.toNat < body.addresses.size)
    (source : LocalName b.raw (var_at body.locals key).id x.id) (typed : ty.code ≠ invalid) :
    let ready := commitRaw b (afterUse b)
    SpillInput x (spillCost ready x) (x,ready) → ready.raw.f.slots.size < invalid.toNat →
    ∃ (state : SessionBuilder) (address : Var), address.id ≠ invalid ∧
      (spillAddress body key address).addresses[key.toNat]? = some address.id ∧
      ∃ bound, ∀ k ≥ bound, «Body::spill$fuel» (m := Option) k body b ty key =
        some ((),spillAddress body key address,state) := by
  intro ready input slots
  obtain ⟨state, address, fresh, stored, _, run⟩ :=
    local_spill_slots s seed body b ty key x valid source typed input slots
  exact ⟨state, address, fresh, stored, run⟩

end Resumption.Vesper.Session
