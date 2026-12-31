namespace Resumption.Vesper.Session
open Transfer Scalar Temporaries

def withDeferred (b : SessionBuilder) (t : Ssa) (v ty : UInt32) :=
  let start := ensure b.raw
  {b with raw := {start with f := growParams start.f b.raw.position ty,
                              ssa := queuedRead t b.raw.position v}}

theorem deferred_room (b : SessionBuilder) (t : Ssa) (v ty : UInt32) (n : Nat)
    (room : RoomFor b (n+1)) : RoomFor (withDeferred b t v ty) n := by
  obtain ⟨ready,write,_,results⟩ := ensure_ready b.raw room.writable room.ready
  obtain ⟨kept,insts,pos⟩ := ensured b.raw
  obtain ⟨_,_,inside,rows,vals,args,ends⟩ := room
  dsimp only [state] at inside rows vals args ends
  refine ⟨⟨ready.1,ready.2⟩,⟨write.position,write.openBlock,write.fits⟩,?_,?_,?_,?_,?_⟩
  all_goals simp only [state,withDeferred,growParams,installParam,Array.size_setIfInBounds,Array.size_push,
    pos,kept.blocks,insts,kept.vals,kept.args,results] <;> omega

theorem deferred_table (b : SessionBuilder) (t : Ssa) (v ty x : UInt32)
    (room : TwoSlots b.raw.ssa)
    (stored : Defined (nextSearch (cleared b.raw.ssa)) t v b.raw.position x) :
    ReadyTable (withDeferred b t v ty).raw.ssa := by
  have pre : TwoSlots (nextSearch (cleared b.raw.ssa)) :=
    ⟨⟨⟨room.ready.shape.aligned,room.ready.shape.power,room.ready.shape.spare⟩,
      same_index (s := b.raw.ssa) rfl room.ready.indexed,room.ready.growth⟩,room.range,room.spare⟩
  have post := defined_again pre stored
  exact ⟨⟨post.shape.aligned,post.shape.power,post.shape.spare⟩,same_index (s := t) rfl post.indexed,post.growth⟩

theorem deferred_live (b : SessionBuilder) (t : Ssa) (v ty : UInt32)
    (typed : ty ≠ invalid) (rows : RoomFor (withDeferred b t v ty) freshSpillRows) :
    Live (withDeferred b t v ty).raw (answerId (ensure b.raw).f) := by
  let f := (ensure b.raw).f
  have size : (f.vals.push ⟨paramKind,b.raw.position,(«Func::blk» f b.raw.position).pn,ty⟩).size + freshSpillRows ≤ invalid.toNat := rows.vals
  rw [Array.size_push] at size
  have index : (answerId f).toNat = f.vals.size := Transfer.narrow _ (by have := invalid.toNat_lt; omega)
  have valid : answerId f ≠ invalid := by
    intro bad
    rw [bad] at index
    omega
  refine ⟨⟨valid,?_⟩,?_⟩
  · change (answerId f).toNat < (f.vals.push ⟨paramKind,b.raw.position,(«Func::blk» f b.raw.position).pn,ty⟩).size
    rw [index,Array.size_push]
    omega
  · change «Func::value_type» (growParams f b.raw.position ty) (answerId f) ≠ invalid
    simp only [«Func::value_type»,«$block_Func::value_type_0»,«Func::val»,«$block_Func::val_0»,
      growParams,installParam,widen,index,Array.getElem?_push_size]
    exact typed

theorem deferred_spill (s : ParkSeeds) (seed : Scalar.Seeds) (r : Remote) (move : MovePreds)
    (body : Body) (b : SessionBuilder) (ptr : Ty) (index : UInt64) (ty : UInt32)
    (valid : index.toNat < body.addresses.size) (typed : ptr.code ≠ invalid)
    (space : RoomFor b (freshSpillRows+1))
    (idle : b.raw.ssa.call_kind.size = 0) (small : b.raw.ssa.results.size < UInt64.size)
    (unsealed : «Ssa::is_sealed» b.raw.ssa b.raw.position = false)
    (absent : parent b.raw.ssa b.raw.position = invalid)
    (table : TwoSlots b.raw.ssa) :
    let v := var_at body.locals index
    let x := Value.mk (answerId (ensure b.raw).f)
    b.raw.var_types[(w v.id).toNat]? = some ty → ty ≠ invalid →
    valueAt b.raw.ssa (key v.id b.raw.position) = invalid →
    b.raw.var_types.size < invalid.toNat → b.raw.f.slots.size < invalid.toNat →
    ∃ t, Defined (nextSearch (cleared b.raw.ssa)) t v.id b.raw.position x.id ∧
      let used := withDeferred b t v.id ty
      ∃ (state : SessionBuilder) (address : Var), address.id ≠ invalid ∧
        (spillAddress body index address).addresses[index.toNat]? = some address.id ∧
        state.raw.f.slots = used.raw.f.slots.push ⟨spillWidth (value_type used x).1,spillAlignShift⟩ ∧
        PreservesSources used.raw state.raw ∧ SpillRoom used state (spillCost used x) ∧
        ∃ bound, ∀ k ≥ bound, «Body::spill$fuel» (m := Option) k body b ptr index =
          some ((),spillAddress body index address,state) := by
  intro v x declared good miss names slots
  have pre : ReadyTable (nextSearch (cleared b.raw.ssa)) :=
    ⟨⟨table.ready.shape.aligned,table.ready.shape.power,table.ready.shape.spare⟩,
      same_index (s := b.raw.ssa) rfl table.ready.indexed,table.ready.growth⟩
  obtain ⟨t,stored,q,get⟩ := deferred_builder r move b.raw _ v.id ty x.id space.ready space.writable idle small
    declared good miss absent unsealed pre (append_params _ _ ty)
  refine ⟨t,stored,?_⟩
  intro used
  have rows := deferred_room b t v.id ty _ space
  have reserve := deferred_table b t v.id ty x.id table stored
  have input := source_input used x _ rows (Nat.le_refl _) (deferred_live b t v.id ty good rows) reserve
    (by change (ensure b.raw).var_types.size < _; rw [(ensured_types b.raw).1]; exact names)
  apply spill_after_read s seed body b ptr index x valid used _ typed input
    (by change (ensure b.raw).f.slots.size < _; rw [ensured_slots]; exact slots)
  refine ⟨q+1,?_⟩
  intro k high
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  change «use_var$fuel» (m := Option) (j+1) b v = _
  simp only [«use_var$fuel»,get j (by omega),Option.bind_eq_bind,Option.bind_some]
  rfl

end Resumption.Vesper.Session
