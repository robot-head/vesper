namespace Resumption.Vesper.Session
open Transfer ResumeEquations Scalar Temporaries

theorem local_frame (s : ParkSeeds) (seed : Scalar.Seeds) (body : Body) (b : SessionBuilder)
    (ty : Ty) (key : UInt64) (x : Value) (valid : key.toNat < body.addresses.size)
    (source : LocalName b.raw (var_at body.locals key).id x.id) (typed : ty.code ≠ invalid) :
    let ready := commitRaw b (afterUse b)
    SpillInput x (spillCost ready x) (x,ready) → ready.raw.f.slots.size < invalid.toNat →
    ∃ (state : SessionBuilder) (address : Var), address.id ≠ invalid ∧
      (spillAddress body key address).addresses[key.toNat]? = some address.id ∧
      NativeFrames.Vesper.PhysicalSpill state.raw.f.slots b.raw.f.slots.size (value_type ready x).1 ∧
      ∃ bound, ∀ k ≥ bound, «Body::spill$fuel» (m := Option) k body b ty key =
        some ((),spillAddress body key address,state) := by
  intro ready input room
  obtain ⟨state, address, fresh, stored, table, run⟩ :=
    local_spill_slots s seed body b ty key x valid source typed input room
  refine ⟨state, address, fresh, stored, ?_, run⟩
  rw [table]
  have keep : ready.raw.f.slots = b.raw.f.slots := ensured_slots b.raw
  have physical := NativeFrames.Vesper.spill_images ready (value_type ready x).1
    (no_error _ input.space.ready) room
  rw [keep] at physical
  exact physical

end Resumption.Vesper.Session
