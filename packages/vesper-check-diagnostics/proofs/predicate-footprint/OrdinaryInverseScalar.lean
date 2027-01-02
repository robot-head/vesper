import OrdinaryInverseTrace
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

-- Actual unsigned fresh_val success inversion at exact residual fuel.
-- The ordinary dispatch has already excluded the opaque/nonleaf routes.
theorem fresh_val_unsigned_inverse (fuel : Nat) (p q : Prover) (width : UInt64) (v : Val)
    (h : «fresh_val$fuel» (m:=Option) fuel p (shape 1 width)=some (v,q))
    (hv : v.kind≠5) :
    ∃ tail t ctx, fuel=tail+8 ∧
      «fresh$fuel» (m:=Option) (tail+2) p.ctx 1 width=some (some t,ctx) ∧
      (v,q)=intern {p with ctx:=ctx} t := by
  -- The actual decision to enter fresh is after six block decrements.
  -- Below eight the actual intern/unknown return cannot complete.
  by_cases hf : 8≤fuel
  · obtain ⟨tail,rfl⟩ : ∃ tail, fuel=tail+8 := ⟨fuel-8,by omega⟩
    cases hr : «fresh$fuel» (m:=Option) (tail+2) p.ctx 1 width with
    | none => simp [«fresh_val$fuel»,shape,typed,hr] at h
    | some pair =>
      rcases pair with ⟨term,ctx⟩
      cases term with
      | none =>
        simp [«fresh_val$fuel»,shape,typed,hr] at h
        have hv' : v=unknown := h.1.symm
        exact False.elim (hv (by rw [hv'];rfl))
      | some t =>
        rw [fresh_val_unsigned_dispatch tail p width t ctx hr] at h
        exact ⟨tail,t,ctx,rfl,hr,(Option.some.inj h).symm⟩
  · have hh : fuel=0 ∨ fuel=1 ∨ fuel=2 ∨ fuel=3 ∨ fuel=4 ∨ fuel=5 ∨ fuel=6 ∨ fuel=7 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [«fresh_val$fuel»,«$block_fresh_val_10$fuel»,shape,typed,VesperDiverge.diverge] at h
    · cases hfresh : «fresh$fuel» (m:=Option) 0 p.ctx 1 width with
      | none => simp [hfresh] at h
      | some pair => rcases pair with ⟨term,ctx⟩; cases term <;> simp [hfresh] at h
    · cases hfresh : «fresh$fuel» (m:=Option) 1 p.ctx 1 width with
      | none => simp [hfresh] at h
      | some pair => rcases pair with ⟨term,ctx⟩; cases term <;> simp [hfresh] at h

-- Invert the actual ordinary leaf route with an explicit outer classification
-- at the actual residual fuel. The capacity bound is a genuine external
-- representability requirement, not a shape conclusion.
theorem ordinary_leaf_inverse (fuel : Nat) (a : Ast) (p q : Prover)
    (written : UInt32) (depth width : UInt64) (v : Val)
    (hs : type_shape a (normalizedTy a written)=shape 1 width)
    (hop : «option_payload$fuel» (m:=Option) (fuel+9) a (normalizedTy a written)=some none)
    (henum : enum_of_type_at a (normalizedTy a written) depth=Option.none)
    (hseq : sequence_element a (normalizedTy a written)=none)
    (hres : «result_type$fuel» (m:=Option) (fuel+3) a (normalizedTy a written)=some false)
    (wireFit : p.wires.size+width.toNat≤2^64)
    (h : «fresh_typed$fuel» (m:=Option) (fuel+11) a p written depth=some (v,q))
    (hv : v.kind≠5) :
    OrdinaryRun a written depth (fuel+11) p (.unsigned width.toNat) v q := by
  let ty := normalizedTy a written
  have hleaf : leaf (shape 1 width)=true := by simp [leaf,typed,shape]
  rw [ordinary_leaf_dispatch fuel a p written depth ty (shape 1 width) rfl hs hop henum hseq hres hleaf] at h
  cases hc : «fresh_val$fuel» (m:=Option) fuel p (shape 1 width) with
  | none => simp [hc] at h
  | some pair =>
    rcases pair with ⟨item,p1⟩
    have he : projectedScalar p (item,p1)=(v,q) := by simpa [hc] using h
    have hi : item.kind≠5 := by
      intro bad
      apply hv
      exact (congrArg Val.kind (congrArg Prod.fst he)).symm.trans bad
    obtain ⟨tail,t,ctx,hfuel,hfresh,hret⟩ := fresh_val_unsigned_inverse fuel p p1 width item hc hi
    have hwidth := (fresh_unsigned_success (tail+2) p.ctx width t ctx hfresh).2.2.2.1
    subst fuel
    have he' : projectedScalar p (intern {p with ctx:=ctx} t)=(v,q) := by rw [←hret]; exact he
    have hr := OrdinaryRun.unsigned (ty:=ty) (fuel:=tail) (p:=p) (t:=t) (ctx:=ctx)
      rfl hs hop henum hseq hres hfresh (by rw [hwidth];exact wireFit)
    rcases (Prod.mk.inj he') with ⟨h1,h2⟩
    change (intern {p with ctx:=ctx} t).1=v at h1
    rw [←h1,←h2]
    exact hr

end Vesper
#print axioms Vesper.fresh_val_unsigned_inverse
#print axioms Vesper.ordinary_leaf_inverse
