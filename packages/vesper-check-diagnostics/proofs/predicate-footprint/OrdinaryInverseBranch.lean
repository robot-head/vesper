import OrdinaryInversePrefix
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

theorem ordinary_leaf_branch_inverse (fuel : Nat) (a : Ast) (ty : UInt32)
    (s : Shape) (depth : UInt64) (p q : Prover) (v : Val)
    (hleaf : leaf s=true)
    (h : «$block_fresh_typed_32$fuel» (m:=Option) fuel s ty a depth p=some (v,q)) :
    ∃ k item p1, fuel=k+3 ∧
      «fresh_val$fuel» (m:=Option) k p s=some (item,p1) ∧ projectedScalar p (item,p1)=(v,q) := by
  by_cases hf : 3≤fuel
  · obtain ⟨k,rfl⟩ : ∃ k, fuel=k+3 := ⟨fuel-3,by omega⟩
    cases hr : «fresh_val$fuel» (m:=Option) k p s with
    | none => simp [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,hr] at h
    | some pair =>
      rcases pair with ⟨item,p1⟩
      exact ⟨k,item,p1,rfl,hr,by simpa [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,hr,projectedScalar] using h⟩
  · have hh : fuel=0 ∨ fuel=1 ∨ fuel=2 := by omega
    rcases hh with rfl|rfl|rfl <;>
      simp [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,VesperDiverge.diverge] at h

theorem ordinary_product_branch_inverse (fuel : Nat) (a : Ast) (ty : UInt32)
    (s : Shape) (depth : UInt64) (p q : Prover) (v : Val)
    (hleaf : leaf s=false) (hkind : s.kind=7)
    (h : «$block_fresh_typed_32$fuel» (m:=Option) fuel s ty a depth p=some (v,q))
    (healthy : v.kind≠5) :
    ∃ k, fuel=k+8 ∧ depth<6 ∧
      «$block_fresh_typed_63$fuel» (m:=Option) k 0 (element_count a ty) p.pending_kids.size.toUInt64 ty a depth p=some (v,q) := by
  have hd : depth<6 := by
    by_cases hd : depth<6
    · exact hd
    · have high : depth≥6 := UInt64.not_lt.mp hd
      by_cases hf : 7≤fuel
      · obtain ⟨k,rfl⟩ : ∃ k, fuel=k+7 := ⟨fuel-7,by omega⟩
        simp [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
          «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,hkind,
          «$block_fresh_typed_57$fuel»,«$block_fresh_typed_58$fuel»,high] at h
        exact False.elim (healthy (by rw [←h.1];rfl))
      · have hh : fuel=0 ∨ fuel=1 ∨ fuel=2 ∨ fuel=3 ∨ fuel=4 ∨ fuel=5 ∨ fuel=6 := by omega
        rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
            «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,hkind,
            «$block_fresh_typed_57$fuel»,«$block_fresh_typed_58$fuel»,high,VesperDiverge.diverge] at h
  have low : ¬depth≥6 := UInt64.not_le.mpr hd
  by_cases hf : 8≤fuel
  · obtain ⟨k,rfl⟩ : ∃ k, fuel=k+8 := ⟨fuel-8,by omega⟩
    exact ⟨k,rfl,hd,by simpa [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
      «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,hkind,
      «$block_fresh_typed_57$fuel»,«$block_fresh_typed_58$fuel»,low,
      «$block_fresh_typed_60$fuel»,«$block_fresh_typed_61$fuel»] using h⟩
  · have hh : fuel=0 ∨ fuel=1 ∨ fuel=2 ∨ fuel=3 ∨ fuel=4 ∨ fuel=5 ∨ fuel=6 ∨ fuel=7 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
        «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,hkind,
        «$block_fresh_typed_57$fuel»,«$block_fresh_typed_58$fuel»,low,
        «$block_fresh_typed_60$fuel»,«$block_fresh_typed_61$fuel»,VesperDiverge.diverge] at h

end Vesper
#print axioms Vesper.ordinary_leaf_branch_inverse
#print axioms Vesper.ordinary_product_branch_inverse
