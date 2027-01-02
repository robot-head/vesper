import OrdinaryDescriptorOrigin
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

-- Exact actual loop, not an admitted schedule: the source has no result
-- after insufficient fuel and a failed child yields unknown (kind5).
theorem ordinary_loop_success_next (fuel : Nat) (a : Ast) (ty : UInt32)
    (depth i bound mark : UInt64) (p out : Prover) (v : Val)
    (hi : i<bound)
    (h : «$block_fresh_typed_63$fuel» (m:=Option) fuel i bound mark ty a depth p=some (v,out))
    (healthy : v.kind≠5) :
    ∃ rest item q, fuel=rest+5 ∧
      «fresh_typed$fuel» (m:=Option) (rest+3) a p (element_type a ty i) (depth+1)=some (item,q) ∧
      item.kind≠5 ∧
      «$block_fresh_typed_63$fuel» (m:=Option) rest (i+1) bound mark ty a depth
        (appendChild q item (element_label a ty i))=some (v,out) := by
  cases fuel with
  | zero => simp [«$block_fresh_typed_63$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases f with
    | zero => simp [«$block_fresh_typed_63$fuel»,«$block_fresh_typed_64$fuel»,hi,VesperDiverge.diverge] at h
    | succ f =>
      let r := «fresh_typed$fuel» (m:=Option) f a p (element_type a ty i) (depth+1)
      have hc : «$block_fresh_typed_63$fuel» (m:=Option) (f+2) i bound mark ty a depth p =
          r.bind fun (item,q) =>
            if item.kind=5 then «$block_fresh_typed_66$fuel» (m:=Option) f mark a q
            else «$block_fresh_typed_67$fuel» (m:=Option) f i bound mark i item ty a depth q := by
        simp only [«$block_fresh_typed_63$fuel»,hi,decide_true,ite_true,
          «$block_fresh_typed_64$fuel»,Bind.bind,Option.bind,r]
        cases «fresh_typed$fuel» (m:=Option) f a p (element_type a ty i) (depth+1) with
        | none => rfl
        | some pair =>
          rcases pair with ⟨item,q⟩
          by_cases bad : item.kind=5 <;> simp [bad,beq_eq_false_iff_ne.mpr]
      change «$block_fresh_typed_63$fuel» (m:=Option) (f+2) i bound mark ty a depth p=some (v,out) at h
      rw [hc] at h
      cases hr : r with
      | none => simp [hr] at h
      | some pair =>
        rcases pair with ⟨item,q⟩
        by_cases bad : item.kind=5
        · simp only [hr,Option.bind_some,bad,ite_true] at h
          cases f with
          | zero => simp [«$block_fresh_typed_66$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            rw [fresh_failed_projected] at h
            have hv : unknown=v := (Prod.mk.inj (Option.some.inj h)).1
            rw [←hv] at healthy
            exact False.elim (healthy rfl)
        · simp only [hr,Option.bind_some,bad,ite_false] at h
          have hchild : «fresh_typed$fuel» (m:=Option) f a p (element_type a ty i) (depth+1)=some (item,q) := hr
          cases f with
          | zero => simp [«$block_fresh_typed_67$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            cases f with
            | zero => simp [«$block_fresh_typed_67$fuel»,«$block_fresh_typed_68$fuel»,VesperDiverge.diverge] at h
            | succ f =>
              cases f with
              | zero => simp [«$block_fresh_typed_67$fuel»,«$block_fresh_typed_68$fuel»,«$block_fresh_typed_70$fuel»,VesperDiverge.diverge] at h
              | succ f =>
                exact ⟨f,item,q,rfl,hchild,bad,h⟩

theorem ordinary_loop_success_end (fuel : Nat) (a : Ast) (ty : UInt32)
    (depth i bound mark : UInt64) (p out : Prover) (v : Val)
    (hi : ¬i<bound)
    (h : «$block_fresh_typed_63$fuel» (m:=Option) fuel i bound mark ty a depth p=some (v,out)) :
    ∃ tail, fuel=tail+2 ∧
      «$block_fresh_typed_65$fuel» (m:=Option) (tail+1) mark a p=some (v,out) := by
  cases fuel with
  | zero => simp [«$block_fresh_typed_63$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [fresh_ordinary_terminal_dispatch _ _ _ _ _ _ _ _ hi] at h
    cases f with
    | zero => simp [«$block_fresh_typed_65$fuel»,VesperDiverge.diverge] at h
    | succ f => exact ⟨f,rfl,h⟩

end Vesper
#print axioms Vesper.ordinary_loop_success_next
#print axioms Vesper.ordinary_loop_success_end
