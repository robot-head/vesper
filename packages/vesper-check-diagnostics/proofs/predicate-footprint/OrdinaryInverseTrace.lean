import OrdinaryInverseCuts
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

theorem pending_budget_weaken {p : Prover} {fuel n : Nat}
    (h : PendingBudget p fuel) (hn : n≤fuel) : PendingBudget p n := by
  exact ⟨h.1,by have hh:=h.2; omega⟩

-- Finite projection from genuine successful execution. The row type need
-- not yet be classified ordinary: this gives actual child results even
-- if children are special forms, not a semantic descriptor certificate.
theorem ordinary_actual_rows_inverse (fuel : Nat) (a : Ast) (ty : UInt32)
    (depth i bound mark : UInt64) (p out : Prover) (v : Val)
    (hb : PendingBudget p fuel)
    (h : «$block_fresh_typed_63$fuel» (m:=Option) fuel i bound mark ty a depth p=some (v,out))
    (healthy : v.kind≠5) :
    ∃ tail j final ks ls,
      OrdinaryRowsTrace a ty depth bound mark fuel i p (tail+2) j final ks ls ∧
      ¬j<bound ∧
      fuel=tail+2+5*ks.length ∧
      «$block_fresh_typed_65$fuel» (m:=Option) (tail+1) mark a final=some (v,out) := by
  induction fuel using Nat.strongRecOn generalizing i p with
  | ind fuel ih =>
    by_cases hi : i<bound
    · obtain ⟨rest,item,q,hfuel,child,hitem,follow⟩ :=
        ordinary_loop_success_next fuel a ty depth i bound mark p out v hi h healthy
      have hcb : PendingBudget p (rest+3) := pending_budget_weaken hb (by omega)
      have hp := fresh_typed_init (rest+3) a p (element_type a ty i) (depth+1) item q hcb child
      have hq : PendingBudget q (rest+1) := by
        constructor
        · rw [PendingShape,hp.1.2.2.2.1,hp.1.2.2.2.2]
          exact hb.1
        · rw [hp.1.2.2.2.1]
          have hh:=hb.2
          omega
      have hb' := pending_budget_push item (element_label a ty i) hq
      obtain ⟨tail,j,final,ks,ls,tr,done,cost,terminal⟩ :=
        ih rest (by omega) (i+1) (appendChild q item (element_label a ty i)) hb' follow
      refine ⟨tail,j,final,item::ks,element_label a ty i::ls,?_,done,?_,terminal⟩
      · rw [hfuel]
        exact ordinary_rows_next_guarded item hi hcb child hitem tr
      · simp
        omega
    · obtain ⟨tail,hfuel,terminal⟩ := ordinary_loop_success_end fuel a ty depth i bound mark p out v hi h
      refine ⟨tail,i,p,[],[],?_,hi,by simpa using hfuel,terminal⟩
      rw [hfuel]
      exact .done

-- Actual physical terminal guard inversion: non-unknown output can
-- never be an abandon branch. Use exact pure generated make_product,
-- then transfer the modular guard to Nat via the representability proof
-- of the actual pending trace and an explicit representable store premise.
theorem make_product_healthy_guards (p : Prover) (mark : UInt64)
    (healthy : (make_product p mark).1.kind≠5) :
    p.pending_kids.size.toUInt64-mark≠0 ∧
    p.pending_kids.size.toUInt64-mark≤256 ∧ p.kids.size.toUInt64≤65536 := by
  have hn : p.pending_kids.size.toUInt64-mark≠0 := by
    intro bad
    apply healthy
    simp [make_product,bad,abandon_product,unknown]
  have hw : p.pending_kids.size.toUInt64-mark≤256 := by
    by_cases bad : (256:UInt64)<p.pending_kids.size.toUInt64-mark
    · exfalso
      apply healthy
      simp [make_product,hn,bad,abandon_product,unknown]
    · exact UInt64.not_lt.mp bad
  have hk : p.kids.size.toUInt64≤65536 := by
    by_cases bad : (65536:UInt64)<p.kids.size.toUInt64
    · exfalso
      apply healthy
      simp [make_product,hn,UInt64.not_lt.mpr hw,bad,abandon_product,unknown]
    · exact UInt64.not_lt.mp bad
  exact ⟨hn,hw,hk⟩

theorem ordinary_terminal_healthy_guards (tail : Nat) (a : Ast) (p q : Prover)
    (mark : UInt64) (v : Val)
    (h : «$block_fresh_typed_65$fuel» (m:=Option) (tail+1) mark a p=some (v,q))
    (hv : v.kind≠5) :
    p.pending_kids.size.toUInt64-mark≠0 ∧
    p.pending_kids.size.toUInt64-mark≤256 ∧ p.kids.size.toUInt64≤65536 := by
  rw [fresh_terminal_projected] at h
  have he : (make_product p mark).1=v := (Prod.mk.inj (Option.some.inj h)).1
  exact make_product_healthy_guards p mark (he ▸ hv)
end Vesper
#print axioms Vesper.pending_budget_weaken
#print axioms Vesper.ordinary_actual_rows_inverse
#print axioms Vesper.make_product_healthy_guards
#print axioms Vesper.ordinary_terminal_healthy_guards
