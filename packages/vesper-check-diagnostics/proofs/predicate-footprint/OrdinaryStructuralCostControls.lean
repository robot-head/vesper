import OrdinaryStructuralCost
import ObservedNested20
import ObservedNested21
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

theorem cost_two_index (i : UInt64) (h : i<2) : i=0 ∨ i=1 := by
  have hn:=UInt64.lt_iff_toNat_lt.mp h
  change i.toNat<2 at hn
  have hh : i.toNat=0 ∨ i.toNat=1 := by omega
  rcases hh with h|h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (UInt64.toNat_inj.mp h)

def costInner (i : Nat) : Nat×Nat := if i=0 then (8,0) else (16,0)
def costOuter (i : Nat) : Nat×Nat := if i=0 then (24,2) else (32,0)

theorem observed20_cost_inner : OrdinaryStaticCost sourceAst20 2 1 24 2 := by
  have hc : (element_count sourceAst20 (normalizedTy sourceAst20 2)).toNat=2 := rfl
  have ht : (ordinaryCostSum costInner 0 (element_count sourceAst20 (normalizedTy sourceAst20 2)).toNat).1=24 := by rw [hc];rfl
  have hk : (ordinaryCostSum costInner 0 (element_count sourceAst20 (normalizedTy sourceAst20 2)).toNat).2+(element_count sourceAst20 (normalizedTy sourceAst20 2)).toNat=2 := by rw [hc];rfl
  rw [←ht,←hk]

  refine OrdinaryStaticCost.product (written:=2) (depth:=1) costInner
    (plain_table_queries sourceAst20 2 ⟨7,0⟩ 1 row20_2_2_1) rfl rfl ?_
  intro i hi
  change i<2 at hi
  rcases cost_two_index i hi with rfl|rfl
  · change OrdinaryStaticCost sourceAst20 0 2 8 0
    exact OrdinaryStaticCost.unsigned (written:=0) (depth:=2)
      (plain_table_queries sourceAst20 0 ⟨1,8⟩ 2 row20_0_0_2) rfl
  · change OrdinaryStaticCost sourceAst20 1 2 16 0
    exact OrdinaryStaticCost.unsigned (written:=1) (depth:=2)
      (plain_table_queries sourceAst20 1 ⟨1,16⟩ 2 row20_1_1_2) rfl

theorem observed20_static_cost : OrdinaryStaticCost sourceAst20 4 0 56 4 := by
  have hc : (element_count sourceAst20 (normalizedTy sourceAst20 4)).toNat=2 := rfl
  have ht : (ordinaryCostSum costOuter 0 (element_count sourceAst20 (normalizedTy sourceAst20 4)).toNat).1=56 := by rw [hc];rfl
  have hk : (ordinaryCostSum costOuter 0 (element_count sourceAst20 (normalizedTy sourceAst20 4)).toNat).2+(element_count sourceAst20 (normalizedTy sourceAst20 4)).toNat=4 := by rw [hc];rfl
  rw [←ht,←hk]

  refine OrdinaryStaticCost.product (written:=4) (depth:=0) costOuter
    (plain_table_queries sourceAst20 4 ⟨7,0⟩ 0 row20_4_4_0) rfl rfl ?_
  intro i hi
  change i<2 at hi
  rcases cost_two_index i hi with rfl|rfl
  · change OrdinaryStaticCost sourceAst20 2 1 24 2
    exact observed20_cost_inner
  · change OrdinaryStaticCost sourceAst20 3 1 32 0
    exact OrdinaryStaticCost.unsigned (written:=3) (depth:=1)
      (plain_table_queries sourceAst20 3 ⟨1,32⟩ 1 row20_3_3_1) rfl

theorem observed20_actual_cost : OrdinaryExactCost nestedObserved20_0_before nestedObserved20_0_after 56 4 :=
  ordinary_actual_exact_cost 200 sourceAst20 4 0 nestedObserved20_0_before nestedObserved20_0_value nestedObserved20_0_after
    56 4 observed20_static_cost (by unfold PendingBudget PendingShape;decide +kernel) nestedObserved20_0_fresh (by decide +kernel)

#print axioms observed20_cost_inner
#print axioms observed20_static_cost
#print axioms observed20_actual_cost

theorem observed21_cost_inner : OrdinaryStaticCost sourceAst21 2 1 24 2 := by
  have hc : (element_count sourceAst21 (normalizedTy sourceAst21 2)).toNat=2 := rfl
  have ht : (ordinaryCostSum costInner 0 (element_count sourceAst21 (normalizedTy sourceAst21 2)).toNat).1=24 := by rw [hc];rfl
  have hk : (ordinaryCostSum costInner 0 (element_count sourceAst21 (normalizedTy sourceAst21 2)).toNat).2+(element_count sourceAst21 (normalizedTy sourceAst21 2)).toNat=2 := by rw [hc];rfl
  rw [←ht,←hk]

  refine OrdinaryStaticCost.product (written:=2) (depth:=1) costInner
    (plain_table_queries sourceAst21 2 ⟨7,0⟩ 1 row21_2_2_1) rfl rfl ?_
  intro i hi
  change i<2 at hi
  rcases cost_two_index i hi with rfl|rfl
  · change OrdinaryStaticCost sourceAst21 0 2 8 0
    exact OrdinaryStaticCost.unsigned (written:=0) (depth:=2)
      (plain_table_queries sourceAst21 0 ⟨1,8⟩ 2 row21_0_0_2) rfl
  · change OrdinaryStaticCost sourceAst21 1 2 16 0
    exact OrdinaryStaticCost.unsigned (written:=1) (depth:=2)
      (plain_table_queries sourceAst21 1 ⟨1,16⟩ 2 row21_1_1_2) rfl

theorem observed21_static_cost : OrdinaryStaticCost sourceAst21 4 0 56 4 := by
  have hc : (element_count sourceAst21 (normalizedTy sourceAst21 4)).toNat=2 := rfl
  have ht : (ordinaryCostSum costOuter 0 (element_count sourceAst21 (normalizedTy sourceAst21 4)).toNat).1=56 := by rw [hc];rfl
  have hk : (ordinaryCostSum costOuter 0 (element_count sourceAst21 (normalizedTy sourceAst21 4)).toNat).2+(element_count sourceAst21 (normalizedTy sourceAst21 4)).toNat=4 := by rw [hc];rfl
  rw [←ht,←hk]

  refine OrdinaryStaticCost.product (written:=4) (depth:=0) costOuter
    (plain_table_queries sourceAst21 4 ⟨7,0⟩ 0 row21_4_4_0) rfl rfl ?_
  intro i hi
  change i<2 at hi
  rcases cost_two_index i hi with rfl|rfl
  · change OrdinaryStaticCost sourceAst21 2 1 24 2
    exact observed21_cost_inner
  · change OrdinaryStaticCost sourceAst21 3 1 32 0
    exact OrdinaryStaticCost.unsigned (written:=3) (depth:=1)
      (plain_table_queries sourceAst21 3 ⟨1,32⟩ 1 row21_3_3_1) rfl

theorem observed21_actual_cost : OrdinaryExactCost nestedObserved21_0_before nestedObserved21_0_after 56 4 :=
  ordinary_actual_exact_cost 200 sourceAst21 4 0 nestedObserved21_0_before nestedObserved21_0_value nestedObserved21_0_after
    56 4 observed21_static_cost (by unfold PendingBudget PendingShape;decide +kernel) nestedObserved21_0_fresh (by decide +kernel)

#print axioms observed21_cost_inner
#print axioms observed21_static_cost
#print axioms observed21_actual_cost

end Vesper
#print axioms Vesper.cost_two_index
