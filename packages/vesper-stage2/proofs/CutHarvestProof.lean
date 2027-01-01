import CutHarvestSplitExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace CutHarvest
def replayFuel : Nat := 3000
theorem missing_branch (a : Ast) :
    direct_return a 18446744073709551615 = false := by simp [direct_return,Id.run,pure]
theorem direct_leaf (a : Ast) (i : UInt64) (h : i ≠ 18446744073709551615)
    (k : («Ast::ex» a i).kind ≠ 10) :
    direct_return a i = ((«Ast::ex» a i).kind == 20) := by
  simp [direct_return,Id.run,pure,h,k]
theorem block_tail (a : Ast) (i : UInt64) (h : i ≠ 18446744073709551615)
    (k : («Ast::ex» a i).kind = 10) (b : («Ast::ex» a i).b ≠ 18446744073709551615) :
    direct_return a i = ((«Ast::ex» a («Ast::ex» a i).b).kind == 20) := by
  simp [direct_return,Id.run,pure,h,k,b]
theorem empty_block (a : Ast) (i : UInt64) (h : i ≠ 18446744073709551615)
    (k : («Ast::ex» a i).kind = 10) (b : («Ast::ex» a i).b = 18446744073709551615)
    (z : («Ast::ex» a i).n = 0) :
    direct_return a i = false := by simp [direct_return,Id.run,pure,h,k,b,z]
theorem last_statement (a : Ast) (i : UInt64) (h : i ≠ 18446744073709551615)
    (k : («Ast::ex» a i).kind = 10) (b : («Ast::ex» a i).b = 18446744073709551615)
    (n : («Ast::ex» a i).n ≠ 0) :
    direct_return a i = ((«Ast::ex» a («Ast::x» a ((«Ast::ex» a i).a + («Ast::ex» a i).n * 3 - 1))).kind == 20) := by
  simp [direct_return,add,Id.run,pure,h,k,b,n]

theorem relation_priority (n : Names) (s : UInt32) :
    cut_relation n s =
      if «Names::spells» n s "==".toUTF8.data then 0
      else if «Names::spells» n s "!=".toUTF8.data then 1
      else if «Names::spells» n s "<".toUTF8.data then 2
      else if «Names::spells» n s "<=".toUTF8.data then 3
      else if «Names::spells» n s ">".toUTF8.data then 4
      else if «Names::spells» n s ">=".toUTF8.data then 5 else 6 := by
  simp [cut_relation,Id.run,pure]

theorem atom_append (n : Names) (lc : Lc) (left right : UInt64) (f r : Bool) (fuel : Nat) :
    «$block_refine_slice_order_40$fuel» (m := Option) (fuel+5) left right f r lc n =
      some ((), {lc with cut_order := if r then (if f then lc.cut_order.push ⟨left,right⟩ else lc.cut_order).push ⟨right,left⟩
                                     else if f then lc.cut_order.push ⟨left,right⟩ else lc.cut_order}) := by
  cases f <;> cases r <;> simp <;> cases lc <;> rfl

theorem inert_kind (n : Names) (lc : Lc) (a : Ast) (e : Ex) (truth : Bool) (fuel : Nat)
    (u : e.kind ≠ 7) (b : e.kind ≠ 8) :
    «refine_slice_order$fuel» (m := Option) (fuel+7) n lc a e truth = some ((),lc) := by
  simp [«refine_slice_order$fuel»,«$block_refine_slice_order_0$fuel»,«$block_refine_slice_order_2$fuel»,
    «$block_refine_slice_order_3$fuel»,«$block_refine_slice_order_5$fuel»,«$block_refine_slice_order_6$fuel»,u,b]
theorem observed_return_0 : return_observe 0 = true := by decide +kernel
theorem observed_return_1 : return_observe 1 = true := by decide +kernel
theorem observed_return_2 : return_observe 2 = true := by decide +kernel
theorem observed_return_3 : return_observe 3 = true := by decide +kernel
theorem observed_return_4 : return_observe 4 = true := by decide +kernel
theorem observed_return_5 : return_observe 5 = true := by decide +kernel
theorem observed_return_6 : return_observe 6 = true := by decide +kernel
theorem observed_return_7 : return_observe 7 = true := by decide +kernel
theorem observed_edge_0 : «edge_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_edge_1 : «edge_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_edge_2 : «edge_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_edge_3 : «edge_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_edge_4 : «edge_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_edge_5 : «edge_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_edge_6 : «edge_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_edge_7 : «edge_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_edge_8 : «edge_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_edge_9 : «edge_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem observed_edge_10 : «edge_observe$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem observed_edge_11 : «edge_observe$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem observed_edge_12 : «edge_observe$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem observed_edge_13 : «edge_observe$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel
theorem observed_edge_14 : «edge_observe$fuel» (m := Option) replayFuel 14 = some true := by decide +kernel
theorem observed_edge_15 : «edge_observe$fuel» (m := Option) replayFuel 15 = some true := by decide +kernel
theorem observed_edge_16 : «edge_observe$fuel» (m := Option) replayFuel 16 = some true := by decide +kernel
theorem observed_edge_17 : «edge_observe$fuel» (m := Option) replayFuel 17 = some true := by decide +kernel
theorem observed_edge_18 : «edge_observe$fuel» (m := Option) replayFuel 18 = some true := by decide +kernel
theorem observed_edge_19 : «edge_observe$fuel» (m := Option) replayFuel 19 = some true := by decide +kernel
theorem observed_edge_20 : «edge_observe$fuel» (m := Option) replayFuel 20 = some true := by decide +kernel
theorem observed_relation_0 : relation_observe 0 = true := by decide +kernel
theorem observed_relation_1 : relation_observe 1 = true := by decide +kernel
theorem observed_relation_2 : relation_observe 2 = true := by decide +kernel
theorem observed_relation_3 : relation_observe 3 = true := by decide +kernel
theorem observed_relation_4 : relation_observe 4 = true := by decide +kernel
theorem observed_relation_5 : relation_observe 5 = true := by decide +kernel
theorem observed_relation_6 : relation_observe 6 = true := by decide +kernel
theorem observed_relation_7 : relation_observe 7 = true := by decide +kernel
theorem observed_relation_8 : relation_observe 8 = true := by decide +kernel
theorem observed_relation_9 : relation_observe 9 = true := by decide +kernel
end CutHarvest
#print axioms CutHarvest.missing_branch
#print axioms CutHarvest.direct_leaf
#print axioms CutHarvest.block_tail
#print axioms CutHarvest.empty_block
#print axioms CutHarvest.last_statement
#print axioms CutHarvest.relation_priority
#print axioms CutHarvest.atom_append
#print axioms CutHarvest.inert_kind
#print axioms CutHarvest.observed_return_0
#print axioms CutHarvest.observed_return_1
#print axioms CutHarvest.observed_return_2
#print axioms CutHarvest.observed_return_3
#print axioms CutHarvest.observed_return_4
#print axioms CutHarvest.observed_return_5
#print axioms CutHarvest.observed_return_6
#print axioms CutHarvest.observed_return_7
#print axioms CutHarvest.observed_edge_0
#print axioms CutHarvest.observed_edge_1
#print axioms CutHarvest.observed_edge_2
#print axioms CutHarvest.observed_edge_3
#print axioms CutHarvest.observed_edge_4
#print axioms CutHarvest.observed_edge_5
#print axioms CutHarvest.observed_edge_6
#print axioms CutHarvest.observed_edge_7
#print axioms CutHarvest.observed_edge_8
#print axioms CutHarvest.observed_edge_9
#print axioms CutHarvest.observed_edge_10
#print axioms CutHarvest.observed_edge_11
#print axioms CutHarvest.observed_edge_12
#print axioms CutHarvest.observed_edge_13
#print axioms CutHarvest.observed_edge_14
#print axioms CutHarvest.observed_edge_15
#print axioms CutHarvest.observed_edge_16
#print axioms CutHarvest.observed_edge_17
#print axioms CutHarvest.observed_edge_18
#print axioms CutHarvest.observed_edge_19
#print axioms CutHarvest.observed_edge_20
#print axioms CutHarvest.observed_relation_0
#print axioms CutHarvest.observed_relation_1
#print axioms CutHarvest.observed_relation_2
#print axioms CutHarvest.observed_relation_3
#print axioms CutHarvest.observed_relation_4
#print axioms CutHarvest.observed_relation_5
#print axioms CutHarvest.observed_relation_6
#print axioms CutHarvest.observed_relation_7
#print axioms CutHarvest.observed_relation_8
#print axioms CutHarvest.observed_relation_9
