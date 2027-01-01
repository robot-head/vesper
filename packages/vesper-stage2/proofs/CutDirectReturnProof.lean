import ReturnMinimalExtract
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
theorem observed_return_0 : return_observe 0 = true := by decide +kernel
theorem observed_return_1 : return_observe 1 = true := by decide +kernel
theorem observed_return_2 : return_observe 2 = true := by decide +kernel
theorem observed_return_3 : return_observe 3 = true := by decide +kernel
theorem observed_return_4 : return_observe 4 = true := by decide +kernel
theorem observed_return_5 : return_observe 5 = true := by decide +kernel
theorem observed_return_6 : return_observe 6 = true := by decide +kernel
theorem observed_return_7 : return_observe 7 = true := by decide +kernel
end CutHarvest
#print axioms CutHarvest.missing_branch
#print axioms CutHarvest.direct_leaf
#print axioms CutHarvest.block_tail
#print axioms CutHarvest.empty_block
#print axioms CutHarvest.last_statement
#print axioms CutHarvest.observed_return_0
#print axioms CutHarvest.observed_return_1
#print axioms CutHarvest.observed_return_2
#print axioms CutHarvest.observed_return_3
#print axioms CutHarvest.observed_return_4
#print axioms CutHarvest.observed_return_5
#print axioms CutHarvest.observed_return_6
#print axioms CutHarvest.observed_return_7
