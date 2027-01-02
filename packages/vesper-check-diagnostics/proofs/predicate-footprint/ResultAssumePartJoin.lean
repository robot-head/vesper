import ResultAssumePartSteps0
import ResultAssumePartSteps1
import ResultAssumePartSteps2
import ResultAssumePartSteps3
import ResultAssumePartSteps4
import ResultAssumePartSteps5
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssume_succ (fuel : Nat) (ih : ResultAssume fuel) : ResultAssume (fuel+1) :=
  ⟨ResultAssumePart_next_assume_result_4 fuel ih,
    ResultAssumePart_next_assume_result_10 fuel ih,
    ResultAssumePart_next_assume_result_29 fuel ih,
    ResultAssumePart_next_assume_result_24 fuel ih,
    ResultAssumePart_next_assume_result_14 fuel ih,
    ResultAssumePart_next_assume_result_12 fuel ih,
    ResultAssumePart_next_assume_result_13 fuel ih,
    ResultAssumePart_next_assume_result_15 fuel ih,
    ResultAssumePart_next_assume_result_16 fuel ih,
    ResultAssumePart_next_assume_result_17 fuel ih,
    ResultAssumePart_next_assume_result_19 fuel ih,
    ResultAssumePart_next_assume_result_20 fuel ih,
    ResultAssumePart_next_assume_result_21 fuel ih,
    ResultAssumePart_next_assume_result_22 fuel ih,
    ResultAssumePart_next_assume_result_23 fuel ih,
    ResultAssumePart_next_assume_result_26 fuel ih,
    ResultAssumePart_next_assume_result_27 fuel ih,
    ResultAssumePart_next_assume_result_28 fuel ih,
    ResultAssumePart_next_assume_result_30 fuel ih,
    ResultAssumePart_next_assume_result_31 fuel ih,
    ResultAssumePart_next_assume_result_33 fuel ih,
    ResultAssumePart_next_assume_result_34 fuel ih,
    ResultAssumePart_next_assume_result_8 fuel ih,
    ResultAssumePart_next_assume_result_9 fuel ih,
    ResultAssumePart_next_assume_result_6 fuel ih,
    ResultAssumePart_next_assume_result_5 fuel ih,
    ResultAssumePart_next_assume_result_3 fuel ih,
    ResultAssumePart_next_assume_result_1 fuel ih,
    ResultAssumePart_next_assume_result_2 fuel ih,
    ResultAssumePart_next_assume_result_0 fuel ih,
    ResultAssumePart_next_assume_result_Main fuel ih⟩
theorem ResultAssume_all (fuel : Nat) : ResultAssume fuel := by
  induction fuel with
  | zero => exact ResultAssume_zero
  | succ n ih => exact ResultAssume_succ n ih
theorem ResultAssume_assume_result (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) : PreservesState p («assume_result$fuel» (m:=Option) fuel «a» «p» «reach» «v» «written» «old») := (ResultAssume_all fuel).assume_result_Main «a» «p» «reach» «v» «written» «old»
end Vesper
#print axioms Vesper.ResultAssume_all
#print axioms Vesper.ResultAssume_assume_result
