import ResultCheckPartSteps0
import ResultCheckPartSteps1
import ResultCheckPartSteps2
import ResultCheckPartSteps3
import ResultCheckPartSteps4
import ResultCheckPartSteps5
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultCheck_succ (fuel : Nat) (ih : ResultCheck fuel) : ResultCheck (fuel+1) :=
  ⟨ResultCheckPart_next_check_result_4 fuel ih,
    ResultCheckPart_next_check_result_10 fuel ih,
    ResultCheckPart_next_check_result_29 fuel ih,
    ResultCheckPart_next_check_result_24 fuel ih,
    ResultCheckPart_next_check_result_14 fuel ih,
    ResultCheckPart_next_check_result_12 fuel ih,
    ResultCheckPart_next_check_result_13 fuel ih,
    ResultCheckPart_next_check_result_15 fuel ih,
    ResultCheckPart_next_check_result_16 fuel ih,
    ResultCheckPart_next_check_result_17 fuel ih,
    ResultCheckPart_next_check_result_19 fuel ih,
    ResultCheckPart_next_check_result_20 fuel ih,
    ResultCheckPart_next_check_result_21 fuel ih,
    ResultCheckPart_next_check_result_22 fuel ih,
    ResultCheckPart_next_check_result_23 fuel ih,
    ResultCheckPart_next_check_result_26 fuel ih,
    ResultCheckPart_next_check_result_27 fuel ih,
    ResultCheckPart_next_check_result_28 fuel ih,
    ResultCheckPart_next_check_result_30 fuel ih,
    ResultCheckPart_next_check_result_31 fuel ih,
    ResultCheckPart_next_check_result_33 fuel ih,
    ResultCheckPart_next_check_result_34 fuel ih,
    ResultCheckPart_next_check_result_8 fuel ih,
    ResultCheckPart_next_check_result_9 fuel ih,
    ResultCheckPart_next_check_result_6 fuel ih,
    ResultCheckPart_next_check_result_5 fuel ih,
    ResultCheckPart_next_check_result_3 fuel ih,
    ResultCheckPart_next_check_result_1 fuel ih,
    ResultCheckPart_next_check_result_2 fuel ih,
    ResultCheckPart_next_check_result_0 fuel ih,
    ResultCheckPart_next_check_result_Main fuel ih⟩
theorem ResultCheck_all (fuel : Nat) : ResultCheck fuel := by
  induction fuel with
  | zero => exact ResultCheck_zero
  | succ n ih => exact ResultCheck_succ n ih
theorem ResultCheck_check_result (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32») : PreservesState p («check_result$fuel» (m:=Option) fuel «a» «p» «reach» «v» «written» «old» «start» «end») := (ResultCheck_all fuel).check_result_Main «a» «p» «reach» «v» «written» «old» «start» «end»
end Vesper
#print axioms Vesper.ResultCheck_all
#print axioms Vesper.ResultCheck_check_result
