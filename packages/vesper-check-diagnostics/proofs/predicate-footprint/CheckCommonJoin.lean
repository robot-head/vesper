import CheckCommonSteps0
import CheckCommonSteps1
import CheckCommonSteps2
import CheckCommonSteps3
import CheckCommonSteps4
import CheckCommonSteps5
import CheckCommonSteps6
import CheckCommonSteps7
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem CheckPredCommon_succ (fuel : Nat) (ih : CheckPredCommon fuel) : CheckPredCommon (fuel+1) :=
  ⟨check_next_check_7 fuel ih,
    check_next_check_21 fuel ih,
    check_next_check_22 fuel ih,
    check_next_check_23 fuel ih,
    check_next_check_18 fuel ih,
    check_next_check_32 fuel ih,
    check_next_check_41 fuel ih,
    check_next_check_39 fuel ih,
    check_next_check_47 fuel ih,
    check_next_check_45 fuel ih,
    check_next_check_46 fuel ih,
    check_next_check_44 fuel ih,
    check_next_check_42 fuel ih,
    check_next_check_43 fuel ih,
    check_next_check_40 fuel ih,
    check_next_check_38 fuel ih,
    check_next_check_36 fuel ih,
    check_next_check_37 fuel ih,
    check_next_check_34 fuel ih,
    check_next_check_33 fuel ih,
    check_next_check_31 fuel ih,
    check_next_check_29 fuel ih,
    check_next_check_30 fuel ih,
    check_next_check_28 fuel ih,
    check_next_check_26 fuel ih,
    check_next_check_27 fuel ih,
    check_next_check_20 fuel ih,
    check_next_check_19 fuel ih,
    check_next_check_14 fuel ih,
    check_next_check_15 fuel ih,
    check_next_check_16 fuel ih,
    check_next_check_13 fuel ih,
    check_next_check_11 fuel ih,
    check_next_check_12 fuel ih,
    check_next_check_9 fuel ih,
    check_next_check_8 fuel ih,
    check_next_check_3 fuel ih,
    check_next_check_1 fuel ih,
    check_next_check_6 fuel ih,
    check_next_check_4 fuel ih,
    check_next_check_5 fuel ih,
    check_next_check_2 fuel ih,
    check_next_check_0 fuel ih,
    check_next_check_Main fuel ih⟩
theorem CheckPredCommon_all (fuel : Nat) : CheckPredCommon fuel := by
  induction fuel with
  | zero => exact CheckPredCommon_zero
  | succ n ih => exact CheckPredCommon_succ n ih
theorem CheckPredCommon_check (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32») : PreservesState p («check$fuel» (m:=Option) fuel «a» «p» «reach» «pred» «value» «old» «start» «end») := (CheckPredCommon_all fuel).check_Main «a» «p» «reach» «pred» «value» «old» «start» «end»
end Vesper
#print axioms Vesper.CheckPredCommon_all
#print axioms Vesper.CheckPredCommon_check
