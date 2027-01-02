import OptionCheckPartSteps0
import OptionCheckPartSteps1
import OptionCheckPartSteps2
import OptionCheckPartSteps3
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem OptionCheck_succ (fuel : Nat) (ih : OptionCheck fuel) : OptionCheck (fuel+1) :=
  ⟨OptionCheckPart_next_check_option_1 fuel ih,
    OptionCheckPart_next_check_option_5 fuel ih,
    OptionCheckPart_next_check_option_13 fuel ih,
    OptionCheckPart_next_check_option_21 fuel ih,
    OptionCheckPart_next_check_option_22 fuel ih,
    OptionCheckPart_next_check_option_23 fuel ih,
    OptionCheckPart_next_check_option_17 fuel ih,
    OptionCheckPart_next_check_option_18 fuel ih,
    OptionCheckPart_next_check_option_19 fuel ih,
    OptionCheckPart_next_check_option_15 fuel ih,
    OptionCheckPart_next_check_option_14 fuel ih,
    OptionCheckPart_next_check_option_11 fuel ih,
    OptionCheckPart_next_check_option_10 fuel ih,
    OptionCheckPart_next_check_option_9 fuel ih,
    OptionCheckPart_next_check_option_7 fuel ih,
    OptionCheckPart_next_check_option_6 fuel ih,
    OptionCheckPart_next_check_option_3 fuel ih,
    OptionCheckPart_next_check_option_2 fuel ih,
    OptionCheckPart_next_check_option_0 fuel ih,
    OptionCheckPart_next_check_option_Main fuel ih⟩
theorem OptionCheck_all (fuel : Nat) : OptionCheck fuel := by
  induction fuel with
  | zero => exact OptionCheck_zero
  | succ n ih => exact OptionCheck_succ n ih
theorem OptionCheck_check_option (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32») : PreservesState p («check_option$fuel» (m:=Option) fuel «a» «p» «reach» «v» «written» «old» «start» «end») := (OptionCheck_all fuel).check_option_Main «a» «p» «reach» «v» «written» «old» «start» «end»
end Vesper
#print axioms Vesper.OptionCheck_all
#print axioms Vesper.OptionCheck_check_option
