import BoxCheckPartSteps0
import BoxCheckPartSteps1
import BoxCheckPartSteps2
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem BoxCheck_succ (fuel : Nat) (ih : BoxCheck fuel) : BoxCheck (fuel+1) :=
  ⟨BoxCheckPart_next_check_box_1 fuel ih,
    BoxCheckPart_next_check_box_11 fuel ih,
    BoxCheckPart_next_check_box_13 fuel ih,
    BoxCheckPart_next_check_box_12 fuel ih,
    BoxCheckPart_next_check_box_10 fuel ih,
    BoxCheckPart_next_check_box_8 fuel ih,
    BoxCheckPart_next_check_box_9 fuel ih,
    BoxCheckPart_next_check_box_7 fuel ih,
    BoxCheckPart_next_check_box_5 fuel ih,
    BoxCheckPart_next_check_box_6 fuel ih,
    BoxCheckPart_next_check_box_3 fuel ih,
    BoxCheckPart_next_check_box_2 fuel ih,
    BoxCheckPart_next_check_box_0 fuel ih,
    BoxCheckPart_next_check_box_Main fuel ih⟩
theorem BoxCheck_all (fuel : Nat) : BoxCheck fuel := by
  induction fuel with
  | zero => exact BoxCheck_zero
  | succ n ih => exact BoxCheck_succ n ih
theorem BoxCheck_check_box (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32») : PreservesState p («check_box$fuel» (m:=Option) fuel «a» «p» «reach» «v» «written» «old» «start» «end») := (BoxCheck_all fuel).check_box_Main «a» «p» «reach» «v» «written» «old» «start» «end»
end Vesper
#print axioms Vesper.BoxCheck_all
#print axioms Vesper.BoxCheck_check_box
