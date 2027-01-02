import FieldKeepPartSteps0
import FieldKeepPartSteps1
import FieldKeepPartSteps2
import FieldKeepPartSteps3
import FieldKeepPartSteps4
import FieldKeepPartSteps5
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeep_succ (fuel : Nat) (ih : FieldKeep fuel) : FieldKeep (fuel+1) :=
  ⟨FieldKeepPart_next_keeps_field_invariant_1 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_14 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_18 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_23 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_24 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_28 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_32 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_36 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_38 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_37 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_34 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_33 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_30 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_29 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_22 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_25 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_20 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_19 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_7 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_5 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_6 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_8 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_9 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_10 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_12 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_13 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_16 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_17 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_3 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_2 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_0 fuel ih,
    FieldKeepPart_next_keeps_field_invariant_Main fuel ih⟩
theorem FieldKeep_all (fuel : Nat) : FieldKeep fuel := by
  induction fuel with
  | zero => exact FieldKeep_zero
  | succ n ih => exact FieldKeep_succ n ih
theorem FieldKeep_keeps_field_invariant (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val») («e» : «ExprNode») : PreservesState p («keeps_field_invariant$fuel» (m:=Option) fuel «a» «p» «reach» «steps» «value» «e») := (FieldKeep_all fuel).keeps_field_invariant_Main «a» «p» «reach» «steps» «value» «e»
end Vesper
#print axioms Vesper.FieldKeep_all
#print axioms Vesper.FieldKeep_keeps_field_invariant
