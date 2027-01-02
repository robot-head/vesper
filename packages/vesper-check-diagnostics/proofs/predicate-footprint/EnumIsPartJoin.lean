import EnumIsPartSteps0
import EnumIsPartSteps1
import EnumIsPartSteps2
import EnumIsPartSteps3
import EnumIsPartSteps4
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem EnumIs_succ (fuel : Nat) (ih : EnumIs fuel) : EnumIs (fuel+1) :=
  ⟨EnumIsPart_next_enum_is_10 fuel ih,
    EnumIsPart_next_enum_is_14 fuel ih,
    EnumIsPart_next_enum_is_6 fuel ih,
    EnumIsPart_next_enum_is_19 fuel ih,
    EnumIsPart_next_enum_is_28 fuel ih,
    EnumIsPart_next_enum_is_29 fuel ih,
    EnumIsPart_next_enum_is_30 fuel ih,
    EnumIsPart_next_enum_is_24 fuel ih,
    EnumIsPart_next_enum_is_25 fuel ih,
    EnumIsPart_next_enum_is_26 fuel ih,
    EnumIsPart_next_enum_is_20 fuel ih,
    EnumIsPart_next_enum_is_21 fuel ih,
    EnumIsPart_next_enum_is_22 fuel ih,
    EnumIsPart_next_enum_is_17 fuel ih,
    EnumIsPart_next_enum_is_18 fuel ih,
    EnumIsPart_next_enum_is_3 fuel ih,
    EnumIsPart_next_enum_is_1 fuel ih,
    EnumIsPart_next_enum_is_2 fuel ih,
    EnumIsPart_next_enum_is_4 fuel ih,
    EnumIsPart_next_enum_is_5 fuel ih,
    EnumIsPart_next_enum_is_8 fuel ih,
    EnumIsPart_next_enum_is_9 fuel ih,
    EnumIsPart_next_enum_is_12 fuel ih,
    EnumIsPart_next_enum_is_13 fuel ih,
    EnumIsPart_next_enum_is_16 fuel ih,
    EnumIsPart_next_enum_is_0 fuel ih,
    EnumIsPart_next_enum_is_Main fuel ih⟩
theorem EnumIs_all (fuel : Nat) : EnumIs fuel := by
  induction fuel with
  | zero => exact EnumIs_zero
  | succ n ih => exact EnumIs_succ n ih
theorem EnumIs_enum_is (fuel : Nat) («a» : «Ast») («p» : «Prover») («scrutinee» : «Val») («count» : _root_.«UInt64») («v» : _root_.«UInt64») : PreservesState p («enum_is$fuel» (m:=Option) fuel «a» «p» «scrutinee» «count» «v») := (EnumIs_all fuel).enum_is_Main «a» «p» «scrutinee» «count» «v»
end Vesper
#print axioms Vesper.EnumIs_all
#print axioms Vesper.EnumIs_enum_is
