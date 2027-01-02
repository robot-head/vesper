import PendingFamilyPartSteps0
import PendingFamilyPartSteps1
import PendingFamilyPartSteps2
import PendingFamilyPartSteps3
import PendingFamilyPartSteps4
import PendingFamilyPartSteps5
import PendingFamilyPartSteps6
import PendingFamilyPartSteps7
import PendingFamilyPartSteps8
import PendingFamilyPartSteps9
import PendingFamilyPartSteps10
import PendingFamilyPartSteps11
import PendingFamilyPartSteps12
import PendingFamilyPartSteps13
import PendingFamilyPartSteps14
import PendingFamilyPartSteps15
import PendingFamilyPartSteps16
import PendingFamilyPartSteps17
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamily_succ (fuel : Nat) (ih : PendingFamily fuel) : PendingFamily (fuel+1) :=
  ⟨PendingFamilyPart_next_fresh_typed_7 fuel ih,
    PendingFamilyPart_next_fresh_typed_14 fuel ih,
    PendingFamilyPart_next_fresh_typed_16 fuel ih,
    PendingFamilyPart_next_fresh_typed_15 fuel ih,
    PendingFamilyPart_next_fresh_typed_13 fuel ih,
    PendingFamilyPart_next_fresh_typed_11 fuel ih,
    PendingFamilyPart_next_fresh_typed_12 fuel ih,
    PendingFamilyPart_next_fresh_typed_26 fuel ih,
    PendingFamilyPart_next_fresh_typed_28 fuel ih,
    PendingFamilyPart_next_fresh_typed_27 fuel ih,
    PendingFamilyPart_next_fresh_typed_23 fuel ih,
    PendingFamilyPart_next_fresh_typed_37 fuel ih,
    PendingFamilyPart_next_fresh_typed_47 fuel ih,
    PendingFamilyPart_next_fresh_typed_49 fuel ih,
    PendingFamilyPart_next_fresh_typed_48 fuel ih,
    PendingFamilyPart_next_fresh_typed_46 fuel ih,
    PendingFamilyPart_next_fresh_typed_44 fuel ih,
    PendingFamilyPart_next_fresh_typed_45 fuel ih,
    PendingFamilyPart_next_fresh_typed_43 fuel ih,
    PendingFamilyPart_next_fresh_typed_41 fuel ih,
    PendingFamilyPart_next_fresh_typed_42 fuel ih,
    PendingFamilyPart_next_fresh_typed_52 fuel ih,
    PendingFamilyPart_next_fresh_typed_59 fuel ih,
    PendingFamilyPart_next_fresh_typed_66 fuel ih,
    PendingFamilyPart_next_fresh_typed_65 fuel ih,
    PendingFamilyPart_next_fresh_typed_0 fuel ih,
    PendingFamilyPart_next_fresh_typed_1 fuel ih,
    PendingFamilyPart_next_fresh_typed_2 fuel ih,
    PendingFamilyPart_next_fresh_typed_3 fuel ih,
    PendingFamilyPart_next_fresh_typed_4 fuel ih,
    PendingFamilyPart_next_fresh_typed_5 fuel ih,
    PendingFamilyPart_next_fresh_typed_6 fuel ih,
    PendingFamilyPart_next_fresh_typed_8 fuel ih,
    PendingFamilyPart_next_fresh_typed_9 fuel ih,
    PendingFamilyPart_next_fresh_typed_19 fuel ih,
    PendingFamilyPart_next_fresh_typed_20 fuel ih,
    PendingFamilyPart_next_fresh_typed_21 fuel ih,
    PendingFamilyPart_next_fresh_typed_24 fuel ih,
    PendingFamilyPart_next_fresh_typed_25 fuel ih,
    PendingFamilyPart_next_fresh_typed_31 fuel ih,
    PendingFamilyPart_next_fresh_typed_32 fuel ih,
    PendingFamilyPart_next_fresh_typed_33 fuel ih,
    PendingFamilyPart_next_fresh_typed_34 fuel ih,
    PendingFamilyPart_next_fresh_typed_35 fuel ih,
    PendingFamilyPart_next_fresh_typed_36 fuel ih,
    PendingFamilyPart_next_fresh_typed_38 fuel ih,
    PendingFamilyPart_next_fresh_typed_39 fuel ih,
    PendingFamilyPart_next_fresh_typed_53 fuel ih,
    PendingFamilyPart_next_fresh_typed_54 fuel ih,
    PendingFamilyPart_next_fresh_typed_56 fuel ih,
    PendingFamilyPart_next_fresh_typed_57 fuel ih,
    PendingFamilyPart_next_fresh_typed_58 fuel ih,
    PendingFamilyPart_next_fresh_typed_60 fuel ih,
    PendingFamilyPart_next_fresh_typed_61 fuel ih,
    PendingFamilyPart_next_fresh_typed_63 fuel ih,
    PendingFamilyPart_next_fresh_typed_64 fuel ih,
    PendingFamilyPart_next_fresh_typed_67 fuel ih,
    PendingFamilyPart_next_fresh_typed_68 fuel ih,
    PendingFamilyPart_next_fresh_typed_70 fuel ih,
    PendingFamilyPart_next_fresh_typed_Main fuel ih,
    PendingFamilyPart_next_enum_fresh_5 fuel ih,
    PendingFamilyPart_next_enum_fresh_12 fuel ih,
    PendingFamilyPart_next_enum_fresh_27 fuel ih,
    PendingFamilyPart_next_enum_fresh_25 fuel ih,
    PendingFamilyPart_next_enum_fresh_19 fuel ih,
    PendingFamilyPart_next_enum_fresh_3 fuel ih,
    PendingFamilyPart_next_enum_fresh_0 fuel ih,
    PendingFamilyPart_next_enum_fresh_1 fuel ih,
    PendingFamilyPart_next_enum_fresh_2 fuel ih,
    PendingFamilyPart_next_enum_fresh_6 fuel ih,
    PendingFamilyPart_next_enum_fresh_7 fuel ih,
    PendingFamilyPart_next_enum_fresh_9 fuel ih,
    PendingFamilyPart_next_enum_fresh_10 fuel ih,
    PendingFamilyPart_next_enum_fresh_11 fuel ih,
    PendingFamilyPart_next_enum_fresh_13 fuel ih,
    PendingFamilyPart_next_enum_fresh_14 fuel ih,
    PendingFamilyPart_next_enum_fresh_16 fuel ih,
    PendingFamilyPart_next_enum_fresh_17 fuel ih,
    PendingFamilyPart_next_enum_fresh_18 fuel ih,
    PendingFamilyPart_next_enum_fresh_20 fuel ih,
    PendingFamilyPart_next_enum_fresh_21 fuel ih,
    PendingFamilyPart_next_enum_fresh_22 fuel ih,
    PendingFamilyPart_next_enum_fresh_23 fuel ih,
    PendingFamilyPart_next_enum_fresh_24 fuel ih,
    PendingFamilyPart_next_enum_fresh_28 fuel ih,
    PendingFamilyPart_next_enum_fresh_29 fuel ih,
    PendingFamilyPart_next_enum_fresh_31 fuel ih,
    PendingFamilyPart_next_enum_fresh_32 fuel ih,
    PendingFamilyPart_next_enum_fresh_Main fuel ih,
    PendingFamilyPart_next_fresh_val_1 fuel ih,
    PendingFamilyPart_next_fresh_val_5 fuel ih,
    PendingFamilyPart_next_fresh_val_9 fuel ih,
    PendingFamilyPart_next_fresh_val_10 fuel ih,
    PendingFamilyPart_next_fresh_val_11 fuel ih,
    PendingFamilyPart_next_fresh_val_7 fuel ih,
    PendingFamilyPart_next_fresh_val_6 fuel ih,
    PendingFamilyPart_next_fresh_val_3 fuel ih,
    PendingFamilyPart_next_fresh_val_2 fuel ih,
    PendingFamilyPart_next_fresh_val_0 fuel ih,
    PendingFamilyPart_next_fresh_val_Main fuel ih,
    PendingFamilyPart_next_sequence_value_4 fuel ih,
    PendingFamilyPart_next_sequence_value_6 fuel ih,
    PendingFamilyPart_next_sequence_value_5 fuel ih,
    PendingFamilyPart_next_sequence_value_3 fuel ih,
    PendingFamilyPart_next_sequence_value_1 fuel ih,
    PendingFamilyPart_next_sequence_value_2 fuel ih,
    PendingFamilyPart_next_sequence_value_0 fuel ih,
    PendingFamilyPart_next_sequence_value_Main fuel ih⟩
theorem PendingFamily_all (fuel : Nat) : PendingFamily fuel := by
  induction fuel with
  | zero => exact PendingFamily_zero
  | succ n ih => exact PendingFamily_succ n ih
theorem PendingFamily_fresh_typed (fuel : Nat) («a» : «Ast») («p» : «Prover») («written» : _root_.«UInt32») («depth» : _root_.«UInt64») : PendingBudget p fuel → PendingExactOutcome p («fresh_typed$fuel» (m:=Option) fuel «a» «p» «written» «depth») := (PendingFamily_all fuel).fresh_typed_Main «a» «p» «written» «depth»
theorem PendingFamily_enum_fresh (fuel : Nat) («a» : «Ast») («p» : «Prover») («info» : «EnumInfo») («depth» : _root_.«UInt64») : PendingBudget p fuel → PendingExactOutcome p («enum_fresh$fuel» (m:=Option) fuel «a» «p» «info» «depth») := (PendingFamily_all fuel).enum_fresh_Main «a» «p» «info» «depth»
theorem PendingFamily_fresh_val (fuel : Nat) («p» : «Prover») («s» : «Shape») : PendingBudget p fuel → PendingExactOutcome p («fresh_val$fuel» (m:=Option) fuel «p» «s») := (PendingFamily_all fuel).fresh_val_Main «p» «s»
theorem PendingFamily_sequence_value (fuel : Nat) («p» : «Prover») («element» : _root_.«UInt32») : PendingBudget p fuel → PendingExactOutcome p («sequence_value$fuel» (m:=Option) fuel «p» «element») := (PendingFamily_all fuel).sequence_value_Main «p» «element»
end Vesper
#print axioms Vesper.PendingFamily_all
#print axioms Vesper.PendingFamily_fresh_typed
#print axioms Vesper.PendingFamily_enum_fresh
#print axioms Vesper.PendingFamily_fresh_val
#print axioms Vesper.PendingFamily_sequence_value
