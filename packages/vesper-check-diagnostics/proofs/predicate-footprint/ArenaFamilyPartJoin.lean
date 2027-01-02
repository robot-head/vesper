import ArenaFamilyPartSteps0
import ArenaFamilyPartSteps1
import ArenaFamilyPartSteps2
import ArenaFamilyPartSteps3
import ArenaFamilyPartSteps4
import ArenaFamilyPartSteps5
import ArenaFamilyPartSteps6
import ArenaFamilyPartSteps7
import ArenaFamilyPartSteps8
import ArenaFamilyPartSteps9
import ArenaFamilyPartSteps10
import ArenaFamilyPartSteps11
import ArenaFamilyPartSteps12
import ArenaFamilyPartSteps13
import ArenaFamilyPartSteps14
import ArenaFamilyPartSteps15
import ArenaFamilyPartSteps16
import ArenaFamilyPartSteps17
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamily_succ (fuel : Nat) (ih : ArenaFamily fuel) : ArenaFamily (fuel+1) :=
  ⟨ArenaFamilyPart_next_fresh_typed_7 fuel ih,
    ArenaFamilyPart_next_fresh_typed_14 fuel ih,
    ArenaFamilyPart_next_fresh_typed_16 fuel ih,
    ArenaFamilyPart_next_fresh_typed_15 fuel ih,
    ArenaFamilyPart_next_fresh_typed_13 fuel ih,
    ArenaFamilyPart_next_fresh_typed_11 fuel ih,
    ArenaFamilyPart_next_fresh_typed_12 fuel ih,
    ArenaFamilyPart_next_fresh_typed_26 fuel ih,
    ArenaFamilyPart_next_fresh_typed_28 fuel ih,
    ArenaFamilyPart_next_fresh_typed_27 fuel ih,
    ArenaFamilyPart_next_fresh_typed_23 fuel ih,
    ArenaFamilyPart_next_fresh_typed_37 fuel ih,
    ArenaFamilyPart_next_fresh_typed_47 fuel ih,
    ArenaFamilyPart_next_fresh_typed_49 fuel ih,
    ArenaFamilyPart_next_fresh_typed_48 fuel ih,
    ArenaFamilyPart_next_fresh_typed_46 fuel ih,
    ArenaFamilyPart_next_fresh_typed_44 fuel ih,
    ArenaFamilyPart_next_fresh_typed_45 fuel ih,
    ArenaFamilyPart_next_fresh_typed_43 fuel ih,
    ArenaFamilyPart_next_fresh_typed_41 fuel ih,
    ArenaFamilyPart_next_fresh_typed_42 fuel ih,
    ArenaFamilyPart_next_fresh_typed_52 fuel ih,
    ArenaFamilyPart_next_fresh_typed_59 fuel ih,
    ArenaFamilyPart_next_fresh_typed_66 fuel ih,
    ArenaFamilyPart_next_fresh_typed_65 fuel ih,
    ArenaFamilyPart_next_fresh_typed_0 fuel ih,
    ArenaFamilyPart_next_fresh_typed_1 fuel ih,
    ArenaFamilyPart_next_fresh_typed_2 fuel ih,
    ArenaFamilyPart_next_fresh_typed_3 fuel ih,
    ArenaFamilyPart_next_fresh_typed_4 fuel ih,
    ArenaFamilyPart_next_fresh_typed_5 fuel ih,
    ArenaFamilyPart_next_fresh_typed_6 fuel ih,
    ArenaFamilyPart_next_fresh_typed_8 fuel ih,
    ArenaFamilyPart_next_fresh_typed_9 fuel ih,
    ArenaFamilyPart_next_fresh_typed_19 fuel ih,
    ArenaFamilyPart_next_fresh_typed_20 fuel ih,
    ArenaFamilyPart_next_fresh_typed_21 fuel ih,
    ArenaFamilyPart_next_fresh_typed_24 fuel ih,
    ArenaFamilyPart_next_fresh_typed_25 fuel ih,
    ArenaFamilyPart_next_fresh_typed_31 fuel ih,
    ArenaFamilyPart_next_fresh_typed_32 fuel ih,
    ArenaFamilyPart_next_fresh_typed_33 fuel ih,
    ArenaFamilyPart_next_fresh_typed_34 fuel ih,
    ArenaFamilyPart_next_fresh_typed_35 fuel ih,
    ArenaFamilyPart_next_fresh_typed_36 fuel ih,
    ArenaFamilyPart_next_fresh_typed_38 fuel ih,
    ArenaFamilyPart_next_fresh_typed_39 fuel ih,
    ArenaFamilyPart_next_fresh_typed_53 fuel ih,
    ArenaFamilyPart_next_fresh_typed_54 fuel ih,
    ArenaFamilyPart_next_fresh_typed_56 fuel ih,
    ArenaFamilyPart_next_fresh_typed_57 fuel ih,
    ArenaFamilyPart_next_fresh_typed_58 fuel ih,
    ArenaFamilyPart_next_fresh_typed_60 fuel ih,
    ArenaFamilyPart_next_fresh_typed_61 fuel ih,
    ArenaFamilyPart_next_fresh_typed_63 fuel ih,
    ArenaFamilyPart_next_fresh_typed_64 fuel ih,
    ArenaFamilyPart_next_fresh_typed_67 fuel ih,
    ArenaFamilyPart_next_fresh_typed_68 fuel ih,
    ArenaFamilyPart_next_fresh_typed_70 fuel ih,
    ArenaFamilyPart_next_fresh_typed_Main fuel ih,
    ArenaFamilyPart_next_enum_fresh_5 fuel ih,
    ArenaFamilyPart_next_enum_fresh_12 fuel ih,
    ArenaFamilyPart_next_enum_fresh_27 fuel ih,
    ArenaFamilyPart_next_enum_fresh_25 fuel ih,
    ArenaFamilyPart_next_enum_fresh_19 fuel ih,
    ArenaFamilyPart_next_enum_fresh_3 fuel ih,
    ArenaFamilyPart_next_enum_fresh_0 fuel ih,
    ArenaFamilyPart_next_enum_fresh_1 fuel ih,
    ArenaFamilyPart_next_enum_fresh_2 fuel ih,
    ArenaFamilyPart_next_enum_fresh_6 fuel ih,
    ArenaFamilyPart_next_enum_fresh_7 fuel ih,
    ArenaFamilyPart_next_enum_fresh_9 fuel ih,
    ArenaFamilyPart_next_enum_fresh_10 fuel ih,
    ArenaFamilyPart_next_enum_fresh_11 fuel ih,
    ArenaFamilyPart_next_enum_fresh_13 fuel ih,
    ArenaFamilyPart_next_enum_fresh_14 fuel ih,
    ArenaFamilyPart_next_enum_fresh_16 fuel ih,
    ArenaFamilyPart_next_enum_fresh_17 fuel ih,
    ArenaFamilyPart_next_enum_fresh_18 fuel ih,
    ArenaFamilyPart_next_enum_fresh_20 fuel ih,
    ArenaFamilyPart_next_enum_fresh_21 fuel ih,
    ArenaFamilyPart_next_enum_fresh_22 fuel ih,
    ArenaFamilyPart_next_enum_fresh_23 fuel ih,
    ArenaFamilyPart_next_enum_fresh_24 fuel ih,
    ArenaFamilyPart_next_enum_fresh_28 fuel ih,
    ArenaFamilyPart_next_enum_fresh_29 fuel ih,
    ArenaFamilyPart_next_enum_fresh_31 fuel ih,
    ArenaFamilyPart_next_enum_fresh_32 fuel ih,
    ArenaFamilyPart_next_enum_fresh_Main fuel ih,
    ArenaFamilyPart_next_fresh_val_1 fuel ih,
    ArenaFamilyPart_next_fresh_val_5 fuel ih,
    ArenaFamilyPart_next_fresh_val_9 fuel ih,
    ArenaFamilyPart_next_fresh_val_10 fuel ih,
    ArenaFamilyPart_next_fresh_val_11 fuel ih,
    ArenaFamilyPart_next_fresh_val_7 fuel ih,
    ArenaFamilyPart_next_fresh_val_6 fuel ih,
    ArenaFamilyPart_next_fresh_val_3 fuel ih,
    ArenaFamilyPart_next_fresh_val_2 fuel ih,
    ArenaFamilyPart_next_fresh_val_0 fuel ih,
    ArenaFamilyPart_next_fresh_val_Main fuel ih,
    ArenaFamilyPart_next_sequence_value_4 fuel ih,
    ArenaFamilyPart_next_sequence_value_6 fuel ih,
    ArenaFamilyPart_next_sequence_value_5 fuel ih,
    ArenaFamilyPart_next_sequence_value_3 fuel ih,
    ArenaFamilyPart_next_sequence_value_1 fuel ih,
    ArenaFamilyPart_next_sequence_value_2 fuel ih,
    ArenaFamilyPart_next_sequence_value_0 fuel ih,
    ArenaFamilyPart_next_sequence_value_Main fuel ih⟩
theorem ArenaFamily_all (fuel : Nat) : ArenaFamily fuel := by
  induction fuel with
  | zero => exact ArenaFamily_zero
  | succ n ih => exact ArenaFamily_succ n ih
theorem ArenaFamily_fresh_typed (fuel : Nat) («a» : «Ast») («p» : «Prover») («written» : _root_.«UInt32») («depth» : _root_.«UInt64») : ArenaResult p («fresh_typed$fuel» (m:=Option) fuel «a» «p» «written» «depth») := (ArenaFamily_all fuel).fresh_typed_Main «a» «p» «written» «depth»
theorem ArenaFamily_enum_fresh (fuel : Nat) («a» : «Ast») («p» : «Prover») («info» : «EnumInfo») («depth» : _root_.«UInt64») : ArenaResult p («enum_fresh$fuel» (m:=Option) fuel «a» «p» «info» «depth») := (ArenaFamily_all fuel).enum_fresh_Main «a» «p» «info» «depth»
theorem ArenaFamily_fresh_val (fuel : Nat) («p» : «Prover») («s» : «Shape») : ArenaResult p («fresh_val$fuel» (m:=Option) fuel «p» «s») := (ArenaFamily_all fuel).fresh_val_Main «p» «s»
theorem ArenaFamily_sequence_value (fuel : Nat) («p» : «Prover») («element» : _root_.«UInt32») : ArenaResult p («sequence_value$fuel» (m:=Option) fuel «p» «element») := (ArenaFamily_all fuel).sequence_value_Main «p» «element»
end Vesper
#print axioms Vesper.ArenaFamily_all
#print axioms Vesper.ArenaFamily_fresh_typed
#print axioms Vesper.ArenaFamily_enum_fresh
#print axioms Vesper.ArenaFamily_fresh_val
#print axioms Vesper.ArenaFamily_sequence_value
