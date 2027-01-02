import ResultAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssumePart_next_assume_result_21 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («$value66» : _root_.«UInt64»), PreservesState p («$block_assume_result_21$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» «p» «reach» «v» «written» «$value66») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» p «reach» «v» «written» «$value66» out q h
  simp only [«$block_assume_result_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_24; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_23; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_22 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («$value76» : _root_.«UInt64»), PreservesState p («$block_assume_result_22$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» «p» «reach» «v» «written» «$value76») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» p «reach» «v» «written» «$value76» out q h
  simp only [«$block_assume_result_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_26; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_27; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_23 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («$slot77_r» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_23$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «$slot77_r» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «$slot77_r» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_22; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_26 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot56_pred» : «Pred») («$slot87_present» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_26$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot56_pred» «$slot87_present» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot56_pred» «$slot87_present» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_28; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_27 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot56_pred» : «Pred») («$slot87_present» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_27$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot56_pred» «$slot87_present» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot56_pred» «$slot87_present» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_28; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_28 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot56_pred» : «Pred») («$slot87_present» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («$value90» : _root_.«UInt64»), PreservesState p («$block_assume_result_28$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot56_pred» «$slot87_present» «a» «old» «p» «reach» «v» «written» «$value90») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot56_pred» «$slot87_present» «a» «old» p «reach» «v» «written» «$value90» out q h
  simp only [«$block_assume_result_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_result_29; exact h) | (apply ih.assume_result_30; exact h) | (cases h; rfl)
    · apply state_pair_result (AssumePredCommon_assume_pred _ _ _ _ _ _ _)
      assumption

end Vesper
#print axioms Vesper.ResultAssumePart_next_assume_result_21
#print axioms Vesper.ResultAssumePart_next_assume_result_22
#print axioms Vesper.ResultAssumePart_next_assume_result_23
#print axioms Vesper.ResultAssumePart_next_assume_result_26
#print axioms Vesper.ResultAssumePart_next_assume_result_27
#print axioms Vesper.ResultAssumePart_next_assume_result_28
