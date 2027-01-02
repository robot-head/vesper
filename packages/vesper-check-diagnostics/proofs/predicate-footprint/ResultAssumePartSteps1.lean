import ResultAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssumePart_next_assume_result_13 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_13$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_15; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_16; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_15 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_15$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_33; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_16 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_16$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_17; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_17 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_17$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_19; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_20; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_19 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_19$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_21; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_20 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («$slot48_ok_side» : _root_.«Bool») («$slot56_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_20$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «$slot48_ok_side» «$slot56_pred» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_21; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultAssumePart_next_assume_result_13
#print axioms Vesper.ResultAssumePart_next_assume_result_15
#print axioms Vesper.ResultAssumePart_next_assume_result_16
#print axioms Vesper.ResultAssumePart_next_assume_result_17
#print axioms Vesper.ResultAssumePart_next_assume_result_19
#print axioms Vesper.ResultAssumePart_next_assume_result_20
