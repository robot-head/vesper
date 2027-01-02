import ResultAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssumePart_next_assume_result_30 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_30$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_31; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_31 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_31$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_33; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_33 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_33$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_34; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_34 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_34$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_12; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_8 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («$value19» : _root_.«UInt64»), PreservesState p («$block_assume_result_8$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written» «$value19») := by
  intro «a» «old» p «reach» «v» «written» «$value19» out q h
  simp only [«$block_assume_result_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_12; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_9 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$slot20_w» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_9$fuel» (m:=Option) (fuel+1) «$slot20_w» «a» «old» «p» «reach» «v» «written») := by
  intro «$slot20_w» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_8; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultAssumePart_next_assume_result_30
#print axioms Vesper.ResultAssumePart_next_assume_result_31
#print axioms Vesper.ResultAssumePart_next_assume_result_33
#print axioms Vesper.ResultAssumePart_next_assume_result_34
#print axioms Vesper.ResultAssumePart_next_assume_result_8
#print axioms Vesper.ResultAssumePart_next_assume_result_9
