import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_box_17 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_17$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_19; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_20; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_16 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_16$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_17; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_3 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_3$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_15; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_16; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_13 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_13$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_3; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_12 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_12$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_13; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_2 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_2$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_3; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_box_17
#print axioms Vesper.FieldAssumePart_next_assume_box_16
#print axioms Vesper.FieldAssumePart_next_assume_box_3
#print axioms Vesper.FieldAssumePart_next_assume_box_13
#print axioms Vesper.FieldAssumePart_next_assume_box_12
#print axioms Vesper.FieldAssumePart_next_assume_box_2
