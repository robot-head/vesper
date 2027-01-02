import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_box_24 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value77» : _root_.«Bool»), PreservesState p («$block_assume_box_24$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v» «$value77») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» «$value77» out q h
  simp only [«$block_assume_box_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_25; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_26; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_22 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_22$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_24; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_23 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_23$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_24; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_21 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value72» : _root_.«Bool»), PreservesState p («$block_assume_box_21$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v» «$value72») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» «$value72» out q h
  simp only [«$block_assume_box_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_22; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_23; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_19 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_19$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_21; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_20 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot58_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_20$fuel» (m:=Option) (fuel+1) «$slot58_pred» «a» «old» «p» «reach» «v») := by
  intro «$slot58_pred» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_21; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_box_24
#print axioms Vesper.FieldAssumePart_next_assume_box_22
#print axioms Vesper.FieldAssumePart_next_assume_box_23
#print axioms Vesper.FieldAssumePart_next_assume_box_21
#print axioms Vesper.FieldAssumePart_next_assume_box_19
#print axioms Vesper.FieldAssumePart_next_assume_box_20
