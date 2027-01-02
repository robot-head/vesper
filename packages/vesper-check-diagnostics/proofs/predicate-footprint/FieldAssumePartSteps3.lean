import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_box_0 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_box_0$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_box_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_2; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_1; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_1 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_1$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_4; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_5; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_4 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_4$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_6; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_5 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_5$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_6; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_6 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value24» : _root_.«Bool»), PreservesState p («$block_assume_box_6$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v» «$value24») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» «$value24» out q h
  simp only [«$block_assume_box_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_7; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_box_8; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_box_8 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_8$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_9; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_box_0
#print axioms Vesper.FieldAssumePart_next_assume_box_1
#print axioms Vesper.FieldAssumePart_next_assume_box_4
#print axioms Vesper.FieldAssumePart_next_assume_box_5
#print axioms Vesper.FieldAssumePart_next_assume_box_6
#print axioms Vesper.FieldAssumePart_next_assume_box_8
