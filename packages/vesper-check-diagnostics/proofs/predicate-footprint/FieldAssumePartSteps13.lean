import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_2 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_2$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_3; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_3 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_3$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_5; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_6; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_5 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_5$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (ih.assume_box_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_option_6 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_6$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_7; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_7 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_7$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_option_9; exact h) | (apply ih.assume_option_10; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_fields_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_option_10 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_10$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_11; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_2
#print axioms Vesper.FieldAssumePart_next_assume_option_3
#print axioms Vesper.FieldAssumePart_next_assume_option_5
#print axioms Vesper.FieldAssumePart_next_assume_option_6
#print axioms Vesper.FieldAssumePart_next_assume_option_7
#print axioms Vesper.FieldAssumePart_next_assume_option_10
