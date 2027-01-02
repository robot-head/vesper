import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_box_9 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_box_9$fuel» (m:=Option) (fuel+1) «$slot14_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot14_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_box_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_box_11; exact h) | (apply ih.assume_box_12; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_fields_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_box_Main (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)), PreservesState p («assume_box$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «written» «old») := by
  intro «a» p «reach» «v» «written» «old» out q h
  simp only [«assume_box$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_box_0; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_1 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_1$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_12 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_12$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_19 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_19$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_26 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_26$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_box_9
#print axioms Vesper.FieldAssumePart_next_assume_box_Main
#print axioms Vesper.FieldAssumePart_next_assume_fields_1
#print axioms Vesper.FieldAssumePart_next_assume_fields_12
#print axioms Vesper.FieldAssumePart_next_assume_fields_19
#print axioms Vesper.FieldAssumePart_next_assume_fields_26
