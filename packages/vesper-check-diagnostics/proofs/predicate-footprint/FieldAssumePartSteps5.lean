import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_fields_33 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_33$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_37 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_37$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_37$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_18 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_fields_18$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_fields_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_0 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_fields_0$fuel» (m:=Option) (fuel+1) «a» «depth» «p» «reach» «v» «written») := by
  intro «a» «depth» p «reach» «v» «written» out q h
  simp only [«$block_assume_fields_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_2; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_2 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_fields_2$fuel» (m:=Option) (fuel+1) «a» «depth» «p» «reach» «v» «written») := by
  intro «a» «depth» p «reach» «v» «written» out q h
  simp only [«$block_assume_fields_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_3; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_3 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_fields_3$fuel» (m:=Option) (fuel+1) «a» «depth» «p» «reach» «v» «written») := by
  intro «a» «depth» p «reach» «v» «written» out q h
  simp only [«$block_assume_fields_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_6; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_7; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_fields_33
#print axioms Vesper.FieldAssumePart_next_assume_fields_37
#print axioms Vesper.FieldAssumePart_next_assume_fields_18
#print axioms Vesper.FieldAssumePart_next_assume_fields_0
#print axioms Vesper.FieldAssumePart_next_assume_fields_2
#print axioms Vesper.FieldAssumePart_next_assume_fields_3
