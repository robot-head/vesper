import FieldKeepPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeepPart_next_keeps_field_invariant_0 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_0$fuel» (m:=Option) (fuel+1) «a» «e» «p» «reach» «steps» «value») := by
  intro «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_2; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_Main (fuel : Nat) (ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val») («e» : «ExprNode»), PreservesState p («keeps_field_invariant$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «steps» «value» «e») := by
  intro «a» p «reach» «steps» «value» «e» out q h
  simp only [«keeps_field_invariant$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_0
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_Main
