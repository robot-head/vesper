import FieldKeepPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeepPart_next_keeps_field_invariant_32 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_32$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_36 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_36$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_38 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («$slot118_pred» : «Pred») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_38$fuel» (m:=Option) (fuel+1) «$slot118_pred» «a» «e» «p» «reach» «value») := by
  intro «$slot118_pred» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (CheckPredCommon_check _ _ _ _ _ _ _ _ _)
      assumption

theorem FieldKeepPart_next_keeps_field_invariant_37 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot118_pred» : «Pred») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_37$fuel» (m:=Option) (fuel+1) «$slot118_pred» «a» «e» «p» «reach» «value») := by
  intro «$slot118_pred» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_37$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_38; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_34 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot118_pred» : «Pred») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_34$fuel» (m:=Option) (fuel+1) «$slot118_pred» «a» «e» «p» «reach» «value») := by
  intro «$slot118_pred» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_36; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_37; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_33 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot118_pred» : «Pred») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_33$fuel» (m:=Option) (fuel+1) «$slot118_pred» «a» «e» «p» «reach» «value») := by
  intro «$slot118_pred» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_34; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_32
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_36
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_38
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_37
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_34
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_33
