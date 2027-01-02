import FieldKeepPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeepPart_next_keeps_field_invariant_1 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_1$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_14 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_14$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_18 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_18$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_23 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_23$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_24 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_keeps_field_invariant_24$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_keeps_field_invariant_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_28 (fuel : Nat) (_ih : FieldKeep fuel) : ∀ («$slot93_ty» : _root_.«UInt32») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_28$fuel» (m:=Option) (fuel+1) «$slot93_ty» «a» «e» «p» «reach» «value») := by
  intro «$slot93_ty» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (OptionCheck_check_option _ _ _ _ _ _ _ _ _)
      assumption

end Vesper
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_1
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_14
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_18
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_23
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_24
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_28
