import FieldKeepPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeepPart_next_keeps_field_invariant_30 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot93_ty» : _root_.«UInt32») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_30$fuel» (m:=Option) (fuel+1) «$slot93_ty» «a» «e» «p» «reach» «value») := by
  intro «$slot93_ty» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_32; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_33; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_29 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot93_ty» : _root_.«UInt32») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_29$fuel» (m:=Option) (fuel+1) «$slot93_ty» «a» «e» «p» «reach» «value») := by
  intro «$slot93_ty» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_29$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_30; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_22 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val») («$value81» : _root_.«UInt32»), PreservesState p («$block_keeps_field_invariant_22$fuel» (m:=Option) (fuel+1) «a» «e» «p» «reach» «value» «$value81») := by
  intro «a» «e» p «reach» «value» «$value81» out q h
  simp only [«$block_keeps_field_invariant_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_28; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_29; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_25 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot90_ty» : _root_.«UInt32») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_25$fuel» (m:=Option) (fuel+1) «$slot90_ty» «a» «e» «p» «reach» «value») := by
  intro «$slot90_ty» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_22; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_20 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot67_last» : «Step») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_20$fuel» (m:=Option) (fuel+1) «$slot67_last» «a» «e» «p» «reach» «value») := by
  intro «$slot67_last» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_23; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_24; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_25; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_19 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot67_last» : «Step») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_keeps_field_invariant_19$fuel» (m:=Option) (fuel+1) «$slot67_last» «a» «e» «p» «reach» «value») := by
  intro «$slot67_last» «a» «e» p «reach» «value» out q h
  simp only [«$block_keeps_field_invariant_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_20; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_30
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_29
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_22
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_25
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_20
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_19
