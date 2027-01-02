import FieldKeepPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeepPart_next_keeps_field_invariant_12 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_12$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_16; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_13 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_13$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_12; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_16 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_16$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_17; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_17 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_17$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_5; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_3 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_3$fuel» (m:=Option) (fuel+1) «a» «e» «p» «reach» «steps» «value») := by
  intro «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_5; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_2 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_2$fuel» (m:=Option) (fuel+1) «a» «e» «p» «reach» «steps» «value») := by
  intro «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_3; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_12
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_13
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_16
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_17
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_3
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_2
