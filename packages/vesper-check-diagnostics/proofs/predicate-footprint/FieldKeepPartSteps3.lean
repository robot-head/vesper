import FieldKeepPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldKeepPart_next_keeps_field_invariant_7 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_7$fuel» (m:=Option) (fuel+1) «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_18; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_19; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_5 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_5$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_7; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_6; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_6 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_6$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_8; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_9; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_8 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_8$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_16; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_9 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («$slot36_step» : «Step») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_9$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «$slot36_step» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «$slot36_step» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_10; exact h) | rfl) | (cases h; rfl)

theorem FieldKeepPart_next_keeps_field_invariant_10 (fuel : Nat) (ih : FieldKeep fuel) : ∀ («$loop18_index» : _root_.«UInt64») («$loop19_bound» : _root_.«UInt64») («$slot14_ancestors» : _root_.«UInt64») («$slot36_step» : «Step») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («reach» : _root_.«UInt64») («steps» : (_root_.«Array» «Step»)) («value» : «Val»), PreservesState p («$block_keeps_field_invariant_10$fuel» (m:=Option) (fuel+1) «$loop18_index» «$loop19_bound» «$slot14_ancestors» «$slot36_step» «a» «e» «p» «reach» «steps» «value») := by
  intro «$loop18_index» «$loop19_bound» «$slot14_ancestors» «$slot36_step» «a» «e» p «reach» «steps» «value» out q h
  simp only [«$block_keeps_field_invariant_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_14; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.keeps_field_invariant_13; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_7
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_5
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_6
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_8
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_9
#print axioms Vesper.FieldKeepPart_next_keeps_field_invariant_10
