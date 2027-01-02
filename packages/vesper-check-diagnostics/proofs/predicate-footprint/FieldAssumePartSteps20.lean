import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_enum_7 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_adt» : «AdtNode») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value19» : _root_.«Bool»), PreservesState p («$block_assume_enum_7$fuel» (m:=Option) (fuel+1) «$slot14_adt» «a» «p» «reach» «v» «$value19») := by
  intro «$slot14_adt» «a» p «reach» «v» «$value19» out q h
  simp only [«$block_assume_enum_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_8; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_9; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_9 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_adt» : «AdtNode») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_9$fuel» (m:=Option) (fuel+1) «$slot14_adt» «a» «p» «reach» «v») := by
  intro «$slot14_adt» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_10; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_10 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_adt» : «AdtNode») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_10$fuel» (m:=Option) (fuel+1) «$slot14_adt» «a» «p» «reach» «v») := by
  intro «$slot14_adt» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_12; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_12 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_12$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_14; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_13; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_13 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_13$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_enum_17; exact h) | (apply ih.assume_enum_16; exact h) | (cases h; rfl)
    · apply state_pair_result (EnumIs_enum_is _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_enum_15 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value61» : _root_.«UInt64»), PreservesState p («$block_assume_enum_15$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «a» «p» «reach» «v» «$value61») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «a» p «reach» «v» «$value61» out q h
  simp only [«$block_assume_enum_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_21; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_20; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_enum_7
#print axioms Vesper.FieldAssumePart_next_assume_enum_9
#print axioms Vesper.FieldAssumePart_next_assume_enum_10
#print axioms Vesper.FieldAssumePart_next_assume_enum_12
#print axioms Vesper.FieldAssumePart_next_assume_enum_13
#print axioms Vesper.FieldAssumePart_next_assume_enum_15
