import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_enum_16 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot62_x» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_16$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot62_x» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot62_x» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_15; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_19 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value78» : _root_.«UInt64»), PreservesState p («$block_assume_enum_19$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «a» «p» «reach» «v» «$value78») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «a» p «reach» «v» «$value78» out q h
  simp only [«$block_assume_enum_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_23; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_20 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot79_x» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_20$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot79_x» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot79_x» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_19; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_23 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_23$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_24; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_25; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_24 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_24$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_28; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_27; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_25 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_25$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_49; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_enum_16
#print axioms Vesper.FieldAssumePart_next_assume_enum_19
#print axioms Vesper.FieldAssumePart_next_assume_enum_20
#print axioms Vesper.FieldAssumePart_next_assume_enum_23
#print axioms Vesper.FieldAssumePart_next_assume_enum_24
#print axioms Vesper.FieldAssumePart_next_assume_enum_25
