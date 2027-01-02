import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_enum_fresh_5 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_5$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_fresh_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_12 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_12$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_27 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_27$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_25 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_25$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_19 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_19$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_3 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_3$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_fresh_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_5
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_12
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_27
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_25
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_19
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_3
