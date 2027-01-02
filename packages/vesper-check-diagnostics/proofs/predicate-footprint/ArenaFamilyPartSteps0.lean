import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_7 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_7$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_14 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_14$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_16 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_16$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» a p out q h
  change some ((option_pack p «$slot40_tag» «$slot49_item»).1, {p with kids:=(option_pack p «$slot40_tag» «$slot49_item»).2.kids,labels:=(option_pack p «$slot40_tag» «$slot49_item»).2.labels,pending_kids:=(option_pack p «$slot40_tag» «$slot49_item»).2.pending_kids,pending_labels:=(option_pack p «$slot40_tag» «$slot49_item»).2.pending_labels}) = some (out,q) at h
  cases h
  exact arena_copy_pool p _ (option_pack_arena p «$slot40_tag» «$slot49_item»)

theorem ArenaFamilyPart_next_fresh_typed_15 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_15$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_16; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_13 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover») («$value54» : _root_.«Bool»), ArenaResult p («$block_fresh_typed_13$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p» «$value54») := by
  intro «$slot40_tag» «$slot49_item» «a» p «$value54» out q h
  simp only [«$block_fresh_typed_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_14; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_15; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_11 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_11$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_13; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_7
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_14
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_16
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_15
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_13
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_11
