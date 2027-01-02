import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_val_3 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), ArenaResult p («$block_fresh_val_3$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_5; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_val_6; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_2 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), ArenaResult p («$block_fresh_val_2$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_3; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_0 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), ArenaResult p («$block_fresh_val_0$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_1; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_val_2; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_Main (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), ArenaResult p («fresh_val$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«fresh_val$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_0; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_sequence_value_4 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («p» : «Prover»), ArenaResult p («$block_sequence_value_4$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_sequence_value_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_sequence_value_6 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), ArenaResult p («$block_sequence_value_6$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro elements mark marker element p out q h
  let p0 := {p with pending_kids := Array.push (Array.push p.pending_kids marker) elements, pending_labels := Array.push (Array.push p.pending_labels 4294967291) element}
  let z := make_product p0 mark
  change some (z.1,{p0 with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) = some (out,q) at h
  cases h
  exact arena_trans (arena_unchanged rfl rfl rfl) (arena_copy_pool p0 _ (make_product_arena p0 mark))

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_3
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_2
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_0
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_Main
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_4
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_6
