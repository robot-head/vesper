import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_val_5 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («p» : «Prover»), ArenaResult p («$block_fresh_val_5$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_fresh_val_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_9 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («p» : «Prover») («$value22» : «Val»), ArenaResult p («$block_fresh_val_9$fuel» (m:=Option) (fuel+1) «p» «$value22») := by
  intro p «$value22» out q h
  simp only [«$block_fresh_val_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_10 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot23_t» : «Term») («p» : «Prover»), ArenaResult p («$block_fresh_val_10$fuel» (m:=Option) (fuel+1) «$slot23_t» «p») := by
  intro t p out q h
  have H : ArenaGrow p {p with wires:=(intern p t).2.wires} := arena_copy_only_wires p _ (intern_arena p t)
  change «$block_fresh_val_9$fuel» (m:=Option) fuel {p with wires:=(intern p t).2.wires} (intern p t).1 = some (out,q) at h
  exact arena_trans H (ih.fresh_val_9 _ _ out q h)

theorem ArenaFamilyPart_next_fresh_val_11 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover»), ArenaResult p («$block_fresh_val_11$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_fresh_val_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_9; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_7 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), ArenaResult p («$block_fresh_val_7$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_10; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_val_11; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_6 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), ArenaResult p («$block_fresh_val_6$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_val_7; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_5
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_9
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_10
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_11
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_7
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_6
