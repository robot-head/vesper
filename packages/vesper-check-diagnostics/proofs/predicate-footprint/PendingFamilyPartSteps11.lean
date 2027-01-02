import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_enum_fresh_0 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_0$fuel» (m:=Option) (fuel+1) «a» «depth» «info» «p») := by
  intro «a» «depth» «info» p hb out q h
  simp only [«$block_enum_fresh_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_2 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.enum_fresh_3 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_1 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover») («$value3» : «AdtNode»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_1$fuel» (m:=Option) (fuel+1) «a» «depth» «info» «p» «$value3») := by
  intro «a» «depth» «info» p «$value3» hb out q h
  simp only [«$block_enum_fresh_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_5 _ _ (pending_budget_predecessor hb) out q h) | (exact ih.enum_fresh_6 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_2 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot4_x» : «AdtNode») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_2$fuel» (m:=Option) (fuel+1) «$slot4_x» «a» «depth» «info» «p») := by
  intro «$slot4_x» «a» «depth» «info» p hb out q h
  simp only [«$block_enum_fresh_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_1 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_6 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot11_adt» : «AdtNode») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_6$fuel» (m:=Option) (fuel+1) «$slot11_adt» «a» «depth» «info» «p») := by
  intro «$slot11_adt» «a» «depth» «info» p hb out q h
  simp only [«$block_enum_fresh_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_7 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_7 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot11_adt» : «AdtNode») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_7$fuel» (m:=Option) (fuel+1) «$slot11_adt» «a» «depth» «info» «p») := by
  intro adt a depth info p hb out q h
  change «$block_enum_fresh_9$fuel» (m:=Option) fuel 0 (list_len a adt.variants-1) adt (list_len a adt.variants) p.pending_kids.size.toUInt64 a depth info p = some (out,q) at h
  have hm := (pending_budget_mark hb).1
  have h0 := ih.enum_fresh_9 0 (list_len a adt.variants-1) adt (list_len a adt.variants) p.pending_kids.size.toUInt64 a depth info p (pending_budget_predecessor hb) (by rw [hm]; exact Nat.le_refl _) out q h
  exact pending_at_to_exact hb.1 h0 hm

theorem PendingFamilyPart_next_enum_fresh_9 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_9$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_10 _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (exact ih.enum_fresh_11 _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_0
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_1
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_2
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_6
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_7
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_9
