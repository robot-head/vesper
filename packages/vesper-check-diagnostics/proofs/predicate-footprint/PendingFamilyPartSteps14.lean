import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_enum_fresh_28 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot131_held» : «Val») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_28$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_29 _ _ _ _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_29 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot131_held» : «Val») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_29$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro i bound j bound2 adt held mark k a depth info p hb hm out q h
  change «$block_enum_fresh_31$fuel» (m:=Option) fuel i bound j bound2 adt mark k a depth info (appendChild p held none) = some (out,q) at h
  have h0 := ih.enum_fresh_31 i bound j bound2 adt mark k a depth info (appendChild p held none) (pending_budget_push held none hb) (pending_budget_push_mark held none hm) out q h
  exact pending_at_after_push held none hb.1 hm h0

theorem PendingFamilyPart_next_enum_fresh_31 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_31$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_20 _ _ _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_32 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_32$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_17 _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_Main (fuel : Nat) (ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover») («info» : «EnumInfo») («depth» : _root_.«UInt64»), PendingBudget p (fuel+1) → PendingExactOutcome p («enum_fresh$fuel» (m:=Option) (fuel+1) «a» «p» «info» «depth») := by
  intro «a» p «info» «depth» hb out q h
  simp only [«enum_fresh$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_0 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_1 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_1$fuel» (m:=Option) (fuel+1) «p») := by
  intro p hb out q h
  simp only [«$block_fresh_val_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_28
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_29
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_31
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_32
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_Main
#print axioms Vesper.PendingFamilyPart_next_fresh_val_1
