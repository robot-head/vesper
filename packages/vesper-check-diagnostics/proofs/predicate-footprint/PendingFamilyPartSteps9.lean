import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_63 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_63$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» p hb hm out q h
  simp only [«$block_fresh_typed_63$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_64 _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (exact ih.fresh_typed_65 _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_64 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_64$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» «p») := by
  intro i bound mark ty a depth p hb hm
  change PendingMarkedOutcome p mark
    ((«fresh_typed$fuel» (m:=Option) fuel a p (element_type a ty i) (depth+1)).bind fun (item,p1) =>
      if item.kind == 5 then «$block_fresh_typed_66$fuel» (m:=Option) fuel mark a p1
      else «$block_fresh_typed_67$fuel» (m:=Option) fuel i bound mark i item ty a depth p1)
  have hb0 := pending_budget_predecessor hb
  refine pending_bind_marked p mark («fresh_typed$fuel» (m:=Option) fuel a p (element_type a ty i) (depth+1)) (fun item p1 =>
    if item.kind == 5 then «$block_fresh_typed_66$fuel» (m:=Option) fuel mark a p1
    else «$block_fresh_typed_67$fuel» (m:=Option) fuel i bound mark i item ty a depth p1) (ih.fresh_typed_Main a p (element_type a ty i) (depth+1) hb0) ?_
  intro item p1 h0
  have hb1 := pending_restored_budget h0 hb0
  have hm1 := pending_restored_mark h0 hm
  by_cases h : item.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.fresh_typed_66 mark a p1 hb1 hm1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.fresh_typed_67 i bound mark i item ty a depth p1 hb1 hm1

theorem PendingFamilyPart_next_fresh_typed_67 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot235_i» : _root_.«UInt64») («$slot247_item» : «Val») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_67$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» p hb hm out q h
  simp only [«$block_fresh_typed_67$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_68 _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_68 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot235_i» : _root_.«UInt64») («$slot247_item» : «Val») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_68$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» «p») := by
  intro i bound mark slot item ty a depth p hb hm out q h
  let label := element_label a ty slot
  change «$block_fresh_typed_70$fuel» (m:=Option) fuel i bound mark ty a depth (appendChild p item label) = some (out,q) at h
  have h0 := ih.fresh_typed_70 i bound mark ty a depth (appendChild p item label) (pending_budget_push item label hb) (pending_budget_push_mark item label hm) out q h
  exact pending_at_after_push item label hb.1 hm h0

theorem PendingFamilyPart_next_fresh_typed_70 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_70$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» p hb hm out q h
  simp only [«$block_fresh_typed_70$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_63 _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_Main (fuel : Nat) (ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover») («written» : _root_.«UInt32») («depth» : _root_.«UInt64»), PendingBudget p (fuel+1) → PendingExactOutcome p («fresh_typed$fuel» (m:=Option) (fuel+1) «a» «p» «written» «depth») := by
  intro «a» p «written» «depth» hb out q h
  simp only [«fresh_typed$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_0 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_63
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_64
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_67
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_68
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_70
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_Main
