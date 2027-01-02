import ArenaJoint
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
def PendingShape (p : Prover) : Prop := p.pending_kids.size=p.pending_labels.size
def PendingRestored (p q : Prover) : Prop :=
  q.pending_kids=p.pending_kids ∧ q.pending_labels=p.pending_labels
def PendingAt (p q : Prover) (mark : UInt64) : Prop :=
  q.pending_kids=p.pending_kids.extract 0 mark.toNat ∧
  q.pending_labels=p.pending_labels.extract 0 mark.toNat
def PendingBudget (p : Prover) (fuel : Nat) : Prop :=
  PendingShape p ∧ p.pending_kids.size+3*fuel<2^64
theorem abandon_pending_at (p : Prover) (mark : UInt64) :
    PendingAt p (abandon_product p mark).2 mark := by
  exact ⟨rfl,rfl⟩
theorem make_product_pending_at (p : Prover) (mark : UInt64) :
    PendingAt p (make_product p mark).2 mark := by
  unfold make_product
  simp only [«$block_make_product_0»,Id.run,pure]
  repeat' split
  all_goals simp only [«$block_make_product_1»,«$block_make_product_2»,«$block_make_product_3»,«$block_make_product_4»,«$block_make_product_5»,«$block_make_product_6»,«$block_make_product_7»,«$block_make_product_8»,«$block_make_product_9»,Id.run,pure]
  all_goals repeat' split
  all_goals exact ⟨rfl,rfl⟩
theorem pending_at_same_size {p q : Prover} {mark : UInt64}
    (h : PendingAt p q mark) (hk : mark.toNat=p.pending_kids.size) (hl : mark.toNat=p.pending_labels.size) :
    PendingRestored p q := by
  exact ⟨h.1.trans (by rw [hk]; exact Array.extract_size),h.2.trans (by rw [hl]; exact Array.extract_size)⟩
theorem pending_at_append {p q : Prover} {mark : UInt64} (ks : Array Val) (ls : Array UInt32)
    (hk : mark.toNat≤p.pending_kids.size) (hl : mark.toNat≤p.pending_labels.size)
    (h : PendingAt (appendRows p ks ls) q mark) : PendingAt p q mark := by
  constructor
  · exact h.1.trans (by simp [appendRows,Array.extract_append,Nat.sub_eq_zero_of_le hk])
  · exact h.2.trans (by simp [appendRows,Array.extract_append,Nat.sub_eq_zero_of_le hl])
theorem pending_budget_predecessor {p : Prover} {fuel : Nat}
    (h : PendingBudget p (fuel+1)) : PendingBudget p fuel :=
  ⟨h.1,by unfold PendingBudget at h; omega⟩
theorem pending_budget_push {p : Prover} {fuel : Nat} (item : Val) (label : UInt32)
    (h : PendingBudget p (fuel+1)) : PendingBudget (appendChild p item label) fuel := by
  obtain ⟨hb,hn⟩ := h
  constructor
  · simp [PendingShape,appendChild,PendingShape] at hb ⊢
    exact hb
  · simp [appendChild]
    omega
theorem pending_budget_mark {p : Prover} {fuel : Nat} (h : PendingBudget p fuel) :
    p.pending_kids.size.toUInt64.toNat=p.pending_kids.size ∧
    p.pending_kids.size.toUInt64.toNat=p.pending_labels.size := by
  obtain ⟨hb,hn⟩ := h
  have hs : p.pending_kids.size<2^64 := by omega
  change p.pending_kids.size % 2^64 = p.pending_kids.size ∧ p.pending_kids.size % 2^64 = p.pending_labels.size
  rw [Nat.mod_eq_of_lt hs]
  exact ⟨rfl,hb⟩
end Vesper
#print axioms Vesper.abandon_pending_at
#print axioms Vesper.make_product_pending_at
#print axioms Vesper.pending_at_same_size
#print axioms Vesper.pending_at_append
#print axioms Vesper.pending_budget_predecessor
#print axioms Vesper.pending_budget_push
#print axioms Vesper.pending_budget_mark
