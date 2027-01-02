import PendingCore
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

def PendingExactOutcome {A : Type} (p : Prover) (r : Option (A × Prover)) : Prop :=
  ∀ a q, r=some (a,q) → PendingRestored p q
def PendingMarkedOutcome {A : Type} (p : Prover) (mark : UInt64) (r : Option (A × Prover)) : Prop :=
  ∀ a q, r=some (a,q) → PendingAt p q mark

theorem pending_restored_refl (p : Prover) : PendingRestored p p := ⟨rfl,rfl⟩
theorem pending_restored_trans {p q r : Prover} (h : PendingRestored p q) (j : PendingRestored q r) :
    PendingRestored p r := ⟨j.1.trans h.1,j.2.trans h.2⟩
theorem pending_at_after_exact {p q r : Prover} {mark : UInt64}
    (h : PendingRestored p q) (j : PendingAt q r mark) : PendingAt p r mark := by
  exact ⟨j.1.trans (congrArg (fun x => x.extract 0 mark.toNat) h.1),
         j.2.trans (congrArg (fun x => x.extract 0 mark.toNat) h.2)⟩
theorem pending_restored_budget {p q : Prover} {fuel : Nat} (h : PendingRestored p q)
    (hb : PendingBudget p fuel) : PendingBudget q fuel := by
  unfold PendingBudget PendingShape at hb ⊢
  rw [h.1,h.2]
  exact hb
theorem pending_restored_mark {p q : Prover} {mark : UInt64} (h : PendingRestored p q)
    (hm : mark.toNat≤p.pending_kids.size) : mark.toNat≤q.pending_kids.size := by rw [h.1]; exact hm
theorem pending_restored_markEq {p q : Prover} {mark : UInt64} (h : PendingRestored p q)
    (hm : mark.toNat=p.pending_kids.size) : mark.toNat=q.pending_kids.size := by rw [h.1]; exact hm
theorem pending_budget_push_mark {p : Prover} (v : Val) (l : UInt32) {mark : UInt64}
    (hm : mark.toNat≤p.pending_kids.size) : mark.toNat≤(appendChild p v l).pending_kids.size := by
  simp [appendChild]
  omega
theorem pending_at_after_push {p q : Prover} {mark : UInt64} (v : Val) (l : UInt32)
    (hb : PendingShape p) (hm : mark.toNat≤p.pending_kids.size)
    (h : PendingAt (appendChild p v l) q mark) : PendingAt p q mark := by
  have hl : mark.toNat≤p.pending_labels.size := by rw [←show p.pending_kids.size=p.pending_labels.size from hb]; exact hm
  have he : appendChild p v l = appendRows p #[v] #[l] := by
    simp [appendChild,appendRows]
  rw [he] at h
  exact pending_at_append #[v] #[l] hm hl h
theorem pending_at_to_exact {p q : Prover} {mark : UInt64} (hb : PendingShape p)
    (h : PendingAt p q mark) (hm : mark.toNat=p.pending_kids.size) : PendingRestored p q :=
  pending_at_same_size h hm (hm.trans hb)
theorem pending_make_product_copy (p : Prover) (mark : UInt64) :
    PendingAt p {p with kids:=(make_product p mark).2.kids,labels:=(make_product p mark).2.labels,pending_kids:=(make_product p mark).2.pending_kids,pending_labels:=(make_product p mark).2.pending_labels} mark :=
  make_product_pending_at p mark
theorem pending_abandon_copy (p : Prover) (mark : UInt64) :
    PendingAt p {p with pending_kids:=(abandon_product p mark).2.pending_kids,pending_labels:=(abandon_product p mark).2.pending_labels} mark :=
  abandon_pending_at p mark

theorem pending_pack_rows (p : Prover) (ks : Array Val) (ls : Array UInt32)
    (hb : PendingShape p) (hm : p.pending_kids.size.toUInt64.toNat=p.pending_kids.size) :
    PendingRestored p (make_product (appendRows p ks ls) p.pending_kids.size.toUInt64).2 := by
  have hl : p.pending_kids.size.toUInt64.toNat=p.pending_labels.size := hm.trans hb
  exact pending_at_same_size (pending_at_append ks ls (by rw [hm]; exact Nat.le_refl _) (by rw [hl]; exact Nat.le_refl _)
    (make_product_pending_at (appendRows p ks ls) p.pending_kids.size.toUInt64)) hm hl

-- Exact emitted Option/Result pack definitions, including capacity refusal.
theorem pending_option_pack (p : Prover) (tag item : Val) {fuel : Nat} (hb : PendingBudget p fuel) :
    PendingRestored p (option_pack p tag item).2 := by
  let p0 := appendRows p #[tag,item] #[4294967290,none]
  have he : {p with pending_kids := Array.push (Array.push p.pending_kids tag) item, pending_labels := Array.push (Array.push p.pending_labels 4294967290) none}=p0 := by
    simp only [p0,appendRows,Array.push_eq_append,Array.append_assoc]
    rfl
  have g := pending_pack_rows p #[tag,item] #[4294967290,none] hb.1 (pending_budget_mark hb).1
  unfold option_pack
  simp only [«$block_option_pack_0»,Id.run,pure]
  rw [he]
  exact g
theorem pending_result_pack (p : Prover) (tag ok err : Val) {fuel : Nat} (hb : PendingBudget p fuel) :
    PendingRestored p (result_pack p tag ok err).2 := by
  let p0 := appendRows p #[tag,ok,err] #[none,none,none]
  have he : {p with pending_kids := Array.push (Array.push (Array.push p.pending_kids tag) ok) err, pending_labels := Array.push (Array.push (Array.push p.pending_labels none) none) none}=p0 := by
    simp only [p0,appendRows,Array.push_eq_append,Array.append_assoc]
    rfl
  have g := pending_pack_rows p #[tag,ok,err] #[none,none,none] hb.1 (pending_budget_mark hb).1
  unfold result_pack
  simp only [«$block_result_pack_0»,Id.run,pure]
  rw [he]
  exact g

theorem pending_bind_exact {A B : Type} (p : Prover) (r : Option (A × Prover))
    (next : A → Prover → Option (B × Prover)) (h : PendingExactOutcome p r)
    (j : ∀ a q, PendingRestored p q → PendingExactOutcome q (next a q)) :
    PendingExactOutcome p (r.bind fun (a,q) => next a q) := by
  intro b s hb
  cases hr : r with
  | none => simp [hr] at hb
  | some row =>
    rcases row with ⟨a,q⟩
    have h0 := h a q hr
    exact pending_restored_trans h0 (j a q h0 b s (by simpa [hr] using hb))
theorem pending_bind_marked {A B : Type} (p : Prover) (mark : UInt64) (r : Option (A × Prover))
    (next : A → Prover → Option (B × Prover)) (h : PendingExactOutcome p r)
    (j : ∀ a q, PendingRestored p q → PendingMarkedOutcome q mark (next a q)) :
    PendingMarkedOutcome p mark (r.bind fun (a,q) => next a q) := by
  intro b s hb
  cases hr : r with
  | none => simp [hr] at hb
  | some row =>
    rcases row with ⟨a,q⟩
    have h0 := h a q hr
    exact pending_at_after_exact h0 (j a q h0 b s (by simpa [hr] using hb))
theorem pending_readonly_exact {A B : Type} (p : Prover) (r : Option A)
    (next : A → Option (B × Prover)) (h : ∀ a, PendingExactOutcome p (next a)) :
    PendingExactOutcome p (r.bind next) := by
  intro b q hb
  cases hr : r with
  | none => simp [hr] at hb
  | some a => exact h a b q (by simpa [hr] using hb)
theorem pending_readonly_marked {A B : Type} (p : Prover) (mark : UInt64) (r : Option A)
    (next : A → Option (B × Prover)) (h : ∀ a, PendingMarkedOutcome p mark (next a)) :
    PendingMarkedOutcome p mark (r.bind next) := by
  intro b q hb
  cases hr : r with
  | none => simp [hr] at hb
  | some a => exact h a b q (by simpa [hr] using hb)
theorem pending_tag_exact {A B : Type} (p : Prover) (r : Option (A × Prover))
    (next : A → Prover → Option (B × Prover))
    (j : ∀ (a : A) (q : Prover), PendingExactOutcome {p with ctx:=q.ctx,wires:=q.wires}
       (next a {p with ctx:=q.ctx,wires:=q.wires})) :
    PendingExactOutcome p (r.bind fun (a,q) => next a {p with ctx:=q.ctx,wires:=q.wires}) := by
  intro b s hb
  cases hr : r with
  | none => simp [hr] at hb
  | some row =>
    rcases row with ⟨a,q⟩
    exact j a q b s (by simpa [hr] using hb)
theorem pending_tag_marked {A B : Type} (p : Prover) (mark : UInt64) (r : Option (A × Prover))
    (next : A → Prover → Option (B × Prover))
    (j : ∀ (a : A) (q : Prover), PendingMarkedOutcome {p with ctx:=q.ctx,wires:=q.wires} mark
       (next a {p with ctx:=q.ctx,wires:=q.wires})) :
    PendingMarkedOutcome p mark (r.bind fun (a,q) => next a {p with ctx:=q.ctx,wires:=q.wires}) := by
  intro b s hb
  cases hr : r with
  | none => simp [hr] at hb
  | some row =>
    rcases row with ⟨a,q⟩
    exact j a q b s (by simpa [hr] using hb)
end Vesper
#print axioms Vesper.pending_restored_trans
#print axioms Vesper.pending_at_after_exact
#print axioms Vesper.pending_restored_budget
#print axioms Vesper.pending_restored_mark
#print axioms Vesper.pending_budget_push_mark
#print axioms Vesper.pending_at_after_push
#print axioms Vesper.pending_at_to_exact
#print axioms Vesper.pending_make_product_copy
#print axioms Vesper.pending_abandon_copy
#print axioms Vesper.pending_pack_rows
#print axioms Vesper.pending_option_pack
#print axioms Vesper.pending_result_pack
#print axioms Vesper.pending_bind_exact
#print axioms Vesper.pending_bind_marked
#print axioms Vesper.pending_readonly_exact
#print axioms Vesper.pending_readonly_marked
#print axioms Vesper.pending_tag_exact
#print axioms Vesper.pending_tag_marked
