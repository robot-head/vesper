import FreshPublish
namespace Vesper
set_option maxRecDepth 32000

-- Full-state calls must preserve their own input projection. The bind lemma
-- composes successive actual returned states, not just the last callback.
theorem fresh_bind_state {A B : Type} (p : Prover)
    (r : Option (A × Prover)) (k : A → Prover → Option (B × Prover))
    (first : FreshPreservesState p r)
    (rest : ∀ a q, FreshPreservesState q (k a q)) :
    FreshPreservesState p (r.bind fun (a,q) => k a q) := by
  intro b q h
  cases hr : r with
  | none => simp [hr] at h
  | some row =>
    rcases row with ⟨a,m⟩
    have hnext : k a m=some (b,q) := by simpa [hr] using h
    exact (rest a m b q hnext).trans (first a m hr)

theorem fresh_bind_readonly {A B : Type} (p : Prover) (r : Option A)
    (k : A → Option (B × Prover)) (rest : ∀ a, FreshPreservesState p (k a)) :
    FreshPreservesState p (r.bind k) := by
  intro b q h
  cases hr : r with
  | none => simp [hr] at h
  | some a =>
    have hnext : k a=some (b,q) := by simpa [hr] using h
    exact rest a b q hnext

theorem fresh_rebase {A : Type} {p p' : Prover} {r : Option (A × Prover)}
    (hp : freshProtected p' = freshProtected p)
    (hr : FreshPreservesState p' r) : FreshPreservesState p r := by
  intro a q h
  exact (hr a q h).trans hp

theorem fresh_copy_ctx_wires (p q : Prover) :
    freshProtected {p with ctx:=q.ctx,wires:=q.wires}=freshProtected p := rfl

theorem fresh_copy_pool (p q : Prover) :
    freshProtected {p with kids:=q.kids,labels:=q.labels,pending_kids:=q.pending_kids,pending_labels:=q.pending_labels}=freshProtected p := rfl

theorem fresh_copy_ctx_pool_wires (p q : Prover) :
    freshProtected {p with ctx:=q.ctx,wires:=q.wires,kids:=q.kids,labels:=q.labels,pending_kids:=q.pending_kids,pending_labels:=q.pending_labels}=freshProtected p := rfl

theorem fresh_tag_projected_bind {B : Type} (p : Prover)
    (r : Option (Val × Prover)) (k : Val → Prover → Option (B × Prover))
    (rest : ∀ v q, FreshPreservesState q (k v q)) :
    FreshPreservesState p (r.bind fun (v,q) =>
      k v {p with ctx:=q.ctx,wires:=q.wires}) := by
  apply fresh_bind_readonly
  intro row
  rcases row with ⟨v,q⟩
  exact fresh_rebase (fresh_copy_ctx_wires p q) (rest v _)

theorem field_bind_state {A B : Type} (p : Prover)
    (r : Option (A × Prover)) (k : A → Prover → Option (B × Prover))
    (first : PreservesState p r)
    (rest : ∀ a q, PreservesState q (k a q)) :
    PreservesState p (r.bind fun (a,q) => k a q) := by
  intro b q h
  cases hr : r with
  | none => simp [hr] at h
  | some row =>
    rcases row with ⟨a,m⟩
    have hnext : k a m=some (b,q) := by simpa [hr] using h
    exact (rest a m b q hnext).trans (first a m hr)

theorem field_bind_readonly {A B : Type} (p : Prover) (r : Option A)
    (k : A → Option (B × Prover)) (rest : ∀ a, PreservesState p (k a)) :
    PreservesState p (r.bind k) := by
  intro b q h
  cases hr : r with
  | none => simp [hr] at h
  | some a =>
    have hnext : k a=some (b,q) := by simpa [hr] using h
    exact rest a b q hnext

theorem field_rebase {A : Type} {p p' : Prover} {r : Option (A × Prover)}
    (hp : encoderProtected p' = encoderProtected p)
    (hr : PreservesState p' r) : PreservesState p r := by
  intro a q h
  exact (hr a q h).trans hp

end Vesper
#print axioms Vesper.fresh_bind_state
#print axioms Vesper.fresh_bind_readonly
#print axioms Vesper.fresh_rebase
#print axioms Vesper.fresh_copy_ctx_wires
#print axioms Vesper.fresh_copy_pool
#print axioms Vesper.fresh_copy_ctx_pool_wires
#print axioms Vesper.fresh_tag_projected_bind
#print axioms Vesper.field_bind_state
#print axioms Vesper.field_bind_readonly
#print axioms Vesper.field_rebase
