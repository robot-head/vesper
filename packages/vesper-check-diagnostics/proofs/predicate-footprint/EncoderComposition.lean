import CommonHooksSplit
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

-- Projection of actual protected source fields. Context, wires, wide literal
-- storage and the explicit predicate-node budget may legitimately change.
def encoderProtected (p : Prover) :=
  (p.kids, p.labels, p.pending_kids, p.pending_labels,
    p.loan_path, p.owned, p.unpacking, p.marker)

def PreservesState {A : Type} (p : Prover) (r : Option (A × Prover)) : Prop :=
  ∀ a q, r = some (a,q) → encoderProtected q = encoderProtected p

def PreservesRows {A B : Type} (p : Prover) (r : Option (A × Prover × B)) : Prop :=
  ∀ a q b, r = some (a,q,b) → encoderProtected q = encoderProtected p

theorem encoder_no_state_return {A B : Type} (p : Prover) :
    PreservesRows (A:=A) (B:=B) p Option.none := by
  intro a q b h
  contradiction

theorem encoder_preserves_return {A B : Type} (p : Prover) (a : A) (b : B) :
    PreservesRows p (some (a,p,b)) := by
  intro a' q b' h
  cases h
  rfl

theorem encoder_copy_allowed_fields (p q : Prover) :
    encoderProtected {p with ctx:=q.ctx,wires:=q.wires,wide_lits:=q.wide_lits} =
      encoderProtected p := rfl

theorem encoder_bind_preserves {A B C D : Type} (p : Prover)
    (r : Option (A × Prover × B)) (next : A → Prover → B → Option (C × Prover × D))
    (first : PreservesRows p r)
    (rest : ∀ a q b, PreservesRows q (next a q b)) :
    PreservesRows p (r.bind fun (a,q,b) => next a q b) := by
  intro c f d h
  cases e : r with
  | none => simp [e] at h
  | some row =>
    rcases row with ⟨a,q,b⟩
    have hnext : next a q b = some (c,f,d) := by simpa [e] using h
    exact (rest a q b c f d hnext).trans (first a q b e)

theorem encoder_bind_leaf {A B C : Type} (p : Prover)
    (r : Option (A × Prover)) (next : A → Prover → Option (B × Prover × C))
    (first : PreservesState p r)
    (rest : ∀ a q, PreservesRows q (next a q)) :
    PreservesRows p (r.bind fun (a,q) => next a q) := by
  intro c f d h
  cases e : r with
  | none => simp [e] at h
  | some row =>
    rcases row with ⟨a,q⟩
    have hnext : next a q = some (c,f,d) := by simpa [e] using h
    exact (rest a q c f d hnext).trans (first a q e)

end Vesper
#print axioms Vesper.encoder_no_state_return
#print axioms Vesper.encoder_preserves_return
#print axioms Vesper.encoder_copy_allowed_fields
#print axioms Vesper.encoder_bind_preserves
#print axioms Vesper.encoder_bind_leaf
