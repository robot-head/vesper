import ArenaBase
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

theorem arena_unchanged {p q : Prover} (w : q.wires=p.wires)
    (k : q.kids=p.kids) (l : q.labels=p.labels) : ArenaGrow p q := by
  unfold ArenaGrow
  rw [w,k,l]
  exact ⟨append_prefix_refl _,append_prefix_refl _,append_prefix_refl _⟩
theorem arena_result_pair {A : Type} {p : Prover} {r : Option (A × Prover)}
    (H : ArenaResult p r) (row : A × Prover) (h : r=some row) : ArenaGrow p row.2 := by
  rcases row with ⟨a,q⟩
  exact H a q h
theorem arena_bind_state {A B : Type} (p : Prover) (r : Option (A × Prover))
    (next : A → Prover → Option (B × Prover)) (h : ArenaResult p r)
    (j : ∀ a q, ArenaResult q (next a q)) :
    ArenaResult p (r.bind fun (a,q) => next a q) := by
  intro b s hb
  cases hr : r with
  | none => simp [hr] at hb
  | some row =>
    rcases row with ⟨a,q⟩
    exact arena_trans (h a q hr) (j a q b s (by simpa [hr] using hb))
theorem arena_bind_readonly {A B : Type} (p : Prover) (r : Option A)
    (next : A → Option (B × Prover)) (h : ∀ a, ArenaResult p (next a)) :
    ArenaResult p (r.bind next) := by
  intro b q hb
  cases hr : r with
  | none => simp [hr] at hb
  | some a => exact h a b q (by simpa [hr] using hb)
theorem arena_tag_projected_bind {A B : Type} (p : Prover) (r : Option (A × Prover))
    (next : A → Prover → Option (B × Prover)) (h : ArenaResult p r)
    (j : ∀ a q, ArenaResult q (next a q)) :
    ArenaResult p (r.bind fun (a,q) => next a {p with ctx:=q.ctx,wires:=q.wires}) := by
  intro b s hb
  cases hr : r with
  | none => simp [hr] at hb
  | some row =>
    rcases row with ⟨a,q⟩
    let p0 := {p with ctx:=q.ctx,wires:=q.wires}
    have h0 : ArenaGrow p p0 := arena_copy_wires p q (h a q hr)
    exact arena_trans h0 (j a p0 b s (by simpa [hr,p0] using hb))

theorem option_pack_arena (p : Prover) (tag item : Val) : ArenaGrow p (option_pack p tag item).2 := by
  let q := {p with pending_kids := Array.push (Array.push p.pending_kids tag) item, pending_labels := Array.push (Array.push p.pending_labels 4294967290) none}
  have h : ArenaGrow p q := arena_unchanged rfl rfl rfl
  exact arena_trans h (arena_copy_pool q (make_product q p.pending_kids.size.toUInt64).2 (make_product_arena q _))
theorem result_pack_arena (p : Prover) (tag ok err : Val) : ArenaGrow p (result_pack p tag ok err).2 := by
  let q := {p with pending_kids := Array.push (Array.push (Array.push p.pending_kids tag) ok) err, pending_labels := Array.push (Array.push (Array.push p.pending_labels none) none) none}
  exact arena_trans (arena_unchanged rfl rfl rfl)
    (arena_copy_pool q (make_product q p.pending_kids.size.toUInt64).2 (make_product_arena q _))
end Vesper
#print axioms Vesper.arena_bind_state
#print axioms Vesper.arena_bind_readonly
#print axioms Vesper.arena_tag_projected_bind
#print axioms Vesper.option_pack_arena
#print axioms Vesper.result_pack_arena
