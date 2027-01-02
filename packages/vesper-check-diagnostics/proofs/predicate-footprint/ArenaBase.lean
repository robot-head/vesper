import FreshOrdinaryTerminal
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
def AppendPrefix {A : Type} (x y : Array A) : Prop := ∃ z, y=x++z
def ArenaGrow (p q : Prover) : Prop :=
  AppendPrefix p.wires q.wires ∧ AppendPrefix p.kids q.kids ∧ AppendPrefix p.labels q.labels
def ArenaResult {A : Type} (p : Prover) (r : Option (A × Prover)) : Prop :=
  ∀ a q, r=some (a,q) → ArenaGrow p q
theorem append_prefix_refl {A : Type} (x : Array A) : AppendPrefix x x :=
  ⟨#[],by simp⟩
theorem append_prefix_append {A : Type} (x y : Array A) : AppendPrefix x (x++y) := ⟨y,rfl⟩
theorem append_prefix_trans {A : Type} {x y z : Array A} (h : AppendPrefix x y)
    (j : AppendPrefix y z) : AppendPrefix x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  exact ⟨a++b,by rw [hb,ha,Array.append_assoc]⟩
theorem arena_refl (p : Prover) : ArenaGrow p p :=
  ⟨append_prefix_refl _,append_prefix_refl _,append_prefix_refl _⟩
theorem arena_trans {p q r : Prover} (h : ArenaGrow p q) (j : ArenaGrow q r) : ArenaGrow p r :=
  ⟨append_prefix_trans h.1 j.1,append_prefix_trans h.2.1 j.2.1,append_prefix_trans h.2.2 j.2.2⟩
theorem arena_copy_wires (p q : Prover) (h : ArenaGrow p q) : ArenaGrow p {p with ctx:=q.ctx,wires:=q.wires} :=
  ⟨h.1,append_prefix_refl _,append_prefix_refl _⟩
theorem arena_copy_only_wires (p q : Prover) (h : ArenaGrow p q) : ArenaGrow p {p with wires:=q.wires} :=
  ⟨h.1,append_prefix_refl _,append_prefix_refl _⟩
theorem arena_copy_pool (p q : Prover) (h : ArenaGrow p q) :
  ArenaGrow p {p with kids:=q.kids,labels:=q.labels,pending_kids:=q.pending_kids,pending_labels:=q.pending_labels} :=
  ⟨append_prefix_refl _,h.2.1,h.2.2⟩
theorem intern_arena (p : Prover) (t : Term) : ArenaGrow p (intern p t).2 := by
  change ArenaGrow p {p with wires:=p.wires++t.bits}
  exact ⟨append_prefix_append _ _,append_prefix_refl _,append_prefix_refl _⟩
theorem make_product_arena (p : Prover) (mark : UInt64) : ArenaGrow p (make_product p mark).2 := by
  unfold make_product
  simp only [«$block_make_product_0»,Id.run,pure]
  repeat' split
  all_goals simp only [«$block_make_product_1»,«$block_make_product_2»,«$block_make_product_3»,«$block_make_product_4»,«$block_make_product_5»,«$block_make_product_6»,«$block_make_product_7»,«$block_make_product_8»,«$block_make_product_9»,Id.run,pure]
  all_goals repeat' split
  all_goals first | exact arena_refl _ | (constructor; exact append_prefix_refl _; constructor <;> exact append_prefix_append _ _)
theorem arena_trans_rev {p q r : Prover} (j : ArenaGrow q r) (h : ArenaGrow p q) : ArenaGrow p r := arena_trans h j
theorem arena_copy_all (p q : Prover) (h : ArenaGrow p q) :
    ArenaGrow p {p with ctx:=q.ctx,kids:=q.kids,labels:=q.labels,pending_kids:=q.pending_kids,pending_labels:=q.pending_labels,wires:=q.wires} := h
end Vesper
#print axioms Vesper.append_prefix_trans
#print axioms Vesper.arena_trans
#print axioms Vesper.intern_arena
#print axioms Vesper.make_product_arena
