import ArenaFamilyPartJoin
namespace Vesper
set_option maxRecDepth 32000
theorem prefix_read {A : Type} {x y : Array A} (h : AppendPrefix x y) (i : Nat) (hi : i<x.size) :
    y[i]?=x[i]? := by
  obtain ⟨z,hz⟩ := h
  rw [hz,Array.getElem?_append_left hi]
theorem arena_old_wire {p q : Prover} (h : ArenaGrow p q) (i : Nat) (hi : i<p.wires.size) :
    q.wires[i]?=p.wires[i]? := prefix_read h.1 i hi
theorem arena_old_kid {p q : Prover} (h : ArenaGrow p q) (i : Nat) (hi : i<p.kids.size) :
    q.kids[i]?=p.kids[i]? := prefix_read h.2.1 i hi
theorem arena_old_label {p q : Prover} (h : ArenaGrow p q) (i : Nat) (hi : i<p.labels.size) :
    q.labels[i]?=p.labels[i]? := prefix_read h.2.2 i hi
theorem arena_existing_kid {p q : Prover} (h : ArenaGrow p q) (v : Val) (i : UInt64)
    (hi : (v.at+i).toNat<p.kids.size) : kid q v i=kid p v i := by
  have hr := arena_old_kid h (v.at+i).toNat hi
  simp only [kid,«$block_kid_0»,«$block_kid_1»,«$block_kid_2»,«$block_kid_3»,«$block_kid_5»,«$block_kid_6»,Id.run,pure]
  repeat' split
  all_goals try rfl
  all_goals try rw [hr]
  all_goals simp_all only [Bool.not_eq_true,beq_iff_eq,decide_eq_true_eq]
theorem arena_existing_label {p q : Prover} (h : ArenaGrow p q) (v : Val) (i : UInt64)
    (hi : (v.at+i).toNat<p.labels.size) : q.labels[(v.at+i).toNat]?=p.labels[(v.at+i).toNat]? :=
  arena_old_label h _ hi
end Vesper
#print axioms Vesper.prefix_read
#print axioms Vesper.arena_old_wire
#print axioms Vesper.arena_old_kid
#print axioms Vesper.arena_old_label
#print axioms Vesper.arena_existing_kid
#print axioms Vesper.arena_existing_label
