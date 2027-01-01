import CutGraphExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CutGraph

def replayFuel : Nat := 4096
abbrev Answer := Bool × Array Bool × Array UInt64
abbrev headLoop (f : Nat) (head : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool) (goal : UInt64) :=
  «$block_ordered_cuts_15$fuel» (m := Option) f head g q s goal
abbrev edgeLoop (f : Nat) (j b head current : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool) (goal : UInt64) :=
  «$block_ordered_cuts_23$fuel» (m := Option) f j b head current g q s goal

theorem reflexive_entry (f : Nat) (g : Array CutOrder) (slots x : UInt64) (s : Array Bool) (q : Array UInt64) :
    «ordered_cuts$fuel» (m := Option) (f+3) g slots x x s q = some (true,s,q) := by
  simp [«ordered_cuts$fuel»]

theorem empty_entry (f : Nat) (slots x y : UInt64) (s : Array Bool) (q : Array UInt64) (ne : x ≠ y) :
    «ordered_cuts$fuel» (m := Option) (f+6) #[] slots x y s q = some (false,s,q) := by
  simp [«ordered_cuts$fuel», ne]

theorem lower_outside (f : Nat) (g : Array CutOrder) (slots x y : UInt64) (s : Array Bool) (q : Array UInt64)
    (ne : x ≠ y) (nonempty : g.size.toUInt64 ≠ 0) (bad : slots ≤ x) :
    «ordered_cuts$fuel» (m := Option) (f+8) g slots x y s q = some (false,s,q) := by
  simp [«ordered_cuts$fuel», ne, nonempty, bad]

theorem upper_outside (f : Nat) (g : Array CutOrder) (slots x y : UInt64) (s : Array Bool) (q : Array UInt64)
    (ne : x ≠ y) (nonempty : g.size.toUInt64 ≠ 0) (ok : ¬ slots ≤ x) (bad : slots ≤ y) :
    «ordered_cuts$fuel» (m := Option) (f+8) g slots x y s q = some (false,s,q) := by
  simp [«ordered_cuts$fuel», ne, nonempty, ok, bad]

theorem entry_reset (f : Nat) (g : Array CutOrder) (slots x y : UInt64) (s : Array Bool) (q : Array UInt64)
    (ne : x ≠ y) (nonempty : g.size.toUInt64 ≠ 0) (hx : ¬ slots ≤ x) (hy : ¬ slots ≤ y) :
    «ordered_cuts$fuel» (m := Option) (f+9) g slots x y s q =
      headLoop f 0 g #[x] ((Array.replicate slots.toNat false).setIfInBounds x.toNat true) y := by
  simp [«ordered_cuts$fuel», headLoop, ne, nonempty, hx, hy]

theorem head_done (f : Nat) (head goal : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool)
    (h : ¬ head < q.size.toUInt64) :
    headLoop (f+4) head g q s goal = some (false,s,q) := by
  simp [headLoop, «$block_ordered_cuts_15$fuel», «$block_ordered_cuts_18$fuel», «$block_ordered_cuts_16$fuel», h]

theorem head_start (f : Nat) (head goal cur : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool)
    (h : head < q.size.toUInt64) (hc : q[head.toNat]? = some cur) :
    headLoop (f+3) head g q s goal = edgeLoop f 0 g.size.toUInt64 head cur g q s goal := by
  simp [headLoop, edgeLoop, «$block_ordered_cuts_15$fuel», «$block_ordered_cuts_17$fuel», «$block_ordered_cuts_21$fuel», h, hc]

theorem edge_done (f : Nat) (j bound head cur goal : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool)
    (h : ¬ j < bound) :
    edgeLoop (f+4) j bound head cur g q s goal = headLoop f (head+1) g q s goal := by
  simp [headLoop, edgeLoop, «$block_ordered_cuts_23$fuel», «$block_ordered_cuts_25$fuel», «$block_ordered_cuts_20$fuel», «$block_ordered_cuts_19$fuel», Vesper.inc, «$block_inc_0», h]

theorem edge_reach (f : Nat) (j bound head cur goal : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool) (fact : CutOrder)
    (h : j < bound) (hr : g[j.toNat]? = some fact) (lo : fact.lower = cur) (hi : fact.upper = goal) :
    edgeLoop (f+4) j bound head cur g q s goal = some (true,s,q) := by
  simp [edgeLoop, «$block_ordered_cuts_23$fuel», «$block_ordered_cuts_24$fuel», «$block_ordered_cuts_27$fuel», follow_cut, h, hr, lo, hi]

theorem edge_enqueue (f : Nat) (j bound head cur goal : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool) (fact : CutOrder)
    (h : j < bound) (hr : g[j.toNat]? = some fact) (lo : fact.lower = cur) (hi : fact.upper ≠ goal)
    (fresh : s[fact.upper.toNat]? = some false) :
    edgeLoop (f+9) j bound head cur g q s goal = edgeLoop f (j+1) bound head cur g
      (q.push fact.upper) (s.setIfInBounds fact.upper.toNat true) goal := by
  simp [edgeLoop, «$block_ordered_cuts_23$fuel», «$block_ordered_cuts_24$fuel», «$block_ordered_cuts_27$fuel», «$block_ordered_cuts_30$fuel», «$block_ordered_cuts_31$fuel», «$block_ordered_cuts_33$fuel», «$block_ordered_cuts_35$fuel», «$block_ordered_cuts_26$fuel», «$block_ordered_cuts_36$fuel», follow_cut, h, hr, lo, hi, fresh]

theorem edge_seen (f : Nat) (j bound head cur goal : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool) (fact : CutOrder)
    (h : j < bound) (hr : g[j.toNat]? = some fact) (lo : fact.lower = cur) (hi : fact.upper ≠ goal)
    (visited : s[fact.upper.toNat]? ≠ some false) :
    edgeLoop (f+9) j bound head cur g q s goal = edgeLoop f (j+1) bound head cur g q s goal := by
  simp [edgeLoop, «$block_ordered_cuts_23$fuel», «$block_ordered_cuts_24$fuel», «$block_ordered_cuts_27$fuel», «$block_ordered_cuts_30$fuel», «$block_ordered_cuts_31$fuel», «$block_ordered_cuts_34$fuel», «$block_ordered_cuts_35$fuel», «$block_ordered_cuts_26$fuel», «$block_ordered_cuts_36$fuel», follow_cut, h, hr, lo, hi, visited]

theorem edge_other (f : Nat) (j bound head cur goal : UInt64) (g : Array CutOrder) (q : Array UInt64) (s : Array Bool) (fact : CutOrder)
    (h : j < bound) (hr : g[j.toNat]? = some fact) (lo : cur ≠ fact.lower) :
    edgeLoop (f+9) j bound head cur g q s goal = edgeLoop f (j+1) bound head cur g q s goal := by
  simp [edgeLoop, «$block_ordered_cuts_23$fuel», «$block_ordered_cuts_24$fuel», «$block_ordered_cuts_27$fuel», «$block_ordered_cuts_30$fuel», «$block_ordered_cuts_31$fuel», «$block_ordered_cuts_34$fuel», «$block_ordered_cuts_35$fuel», «$block_ordered_cuts_26$fuel», «$block_ordered_cuts_36$fuel», follow_cut, h, hr, lo]

-- The finite source worklist trace includes exact emitted block costs.
-- Its inspected rows must be present.
mutual
  inductive HeadTrace (g : Array CutOrder) (goal : UInt64) :
      UInt64 → Array UInt64 → Array Bool → Answer → Nat → Prop
    | done {head q s} (h : ¬ head < q.size.toUInt64) :
        HeadTrace g goal head q s (false,s,q) 4
    | next {head q s cur out cost} (h : head < q.size.toUInt64) (hc : q[head.toNat]? = some cur)
        (t : EdgeTrace g goal 0 g.size.toUInt64 head cur q s out cost) :
        HeadTrace g goal head q s out (cost+3)
  inductive EdgeTrace (g : Array CutOrder) (goal : UInt64) :
      UInt64 → UInt64 → UInt64 → UInt64 → Array UInt64 → Array Bool → Answer → Nat → Prop
    | done {j bound head cur q s out cost} (h : ¬ j < bound)
        (t : HeadTrace g goal (head+1) q s out cost) :
        EdgeTrace g goal j bound head cur q s out (cost+4)
    | reach {j bound head cur q s fact} (h : j < bound)
        (hr : g[j.toNat]? = some fact) (lo : fact.lower = cur) (hi : fact.upper = goal) :
        EdgeTrace g goal j bound head cur q s (true,s,q) 4
    | enqueue {j bound head cur q s fact out cost} (h : j < bound) (hr : g[j.toNat]? = some fact)
        (lo : fact.lower = cur) (hi : fact.upper ≠ goal) (fresh : s[fact.upper.toNat]? = some false)
        (t : EdgeTrace g goal (j+1) bound head cur (q.push fact.upper) (s.setIfInBounds fact.upper.toNat true) out cost) :
        EdgeTrace g goal j bound head cur q s out (cost+9)
    | seen {j bound head cur q s fact out cost} (h : j < bound) (hr : g[j.toNat]? = some fact)
        (lo : fact.lower = cur) (hi : fact.upper ≠ goal) (visited : s[fact.upper.toNat]? ≠ some false)
        (t : EdgeTrace g goal (j+1) bound head cur q s out cost) :
        EdgeTrace g goal j bound head cur q s out (cost+9)
    | other {j bound head cur q s fact out cost} (h : j < bound) (hr : g[j.toNat]? = some fact)
        (lo : cur ≠ fact.lower)
        (t : EdgeTrace g goal (j+1) bound head cur q s out cost) :
        EdgeTrace g goal j bound head cur q s out (cost+9)
end

theorem actual_head_trace {g goal head q s out cost} (t : HeadTrace g goal head q s out cost) (f : Nat) :
    headLoop (f+cost) head g q s goal = some out := by
  apply HeadTrace.rec (motive_1 := fun head q s out cost _ => headLoop (f+cost) head g q s goal = some out)
    (motive_2 := fun j bound head cur q s out cost _ => edgeLoop (f+cost) j bound head cur g q s goal = some out) _ _ _ _ _ _ _ t
  · intro head q s h; exact head_done _ _ _ _ _ _ h
  · intro head q s cur out cost h hc t ih
    rw [show f+(cost+3)=(f+cost)+3 by omega, head_start _ _ _ _ _ _ _ h hc]
    exact ih
  · intro j bound head cur q s out cost h t ih
    rw [show f+(cost+4)=(f+cost)+4 by omega, edge_done _ _ _ _ _ _ _ _ _ h]
    exact ih
  · intro j bound head cur q s fact h hr lo hi
    exact edge_reach _ _ _ _ _ _ _ _ _ _ h hr lo hi
  · intro j bound head cur q s fact out cost h hr lo hi fresh t ih
    rw [show f+(cost+9)=(f+cost)+9 by omega, edge_enqueue _ _ _ _ _ _ _ _ _ _ h hr lo hi fresh]
    exact ih
  · intro j bound head cur q s fact out cost h hr lo hi visited t ih
    rw [show f+(cost+9)=(f+cost)+9 by omega, edge_seen _ _ _ _ _ _ _ _ _ _ h hr lo hi visited]
    exact ih
  · intro j bound head cur q s fact out cost h hr lo t ih
    rw [show f+(cost+9)=(f+cost)+9 by omega, edge_other _ _ _ _ _ _ _ _ _ _ h hr lo]
    exact ih

/-- Abstract directed reachability over precisely the supplied source rows. -/
inductive Reaches (g : Array CutOrder) (root : UInt64) : UInt64 → Prop
  | refl : Reaches g root root
  | step {src dst : UInt64} {j : Nat} {fact : CutOrder}
      (r : Reaches g root src) (hr : g[j]? = some fact)
      (lo : fact.lower = src) (hi : fact.upper = dst) : Reaches g root dst

def QueueReach (g : Array CutOrder) (root : UInt64) (q : Array UInt64) : Prop :=
  ∀ x : UInt64, x ∈ q → Reaches g root x

theorem queue_reach_push (g : Array CutOrder) (root : UInt64) (q : Array UInt64) (x : UInt64)
    (hq : QueueReach g root q) (hx : Reaches g root x) : QueueReach g root (q.push x) := by
  intro y hy
  simp at hy
  rcases hy with hy | hy
  · exact hq y hy
  · subst y; exact hx

theorem head_trace_sound {g goal head q s out cost} (t : HeadTrace g goal head q s out cost)
    (root : UInt64) (hq : QueueReach g root q) (hit : out.1 = true) : Reaches g root goal := by
  apply (HeadTrace.rec (motive_1 := fun _ q _ out _ _ => QueueReach g root q → out.1 = true → Reaches g root goal)
    (motive_2 := fun _ _ _ cur q _ out _ _ => QueueReach g root q → Reaches g root cur → out.1 = true → Reaches g root goal) _ _ _ _ _ _ _ t) hq hit
  · intro h q s t hq hit; simp at hit
  · intro head q s cur out cost h hc t ih hq hit
    have mem : cur ∈ q := by
      rw [Array.getElem?_eq_some_iff] at hc
      obtain ⟨i,eq⟩ := hc
      rw [← eq]
      exact Array.getElem_mem i
    exact ih hq (hq _ mem) hit
  · intro j bound head cur q s out cost h t ih hq hc hit
    exact ih hq hit
  · intro j bound head cur q s fact h hr lo hi hq hc hit
    exact Reaches.step hc hr lo hi
  · intro j bound head cur q s fact out cost h hr lo hi fresh t ih hq hc hit
    have r : Reaches g root fact.upper := Reaches.step hc hr lo rfl
    exact ih (queue_reach_push _ _ _ _ hq r) hc hit
  · intro j bound head cur q s fact out cost h hr lo hi visited t ih hq hc hit
    exact ih hq hc hit
  · intro j bound head cur q s fact out cost h hr lo t ih hq hc hit
    exact ih hq hc hit

theorem rooted_trace_sound {g : Array CutOrder} {goal root slots : UInt64} {out : Answer} {cost : Nat}
    (t : HeadTrace g goal 0 #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) out cost)
    (hit : out.1 = true) :
    Reaches g root goal := by
  apply head_trace_sound t root _ hit
  intro x hx
  simp at hx
  subst x
  exact Reaches.refl

theorem rooted_entry_trace {g : Array CutOrder} {goal root slots : UInt64} {out : Answer} {cost : Nat}
    (t : HeadTrace g goal 0 #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) out cost)
    (s : Array Bool) (q : Array UInt64) (f : Nat)
    (ne : root ≠ goal) (nonempty : g.size.toUInt64 ≠ 0) (hx : ¬ slots ≤ root) (hy : ¬ slots ≤ goal) :
    «ordered_cuts$fuel» (m := Option) ((f+cost)+9) g slots root goal s q = some out ∧
      (out.1 = true → Reaches g root goal) := by
  exact ⟨(entry_reset _ _ _ _ _ _ _ ne nonempty hx hy).trans (actual_head_trace t f), rooted_trace_sound t⟩

abbrev survivorLoop (f : Nat) (j bound : UInt64) (l : Lc) (yes : Array CutOrder) :=
  «$block_join_cuts_7$fuel» (m := Option) f j bound l yes

theorem survivor_done (f : Nat) (j bound : UInt64) (l : Lc) (yes : Array CutOrder) (h : ¬ j < bound) :
    survivorLoop (f+3) j bound l yes = some ((),l) := by
  simp [survivorLoop, «$block_join_cuts_7$fuel», «$block_join_cuts_9$fuel», h]

theorem survivor_next (f : Nat) (j bound : UInt64) (l : Lc) (yes : Array CutOrder) (edge : CutOrder)
    (h : j < bound) (hr : yes[j.toNat]? = some edge) :
    survivorLoop (f+5) j bound l yes =
      survivorLoop f (j+1) bound {l with cut_order := l.cut_order.push edge} yes := by
  simp [survivorLoop, «$block_join_cuts_7$fuel», «$block_join_cuts_8$fuel», «$block_join_cuts_11$fuel», «$block_join_cuts_10$fuel», «$block_join_cuts_13$fuel», h, hr]

def copyFacts (yes : Array CutOrder) (j : UInt64) (acc : Array CutOrder) : Nat → Array CutOrder
  | 0 => acc
  | k+1 => copyFacts yes (j+1) (match yes[j.toNat]? with | some edge => acc.push edge | none => acc) k

theorem survivor_copy (yes : Array CutOrder) (j bound : UInt64) (l : Lc) (k f : Nat)
    (hbound : j.toNat+k = bound.toNat)
    (present : ∀ v : UInt64, v < bound → ∃ edge, yes[v.toNat]? = some edge) :
    survivorLoop (f+3+5*k) j bound l yes = some ((), {l with cut_order := copyFacts yes j l.cut_order k}) := by
  induction k generalizing j l with
  | zero =>
    have h : ¬ j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simpa [copyFacts] using survivor_done f j bound l yes h
  | succ k ih =>
    have h : j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    obtain ⟨edge,hr⟩ := present j h
    rw [show f+3+5*(k+1) = (f+3+5*k)+5 by omega, survivor_next _ _ _ _ _ _ h hr]
    have hn : (j+1).toNat = j.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hb : (j+1).toNat+k = bound.toNat := by omega
    rw [ih (j+1) {l with cut_order := l.cut_order.push edge} hb]
    simp [copyFacts, hr]

theorem survivor_yes_entry (l : Lc) (yes : Array CutOrder) (mark : UInt64) (f : Nat) (h : yes.size < 2^64) :
    «join_cuts$fuel» (m := Option) ((f+3+5*yes.size)+4) l mark yes false true =
      some ((), {l with cut_order := copyFacts yes 0 #[] yes.size}) := by
  change survivorLoop (f+3+5*yes.size) 0 yes.size.toUInt64 {l with cut_order := l.cut_order.extract 0 0} yes = _
  have he := survivor_copy yes 0 yes.size.toUInt64 {l with cut_order := l.cut_order.extract 0 0} yes.size f
    (by simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt h])
    (by intro v hv
        rw [UInt64.lt_iff_toNat_lt] at hv
        simp [Nat.toUInt64, Nat.mod_eq_of_lt h] at hv
        exact ⟨yes[v.toNat], Array.getElem?_eq_getElem hv⟩)
  simpa using he

theorem survivor_no_entry (l : Lc) (yes : Array CutOrder) (mark : UInt64) (f : Nat) :
    «join_cuts$fuel» (m := Option) (f+5) l mark yes true false = some ((), l) := by
  simp [«join_cuts$fuel», remaining_arm]

theorem join_empty_yes (l : Lc) (yes : Array CutOrder) (mark : UInt64) (f : Nat) (h : yes.size.toUInt64 = mark) (ret : Bool) :
    «join_cuts$fuel» (m := Option) (f+7) l mark yes ret ret =
      some ((), {l with cut_order := l.cut_order.extract 0 mark.toNat}) := by
  simp [«join_cuts$fuel», remaining_arm, h]

theorem join_empty_no (l : Lc) (yes : Array CutOrder) (mark : UInt64) (f : Nat)
    (h : l.cut_order.size.toUInt64 = mark) (ret : Bool) :
    «join_cuts$fuel» (m := Option) (f+7) l mark yes ret ret =
      some ((), {l with cut_order := l.cut_order.extract 0 mark.toNat}) := by
  simp [«join_cuts$fuel», remaining_arm, h]

structure Candidate where
  j : UInt64
  jb : UInt64
  i : UInt64
  ib : UInt64
  first : CutOrder
  last : CutOrder
  no : Array CutOrder
  slots : UInt64
  yes : Array CutOrder

def scratch (l : Lc) (s : Array Bool) (q : Array UInt64) : Lc := {l with visited := s, pending := q}
def appendOrder (l : Lc) (z : Candidate) : Lc := {l with cut_order := l.cut_order.push ⟨z.first.lower,z.last.upper⟩}
abbrev candidateBegin (f : Nat) (z : Candidate) (l : Lc) :=
  «$block_join_cuts_32$fuel» (m := Option) f z.j z.jb z.i z.ib z.first z.last z.no z.slots l z.yes
abbrev candidateNext (f : Nat) (z : Candidate) (l : Lc) :=
  «$block_join_cuts_31$fuel» (m := Option) f z.j z.jb z.i z.ib z.first z.no z.slots l z.yes

theorem candidate_prior (f : Nat) (z : Candidate) (l : Lc) (s : Array Bool) (q : Array UInt64)
    (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (true,s,q)) :
    candidateBegin (f+7) z l = candidateNext f z (scratch l s q) := by
  simp [candidateBegin, candidateNext, «$block_join_cuts_32$fuel», «$block_join_cuts_35$fuel», «$block_join_cuts_36$fuel», «$block_join_cuts_38$fuel», «$block_join_cuts_39$fuel», «$block_join_cuts_41$fuel», «$block_join_cuts_42$fuel», new_order, h, scratch]

theorem candidate_no_left (f : Nat) (z : Candidate) (l : Lc) (sa sb : Array Bool) (qa qb : Array UInt64)
    (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (false,sa,qa))
    (hl : «ordered_cuts$fuel» (m := Option) (f+5) z.yes z.slots z.first.lower z.last.upper sa qa = some (false,sb,qb)) :
    candidateBegin (f+7) z l = candidateNext f z (scratch l sb qb) := by
  simp [candidateBegin, candidateNext, «$block_join_cuts_32$fuel», «$block_join_cuts_34$fuel», «$block_join_cuts_36$fuel», «$block_join_cuts_38$fuel», «$block_join_cuts_39$fuel», «$block_join_cuts_41$fuel», «$block_join_cuts_42$fuel», new_order, h, hl, scratch]

theorem candidate_no_right (f : Nat) (z : Candidate) (l : Lc) (sa sb sc : Array Bool) (qa qb qc : Array UInt64)
    (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (false,sa,qa))
    (hl : «ordered_cuts$fuel» (m := Option) (f+5) z.yes z.slots z.first.lower z.last.upper sa qa = some (true,sb,qb))
    (hr : «ordered_cuts$fuel» (m := Option) (f+3) z.no z.slots z.first.lower z.last.upper sb qb = some (false,sc,qc)) :
    candidateBegin (f+7) z l = candidateNext f z (scratch l sc qc) := by
  simp [candidateBegin, candidateNext, «$block_join_cuts_32$fuel», «$block_join_cuts_34$fuel», «$block_join_cuts_36$fuel», «$block_join_cuts_37$fuel», «$block_join_cuts_39$fuel», «$block_join_cuts_41$fuel», «$block_join_cuts_42$fuel», new_order, h, hl, hr, scratch]

theorem candidate_both (f : Nat) (z : Candidate) (l : Lc) (sa sb sc : Array Bool) (qa qb qc : Array UInt64)
    (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (false,sa,qa))
    (hl : «ordered_cuts$fuel» (m := Option) (f+5) z.yes z.slots z.first.lower z.last.upper sa qa = some (true,sb,qb))
    (hr : «ordered_cuts$fuel» (m := Option) (f+3) z.no z.slots z.first.lower z.last.upper sb qb = some (true,sc,qc)) :
    candidateBegin (f+7) z l = candidateNext f z (appendOrder (scratch l sc qc) z) := by
  simp [candidateBegin, candidateNext, «$block_join_cuts_32$fuel», «$block_join_cuts_34$fuel», «$block_join_cuts_36$fuel», «$block_join_cuts_37$fuel», «$block_join_cuts_39$fuel», «$block_join_cuts_40$fuel», «$block_join_cuts_42$fuel», new_order, h, hl, hr, scratch, appendOrder]

theorem copy_reconstruct (yes : Array CutOrder) (j : UInt64) (k : Nat)
    (size : yes.size < 2^64) (bound : j.toNat+k = yes.size) :
    copyFacts yes j (yes.extract 0 j.toNat) k = yes := by
  induction k generalizing j with
  | zero =>
    simp [copyFacts] 
    have eq : j.toNat = yes.size := by omega
    rw [eq]
    simp
  | succ k ih =>
    have hj : j.toNat < yes.size := by omega
    have row := Array.getElem?_eq_getElem (xs := yes) hj
    have hn : (j+1).toNat = j.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [copyFacts, row]
    rw [← Array.extract_succ_right (by omega : 0 < j.toNat+1) hj, ← hn]
    exact ih (j+1) (by omega)

theorem survivor_yes_exact (l : Lc) (yes : Array CutOrder) (mark : UInt64) (f : Nat) (h : yes.size < 2^64) :
    «join_cuts$fuel» (m := Option) ((f+3+5*yes.size)+4) l mark yes false true =
      some ((), {l with cut_order := yes}) := by
  rw [survivor_yes_entry _ _ _ _ h]
  have eq := copy_reconstruct yes 0 yes.size h (by simp)
  simp at eq
  rw [eq]

def HoldsOrder (g : Array CutOrder) (values : UInt64 → Nat) : Prop :=
  ∀ j : Nat, ∀ e, g[j]? = some e → values e.lower ≤ values e.upper

theorem reachable_holds (g : Array CutOrder) (values : UInt64 → Nat) (root dst : UInt64)
    (facts : HoldsOrder g values) (path : Reaches g root dst) :
    values root ≤ values dst := by
  induction path with
  | refl => exact Nat.le_refl _
  | @step src dst j fact path hr lo hi ih =>
    exact Nat.le_trans ih (by rw [← lo, ← hi]; exact facts j fact hr)

theorem rooted_query_holds {g : Array CutOrder} {goal root slots : UInt64} {out : Answer} {cost : Nat}
    (t : HeadTrace g goal 0 #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) out cost)
    (values : UInt64 → Nat) (facts : HoldsOrder g values) (positive : out.1 = true) :
    values root ≤ values goal := by
  exact reachable_holds g values root goal facts (rooted_trace_sound t positive)

theorem append_common_holds (l : Lc) (z : Candidate) (values : UInt64 → Nat)
    (prior : HoldsOrder l.cut_order values)
    (yesPath : Reaches z.yes z.first.lower z.last.upper)
    (yesFacts : HoldsOrder z.yes values) :
    HoldsOrder (appendOrder l z).cut_order values := by
  intro j e he
  simp only [appendOrder] at he
  by_cases hj : j < l.cut_order.size
  · rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj] at he
    exact prior j e he
  · by_cases eq : j = l.cut_order.size
    · subst j
      rw [Array.getElem?_push_size] at he
      cases he
      exact reachable_holds _ _ _ _ yesFacts yesPath
    · have hbig : l.cut_order.size+1 ≤ j := by omega
      have hn : (l.cut_order.push ⟨z.first.lower,z.last.upper⟩)[j]? = none := by
        apply Array.getElem?_eq_none_iff.mpr
        simpa using hbig
      rw [hn] at he
      contradiction

theorem append_common_both_branches (l : Lc) (z : Candidate) (lv rv : UInt64 → Nat)
    (priorL : HoldsOrder l.cut_order lv) (priorR : HoldsOrder l.cut_order rv)
    (yesPath : Reaches z.yes z.first.lower z.last.upper)
    (noPath : Reaches z.no z.first.lower z.last.upper)
    (yesFacts : HoldsOrder z.yes lv) (noFacts : HoldsOrder z.no rv) :
    HoldsOrder (appendOrder l z).cut_order lv ∧ HoldsOrder (appendOrder l z).cut_order rv := by
  refine ⟨append_common_holds l z lv priorL yesPath yesFacts, ?_⟩
  intro j e he
  simp only [appendOrder] at he
  by_cases hj : j < l.cut_order.size
  · rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj] at he
    exact priorR j e he
  · by_cases eq : j = l.cut_order.size
    · subst j
      rw [Array.getElem?_push_size] at he
      cases he
      exact reachable_holds _ _ _ _ noFacts noPath
    · have hbig : l.cut_order.size+1 ≤ j := by omega
      have hn : (l.cut_order.push ⟨z.first.lower,z.last.upper⟩)[j]? = none := by
        apply Array.getElem?_eq_none_iff.mpr
        simpa using hbig
      rw [hn] at he
      contradiction

def Flags (q : Array UInt64) (s : Array Bool) : Prop :=
  ∀ x, x ∈ q ↔ s[x.toNat]? = some true
def ValidEdges (g : Array CutOrder) (s : Array Bool) : Prop :=
  ∀ j : Nat, ∀ fact, g[j]? = some fact → fact.upper.toNat < s.size
def ClosedPrefix (g : Array CutOrder) (q : Array UInt64) (head : UInt64) : Prop :=
  ∀ k : Nat, k < head.toNat → ∀ x, q[k]? = some x →
    ∀ j : Nat, ∀ fact, g[j]? = some fact → fact.lower = x → fact.upper ∈ q
def Scanned (g : Array CutOrder) (q : Array UInt64) (cur j : UInt64) : Prop :=
  ∀ k : Nat, k < j.toNat → ∀ fact, g[k]? = some fact → fact.lower = cur → fact.upper ∈ q
def Closed (g : Array CutOrder) (q : Array UInt64) : Prop :=
  ∀ x, x ∈ q → ∀ j : Nat, ∀ fact, g[j]? = some fact → fact.lower = x → fact.upper ∈ q
def Included (q r : Array UInt64) : Prop := ∀ x, x ∈ q → x ∈ r

theorem flag_push (q : Array UInt64) (s : Array Bool) (x : UInt64) (flags : Flags q s)
    (h : x.toNat < s.size) : Flags (q.push x) (s.setIfInBounds x.toNat true) := by
  intro y
  rw [Array.mem_push, Array.getElem?_setIfInBounds]
  by_cases eq : x = y
  · subst y; simp [h]
  · have ne : x.toNat ≠ y.toNat := fun a => eq (UInt64.toNat_inj.mp a)
    simp [ne, Ne.symm eq, flags y]

theorem visited_in_queue (q : Array UInt64) (s : Array Bool) (x : UInt64)
    (flags : Flags q s) (h : x.toNat < s.size) (visit : s[x.toNat]? ≠ some false) : x ∈ q := by
  rw [flags x]
  rw [Array.getElem?_eq_getElem h] at visit ⊢
  cases hval : s[x.toNat] <;> simp_all

theorem scanned_next (g : Array CutOrder) (q : Array UInt64) (cur j : UInt64) (fact : CutOrder)
    (prior : Scanned g q cur j) (hr : g[j.toNat]? = some fact)
    (hn : (j+1).toNat = j.toNat+1)
    (now : fact.lower = cur → fact.upper ∈ q) : Scanned g q cur (j+1) := by
  intro k hk e he lo
  by_cases eq : k = j.toNat
  · subst k
    rw [hr] at he
    cases he
    exact now lo
  · exact prior k (by omega) e he lo

theorem scanned_push (g : Array CutOrder) (q : Array UInt64) (x cur j : UInt64)
    (prior : Scanned g q cur j) : Scanned g (q.push x) cur j := by
  intro k hk e he lo
  exact Array.mem_push.mpr (Or.inl (prior k hk e he lo))

theorem closed_prefix_push (g : Array CutOrder) (q : Array UInt64) (x head : UInt64)
    (prior : ClosedPrefix g q head) (hb : head.toNat < q.size) : ClosedPrefix g (q.push x) head := by
  intro k hk cur hr j fact hf lo
  have h : k < q.size := by omega
  rw [Array.getElem?_push_lt h, ← Array.getElem?_eq_getElem h] at hr
  exact Array.mem_push.mpr (Or.inl (prior k hk cur hr j fact hf lo))

theorem closed_head_advance (g : Array CutOrder) (q : Array UInt64) (cur head b : UInt64)
    (prior : ClosedPrefix g q head) (scan : Scanned g q cur b)
    (hr : q[head.toNat]? = some cur) (hn : (head+1).toNat = head.toNat+1)
    (hb : b.toNat = g.size) : ClosedPrefix g q (head+1) := by
  intro k hk x hx j fact hf lo
  by_cases he : k = head.toNat
  · subst k
    rw [hr] at hx
    cases hx
    have hj : j < g.size := by rw [Array.getElem?_eq_some_iff] at hf; exact hf.1
    exact scan j (by omega) fact hf lo
  · exact prior k (by omega) x hx j fact hf lo

theorem closed_complete (g : Array CutOrder) (q : Array UInt64) (head : UInt64)
    (prior : ClosedPrefix g q head) (hb : q.size ≤ head.toNat) : Closed g q := by
  intro x hx j fact hr lo
  rw [Array.mem_iff_getElem] at hx
  obtain ⟨k,hk,hx⟩ := hx
  exact prior k (by omega) x (by rw [Array.getElem?_eq_getElem hk, hx]) j fact hr lo

theorem no_closed_path (g : Array CutOrder) (q : Array UInt64) (root goal : UInt64)
    (closed : Closed g q) (hr : root ∈ q) (hg : goal ∉ q) :
    ¬ Reaches g root goal := by
  have mem : ∀ x, Reaches g root x → x ∈ q := by
    intro x r
    induction r with
    | refl => exact hr
    | @step src dst j fact path row lo hi ih =>
      rw [← hi]; exact closed src ih j fact row lo
  exact fun r => hg (mem goal r)

theorem word_next (x : UInt64) (h : x.toNat+1 < 2^64) : (x+1).toNat = x.toNat+1 := by
  rw [UInt64.toNat_add]
  simp only [UInt64.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

def NegativeResult (g : Array CutOrder) (goal : UInt64) (q : Array UInt64) (out : Answer) : Prop :=
  Closed g out.2.2 ∧ Included q out.2.2 ∧ goal ∉ out.2.2

theorem head_trace_negative {g goal head q s out cost} (t : HeadTrace g goal head q s out cost)
    (gfit : g.size < 2^64) (qfit : q.size+cost < 2^64)
    (flags : Flags q s) (valid : ValidEdges g s) (absent : goal ∉ q)
    (prior : ClosedPrefix g q head) (negative : out.1 = false) : NegativeResult g goal q out := by
  apply (HeadTrace.rec
    (motive_1 := fun head q s out cost _ =>
      q.size+cost < 2^64 → Flags q s → ValidEdges g s → goal ∉ q → ClosedPrefix g q head →
        out.1 = false → NegativeResult g goal q out)
    (motive_2 := fun j bound head cur q s out cost _ =>
      q.size+cost < 2^64 → Flags q s → ValidEdges g s → goal ∉ q → ClosedPrefix g q head →
      bound = g.size.toUInt64 → q[head.toNat]? = some cur → Scanned g q cur j →
        out.1 = false → NegativeResult g goal q out)
    _ _ _ _ _ _ _ t) qfit flags valid absent prior negative
  · intro head q s h qfit flags valid absent prior negative
    have hb : q.size ≤ head.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at h
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show q.size < 2^64 by omega)] at h
      omega
    exact ⟨closed_complete g q head prior hb, fun _ h => h, absent⟩
  · intro head q s cur out cost h hc t ih qfit flags valid absent prior negative
    exact ih (by omega) flags valid absent prior rfl hc (by intro k hk; simp at hk) negative
  · intro j bound head cur q s out cost h t ih qfit flags valid absent prior beq hc scan negative
    have hsize : bound.toNat = g.size := by
      rw [beq]; simp [Nat.toUInt64, Nat.mod_eq_of_lt gfit]
    have hj : bound.toNat ≤ j.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at h; omega
    have full : Scanned g q cur bound := fun k hk => scan k (by omega)
    have hhead : head.toNat < q.size := by
      rw [Array.getElem?_eq_some_iff] at hc; exact hc.1
    have hn := word_next head (by omega)
    exact ih (by omega) flags valid absent (closed_head_advance g q cur head bound prior full hc hn hsize) negative
  · intro j bound head cur q s fact h hr lo hi qfit flags valid absent prior beq hc scan negative
    simp at negative
  · intro j bound head cur q s fact out cost h hr lo hi fresh t ih qfit flags valid absent prior beq hc scan negative
    have hidx := valid j.toNat fact hr
    have hhead : head.toNat < q.size := by
      rw [Array.getElem?_eq_some_iff] at hc; exact hc.1
    have hj : j.toNat < g.size := by
      rw [UInt64.lt_iff_toNat_lt, beq] at h
      simpa [Nat.toUInt64, Nat.mod_eq_of_lt gfit] using h
    have hn := word_next j (by omega)
    have hnew : (q.push fact.upper).size + cost < 2^64 := by simp; omega
    have hcurrent : (q.push fact.upper)[head.toNat]? = some cur := by
      rw [Array.getElem?_push_lt hhead, ← Array.getElem?_eq_getElem hhead]
      exact hc
    have validity : ValidEdges g (s.setIfInBounds fact.upper.toNat true) := by
      intro k e he; simpa using valid k e he
    have noGoal : goal ∉ q.push fact.upper := by simp [Array.mem_push, absent, Ne.symm hi]
    have scan' := scanned_next g (q.push fact.upper) cur j fact (scanned_push g q fact.upper cur j scan) hr hn (fun _ => Array.mem_push.mpr (Or.inr rfl))
    have result := ih hnew (flag_push q s fact.upper flags hidx) validity noGoal
      (closed_prefix_push g q fact.upper head prior hhead) beq hcurrent scan' negative
    exact ⟨result.1, fun x hx => result.2.1 x (Array.mem_push.mpr (Or.inl hx)), result.2.2⟩
  · intro j bound head cur q s fact out cost h hr lo hi visited t ih qfit flags valid absent prior beq hc scan negative
    have hj : j.toNat < g.size := by
      rw [UInt64.lt_iff_toNat_lt, beq] at h
      simpa [Nat.toUInt64, Nat.mod_eq_of_lt gfit] using h
    have hn := word_next j (by omega)
    have hv := visited_in_queue q s fact.upper flags (valid j.toNat fact hr) visited
    exact ih (by omega) flags valid absent prior beq hc (scanned_next g q cur j fact scan hr hn (fun _ => hv)) negative
  · intro j bound head cur q s fact out cost h hr lo t ih qfit flags valid absent prior beq hc scan negative
    have hj : j.toNat < g.size := by
      rw [UInt64.lt_iff_toNat_lt, beq] at h
      simpa [Nat.toUInt64, Nat.mod_eq_of_lt gfit] using h
    have hn := word_next j (by omega)
    exact ih (by omega) flags valid absent prior beq hc (scanned_next g q cur j fact scan hr hn (fun eq => False.elim (lo eq.symm))) negative

theorem initial_flags (root slots : UInt64) (hr : root < slots) :
    Flags #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) := by
  intro x
  rw [Array.getElem?_setIfInBounds]
  by_cases eq : x = root
  · subst x
    simp [UInt64.lt_iff_toNat_lt.mp hr]
  · have ne : root.toNat ≠ x.toNat := fun h => eq (UInt64.toNat_inj.mp h.symm)
    simp [ne, eq, Array.getElem?_replicate]

theorem rooted_trace_negative {g : Array CutOrder} {goal root slots : UInt64} {out : Answer} {cost : Nat}
    (t : HeadTrace g goal 0 #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) out cost)
    (gfit : g.size < 2^64) (fuelRoom : 1+cost < 2^64) (rootSlot : root < slots)
    (valid : ∀ j : Nat, ∀ fact, g[j]? = some fact → fact.upper < slots)
    (ne : root ≠ goal) (negative : out.1 = false) : ¬ Reaches g root goal := by
  have valid' : ValidEdges g ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) := by
    intro j e he
    simpa using UInt64.lt_iff_toNat_lt.mp (valid j e he)
  have hg := head_trace_negative t gfit (by simpa using fuelRoom) (initial_flags root slots rootSlot)
    valid' (by simpa using Ne.symm ne) (by intro k hk; simp at hk) negative
  exact no_closed_path g out.2.2 root goal hg.1 (hg.2.1 root (by simp)) hg.2.2

theorem rooted_trace_exact {g : Array CutOrder} {goal root slots : UInt64} {out : Answer} {cost : Nat}
    (t : HeadTrace g goal 0 #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) out cost)
    (gfit : g.size < 2^64) (fuelRoom : 1+cost < 2^64) (rootSlot : root < slots)
    (valid : ∀ j : Nat, ∀ fact, g[j]? = some fact → fact.upper < slots)
    (ne : root ≠ goal) : out.1 = true ↔ Reaches g root goal := by
  constructor
  · exact rooted_trace_sound t
  · intro path
    cases hb : out.1
    · exact False.elim (rooted_trace_negative t gfit fuelRoom rootSlot valid ne hb path)
    · rfl

theorem rooted_entry_exact {g : Array CutOrder} {goal root slots : UInt64} {out : Answer} {cost : Nat}
    (t : HeadTrace g goal 0 #[root] ((Array.replicate slots.toNat false).setIfInBounds root.toNat true) out cost)
    (s : Array Bool) (q : Array UInt64) (f : Nat)
    (ne : root ≠ goal) (nonempty : g.size.toUInt64 ≠ 0)
    (rootSlot : root < slots) (goalSlot : goal < slots) (gfit : g.size < 2^64)
    (fuelRoom : 1+cost < 2^64) (valid : ∀ j : Nat, ∀ fact, g[j]? = some fact → fact.upper < slots) :
    «ordered_cuts$fuel» (m := Option) ((f+cost)+9) g slots root goal s q = some out ∧
      (out.1 = true ↔ Reaches g root goal) := by
  have hx : ¬ slots ≤ root := by rw [UInt64.le_iff_toNat_le]; have h := UInt64.lt_iff_toNat_lt.mp rootSlot; omega
  have hy : ¬ slots ≤ goal := by rw [UInt64.le_iff_toNat_le]; have h := UInt64.lt_iff_toNat_lt.mp goalSlot; omega
  exact ⟨(rooted_entry_trace t s q f ne nonempty hx hy).1, rooted_trace_exact t gfit fuelRoom rootSlot valid ne⟩

abbrev joinOuter (f : Nat) (i ib : UInt64) (no : Array CutOrder) (slots : UInt64) (l : Lc) (yes : Array CutOrder) :=
  «$block_join_cuts_22$fuel» (m := Option) f i ib no slots l yes
abbrev joinInner (f : Nat) (j jb i ib : UInt64) (first : CutOrder) (no : Array CutOrder) (slots : UInt64) (l : Lc) (yes : Array CutOrder) :=
  «$block_join_cuts_28$fuel» (m := Option) f j jb i ib first no slots l yes

theorem copy_seq_exact (xs : Array CutOrder) (fits : xs.size < 2^64) : copy_seq xs = xs := by
  simp [copy_seq, Nat.toUInt64, Nat.mod_eq_of_lt fits]
  split
  · rename_i h
    have hz := congrArg UInt64.toNat h
    simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt fits] at hz
    exact hz.symm
  · simp

theorem join_start (f : Nat) (l : Lc) (yes : Array CutOrder) (mark : UInt64) (ret : Bool)
    (hy : yes.size.toUInt64 ≠ mark) (hn : l.cut_order.size.toUInt64 ≠ mark)
    (fits : l.cut_order.size < 2^64) :
    «join_cuts$fuel» (m := Option) (f+8) l mark yes ret ret =
      joinOuter f 0 yes.size.toUInt64 l.cut_order l.env.size.toUInt64 {l with cut_order := l.cut_order.extract 0 mark.toNat} yes := by
  simp [«join_cuts$fuel», remaining_arm, hy, hn, copy_seq_exact _ fits, joinOuter]

theorem join_outer_done (f : Nat) (i ib : UInt64) (no : Array CutOrder) (slots : UInt64) (l : Lc) (yes : Array CutOrder)
    (h : ¬ i < ib) : joinOuter (f+2) i ib no slots l yes = some ((),l) := by
  simp [joinOuter, «$block_join_cuts_22$fuel», h]

theorem join_outer_pick (f : Nat) (i ib : UInt64) (no : Array CutOrder) (slots : UInt64) (l : Lc) (yes : Array CutOrder)
    (first : CutOrder) (h : i < ib) (row : yes[i.toNat]? = some first) :
    joinOuter (f+3) i ib no slots l yes = joinInner f 0 yes.size.toUInt64 i ib first no slots l yes := by
  simp [joinOuter, joinInner, «$block_join_cuts_22$fuel», «$block_join_cuts_23$fuel», «$block_join_cuts_26$fuel», h, row]

theorem join_inner_done (f : Nat) (j jb i ib : UInt64) (no : Array CutOrder) (slots : UInt64) (l : Lc) (yes : Array CutOrder)
    (first : CutOrder) (h : ¬ j < jb) :
    joinInner (f+4) j jb i ib first no slots l yes = joinOuter f (i+1) ib no slots l yes := by
  simp [joinInner, joinOuter, «$block_join_cuts_28$fuel», «$block_join_cuts_30$fuel», «$block_join_cuts_25$fuel», «$block_join_cuts_44$fuel», h]

theorem join_inner_pick (f : Nat) (z : Candidate) (l : Lc) (h : z.j < z.jb) (row : z.yes[z.j.toNat]? = some z.last) :
    joinInner (f+2) z.j z.jb z.i z.ib z.first z.no z.slots l z.yes = candidateBegin f z l := by
  simp [joinInner, candidateBegin, «$block_join_cuts_28$fuel», «$block_join_cuts_29$fuel», h, row]

theorem candidate_advance (f : Nat) (z : Candidate) (l : Lc) :
    candidateNext (f+2) z l = joinInner f (z.j+1) z.jb z.i z.ib z.first z.no z.slots l z.yes := by
  simp [candidateNext, joinInner, «$block_join_cuts_31$fuel», «$block_join_cuts_43$fuel»]

inductive CandidateEval (z : Candidate) (l : Lc) (f : Nat) : Lc → Prop
  | prior {s q} (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (true,s,q)) :
      CandidateEval z l f (scratch l s q)
  | leftMiss {sa sb qa qb}
      (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (false,sa,qa))
      (hl : «ordered_cuts$fuel» (m := Option) (f+5) z.yes z.slots z.first.lower z.last.upper sa qa = some (false,sb,qb)) :
      CandidateEval z l f (scratch l sb qb)
  | rightMiss {sa sb sc qa qb qc}
      (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (false,sa,qa))
      (hl : «ordered_cuts$fuel» (m := Option) (f+5) z.yes z.slots z.first.lower z.last.upper sa qa = some (true,sb,qb))
      (hr : «ordered_cuts$fuel» (m := Option) (f+3) z.no z.slots z.first.lower z.last.upper sb qb = some (false,sc,qc)) :
      CandidateEval z l f (scratch l sc qc)
  | both {sa sb sc qa qb qc}
      (h : «ordered_cuts$fuel» (m := Option) (f+6) l.cut_order z.slots z.first.lower z.last.upper l.visited l.pending = some (false,sa,qa))
      (hl : «ordered_cuts$fuel» (m := Option) (f+5) z.yes z.slots z.first.lower z.last.upper sa qa = some (true,sb,qb))
      (hr : «ordered_cuts$fuel» (m := Option) (f+3) z.no z.slots z.first.lower z.last.upper sb qb = some (true,sc,qc)) :
      CandidateEval z l f (appendOrder (scratch l sc qc) z)

theorem candidate_eval_exact {z l f next} (t : CandidateEval z l f next) :
    candidateBegin (f+7) z l = candidateNext f z next := by
  cases t with
  | prior h => exact candidate_prior _ _ _ _ _ h
  | leftMiss h hl => exact candidate_no_left _ _ _ _ _ _ _ h hl
  | rightMiss h hl hr => exact candidate_no_right _ _ _ _ _ _ _ _ _ h hl hr
  | both h hl hr => exact candidate_both _ _ _ _ _ _ _ _ _ h hl hr

def candidateAt (j jb i ib : UInt64) (first last : CutOrder) (no : Array CutOrder) (slots : UInt64) (yes : Array CutOrder) : Candidate :=
  ⟨j,jb,i,ib,first,last,no,slots,yes⟩

mutual
  inductive JoinTrace (no yes : Array CutOrder) (slots : UInt64) : UInt64 → UInt64 → Lc → Lc → Nat → Prop
    | done {i ib l} (h : ¬ i < ib) : JoinTrace no yes slots i ib l l 2
    | next {i ib first l out cost} (h : i < ib) (row : yes[i.toNat]? = some first)
        (t : JoinInnerTrace no yes slots 0 yes.size.toUInt64 i ib first l out cost) :
        JoinTrace no yes slots i ib l out (cost+3)
  inductive JoinInnerTrace (no yes : Array CutOrder) (slots : UInt64) :
      UInt64 → UInt64 → UInt64 → UInt64 → CutOrder → Lc → Lc → Nat → Prop
    | done {j jb i ib first l out cost} (h : ¬ j < jb)
        (t : JoinTrace no yes slots (i+1) ib l out cost) :
        JoinInnerTrace no yes slots j jb i ib first l out (cost+4)
    | step {j jb i ib first last l next out cost} (h : j < jb) (row : yes[j.toNat]? = some last)
        (answer : CandidateEval (candidateAt j jb i ib first last no slots yes) l (cost+2) next)
        (t : JoinInnerTrace no yes slots (j+1) jb i ib first next out cost) :
        JoinInnerTrace no yes slots j jb i ib first l out (cost+11)
end

theorem actual_join_trace {no yes slots i ib l out cost} (t : JoinTrace no yes slots i ib l out cost) :
    joinOuter cost i ib no slots l yes = some ((),out) := by
  apply JoinTrace.rec
    (motive_1 := fun i ib l out cost _ => joinOuter cost i ib no slots l yes = some ((),out))
    (motive_2 := fun j jb i ib first l out cost _ => joinInner cost j jb i ib first no slots l yes = some ((),out)) _ _ _ _ t
  · intro i ib l h
    exact join_outer_done 0 _ _ _ _ _ _ h
  · intro i ib first l out cost h row t ih
    rw [join_outer_pick _ _ _ _ _ _ _ _ h row]
    exact ih
  · intro j jb i ib first l out cost h t ih
    rw [join_inner_done _ _ _ _ _ _ _ _ _ _ h]
    exact ih
  · intro j jb i ib first last l next out cost h row answer t ih
    let z := candidateAt j jb i ib first last no slots yes
    have h1 := join_inner_pick ((cost+2)+7) z l h row
    have h2 := candidate_eval_exact answer
    have h3 := candidate_advance cost z next
    calc
      joinInner (cost+11) j jb i ib first no slots l yes = candidateBegin ((cost+2)+7) z l := h1
      _ = candidateNext (cost+2) z next := h2
      _ = joinInner cost (j+1) jb i ib first no slots next yes := h3
      _ = some ((),out) := ih

theorem actual_join_entry_trace (l : Lc) (mark : UInt64) (yes : Array CutOrder) (ret : Bool) (out : Lc) (cost : Nat)
    (hy : yes.size.toUInt64 ≠ mark) (hn : l.cut_order.size.toUInt64 ≠ mark)
    (fits : l.cut_order.size < 2^64)
    (trace : JoinTrace l.cut_order yes l.env.size.toUInt64 0 yes.size.toUInt64
      {l with cut_order := l.cut_order.extract 0 mark.toNat} out cost) :
    «join_cuts$fuel» (m := Option) (cost+8) l mark yes ret ret = some ((),out) := by
  exact (join_start _ _ _ _ _ hy hn fits).trans (actual_join_trace trace)

theorem observed_order_empty : «ordered_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_order_direct : «ordered_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_order_reverse_declared_chain : «ordered_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_order_reverse_query : «ordered_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_order_cycle_reaches : «ordered_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_order_cycle_absent : «ordered_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_order_out_of_range_root : «ordered_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_order_out_of_range_goal : «ordered_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_order_invalid_intermediate : «ordered_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_order_deduplicate : «ordered_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem observed_join_diamond_common : «join_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_join_yes_returns : «join_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_join_no_returns : «join_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_join_empty_no : «join_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_join_empty_yes : «join_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_join_retain_mark : «join_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_join_prefix_only : «join_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_join_one_common_fact : «join_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_reflexive_empty : («ordered_cuts$fuel» (m := Option) replayFuel #[] 0 0 0 #[] #[]).map Prod.fst = some true := by decide +kernel

end CutGraph

#print axioms CutGraph.reflexive_entry
#print axioms CutGraph.empty_entry
#print axioms CutGraph.lower_outside
#print axioms CutGraph.upper_outside
#print axioms CutGraph.entry_reset
#print axioms CutGraph.head_done
#print axioms CutGraph.head_start
#print axioms CutGraph.edge_done
#print axioms CutGraph.edge_reach
#print axioms CutGraph.edge_enqueue
#print axioms CutGraph.edge_seen
#print axioms CutGraph.edge_other
#print axioms CutGraph.actual_head_trace
#print axioms CutGraph.queue_reach_push
#print axioms CutGraph.head_trace_sound
#print axioms CutGraph.rooted_trace_sound
#print axioms CutGraph.rooted_entry_trace
#print axioms CutGraph.survivor_done
#print axioms CutGraph.survivor_next
#print axioms CutGraph.survivor_copy
#print axioms CutGraph.survivor_yes_entry
#print axioms CutGraph.survivor_no_entry
#print axioms CutGraph.join_empty_yes
#print axioms CutGraph.join_empty_no
#print axioms CutGraph.candidate_prior
#print axioms CutGraph.candidate_no_left
#print axioms CutGraph.candidate_no_right
#print axioms CutGraph.candidate_both
#print axioms CutGraph.copy_reconstruct
#print axioms CutGraph.survivor_yes_exact
#print axioms CutGraph.reachable_holds
#print axioms CutGraph.rooted_query_holds
#print axioms CutGraph.append_common_holds
#print axioms CutGraph.append_common_both_branches
#print axioms CutGraph.flag_push
#print axioms CutGraph.visited_in_queue
#print axioms CutGraph.scanned_next
#print axioms CutGraph.scanned_push
#print axioms CutGraph.closed_prefix_push
#print axioms CutGraph.closed_head_advance
#print axioms CutGraph.closed_complete
#print axioms CutGraph.no_closed_path
#print axioms CutGraph.word_next
#print axioms CutGraph.head_trace_negative
#print axioms CutGraph.initial_flags
#print axioms CutGraph.rooted_trace_negative
#print axioms CutGraph.rooted_trace_exact
#print axioms CutGraph.rooted_entry_exact
#print axioms CutGraph.copy_seq_exact
#print axioms CutGraph.join_start
#print axioms CutGraph.join_outer_done
#print axioms CutGraph.join_outer_pick
#print axioms CutGraph.join_inner_done
#print axioms CutGraph.join_inner_pick
#print axioms CutGraph.candidate_advance
#print axioms CutGraph.candidate_eval_exact
#print axioms CutGraph.actual_join_trace
#print axioms CutGraph.actual_join_entry_trace
#print axioms CutGraph.observed_order_empty
#print axioms CutGraph.observed_order_direct
#print axioms CutGraph.observed_order_reverse_declared_chain
#print axioms CutGraph.observed_order_reverse_query
#print axioms CutGraph.observed_order_cycle_reaches
#print axioms CutGraph.observed_order_cycle_absent
#print axioms CutGraph.observed_order_out_of_range_root
#print axioms CutGraph.observed_order_out_of_range_goal
#print axioms CutGraph.observed_order_invalid_intermediate
#print axioms CutGraph.observed_order_deduplicate
#print axioms CutGraph.observed_join_diamond_common
#print axioms CutGraph.observed_join_yes_returns
#print axioms CutGraph.observed_join_no_returns
#print axioms CutGraph.observed_join_empty_no
#print axioms CutGraph.observed_join_empty_yes
#print axioms CutGraph.observed_join_retain_mark
#print axioms CutGraph.observed_join_prefix_only
#print axioms CutGraph.observed_join_one_common_fact
#print axioms CutGraph.observed_reflexive_empty
