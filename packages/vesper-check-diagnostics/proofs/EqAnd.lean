import EqGateMeaning
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def gateLoop (g : Builder) (i bound a b : UInt64) (fuel : Nat) :=
  «$block_and_gate_12$fuel» (m:=Option) fuel i bound a b g.inputs g.left g.right

theorem actual_at_read {values : Array UInt64} {i wire : UInt64}
    (row : values[i.toNat]?=some wire) : «at» values i=wire := by
  simp [«at»,«$block_at_0»,row,«Option::unwrap_or»]
#print axioms actual_at_read

theorem actual_and_lr {g : Builder} {i bound a b : UInt64} (n : Nat)
    (inside : i<bound) (l : g.left[i.toNat]?=some a) (r : g.right[i.toNat]?=some b) :
    gateLoop g i bound a b (n+7)=some ((g.inputs+i+1)*2) := by
  simp only [gateLoop,«$block_and_gate_12$fuel»,inside,decide_true,ite_true,
    «$block_and_gate_13$fuel»,actual_at_read l,actual_at_read r,beq_self_eq_true,
    «$block_and_gate_15$fuel»,«$block_and_gate_17$fuel»,«$block_and_gate_18$fuel»,
    «$block_and_gate_20$fuel»,«$block_and_gate_24$fuel»]
  rfl
#print axioms actual_and_lr

theorem actual_and_rl {g : Builder} {i bound a b : UInt64} (n : Nat)
    (inside : i<bound) (different : a≠b)
    (l : g.left[i.toNat]?=some b) (r : g.right[i.toNat]?=some a) :
    gateLoop g i bound a b (n+9)=some ((g.inputs+i+1)*2) := by
  simp only [gateLoop,«$block_and_gate_12$fuel»,inside,decide_true,ite_true,
    «$block_and_gate_13$fuel»,actual_at_read l,actual_at_read r,beq_iff_eq,
    Ne.symm different,ite_false,«$block_and_gate_16$fuel»,«$block_and_gate_17$fuel»,
    Bool.false_eq_true,«$block_and_gate_19$fuel»,«$block_and_gate_21$fuel»,
    «$block_and_gate_23$fuel»,«$block_and_gate_20$fuel»,«$block_and_gate_24$fuel»]
  rfl
#print axioms actual_and_rl

theorem actual_and_miss {g : Builder} {i bound a b left right : UInt64} (n : Nat)
    (inside : i<bound) (l : g.left[i.toNat]?=some left) (r : g.right[i.toNat]?=some right)
    (lr : ¬(left=a ∧ right=b)) (rl : ¬(left=b ∧ right=a)) :
    gateLoop g i bound a b (n+11)=gateLoop g (i+1) bound a b n := by
  unfold gateLoop
  simp only [«$block_and_gate_12$fuel»,inside,decide_true,ite_true,
    «$block_and_gate_13$fuel»,actual_at_read l,actual_at_read r,beq_iff_eq]
  by_cases la:left=a
  · have rb:right≠b:=fun h=>lr ⟨la,h⟩
    simp only [la,ite_true,«$block_and_gate_15$fuel»,beq_iff_eq,rb,ite_false,
      «$block_and_gate_17$fuel»,Bool.false_eq_true,«$block_and_gate_19$fuel»]
    by_cases lb:left=b
    · have ra:right≠a:=fun h=>rl ⟨lb,h⟩
      have ab:a=b:=la.symm.trans lb
      simp [lb,ra,ab,«$block_and_gate_21$fuel»,«$block_and_gate_23$fuel»,«$block_and_gate_20$fuel»,
        «$block_and_gate_25$fuel»,«$block_and_gate_26$fuel»,«$block_and_gate_28$fuel»]
      exact fun h=>False.elim (rb h)
    · have ab:a≠b:=fun h=>lb (la.trans h)
      simp [lb,ab,«$block_and_gate_22$fuel»,«$block_and_gate_23$fuel»,«$block_and_gate_20$fuel»,
        «$block_and_gate_25$fuel»,«$block_and_gate_26$fuel»,«$block_and_gate_28$fuel»]
  · simp only [la,ite_false,«$block_and_gate_16$fuel»,«$block_and_gate_17$fuel»,Bool.false_eq_true,
      «$block_and_gate_19$fuel»,beq_iff_eq]
    by_cases lb:left=b
    · have ra:right≠a:=fun h=>rl ⟨lb,h⟩
      simp [lb,ra,«$block_and_gate_21$fuel»,«$block_and_gate_23$fuel»,«$block_and_gate_20$fuel»,
        «$block_and_gate_25$fuel»,«$block_and_gate_26$fuel»,«$block_and_gate_28$fuel»]
    · simp [lb,«$block_and_gate_22$fuel»,«$block_and_gate_23$fuel»,«$block_and_gate_20$fuel»,
        «$block_and_gate_25$fuel»,«$block_and_gate_26$fuel»,«$block_and_gate_28$fuel»]
#print axioms actual_and_miss

theorem actual_and_end {g : Builder} {i bound a b : UInt64} (n : Nat)
    (outside : ¬i<bound) : gateLoop g i bound a b (n+2)=some 0 := by
  simp [gateLoop,«$block_and_gate_12$fuel»,outside]
#print axioms actual_and_end

-- Exact finite checked gate search, from actual rows, including
-- ordered and reversed first-match and all earlier nonmatching rows.
inductive AndScan (g : Builder) (bound a b : UInt64) : UInt64→UInt64→Nat→Prop
| lr {i : UInt64} (inside : i<bound) (l : g.left[i.toNat]?=some a)
    (r : g.right[i.toNat]?=some b) : AndScan g bound a b i i 0
| rl {i : UInt64} (inside : i<bound) (different : a≠b)
    (l : g.left[i.toNat]?=some b) (r : g.right[i.toNat]?=some a) :
      AndScan g bound a b i i 0
| skip {i target left right : UInt64} {k : Nat} (inside : i<bound)
    (l : g.left[i.toNat]?=some left) (r : g.right[i.toNat]?=some right)
    (lr : ¬(left=a ∧ right=b)) (rl : ¬(left=b ∧ right=a))
    (rest : AndScan g bound a b (i+1) target k) :
      AndScan g bound a b i target (k+1)

theorem actual_and_scan {g bound a b i target k}
    (trace : AndScan g bound a b i target k) (n : Nat) :
    gateLoop g i bound a b (n+11*k+9)=some ((g.inputs+target+1)*2) ∧
      AndRead g a b ((g.inputs+target+1)*2) := by
  induction trace with
  | lr inside l r =>
    exact ⟨by simpa using actual_and_lr (n+2) inside l r,.row _ (Or.inl ⟨l,r⟩) rfl⟩
  | rl inside different l r =>
    exact ⟨by simpa using actual_and_rl n inside different l r,.row _ (Or.inr ⟨l,r⟩) rfl⟩
  | @skip i target left right k inside l r lr rl rest ih =>
    have fuelEq:n+11*(k+1)+9=(n+11*k+9)+11:=by omega
    rw [fuelEq,actual_and_miss _ inside l r lr rl]
    exact ih
#print axioms actual_and_scan

theorem actual_and_same {g : Builder} {a : UInt64} (n : Nat) (valid : ¬a<2) :
    «and_gate$fuel» (m:=Option) (n+7) g.inputs g.left g.right a a=some a := by
  simp [«and_gate$fuel»,valid,«$block_and_gate_6$fuel»]
#print axioms actual_and_same

theorem actual_and_search {g : Builder} {a b target : UInt64} {k : Nat}
    (validA : ¬a<2) (validB : ¬b<2) (distinct : a≠b)
    (trace : AndScan g g.left.size.toUInt64 a b (first_consumer g.inputs a b) target k) (n : Nat) :
    «and_gate$fuel» (m:=Option) (n+11*k+17) g.inputs g.left g.right a b=
      some ((g.inputs+target+1)*2) ∧ AndRead g a b ((g.inputs+target+1)*2) := by
  have t:=actual_and_scan trace n
  constructor
  · simp only [«and_gate$fuel»,«$block_and_gate_0$fuel»,validA,decide_false,Bool.false_eq_true,
      ite_false,«$block_and_gate_2$fuel»,validB,«$block_and_gate_3$fuel»,
      «$block_and_gate_5$fuel»,«$block_and_gate_6$fuel»,beq_iff_eq,distinct,
      «$block_and_gate_9$fuel»,«$block_and_gate_10$fuel»]
    exact t.1
  · exact t.2
#print axioms actual_and_search

theorem actual_and_search_meaning {g : Builder} {valuation : UInt64→Bool} {a b target : UInt64} {k : Nat}
    (valid : GateValuation g valuation) (validA : ¬a<2) (validB : ¬b<2) (distinct : a≠b)
    (trace : AndScan g g.left.size.toUInt64 a b (first_consumer g.inputs a b) target k) (n : Nat) :
    «and_gate$fuel» (m:=Option) (n+11*k+17) g.inputs g.left g.right a b=
      some ((g.inputs+target+1)*2) ∧ valuation ((g.inputs+target+1)*2)=(valuation a && valuation b) := by
  have t:=actual_and_search validA validB distinct trace n
  exact ⟨t.1,and_read_meaning valid t.2⟩
#print axioms actual_and_search_meaning
end Vesper.EqActual
