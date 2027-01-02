import EqActualConjunction
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Final graph extends real earlier gate rows without changing the
-- input variable count. This is an explicit source prefix relation;
-- arbitrary graph transformations do not qualify.
structure GatePrefix (g q : Builder) : Prop where
  inputs : g.inputs=q.inputs
  left : ∀ (i : Nat) (wire : UInt64), g.left[i]?=some wire→q.left[i]?=some wire
  right : ∀ (i : Nat) (wire : UInt64), g.right[i]?=some wire→q.right[i]?=some wire

theorem and_read_retained {g q : Builder} {a b out : UInt64}
    (kept : GatePrefix g q) (read : AndRead g a b out) : AndRead q a b out := by
  cases read with
  | same h v=>exact .same h v
  | row i lr result=>
    refine .row i ?_ ?_
    · rcases lr with h|h
      · exact Or.inl ⟨kept.left _ _ h.1,kept.right _ _ h.2⟩
      · exact Or.inr ⟨kept.left _ _ h.1,kept.right _ _ h.2⟩
    · simpa [kept.inputs] using result
#print axioms and_read_retained

-- Source false_wire is tied to the actual first contradiction gate.
-- This proves false in any valid graph valuation satisfying the
-- actual row/polarity constraints, never by an independent Boolean
-- assertion about an arbitrary offset.
structure ActualFalseRow (g : Builder) (z : UInt64) where
  input : UInt64
  inputLegal : input≥2
  left : g.left[0]?=some input
  right : g.right[0]?=some (input ^^^ 1)
  index : z=(g.inputs+1)*2
  legal : z≥2
  read : false_wire g.inputs g.left g.right=some z

theorem actual_false_row_meaning {g : Builder} {valuation : WireTruth} {z : UInt64}
    (valid : GateValuation g valuation) (f : ActualFalseRow g z) : valuation z=false :=
  contradiction_gate_false valid f.inputLegal f.left f.right f.index
#print axioms actual_false_row_meaning

theorem retained_false_row_meaning {g q : Builder} {valuation : WireTruth} {z : UInt64}
    (kept : GatePrefix g q) (valid : GateValuation q valuation) (f : ActualFalseRow g z) :
    valuation z=false := by
  exact contradiction_gate_false valid f.inputLegal (kept.left _ _ f.left)
    (kept.right _ _ f.right) (by simpa [kept.inputs] using f.index)
#print axioms retained_false_row_meaning

-- Both branches of actual source conjunction are interpreted in the
-- same final graph, preserving every earlier gate row. The explicit
-- first false row and legal literal polarity are required only by
-- the actual rewrite branch.
theorem actual_conjunction_final_meaning {g h q : Builder} {x y out : UInt64} {fuel : Nat}
    {valuation : WireTruth}
    (trace : ActualConjunction g x y out h fuel)
    (keptG : GatePrefix g q) (keptH : GatePrefix h q)
    (valid : GateValuation q valuation) (yLegal : y≥2)
    (falseRow : ∀ z, false_wire g.inputs g.left g.right=some z→ActualFalseRow g z) :
    valuation out=(valuation x && valuation y) := by
  cases trace with
  | rewrite _ zero read =>
    have f:=falseRow _ zero
    exact and_rewrite_semantics valid f.legal yLegal (retained_false_row_meaning keptG valid f) read
  | fallback _ _ _ read =>
    exact and_read_meaning valid (and_read_retained keptH read)
#print axioms actual_conjunction_final_meaning

end Vesper.EqActual
