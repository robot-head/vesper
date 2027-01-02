import EqAnd
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem c_negate_xor (wire : UInt64) : c_negate wire=wire ^^^ 1 := by rfl
#print axioms c_negate_xor

-- This evidence contains the actual checked AND computation and its
-- exact matched-row (or same-wire) origin. The previous module
-- constructs both from real first-consumer row scans.
structure CheckedAnd (g : Builder) (a b out : UInt64) (fuel : Nat) : Prop where
  result : «and_gate$fuel» (m:=Option) fuel g.inputs g.left g.right a b=some out
  origin : AndRead g a b out

theorem checked_and_from_search {g a b target k}
    (validA : ¬a<2) (validB : ¬b<2) (distinct : a≠b)
    (trace : AndScan g g.left.size.toUInt64 a b (first_consumer g.inputs a b) target k) (n : Nat) :
    CheckedAnd g a b ((g.inputs+target+1)*2) (n+11*k+17) := by
  have t:=actual_and_search validA validB distinct trace n
  exact ⟨t.1,t.2⟩
#print axioms checked_and_from_search

theorem checked_and_from_same {g a} (valid : ¬a<2) (n : Nat) :
    CheckedAnd g a a a (n+7) :=
  ⟨actual_and_same n valid,AndRead.same rfl rfl⟩
#print axioms checked_and_from_same

theorem actual_checked_or {g : Builder} {valuation : UInt64→Bool} {a b z : UInt64}
    (valid : GateValuation g valuation) (n : Nat)
    (aValid : a≥2) (bValid : b≥2) (zValid : z≥2)
    (read : CheckedAnd g (a ^^^ 1) (b ^^^ 1) z n) :
    «or_gate$fuel» (m:=Option) (n+1) g.inputs g.left g.right a b=some (z ^^^ 1) ∧
      valuation (z ^^^ 1)=(valuation a || valuation b) := by
  constructor
  · have known:z≠0:=by
      intro eq
      subst z
      exact (by decide : ¬(0:UInt64)≥2) zValid
    simp [«or_gate$fuel»,c_negate_xor,read.result,known]
  · exact or_gate_meaning valid aValid bValid zValid read.origin rfl
#print axioms actual_checked_or

theorem actual_checked_xor {g : Builder} {valuation : UInt64→Bool} {a b x y z : UInt64}
    (valid : GateValuation g valuation) (n : Nat)
    (aValid : a≥2) (bValid : b≥2) (xValid : x≥2) (yValid : y≥2) (zValid : z≥2)
    (xRead : CheckedAnd g a (b ^^^ 1) x (n+6))
    (yRead : CheckedAnd g (a ^^^ 1) b y (n+6))
    (zRead : CheckedAnd g (x ^^^ 1) (y ^^^ 1) z (n+2)) :
    «xor_gate$fuel» (m:=Option) (n+8) g.inputs g.left g.right a b=some (z ^^^ 1) ∧
      valuation (z ^^^ 1)=(valuation a != valuation b) := by
  constructor
  · have xn:x≠0:=by intro eq; subst x; exact (by decide : ¬(0:UInt64)≥2) xValid
    have yn:y≠0:=by intro eq; subst y; exact (by decide : ¬(0:UInt64)≥2) yValid
    have zn:z≠0:=by intro eq; subst z; exact (by decide : ¬(0:UInt64)≥2) zValid
    simp [«xor_gate$fuel»,c_negate_xor,xRead.result,yRead.result,xn,yn,
      zRead.result,zn]
  · exact xor_gate_meaning valid aValid bValid xValid yValid zValid xRead.origin yRead.origin zRead.origin rfl
#print axioms actual_checked_xor

end Vesper.EqActual
