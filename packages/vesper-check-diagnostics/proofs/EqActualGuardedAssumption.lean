import EqActualGatePrefix
import EqActualAssumeCuts
import EqWords
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

theorem opposite_is_xor (w : UInt64) : opposite w=w ^^^ 1 := by rfl
#print axioms opposite_is_xor

theorem opposite_twice (w : UInt64) : opposite (opposite w)=w := by
  simp [opposite_is_xor,UInt64.xor_assoc]
#print axioms opposite_twice

-- Actual source implication from two real original conjunction
-- traces. The first may be a rewrite, the second may be a rewrite
-- or checked gate append. Their source fuel and actual states are
-- retained. This is not a synthetic Boolean solver callback.
structure ActualGuardedAssumption (ctx : Context) (reach fact : UInt64)
    (n : Nat) (conj joined : UInt64) (g1 g2 : Builder) : Prop where
  guard : ActualConjunction ctx.g (opposite (opposite reach)) (opposite fact) conj g1 (n+2)
  join : ActualConjunction g1 ctx.assumed (opposite conj) joined g2 (n+3)

theorem actual_guarded_assume_replay {ctx reach fact n conj joined g1 g2}
    (trace : ActualGuardedAssumption ctx reach fact n conj joined g1 g2) :
    «assume_under$fuel» (m:=Option) (n+6) ctx reach fact=
      some (true,{ctx with g:=g2,assumed:=joined}) := by
  have imp:=actual_implies_some n (actual_conjunction_replay trace.guard)
  have join:=actual_both_source (ctx:=({ctx with g:=g1})) (n+3) (actual_conjunction_replay trace.join)
  have lit:=actual_assume_literal_some (ctx:=({ctx with g:=g1})) (n+4) join
  exact actual_assume_under_some (n+5) imp lit
#print axioms actual_guarded_assume_replay

-- Every actual gate used by the guarded assumption is interpreted
-- in one final graph. Preserve both earlier graph prefixes explicitly;
-- a legal reached final valuation entails previous assumptions and
-- actual held fact, including the source rewrite path.
theorem actual_guarded_assume_final_meaning
    {ctx reach fact n conj joined g1 g2 final} {valuation : WireTruth}
    (trace : ActualGuardedAssumption ctx reach fact n conj joined g1 g2)
    (keep0 : GatePrefix ctx.g final) (keep1 : GatePrefix g1 final)
    (keep2 : GatePrefix g2 final)
    (legalFact : fact≥2) (legalConj : conj≥2)
    (legalOppFact : opposite fact≥2) (legalOppConj : opposite conj≥2)
    (false0 : ∀ z, false_wire ctx.g.inputs ctx.g.left ctx.g.right=some z→ActualFalseRow ctx.g z)
    (false1 : ∀ z, false_wire g1.inputs g1.left g1.right=some z→ActualFalseRow g1 z)
    (valid : GateValuation final valuation) :
    valuation joined=(valuation ctx.assumed && (!valuation reach || valuation fact)) := by
  have c:=actual_conjunction_final_meaning trace.guard keep0 keep1 valid legalOppFact false0
  have j:=actual_conjunction_final_meaning trace.join keep1 keep2 valid legalOppConj false1
  rw [opposite_twice,opposite_is_xor,valid.polarity fact legalFact] at c
  rw [opposite_is_xor,valid.polarity conj legalConj,c] at j
  cases h:valuation ctx.assumed <;> cases h':valuation reach <;> cases h'':valuation fact <;> simpa [h,h',h''] using j
#print axioms actual_guarded_assume_final_meaning

theorem actual_reached_assumption_derived
    {ctx reach fact n conj joined g1 g2 final} {valuation : WireTruth}
    (trace : ActualGuardedAssumption ctx reach fact n conj joined g1 g2)
    (keep0 : GatePrefix ctx.g final) (keep1 : GatePrefix g1 final)
    (keep2 : GatePrefix g2 final)
    (legalFact : fact≥2) (legalConj : conj≥2)
    (legalOppFact : opposite fact≥2) (legalOppConj : opposite conj≥2)
    (false0 : ∀ z, false_wire ctx.g.inputs ctx.g.left ctx.g.right=some z→ActualFalseRow ctx.g z)
    (false1 : ∀ z, false_wire g1.inputs g1.left g1.right=some z→ActualFalseRow g1 z)
    (valid : GateValuation final valuation)
    (sat : valuation joined=true) (reached : valuation reach=true) :
    valuation ctx.assumed=true ∧ valuation fact=true := by
  rw [actual_guarded_assume_final_meaning trace keep0 keep1 keep2 legalFact legalConj legalOppFact legalOppConj false0 false1 valid,reached] at sat
  simpa using sat
#print axioms actual_reached_assumption_derived

end Vesper.EqActual
