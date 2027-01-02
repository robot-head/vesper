import EqGateMeaning
namespace Vesper.EqActual
open Vesper

-- The actual source lit_implies is either(opposite reach, fact);
-- either calls conjunction of opposite operands, then negates it.
-- The exact emitted source will supply AndRead for both real gates
-- and actual returned guarded/joined IDs. This semantic elimination
-- only uses one valuation of the final graph, not an SMT verdict.
structure AssumptionGateRead (g : Builder) (before reach fact after : UInt64) where
  reachLegal : reach≥2
  factLegal : fact≥2
  conjunction : UInt64
  conjunctionLegal : conjunction≥2
  guardRead : AndRead g reach (fact ^^^ 1) conjunction
  prefixRead : AndRead g before (conjunction ^^^ 1) after

theorem actual_guarded_assumption_meaning {g : Builder} {valuation : UInt64→Bool}
    {before reach fact after : UInt64} (valid : GateValuation g valuation)
    (read : AssumptionGateRead g before reach fact after) :
    valuation after=(valuation before && (!valuation reach || valuation fact)) := by
  rw [and_read_meaning valid read.prefixRead,valid.polarity read.conjunction read.conjunctionLegal,
    and_read_meaning valid read.guardRead,valid.polarity fact read.factLegal]
  cases valuation before <;> cases valuation reach <;> cases valuation fact <;> rfl
#print axioms actual_guarded_assumption_meaning

theorem reached_assumption_retains_prefix {g : Builder} {valuation : UInt64→Bool}
    {before reach fact after : UInt64} (valid : GateValuation g valuation)
    (read : AssumptionGateRead g before reach fact after)
    (sat : valuation after=true) (reached : valuation reach=true) :
    valuation before=true ∧ valuation fact=true := by
  rw [actual_guarded_assumption_meaning valid read,reached] at sat
  simpa using sat
#print axioms reached_assumption_retains_prefix

theorem reached_two_actual_assumptions {g : Builder} {valuation : UInt64→Bool}
    {before mid after reach0 reach1 fact0 fact1 : UInt64}
    (valid : GateValuation g valuation)
    (first : AssumptionGateRead g before reach0 fact0 mid)
    (second : AssumptionGateRead g mid reach1 fact1 after)
    (sat : valuation after=true) (r0 : valuation reach0=true) (r1 : valuation reach1=true) :
    valuation before=true ∧ valuation fact0=true ∧ valuation fact1=true := by
  obtain ⟨midSat,snd⟩:=reached_assumption_retains_prefix valid second sat r1
  obtain ⟨oldSat,fst⟩:=reached_assumption_retains_prefix valid first midSat r0
  exact ⟨oldSat,fst,snd⟩
#print axioms reached_two_actual_assumptions

end Vesper.EqActual
