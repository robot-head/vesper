import EqActualGuardedAssumption
import EqScalarAssumptionEvent
import EqCommonIndexedSwapGoals
namespace Vesper.EqActual
open Vesper
open Vesper.FreshArenaActual
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- Actual guarded conjunction branch witnesses retained for one
-- source assume event; the real earlier builder rows are embedded
-- in the same final graph. No inferred gate identity across graphs.
structure EventGuardProof
    {a p reach pred value old out}
    (event : ActualAssumptionEvent a p reach pred value old out)
    (final : Builder) where
  n : Nat
  conj : UInt64
  intermediate : Builder
  trace : ActualGuardedAssumption
    {event.encodedState.ctx with g:=event.firstGraph} reach event.held n conj event.joined
    intermediate event.finalGraph
  keep0 : GatePrefix event.firstGraph final
  keep1 : GatePrefix intermediate final
  keep2 : GatePrefix event.finalGraph final
  legalFact : event.held≥2
  legalConj : conj≥2
  legalOppFact : opposite event.held≥2
  legalOppConj : opposite conj≥2
  false0 : ∀ z, false_wire event.firstGraph.inputs event.firstGraph.left event.firstGraph.right=some z→
    ActualFalseRow event.firstGraph z
  false1 : ∀ z, false_wire intermediate.inputs intermediate.left intermediate.right=some z→
    ActualFalseRow intermediate z

theorem actual_event_guard_meaning
    {a p reach pred value old out final valuation}
    {event : ActualAssumptionEvent a p reach pred value old out}
    (witness : EventGuardProof event final) (valid : GateValuation final valuation) :
    valuation out.ctx.assumed=(valuation p.ctx.assumed && (!valuation reach || valuation event.held)) := by
  have sem:=actual_guarded_assume_final_meaning witness.trace witness.keep0 witness.keep1 witness.keep2
    witness.legalFact witness.legalConj witness.legalOppFact witness.legalOppConj witness.false0 witness.false1 valid
  have outId:out.ctx.assumed=event.joined:=(actual_assumption_event_arena event).2.2.1
  rw [outId]
  change valuation event.joined=(valuation p.ctx.assumed && (!valuation reach || valuation event.held))
  change valuation event.joined=(valuation event.encodedState.ctx.assumed && (!valuation reach || valuation event.held)) at sem
  rw [event.prefixAssumed] at sem
  exact sem
#print axioms actual_event_guard_meaning

theorem actual_fresh_assumed_unchanged
    {p q : Prover} {s : Shape} {v : Val} {n : Nat}
    (guard : ScalarAllocGuard p s)
    (run : «fresh_val$fuel» (m:=Option) (n+3*s.width.toNat+24) p s=some (v,q)) :
    q.ctx.assumed=p.ctx.assumed := by
  obtain ⟨_,_,_,_,state⟩:=scalar_fresh_arena_state guard run
  rw [state]
#print axioms actual_fresh_assumed_unchanged

theorem actual_ordered_reached_goals
    {a p0 p1 p2 p3 p4 p5 p6 s0 s1 x0 x1 y0 y1 reach pred0 pred1 old}
    (e : ActualFourAllocations a p0 p1 p2 p3 p4 p5 p6 s0 s1 x0 x1 y0 y1 reach pred0 pred1 old)
    {valuation : WireTruth}
    (first : EventGuardProof e.assume0 p6.ctx.g) (second : EventGuardProof e.assume1 p6.ctx.g)
    (valid : GateValuation p6.ctx.g valuation)
    (sat : valuation p6.ctx.assumed=true) (reached : valuation reach=true) :
    valuation e.assume0.held=true ∧ valuation e.assume1.held=true := by
  have left:=actual_event_guard_meaning first valid
  have right:=actual_event_guard_meaning second valid
  rw [actual_fresh_assumed_unchanged e.guard3 e.fresh1,reached,sat] at right
  have r : valuation p4.ctx.assumed=true ∧ valuation e.assume1.held=true:=by simpa using right
  rw [r.1,reached] at left
  have l : valuation p3.ctx.assumed=true ∧ valuation e.assume0.held=true:=by simpa using left
  exact ⟨l.2,r.2⟩
#print axioms actual_ordered_reached_goals

end Vesper.EqActual
