import EqFinalLowGoal
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- Exact successful source name/Eq encoding is linked to actual
-- held wire in the same original assumption event. For the narrow
-- initialized unsigned <=64-bit two-inout exchange, each pair of
-- gathered final words is backed by the corresponding real checked
-- low-word certificate and held conjunction. The assumed final graph
-- must be valid and actually satisfy the accumulated assumption.
theorem actual_ordered_low_source_swap
    {a p0 p1 p2 p3 p4 p5 p6 s0 s1 x0 x1 y0 y1 reach pred0 pred1 old}
    (e : ActualFourAllocations a p0 p1 p2 p3 p4 p5 p6 s0 s1 x0 x1 y0 y1 reach pred0 pred1 old)
    {valuation : WireTruth}
    (first : EventGuardProof e.assume0 p6.ctx.g)
    (second : EventGuardProof e.assume1 p6.ctx.g)
    (goal0 : FinalLowEqGoal p6 valuation y0 x1)
    (goal1 : FinalLowEqGoal p6 valuation y1 x0)
    (held0 : goal0.held=e.assume0.held) (held1 : goal1.held=e.assume1.held)
    (valid : GateValuation p6.ctx.g valuation)
    (sat : valuation p6.ctx.assumed=true) (reached : valuation reach=true) :
    sourceWord valuation p6 y0=sourceWord valuation p6 x1 ∧
    sourceWord valuation p6 y1=sourceWord valuation p6 x0 := by
  obtain ⟨g0,g1⟩:=actual_ordered_reached_goals e first second valid sat reached
  exact ⟨actual_low_goal_source_values goal0 valid (by rw [held0]; exact g0),
    actual_low_goal_source_values goal1 valid (by rw [held1]; exact g1)⟩
#print axioms actual_ordered_low_source_swap

end Vesper.EqActual
