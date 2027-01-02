import EqActualFourAllocation
import EqActualScalarEq
import EqActualGatePrefix
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- Construct actual successful source assume_pred event from genuine
-- read-only two-name Eq encoder, then exact actual holds and assume
-- operations. The protected arena fields are DERIVED from the
-- original emitted source proof, not supplied as arbitrary effect.
noncomputable def actual_scalar_eq_assumption_event
    {a : Ast} {p : Prover} {pred : Pred} {value : Val} {old : Array Local}
    {n : Nat} {left right : Term} {g : Builder} {defined wire : UInt64}
    (r : ScalarEqOperands a p pred value old n left right g defined wire)
    (ok : pred.state=1)
    (reach held joined : UInt64) (g1 g2 : Builder)
    (hold : «holds$fuel» (m:=Option) (n+60) {p.ctx with g:=g}
      (from_literal {p.ctx with g:=g} wire defined)=some (some held,{p.ctx with g:=g1}))
    (assume : «assume_under$fuel» (m:=Option) (n+58) {p.ctx with g:=g1} reach held=
      some (true,{p.ctx with g:=g2,assumed:=joined})) :
    ActualAssumptionEvent a p reach pred value old
      {p with ctx:=({p.ctx with g:=g2,assumed:=joined})} := by
  refine ⟨n+56,{p with ctx:=({p.ctx with g:=g})},g1,g2,
    from_literal {p.ctx with g:=g} wire defined,held,joined,ok,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · exact actual_scalar_eq_readonly_pred r
  · exact hold
  · exact assume

theorem actual_scalar_eq_assumption_replay
    {a : Ast} {p : Prover} {pred : Pred} {value : Val} {old : Array Local}
    {n : Nat} {left right : Term} {g : Builder} {defined wire : UInt64}
    (r : ScalarEqOperands a p pred value old n left right g defined wire)
    (ok : pred.state=1)
    (reach held joined : UInt64) (g1 g2 : Builder)
    (hold : «holds$fuel» (m:=Option) (n+60) {p.ctx with g:=g}
      (from_literal {p.ctx with g:=g} wire defined)=some (some held,{p.ctx with g:=g1}))
    (assume : «assume_under$fuel» (m:=Option) (n+58) {p.ctx with g:=g1} reach held=
      some (true,{p.ctx with g:=g2,assumed:=joined})) :
    «assume_pred$fuel» (m:=Option) (n+66) a p reach pred value old=
      some (true,{p with ctx:=({p.ctx with g:=g2,assumed:=joined})}) := by
  exact actual_assumption_event_result (actual_scalar_eq_assumption_event r ok reach held joined g1 g2 hold assume)
#print axioms actual_scalar_eq_assumption_event
#print axioms actual_scalar_eq_assumption_replay

end Vesper.EqActual
