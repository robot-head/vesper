import EqCommonArenaWord
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem actual_either_some {ctx : Context} {g : Builder} {a b c : UInt64}
    (n : Nat)
    (read : «conjunction$fuel» (m:=Option) (n+2) ctx.g (opposite a) (opposite b)=some (some c,g)) :
    «either$fuel» (m:=Option) (n+4) ctx a b=some (some (opposite c),{ctx with g:=g}) := by
  simp [«either$fuel»,read]
#print axioms actual_either_some

theorem actual_implies_some {ctx : Context} {g : Builder} {reach fact c : UInt64}
    (n : Nat)
    (read : «conjunction$fuel» (m:=Option) (n+2) ctx.g (opposite (opposite reach)) (opposite fact)=some (some c,g)) :
    «lit_implies$fuel» (m:=Option) (n+5) ctx reach fact=some (some (opposite c),{ctx with g:=g}) := by
  simp [«lit_implies$fuel»,actual_either_some n read]
#print axioms actual_implies_some

theorem actual_assume_literal_some {ctx : Context} {g : Builder} {wire joined : UInt64}
    (n : Nat)
    (read : «both$fuel» (m:=Option) n ctx ctx.assumed wire=some (some joined,{ctx with g:=g})) :
    «assume_literal$fuel» (m:=Option) (n+1) ctx wire=some (true,{ctx with g:=g,assumed:=joined}) := by
  simp [«assume_literal$fuel»,read]
#print axioms actual_assume_literal_some

theorem actual_assume_under_some {ctx : Context} {g1 g2 : Builder} {reach fact guarded joined : UInt64}
    (n : Nat)
    (implies : «lit_implies$fuel» (m:=Option) n ctx reach fact=some (some guarded,{ctx with g:=g1}))
    (literal : «assume_literal$fuel» (m:=Option) n {ctx with g:=g1} guarded=
      some (true,{ctx with g:=g2,assumed:=joined})) :
    «assume_under$fuel» (m:=Option) (n+1) ctx reach fact=
      some (true,{ctx with g:=g2,assumed:=joined}) := by
  simp [«assume_under$fuel»,implies,literal]
#print axioms actual_assume_under_some

-- The actual source carries exactly the supplied immutable old
-- entry into encode_pred, then holds the actual encoded term and
-- applies the actual implication/assumption. No invented SAT verdict.
theorem actual_assume_pred_some {a : Ast} {p q : Prover} {pred : Pred}
    {value : Val} {old : Array Local} {reach held joined : UInt64}
    {goal : Term} {g1 g2 : Builder} (n : Nat) (ok : pred.state=1)
    (encode : «encode_pred$fuel» (m:=Option) (n+6) a p pred value old=some (some goal,q))
    (hold : «holds$fuel» (m:=Option) (n+4) q.ctx goal=some (some held,{q.ctx with g:=g1}))
    (assume : «assume_under$fuel» (m:=Option) (n+2) {q.ctx with g:=g1} reach held=
      some (true,{q.ctx with g:=g2,assumed:=joined})) :
    «assume_pred$fuel» (m:=Option) (n+10) a p reach pred value old=
      some (true,{q with ctx := ({ q.ctx with g:=g2,assumed:=joined })}) := by
  simp [«assume_pred$fuel»,ok,encode,hold,assume]
#print axioms actual_assume_pred_some

theorem actual_assume_bad_pred {a : Ast} {p : Prover} {pred : Pred}
    {value : Val} {old : Array Local} (reach : UInt64) (n : Nat) (bad : pred.state≠1) :
    «assume_pred$fuel» (m:=Option) (n+3) a p reach pred value old=
      some (false,{p with declined:=true}) := by
  simp [«assume_pred$fuel»,bad]
#print axioms actual_assume_bad_pred

end Vesper.EqActual
