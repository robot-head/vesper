import EqActualBinaryPrefix
import EqWords
import EqActualAssumeCuts
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 700000

-- Narrow ordinary scalar two-name Eq source route. The two original
-- source name reads and exact actual Eq graph construction are explicit
-- source execution facts, not a blanket read-only callback premise.
structure ScalarEqOperands (a : Ast) (p : Prover) (pred : Pred) (value : Val)
    (old : Array Local) (n : Nat) (left right : Term) (g : Builder) (defined wire : UInt64) where
  e : ExprNode
  width : Shape
  nodes1 : UInt64
  nodes2 : UInt64
  root : expr_at a pred.expr=e
  rootKind : e.kind=11
  suffix : fold_integer_suffix_kind a pred.expr=Option.none
  compatibleShape : compatible value pred.shape=true
  opRead : «op_of$fuel» (m:=Option) (n+39) a e.a=some (some Op.TermEq)
  shapeRead : «place_shape$fuel» (m:=Option) (n+37) a p pred value old e.b=some width
  knownShape : typed width=true
  leftRun : «encode$fuel» (m:=Option) (n+33) a p pred value old e.b width (256-1)=
    some (some left,p,nodes1)
  rightRun : «encode$fuel» (m:=Option) (n+27) a p pred value old e.c (shape 1 left.bits.size.toUInt64) nodes1=
    some (some right,p,nodes2)
  unsigned : left.kind=1
  rightUnsigned : right.kind=1
  widths : left.bits.size.toUInt64=right.bits.size.toUInt64
  widthNZ : left.bits.size.toUInt64≠0
  definedGraph : Builder
  bothRead : «both$fuel» (m:=Option) (n+7) p.ctx left.defined right.defined=
    some (some defined,{p.ctx with g:=definedGraph})
  wordsRead : «words_equal$fuel» (m:=Option) (n+4) definedGraph left.bits right.bits=some (some wire,g)

theorem actual_scalar_eq_readonly_pred {a p pred value old n left right g defined wire}
    (r : ScalarEqOperands a p pred value old n left right g defined wire) :
    «encode_pred$fuel» (m:=Option) (n+62) a p pred value old=
      some (some (from_literal {p.ctx with g:=g} wire defined),
        {p with ctx:=({p.ctx with g:=g})}) := by
  have binary : «binary$fuel» (m:=Option) (n+25) p.ctx Op.TermEq left right=
      some (some (from_literal {p.ctx with g:=g} wire defined),{p.ctx with g:=g}) := by
    rw [actual_eq_binary_prefix (n+8) (r.unsigned.trans r.rightUnsigned.symm) r.widths r.widthNZ (by simp [r.unsigned])]
    exact actual_binary_eq_defined (left.kind==2) n r.bothRead r.wordsRead
  have core:=actual_eq_operands (want:=pred.shape) (n+25) r.opRead r.shapeRead r.knownShape r.leftRun r.unsigned r.rightRun binary
  have encoded:=actual_full_eq_dispatch (n+40) (show (256:UInt64)≠0 by decide) r.root r.rootKind r.suffix core
  have bool : (from_literal {p.ctx with g:=g} wire defined).kind=0:=by rfl
  exact actual_predicate_encode (n+54) r.compatibleShape encoded bool
#print axioms actual_scalar_eq_readonly_pred

theorem actual_scalar_eq_preserves_arena {a p pred value old n left right g defined wire}
    (r : ScalarEqOperands a p pred value old n left right g defined wire) :
    ∃ goal out, «encode_pred$fuel» (m:=Option) (n+62) a p pred value old=some (some goal,out) ∧
      out.wires=p.wires ∧ out.ctx.next=p.ctx.next ∧ out.ctx.assumed=p.ctx.assumed := by
  exact ⟨_,_,actual_scalar_eq_readonly_pred r,rfl,rfl,rfl⟩
#print axioms actual_scalar_eq_preserves_arena

end Vesper.EqActual
