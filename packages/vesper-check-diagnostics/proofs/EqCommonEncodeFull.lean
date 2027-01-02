import EqEncode
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Staged against the normally emitted Eq source of #12534. Recheck
-- exact actual generated blocks in the common callee/caller universe.
theorem actual_no_constants {a : Ast} {p : Prover} {e : ExprNode} {want : Shape}
    (n : Nat) (empty : a.constants=#[]) :
    «constant_term$fuel» (m:=Option) (n+4) a p e want=some (Option.none,p) := by
  simp [«constant_term$fuel»,«$block_constant_term_0$fuel»,
    «$block_constant_term_1$fuel»,empty]
#print axioms actual_no_constants

-- The complete name source encode starts at the original root,
-- decrements source node budget and then takes the exact name branch.
theorem actual_full_name_encode {a : Ast} {p q : Prover} {pred : Pred} {value selected : Val}
    {old : Array Local} {id : UInt32} {nodes : UInt64} {e : ExprNode} {want : Shape} {t : Term}
    (n : Nat) (budget : nodes≠0)
    (expression : expr_at a id=e) (kind : e.kind=2)
    (suffix : fold_integer_suffix_kind a id=Option.none)
    (constantRead : «constant_term$fuel» (m:=Option) (n+8) a p e want=some (Option.none,q))
    (placeRead : «place_value$fuel» (m:=Option) n a q pred value old id=some selected)
    (termRead : «term_of$fuel» (m:=Option) n q selected=some (some t)) :
    «encode$fuel» (m:=Option) (n+17) a p pred value old id want nodes=some (some t,q,nodes-1) := by
  simp only [«encode$fuel»,«$block_encode_0$fuel»,beq_iff_eq,budget,ite_false,
    «$block_encode_2$fuel»,«$block_encode_3$fuel»,expression,suffix,
    «$block_encode_7$fuel»,«$block_encode_5$fuel»,kind,show (2:UInt8)≠1 by decide,
    «$block_encode_34$fuel»,«$block_encode_35$fuel»,ite_true]
  exact actual_name_encode_fallback n kind constantRead placeRead termRead
#print axioms actual_full_name_encode

-- Both source operands select real old/current descriptors through
-- the exact name-place source theorem. This removes a supplied name
-- result when the actual env and actual term read are established.
theorem actual_scalar_name_operand {a : Ast} {p : Prover} {pred : Pred} {value selected : Val}
    {old : Array Local} {id : UInt32} {nodes : UInt64} {e : ExprNode} {want : Shape} {t : Term}
    (n : Nat) (budget : nodes≠0) (expression : expr_at a id=e) (kind : e.kind=2)
    (suffix : fold_integer_suffix_kind a id=Option.none) (known : e.a≠Vesper.none)
    (empty : a.constants=#[])
    (envRead : «env_value$fuel» (m:=Option) (n+5) pred value old e.a=some selected)
    (scalar : selected.kind≠7)
    (termRead : «term_of$fuel» (m:=Option) (n+9) p selected=some (some t)) :
    «encode$fuel» (m:=Option) (n+26) a p pred value old id want nodes=some (some t,p,nodes-1) := by
  exact actual_full_name_encode (n+9) budget expression kind suffix
    (actual_no_constants (n+13) empty)
    (actual_name_place n expression kind known envRead scalar) termRead
#print axioms actual_scalar_name_operand

theorem actual_scalar_name_shape {a : Ast} {p : Prover} {pred : Pred} {value selected : Val}
    {old : Array Local} {id : UInt32} {e : ExprNode} (n : Nat)
    (expression : expr_at a id=e) (kind : e.kind=2)
    (placeRead : «place_value$fuel» (m:=Option) (n+3) a p pred value old id=some selected)
    (unsigned : selected.kind=1) :
    «place_shape$fuel» (m:=Option) (n+11) a p pred value old id=some (shape_of selected) := by
  simp only [«place_shape$fuel»,«$block_place_shape_0$fuel»,expression,kind,
    bne_iff_ne,ne_self_iff_false,ite_false,«$block_place_shape_2$fuel»,«$block_place_shape_3$fuel»,
    Bool.false_eq_true,«$block_place_shape_5$fuel»,«$block_place_shape_6$fuel»,
    «$block_place_shape_8$fuel»,«$block_place_shape_9$fuel»,placeRead,Bind.bind,Option.bind,
    unsigned,beq_self_eq_true,ite_true,«$block_place_shape_11$fuel»,
    «$block_place_shape_13$fuel»,«$block_place_shape_14$fuel»]
  rfl
#print axioms actual_scalar_name_shape

-- Explicit actual left/right source reads, preserving returned p and
-- remaining source node count; no fake precomputed Eq operand.
theorem actual_eq_operands {a : Ast} {p p1 p2 : Prover} {pred : Pred} {value : Val}
    {old : Array Local} {e : ExprNode} {want width : Shape} {nodes nodes1 nodes2 : UInt64}
    {x y : Term} {ctx : Context} {goal : Option Term} (n : Nat)
    (opRead : «op_of$fuel» (m:=Option) (n+14) a e.a=some (some Op.TermEq))
    (shapeRead : «place_shape$fuel» (m:=Option) (n+12) a p pred value old e.b=some width)
    (knownShape : typed width=true)
    (leftRun : «encode$fuel» (m:=Option) (n+8) a p pred value old e.b width nodes=some (some x,p1,nodes1))
    (xUnsigned : x.kind=1)
    (rightRun : «encode$fuel» (m:=Option) (n+2) a p1 pred value old e.c (shape 1 x.bits.size.toUInt64) nodes1=
      some (some y,p2,nodes2))
    (binaryRead : «binary$fuel» (m:=Option) n p2.ctx Op.TermEq x y=some (goal,ctx)) :
    «$block_encode_78$fuel» (m:=Option) (n+15) e a nodes old p pred value want=
      some (goal,{p2 with ctx:=ctx},nodes2) := by
  simp [«$block_encode_78$fuel»,«$block_encode_82$fuel»,«$block_encode_81$fuel»,
    opRead,shapeRead,knownShape,«$block_encode_86$fuel»,«$block_encode_87$fuel»,
    «$block_encode_89$fuel»,«$block_encode_90$fuel»,leftRun,
    «$block_encode_92$fuel»,«$block_encode_91$fuel»,xUnsigned,
    «$block_encode_95$fuel»,«$block_encode_97$fuel»,«$block_encode_98$fuel»,
    «$block_encode_100$fuel»,rightRun,binaryRead]
#print axioms actual_eq_operands

-- Original binary expression route reaches the actual Eq branch
-- after checking suffix/literal/name/field/index/unary alternatives.
theorem actual_full_eq_dispatch {a : Ast} {p q : Prover} {pred : Pred} {value : Val}
    {old : Array Local} {id : UInt32} {e : ExprNode} {want : Shape}
    {nodes nodesOut : UInt64} {goal : Option Term} (n : Nat)
    (budget : nodes≠0) (expression : expr_at a id=e) (kind : e.kind=11)
    (suffix : fold_integer_suffix_kind a id=Option.none)
    (eqRun : «$block_encode_78$fuel» (m:=Option) n e a (nodes-1) old p pred value want=
      some (goal,q,nodesOut)) :
    «encode$fuel» (m:=Option) (n+18) a p pred value old id want nodes=
      some (goal,q,nodesOut) := by
  simp only [«encode$fuel»,«$block_encode_0$fuel»,beq_iff_eq,budget,ite_false,
    «$block_encode_2$fuel»,«$block_encode_3$fuel»,expression,suffix,
    «$block_encode_7$fuel»,«$block_encode_5$fuel»,kind,show (11:UInt8)≠1 by decide,
    «$block_encode_34$fuel»,«$block_encode_35$fuel»,show (11:UInt8)≠2 by decide,
    «$block_encode_42$fuel»,«$block_encode_43$fuel»,«$block_encode_49$fuel»,
    show (11:UInt8)≠7 by decide,«$block_encode_50$fuel»,Bool.false_eq_true,
    «$block_encode_52$fuel»,show (11:UInt8)≠8 by decide,«$block_encode_53$fuel»,
    «$block_encode_55$fuel»,«$block_encode_56$fuel»,show (11:UInt8)≠10 by decide,
    «$block_encode_59$fuel»,«$block_encode_60$fuel»,ite_true]
  exact eqRun
#print axioms actual_full_eq_dispatch

theorem actual_predicate_encode {a : Ast} {p q : Prover} {pred : Pred} {value : Val}
    {old : Array Local} {goal : Term} {nodesOut : UInt64} (n : Nat)
    (compatibleShape : compatible value pred.shape=true)
    (encoded : «encode$fuel» (m:=Option) (n+4) a p pred value old pred.expr pred.shape 256=
      some (some goal,q,nodesOut))
    (boolean : goal.kind=0) :
    «encode_pred$fuel» (m:=Option) (n+8) a p pred value old=some (some goal,q) := by
  simp [«encode_pred$fuel»,compatibleShape,boolean,encoded]
#print axioms actual_predicate_encode
end Vesper.EqActual
