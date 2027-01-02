import EqTerm
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem actual_encode_place_term {a : Ast} {p : Prover} {pred : Pred} {value selected : Val}
    {old : Array Local} {id : UInt32} {nodes : UInt64} {t : Term} (n : Nat)
    (placeRead : «place_value$fuel» (m:=Option) n a p pred value old id=some selected)
    (termRead : «term_of$fuel» (m:=Option) n p selected=some (some t)) :
    «$block_encode_54$fuel» (m:=Option) (n+1) a id nodes old p pred value=some (some t,p,nodes) := by
  simp [placeRead,termRead]
#print axioms actual_encode_place_term

theorem actual_name_encode_constant {a : Ast} {p q : Prover} {pred : Pred} {value : Val}
    {old : Array Local} {id : UInt32} {nodes : UInt64} {e : ExprNode} {want : Shape} {t : Term}
    (n : Nat)
    (constantRead : «constant_term$fuel» (m:=Option) (n+1) a p e want=some (some t,q)) :
    «$block_encode_41$fuel» (m:=Option) (n+2) e a id nodes old p pred value want=some (some t,q,nodes) := by
  simp [«$block_encode_41$fuel»,constantRead]
#print axioms actual_name_encode_constant

theorem actual_name_encode_fallback {a : Ast} {p q : Prover} {pred : Pred} {value selected : Val}
    {old : Array Local} {id : UInt32} {nodes : UInt64} {e : ExprNode} {want : Shape} {t : Term}
    (n : Nat) (kind : e.kind=2)
    (constantRead : «constant_term$fuel» (m:=Option) (n+8) a p e want=some (Option.none,q))
    (placeRead : «place_value$fuel» (m:=Option) n a q pred value old id=some selected)
    (termRead : «term_of$fuel» (m:=Option) n q selected=some (some t)) :
    «$block_encode_41$fuel» (m:=Option) (n+9) e a id nodes old p pred value want=some (some t,q,nodes) := by
  simp only [«$block_encode_41$fuel»,constantRead,Bind.bind,Option.bind,«$block_encode_46$fuel»,
    «$block_encode_44$fuel»,«$block_encode_43$fuel»,kind,beq_self_eq_true,ite_true,
    «$block_encode_48$fuel»,«$block_encode_50$fuel»,«$block_encode_51$fuel»,
    «$block_encode_53$fuel»]
  exact actual_encode_place_term n placeRead termRead
#print axioms actual_name_encode_fallback

theorem actual_eq_source_operator {a : Ast} {sym : UInt32} (n : Nat)
    (notAnd : «named$fuel» (m:=Option) (n+5) a sym "&&"=some false)
    (notOr : «named$fuel» (m:=Option) (n+3) a sym "||"=some false)
    (eq : «named$fuel» (m:=Option) (n+1) a sym "=="=some true) :
    «op_of$fuel» (m:=Option) (n+7) a sym=some (some Op.TermEq) := by
  simp [«op_of$fuel»,notAnd,notOr,eq]
#print axioms actual_eq_source_operator

theorem actual_encode_binary_tail {a : Ast} {p : Prover} {ctx : Context} {x y : Term}
    {nodes : UInt64} {result : Option Term} (n : Nat)
    (binaryRead : «binary$fuel» (m:=Option) n p.ctx Op.TermEq x y=some (result,ctx)) :
    «$block_encode_101$fuel» (m:=Option) (n+1) Op.TermEq x a nodes p y=
      some (result,{p with ctx:=ctx},nodes) := by
  simp [binaryRead]
#print axioms actual_encode_binary_tail

end Vesper.EqActual
