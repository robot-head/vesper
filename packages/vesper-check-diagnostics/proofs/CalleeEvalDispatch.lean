import CalleeLetCuts
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Ordinary assignment dispatcher consumes one source work counter
-- and invokes the actual assign_value. None of the unsupported other
-- expression adapters is reached.
theorem actual_assignment_step_dispatch {n : Nat} {a : Ast} {p : Prover} {fr : Frame}
    {entry : Array Local} {id : UInt32} {want : Shape} {depth : UInt64} {e : ExprNode}
    (present : id≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a id=e) (suffix : fold_integer_suffix_kind a id=Option.none)
    (kind : e.kind=12) :
    «step$fuel» (m:=Option) (n+23) a p fr entry id want depth=
      «assign_value$fuel» (m:=Option) n a {p with fuel:=p.fuel-1} fr entry e (depth+1) := by
  have depthNo : ¬64≤depth:=UInt64.not_le.mpr depthOK
  simp only [«step$fuel»,«$block_step_0$fuel»,present,beq_iff_eq,Bool.false_eq_true,ite_false,
    «$block_step_2$fuel»,«$block_step_3$fuel»,depthNo,decide_false,«$block_step_6$fuel»,
    actual_spend_word work,«$block_step_7$fuel»,Bool.not_true,«$block_step_9$fuel»,«$block_step_10$fuel»,
    expression,suffix,«$block_step_14$fuel»,«$block_step_12$fuel»,kind,«$block_step_24$fuel»,
    «$block_step_25$fuel»,«$block_step_46$fuel»,«$block_step_47$fuel»,«$block_step_53$fuel»,
    «$block_step_54$fuel»,«$block_step_57$fuel»,«$block_step_58$fuel»,«$block_step_61$fuel»,
    «$block_step_62$fuel»,«$block_step_65$fuel»,«$block_step_66$fuel»,«$block_step_68$fuel»,
    show (12:UInt8)≠1 by decide,show (12:UInt8)≠2 by decide,show (12:UInt8)≠14 by decide,
    show (12:UInt8)≠10 by decide, show (12:UInt8)≠11 by decide, show (12:UInt8)≠6 by decide,ite_true]
  cases run : «assign_value$fuel» (m:=Option) n a {p with fuel:=p.fuel-1} fr entry e (depth+1) <;> rfl
#print axioms actual_assignment_step_dispatch

theorem actual_assignment_evaluate_dispatch {n : Nat} {a : Ast} {p : Prover} {fr : Frame}
    {entry : Array Local} {id : UInt32} {want : Shape} {depth : UInt64} {e : ExprNode}
    {ret : Val} {q : Prover} {out : Frame}
    (present : id≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a id=e) (suffix : fold_integer_suffix_kind a id=Option.none)
    (kind : e.kind=12)
    (actual : «assign_value$fuel» (m:=Option) n a {p with fuel:=p.fuel-1} fr entry e (depth+1)=some (ret,q,out))
    (known : ret.kind≠5) :
    «evaluate$fuel» (m:=Option) (n+25) a p fr entry id want depth=some (ret,q,out) := by
  apply actual_evaluate_known_step (n:=n+21) _ known
  rw [actual_assignment_step_dispatch present depthOK work expression suffix kind]
  exact actual
#print axioms actual_assignment_evaluate_dispatch

-- Full original block expression dispatcher. The actual body receives
-- the saved source entry plus the one-unit source fuel/depth change.
theorem actual_block_step_dispatch {n : Nat} {a : Ast} {p : Prover} {fr : Frame}
    {entry : Array Local} {id : UInt32} {want : Shape} {depth : UInt64} {e : ExprNode}
    (present : id≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a id=e) (suffix : fold_integer_suffix_kind a id=Option.none)
    (kind : e.kind=5) :
    «step$fuel» (m:=Option) (n+31) a p fr entry id want depth=
      «block_value$fuel» (m:=Option) n a {p with fuel:=p.fuel-1} fr entry e want (depth+1) := by
  have depthNo : ¬64≤depth:=UInt64.not_le.mpr depthOK
  simp only [«step$fuel»,«$block_step_0$fuel»,present,beq_iff_eq,Bool.false_eq_true,ite_false,
    «$block_step_2$fuel»,«$block_step_3$fuel»,depthNo,decide_false,«$block_step_6$fuel»,
    actual_spend_word work,«$block_step_7$fuel»,Bool.not_true,«$block_step_9$fuel»,«$block_step_10$fuel»,
    expression,suffix,«$block_step_14$fuel»,«$block_step_12$fuel»,kind,«$block_step_24$fuel»,
    «$block_step_25$fuel»,«$block_step_46$fuel»,«$block_step_47$fuel»,«$block_step_53$fuel»,
    «$block_step_54$fuel»,«$block_step_57$fuel»,«$block_step_58$fuel»,«$block_step_61$fuel»,
    «$block_step_62$fuel»,«$block_step_65$fuel»,«$block_step_66$fuel»,«$block_step_69$fuel»,
    «$block_step_70$fuel»,«$block_step_73$fuel»,«$block_step_74$fuel»,«$block_step_77$fuel»,
    «$block_step_78$fuel»,«$block_step_81$fuel»,«$block_step_82$fuel»,«$block_step_84$fuel»,
    show (5:UInt8)≠1 by decide,show (5:UInt8)≠2 by decide,show (5:UInt8)≠14 by decide,
    show (5:UInt8)≠10 by decide, show (5:UInt8)≠11 by decide, show (5:UInt8)≠6 by decide,
    show (5:UInt8)≠12 by decide, show (5:UInt8)≠13 by decide,show (5:UInt8)≠17 by decide,
    show (5:UInt8)≠21 by decide,ite_true]
  cases run : «block_value$fuel» (m:=Option) n a {p with fuel:=p.fuel-1} fr entry e want (depth+1) <;> rfl
#print axioms actual_block_step_dispatch

theorem actual_block_evaluate_dispatch {n : Nat} {a : Ast} {p : Prover} {fr : Frame}
    {entry : Array Local} {id : UInt32} {want : Shape} {depth : UInt64} {e : ExprNode}
    {ret : Val} {q : Prover} {out : Frame}
    (present : id≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a id=e) (suffix : fold_integer_suffix_kind a id=Option.none)
    (kind : e.kind=5)
    (actual : «block_value$fuel» (m:=Option) n a {p with fuel:=p.fuel-1} fr entry e want (depth+1)=some (ret,q,out))
    (known : ret.kind≠5) :
    «evaluate$fuel» (m:=Option) (n+33) a p fr entry id want depth=some (ret,q,out) := by
  apply actual_evaluate_known_step (n:=n+29) _ known
  rw [actual_block_step_dispatch present depthOK work expression suffix kind]
  exact actual
#print axioms actual_block_evaluate_dispatch

end Vesper.CalleeActual
