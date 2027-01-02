import CalleeAssignFull
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

structure BlockCtx where
  a : Ast
  depth : UInt64
  e : ExprNode
  entry : Array Local
  want : Shape
  saved : UInt64
  bound : UInt64

def loop (c : BlockCtx) (fuel : Nat) (i : UInt64) (fr : Frame) (p : Prover) :=
  «$block_block_value_1$fuel» (m:=Option) fuel i c.bound c.saved c.a c.depth c.e c.entry fr p c.want
def dispatch (c : BlockCtx) (fuel : Nat) (i : UInt64) (stmt : StmtNode) (fr : Frame) (p : Prover) :=
  «$block_block_value_38$fuel» (m:=Option) fuel i c.bound c.saved stmt c.a c.depth c.e c.entry fr p c.want
def blockCtx (a : Ast) (e : ExprNode) (entry : Array Local) (want : Shape) (depth : UInt64) (fr : Frame) : BlockCtx :=
  ⟨a,depth,e,entry,want,fr.locals.size.toUInt64,list_len a e.a⟩

theorem actual_block_init (n : Nat) (a : Ast) (p : Prover) (fr : Frame) (entry : Array Local)
    (e : ExprNode) (want : Shape) (depth : UInt64) :
    «block_value$fuel» (m:=Option) (n+2) a p fr entry e want depth=
      loop (blockCtx a e entry want depth fr) n 0 fr p := by rfl
#print axioms actual_block_init

-- Exact real ordinary statement dispatch. All lexical/ghost metadata
-- is the finite explicit AST query projection, not an evaluate callback.
-- The selected StmtNode is the actual list/arena get.
structure OrdinaryStmtRead (c : BlockCtx) (n : Nat) (i : UInt64) (stmt : StmtNode) : Prop where
  inside : i<c.bound
  row : «StmtRows::get» c.a.stmts («idx_from_raw» (T:=StmtNode) (list_at c.a c.e.a i))=some stmt
  notDropped : dropped_exchange c.a stmt=false
  notGhost : «marked$fuel» (m:=Option) (n+7) c.a stmt.value "$ghost"=some false
  notGhostLet : «marked$fuel» (m:=Option) (n+6) c.a stmt.value "$ghost_let"=some false
  notRuntimeGhost : runtime_ghost_call c.a stmt.value=false

theorem actual_ordinary_dispatch {c n i stmt fr p}
    (read : OrdinaryStmtRead c n i stmt) :
    loop c (n+13) i fr p=dispatch c n i stmt fr p := by
  simp only [loop,dispatch,«$block_block_value_1$fuel»,read.inside,decide_true,ite_true,
    «$block_block_value_2$fuel»,read.row,«$block_block_value_5$fuel»,«$block_block_value_4$fuel»,
    read.notDropped,Bool.false_eq_true,ite_false,«$block_block_value_9$fuel»,«$block_block_value_10$fuel»,
    read.notGhost,«$block_block_value_17$fuel»,read.notGhostLet,«$block_block_value_20$fuel»,
    «$block_block_value_21$fuel»,«$block_block_value_18$fuel»,«$block_block_value_23$fuel»,
    «$block_block_value_24$fuel»,read.notRuntimeGhost,«$block_block_value_37$fuel»]
  rfl
#print axioms actual_ordinary_dispatch

theorem actual_expression_statement {c n i stmt fr p v q out}
    (ordinary : stmt.kind≠1)
    (run : «evaluate$fuel» (m:=Option) (n+4) c.a p fr c.entry stmt.value unknown_shape c.depth=some (v,q,out))
    (accepted : q.declined=false) :
    dispatch c (n+6) i stmt fr p=loop c n (i+1) out q := by
  simp only [dispatch,«$block_block_value_38$fuel»,bne_iff_ne,ordinary,ite_true,
    «$block_block_value_51$fuel»,run]
  simp only [Bind.bind,Option.bind]
  simp only [accepted,Bool.false_eq_true,ite_false,«$block_block_value_55$fuel»,
    «$block_block_value_56$fuel»,«$block_block_value_165$fuel»,«$block_block_value_166$fuel»,loop]
  exact if_pos ordinary
#print axioms actual_expression_statement

theorem actual_empty_disown {n : Nat} {p : Prover} {name : UInt32}
    (empty : p.owned=#[]) :
    «disown$fuel» (m:=Option) (n+4) p name=some ((),p) := by
  simp only [«disown$fuel»,«$block_disown_0$fuel»,empty,«$block_disown_1$fuel»,
    «$block_disown_3$fuel»]
  cases p
  simp_all
#print axioms actual_empty_disown

-- Exact source disown result and append: after this let the newly
-- initialized temp is a real lexical slot and ownership row. No
-- fake direct model assignment; the block's real continuation sees
-- the newly appended value. The actual record index is old size.
theorem actual_let_append {c n i pat value fr p q}
    (disownRead : «disown$fuel» (m:=Option) (n+2) p pat.a=some ((),q)) :
    «$block_block_value_157$fuel» (m:=Option) (n+3) i c.bound pat c.saved value c.a c.depth c.e
      c.entry fr p c.want=
      loop c n (i+1) {fr with locals:=fr.locals.push ⟨pat.a,value⟩}
        {p with owned:=q.owned.push ⟨pat.a,fr.locals.size.toUInt64⟩} := by
  simp only [«$block_block_value_157$fuel»,disownRead]
  rfl
#print axioms actual_let_append

theorem actual_unit_evaluate (n : Nat) (a : Ast) (p : Prover) (fr : Frame) (entry : Array Local)
    (want : Shape) (depth : UInt64) :
    «evaluate$fuel» (m:=Option) (n+5) a p fr entry Vesper.none want depth=some (unit,p,fr) := by rfl
#print axioms actual_unit_evaluate

-- At the genuine end of a block with an absent tail expression the
-- source evaluator returns unit and the source truncates exactly
-- the saved lexical length. It deliberately does NOT erase owned
-- metadata; actual p is retained unchanged.
theorem actual_unit_block_exit {c n i fr p}
    (outside : ¬i<c.bound) (unitTail : c.e.b=Vesper.none) :
    loop c (n+11) i fr p=some (unit,p,{fr with locals:=fr.locals.extract 0 c.saved.toNat}) := by
  simp only [loop,«$block_block_value_1$fuel»,outside,decide_false,Bool.false_eq_true,ite_false,
    «$block_block_value_3$fuel»,unitTail,bne_iff_ne,not_true,«$block_block_value_168$fuel»,
    «$block_block_value_169$fuel»,«$block_block_value_171$fuel»,«$block_block_value_172$fuel»,actual_unit_evaluate]
  rfl
#print axioms actual_unit_block_exit

end Vesper.CalleeActual
