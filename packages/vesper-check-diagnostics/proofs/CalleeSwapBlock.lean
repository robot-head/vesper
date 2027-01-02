import CalleeNameRows
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

def firstSwapFrame (fr : Frame) (pat : PatNode) (left right : Local) : Frame :=
  assignmentFrame (tempFrame fr pat left) 0 left right
def secondSwapFrame (fr : Frame) (pat : PatNode) (left right : Local) : Frame :=
  assignmentFrame (firstSwapFrame fr pat left right) 1 right ⟨pat.a,left.val⟩

def firstSwapState (p : Prover) (fr : Frame) (pat : PatNode) (aPost : Bool) : Prover :=
  assignmentState (tempState p fr pat) aPost
def secondSwapState (p : Prover) (fr : Frame) (pat : PatNode) (aPost bPost : Bool) : Prover :=
  assignmentState (firstSwapState p fr pat aPost) bPost

-- Finite actual source evidence for the three ordinary statements
-- let tmp=a; a=b; b=tmp. Each source row/lookup is an actual emitted
-- operation read; no supplied evaluation result or final descriptor
-- permutation. This applies to the direct two-parameter original
-- callee entry (no ghost, sink/out, field invariants, or unrelated
-- statements). Concrete successful source controls also exercise
-- shadows, but arbitrary larger source blocks are outside this proof.
structure SwapBlockRead (n : Nat) (c : BlockCtx) (p : Prover) (fr : Frame)
    (left right : Local) where
  tempStmt : StmtNode
  setA : StmtNode
  setB : StmtNode
  pat : PatNode
  aPost : Bool
  bPost : Bool
  frameRows : fr.locals=#[left,right]
  saved : c.saved=2
  bound : c.bound=3
  unitTail : c.e.b=Vesper.none
  leftRight : left.name≠right.name
  tempFresh : pat.a≠left.name ∧ pat.a≠right.name
  tempDispatch : OrdinaryStmtRead c (n+149) 0 tempStmt
  tempRead : TempNameRead c (n+98) tempStmt pat p fr 0 left
  firstKind : setA.kind≠1
  secondKind : setB.kind≠1
  firstDispatch : OrdinaryStmtRead c (n+85) 1 setA
  firstRead : NameAssignmentRead (n+33) c.a (tempState p fr pat) (tempFrame fr pat left)
    setA.value c.depth 0 1 left right aPost
  secondDispatch : OrdinaryStmtRead c (n+66) 2 setB
  secondRead : NameAssignmentRead (n+14) c.a (firstSwapState p fr pat aPost)
    (firstSwapFrame fr pat left right) setB.value c.depth 1 2 right ⟨pat.a,left.val⟩ bPost

-- Exact full original block loop with the three actual statements,
-- actual name reads and assignments already proved. The callee
-- descriptor values are the original entry descriptors, not arbitrary
-- output model values.
theorem actual_scalar_swap_block_loop {n c p fr left right}
    (read : SwapBlockRead n c p fr left right) :
    loop c (n+162) 0 fr p=
      some (unit,secondSwapState p fr read.pat read.aPost read.bPost,
        {fr with locals:=#[⟨left.name,right.val⟩,⟨right.name,left.val⟩]}) := by
  rw [actual_ordinary_dispatch read.tempDispatch,actual_temp_name_read read.tempRead]
  change loop c (n+98) 1 (tempFrame fr read.pat left) (tempState p fr read.pat)=_
  rw [actual_ordinary_dispatch read.firstDispatch]
  have assignA:=actual_name_assignment_read read.firstRead c.entry unknown_shape
  have acceptA : (assignmentState (tempState p fr read.pat) read.aPost).declined=false := by
    cases read.aPost <;> exact read.firstRead.notDeclined
  rw [actual_expression_statement (n:=n+79) read.firstKind assignA acceptA]
  change loop c (n+79) 2 (firstSwapFrame fr read.pat left right)
    (firstSwapState p fr read.pat read.aPost)=_
  rw [actual_ordinary_dispatch read.secondDispatch]
  have assignB:=actual_name_assignment_read read.secondRead c.entry unknown_shape
  have acceptB : (secondSwapState p fr read.pat read.aPost read.bPost).declined=false := by
    cases read.bPost <;> exact read.secondRead.notDeclined
  rw [actual_expression_statement (n:=n+60) read.secondKind assignB acceptB]
  change loop c (n+60) 3 (secondSwapFrame fr read.pat left right)
    (secondSwapState p fr read.pat read.aPost read.bPost)=_
  rw [actual_unit_block_exit (n:=n+49) (by rw [read.bound]; decide) read.unitTail]
  simp [secondSwapFrame,firstSwapFrame,assignmentFrame,tempFrame,read.frameRows,read.saved]
  try rfl
#print axioms actual_scalar_swap_block_loop

theorem actual_scalar_swap_block {n a p fr entry e want depth left right}
    (read : SwapBlockRead n (blockCtx a e entry want depth fr) p fr left right) :
    «block_value$fuel» (m:=Option) (n+164) a p fr entry e want depth=
      some (unit,secondSwapState p fr read.pat read.aPost read.bPost,
        {fr with locals:=#[⟨left.name,right.val⟩,⟨right.name,left.val⟩]}) := by
  rw [actual_block_init]
  exact actual_scalar_swap_block_loop read
#print axioms actual_scalar_swap_block

-- verify_pass invokes evaluate on the body, which first spends one
-- source work unit and increments depth. The actual nested ordinary
-- block then uses its own five work units. The exact source final
-- arena remains the old wire store; actual exit_check/SMT is separate.
theorem actual_scalar_swap_body {n a p fr entry e want depth bodyId left right}
    (bodyKnown : bodyId≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a bodyId=e)
    (suffix : fold_integer_suffix_kind a bodyId=Option.none) (kind : e.kind=5)
    (read : SwapBlockRead n (blockCtx a e entry want (depth+1) fr) {p with fuel:=p.fuel-1} fr left right) :
    «evaluate$fuel» (m:=Option) (n+197) a p fr entry bodyId want depth=
      some (unit,secondSwapState {p with fuel:=p.fuel-1} fr read.pat read.aPost read.bPost,
        {fr with locals:=#[⟨left.name,right.val⟩,⟨right.name,left.val⟩]}) := by
  exact actual_block_evaluate_dispatch (n:=n+164) bodyKnown depthOK work expression suffix kind
    (actual_scalar_swap_block read) (by decide)
#print axioms actual_scalar_swap_body

theorem scalar_swap_arena_unchanged (p : Prover) (fr : Frame) (pat : PatNode) (aPost bPost : Bool) :
    (secondSwapState p fr pat aPost bPost).wires=p.wires ∧
    (secondSwapState p fr pat aPost bPost).kids=p.kids ∧
    (secondSwapState p fr pat aPost bPost).labels=p.labels ∧
    (secondSwapState p fr pat aPost bPost).owned=#[⟨pat.a,fr.locals.size.toUInt64⟩] := by
  cases aPost <;> cases bPost <;> exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms scalar_swap_arena_unchanged

end Vesper.CalleeActual
