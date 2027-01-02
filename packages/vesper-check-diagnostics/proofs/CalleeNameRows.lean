import CalleeEvalDispatch
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- The real direct name-read inputs to a particular original SET
-- assignment (not a supplied evaluation or result equation).
-- This record names the actual source lexical root and actual
-- original lookup/row reads, including the post-RHS reread.
structure NameAssignmentRead (n : Nat) (a : Ast) (p : Prover) (fr : Frame)
    (id : UInt32) (depth : UInt64) (slot rhsSlot : UInt64)
    (holder rhs : Local) (hasPost : Bool) where
  e : ExprNode
  rhsExpr : ExprNode
  root : UInt32
  idKnown : id≠Vesper.none
  exprRead : expr_at a id=e
  suffix : fold_integer_suffix_kind a id=Option.none
  assignment : e.kind=12
  depthOK : depth<64
  nextDepthOK : depth+1<64
  work : p.fuel≠0
  nextWork : p.fuel-1≠0
  rootRead : «place_root$fuel» (m:=Option) (n+23) a e.b #[]=some (root,#[])
  rootKnown : root≠Vesper.none
  firstRead : «lookup$fuel» (m:=Option) (n+21) fr.locals root=some slot
  holderRead : fr.locals[slot.toNat]?=some holder
  firstSupported : supported (shape_of holder.val)=true
  rhsKnown : e.c≠Vesper.none
  rhsExpression : expr_at a e.c=rhsExpr
  rhsSuffix : fold_integer_suffix_kind a e.c=Option.none
  rhsKind : rhsExpr.kind=2
  rhsLookup : «lookup$fuel» (m:=Option) (n+2) fr.locals rhsExpr.a=some rhsSlot
  rhsHolder : fr.locals[rhsSlot.toNat]?=some rhs
  notDeclined : p.declined=false
  secondRead : «lookup$fuel» (m:=Option) (n+15) fr.locals root=some slot
  inside : slot.toNat<fr.locals.size
  setName : «named$fuel» (m:=Option) (n+13) a e.a "="=some true
  nonliteral : rhs.val.kind≠3
  known : rhs.val.kind≠5
  scalar : holder.val.kind≠7
  sameKind : rhs.val.kind=holder.val.kind
  sameWidth : rhs.val.width=holder.val.width
  post : «post_slot$fuel» (m:=Option) (n+3)
      {p with fuel:=(p.fuel-1)-1} slot=some hasPost

def assignmentState (p : Prover) (hasPost : Bool) : Prover :=
  if hasPost then {p with fuel:=(p.fuel-1)-1,dirty:=true}
  else {p with fuel:=(p.fuel-1)-1}

def assignmentFrame (fr : Frame) (slot : UInt64) (holder rhs : Local) : Frame :=
  {fr with locals:=fr.locals.setIfInBounds slot.toNat ⟨holder.name,rhs.val⟩}

theorem actual_name_assignment_read {n a p fr id depth slot rhsSlot holder rhs hasPost}
    (read : NameAssignmentRead n a p fr id depth slot rhsSlot holder rhs hasPost)
    (entry : Array Local) (want : Shape) :
    «evaluate$fuel» (m:=Option) (n+50) a p fr entry id want depth=
      some (unit,assignmentState p hasPost,assignmentFrame fr slot holder rhs) := by
  have result := actual_direct_name_assignment (n:=n) (a:=a) (p:={p with fuel:=p.fuel-1})
    (fr:=fr) (entry:=entry) (e:=read.e) (rhsExpr:=read.rhsExpr) (depth:=depth+1)
    (root:=read.root) (firstSlot:=slot) (slot:=slot) (rhsSlot:=rhsSlot)
    (first:=holder) (holder:=holder) (rhs:=rhs) (hasPost:=hasPost)
    read.rootRead read.rootKnown read.firstRead read.holderRead read.firstSupported read.rhsKnown
    read.nextDepthOK read.nextWork read.rhsExpression read.rhsSuffix read.rhsKind read.rhsLookup
    read.rhsHolder read.notDeclined read.secondRead read.holderRead read.inside read.setName
    read.nonliteral read.known read.scalar read.sameKind read.sameWidth read.post
  have actual : «assign_value$fuel» (m:=Option) (n+25) a {p with fuel:=p.fuel-1} fr entry read.e (depth+1)=
      some (unit,assignmentState p hasPost,assignmentFrame fr slot holder rhs) := by
    simpa [assignmentState,assignmentFrame] using result
  exact actual_assignment_evaluate_dispatch (n:=n+25) read.idKnown read.depthOK read.work
    read.exprRead read.suffix read.assignment actual (by decide)
#print axioms actual_name_assignment_read

-- An actual plain source name in a scalar inferred let. The actual
-- expression lookup yields that holder, after which the real evaluator
-- spends one work unit and returns its existing descriptor.
structure TempNameRead (c : BlockCtx) (n : Nat) (stmt : StmtNode) (pat : PatNode)
    (p : Prover) (fr : Frame) (slot : UInt64) (holder : Local) where
  e : ExprNode
  letStmt : stmt.kind=1
  patRead : pat_at c.a stmt.pat=pat
  bind : pat.kind=2
  inferred : (type_at c.a stmt.ty).kind=5
  idKnown : stmt.value≠Vesper.none
  depthOK : c.depth<64
  work : p.fuel≠0
  expression : expr_at c.a stmt.value=e
  suffix : fold_integer_suffix_kind c.a stmt.value=Option.none
  kind : e.kind=2
  lookupRead : «lookup$fuel» (m:=Option) (n+12) fr.locals e.a=some slot
  holderRead : fr.locals[slot.toNat]?=some holder
  known : holder.val.kind≠5
  nonliteral : holder.val.kind≠3
  notDeclined : p.declined=false
  concreteRead : «concrete$fuel» (m:=Option) (n+22) {p with fuel:=p.fuel-1} holder.val=some true
  emptyOwned : p.owned=#[]
  enoughDisownFuel : 2≤n

def tempState (p : Prover) (fr : Frame) (pat : PatNode) : Prover :=
  {p with fuel:=p.fuel-1,owned:=#[⟨pat.a,fr.locals.size.toUInt64⟩]}
def tempFrame (fr : Frame) (pat : PatNode) (holder : Local) : Frame :=
  {fr with locals:=fr.locals.push ⟨pat.a,holder.val⟩}

theorem actual_temp_name_read {c n stmt pat p fr slot holder i}
    (read : TempNameRead c n stmt pat p fr slot holder) :
    dispatch c (n+51) i stmt fr p=loop c n (i+1) (tempFrame fr pat holder) (tempState p fr pat) := by
  have eval:=actual_visible_name_evaluate (n:=n+10) (want:=unknown_shape) (entry:=c.entry)
    read.idKnown read.depthOK read.work read.expression read.suffix read.kind read.lookupRead read.holderRead read.known
  have disown : «disown$fuel» (m:=Option) (n+2) {p with fuel:=p.fuel-1} pat.a=
      some ((),{p with fuel:=p.fuel-1}) := by
    let k:=n-2
    have eq:n=k+2:=by have h:=read.enoughDisownFuel; omega
    rw [eq]
    exact actual_empty_disown (n:=k) read.emptyOwned
  have h:=actual_inferred_let_statement (n:=n) (i:=i) read.letStmt read.patRead read.bind read.inferred
    eval (show ({p with fuel:=p.fuel-1}:Prover).declined=false from read.notDeclined)
    read.nonliteral read.concreteRead disown
  simpa [tempFrame,tempState,read.emptyOwned] using h
#print axioms actual_temp_name_read

end Vesper.CalleeActual
