import AllInoutEntry
namespace Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def scalarTailLoop (c : WritebackContext) (n : Nat) (i : UInt64)
    (fr : Frame) (p : Prover) :=
  «$block_apply_function_235$fuel» (m:=Option) n i c.count c.count
    c.old c.moved c.passed c.a c.f fr c.owner p

theorem scalar_tail_step (c : WritebackContext) (n : Nat) (i : UInt64)
    (fr : Frame) (p : Prover) (arg : ArgNode) (root : UInt32)
    (steps : Array Step) (slot : UInt64) (holder : Local) (reached : Val)
    (active : i<c.count) (row : c.passed[i.toNat]?=some arg)
    (place : «place_root$fuel» (m:=Option) (n+10) c.a arg.expr (Array.emptyWithCapacity 0)=some (root,steps))
    (rootKnown : root≠none)
    (lookup : «lookup$fuel» (m:=Option) (n+8) fr.locals root=some slot)
    (held : fr.locals[slot.toNat]?=some holder)
    (project : «project$fuel» (m:=Option) (n+7) p holder.val steps=some reached)
    (known : reached.kind≠5)
    (noCell : «has_cell$fuel» (m:=Option) (n+5) p reached 0=some false) :
    scalarTailLoop c (n+14) i fr p=scalarTailLoop c n (i+1) fr p := by
  simp only [scalarTailLoop,«$block_apply_function_235$fuel»,active,decide_true,ite_true,
    «$block_apply_function_236$fuel»,row,«$block_apply_function_239$fuel»,«$block_apply_function_238$fuel»,
    place,Bind.bind,Option.bind,beq_iff_eq,rootKnown,ite_false,«$block_apply_function_243$fuel»,
    «$block_apply_function_244$fuel»,lookup,held,«$block_apply_function_247$fuel»,project,known,
    «$block_apply_function_250$fuel»,«$block_apply_function_251$fuel»,noCell,Bool.false_eq_true,
    «$block_apply_function_254$fuel»,«$block_apply_function_255$fuel»,«$block_apply_function_246$fuel»,
    «$block_apply_function_269$fuel»,«$block_apply_function_270$fuel»]
  try rfl

theorem scalar_tail_unit (c : WritebackContext) (n : Nat) (i : UInt64)
    (fr : Frame) (p : Prover) (done : ¬i<c.count)
    (isUnit : unit_type c.a c.f.result=true) :
    scalarTailLoop c (n+5) i fr p=some (unit,p,fr) := by
  simp only [scalarTailLoop,«$block_apply_function_235$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_237$fuel»,isUnit,ite_true,«$block_apply_function_271$fuel»,
    «$block_apply_function_273$fuel»,«$block_apply_function_274$fuel»]
  rfl

theorem scalar_tail_erased (c : WritebackContext) (n : Nat) (i : UInt64)
    (fr : Frame) (p : Prover) (done : ¬i<c.count)
    (notUnit : unit_type c.a c.f.result=false) (isErased : erased c.a c.f.result=true) :
    scalarTailLoop c (n+5) i fr p=some (unit,p,fr) := by
  simp only [scalarTailLoop,«$block_apply_function_235$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_237$fuel»,notUnit,«$block_apply_function_272$fuel»,isErased,ite_true,
    «$block_apply_function_273$fuel»,«$block_apply_function_274$fuel»]
  rfl

end Vesper
#print axioms Vesper.scalar_tail_step
#print axioms Vesper.scalar_tail_unit
#print axioms Vesper.scalar_tail_erased

namespace Vesper

-- Pointwise actual cell-free projection results at the real remaining
-- fuel of each iteration. This is not a supplied tail execution nor a
-- frame-equality certificate.
structure ScalarTailReads (c : WritebackContext) (fr : Frame) (p : Prover) (slack : Nat) : Prop where
  selected : ∀ (i : UInt64) (remaining : Nat),
    i.toNat+remaining+1=c.count.toNat →
    ∃ arg : ArgNode, ∃ root : UInt32, ∃ steps : Array Step, ∃ slot : UInt64,
    ∃ holder : Local, ∃ reached : Val,
      c.passed[i.toNat]?=some arg ∧
      «place_root$fuel» (m:=Option) (slack+14*remaining+10) c.a arg.expr (Array.emptyWithCapacity 0)=some (root,steps) ∧
      root≠none ∧
      «lookup$fuel» (m:=Option) (slack+14*remaining+8) fr.locals root=some slot ∧
      fr.locals[slot.toNat]?=some holder ∧
      «project$fuel» (m:=Option) (slack+14*remaining+7) p holder.val steps=some reached ∧
      reached.kind≠5 ∧
      «has_cell$fuel» (m:=Option) (slack+14*remaining+5) p reached 0=some false

theorem scalar_tail_read_loop {c fr p slack} (plan : ScalarTailReads c fr p slack) :
    ∀ (remaining : Nat) (i : UInt64), i.toNat+remaining=c.count.toNat →
      scalarTailLoop c (slack+14*remaining) i fr p=scalarTailLoop c slack c.count fr p := by
  intro remaining
  induction remaining with
  | zero =>
    intro i bound
    have eq:i=c.count:=UInt64.toNat_inj.mp (by simpa using bound)
    subst i
    simp
  | succ remaining ih =>
    intro i bound
    have active : i<c.count:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:=prep_index_succ active
    obtain ⟨arg,root,steps,slot,holder,reached,row,place,rootKnown,lookup,held,project,known,noCell⟩:=
      plan.selected i remaining (by omega)
    let n:=slack+14*remaining
    have here:=scalar_tail_step c n i fr p arg root steps slot holder reached active row place rootKnown lookup held project known noCell
    have rest:=ih (i+1) (by rw [next]; omega)
    simpa only [n,show slack+14*(remaining+1)=slack+14*remaining+14 by omega] using here.trans rest

def ScalarTailCompletion (c : WritebackContext) (fuel : Nat) (fr : Frame) (p : Prover) : Prop :=
  ∃ slack : Nat, fuel=slack+5+14*c.count.toNat+1 ∧
    ScalarTailReads c fr p (slack+5) ∧
    (unit_type c.a c.f.result=true ∨ erased c.a c.f.result=true)

theorem actual_scalar_tail_unit {c fuel fr p} (plan : ScalarTailCompletion c fuel fr p) :
    afterWriteback c fuel fr p=some (unit,p,fr) := by
  obtain ⟨slack,hfuel,reads,result⟩:=plan
  rw [hfuel]
  change scalarTailLoop c (slack+5+14*c.count.toNat) 0 fr p=some (unit,p,fr)
  rw [scalar_tail_read_loop reads c.count.toNat 0 (by simp)]
  rcases result with isUnit|isErased
  · exact scalar_tail_unit c slack c.count fr p (by simp) isUnit
  · cases hu : unit_type c.a c.f.result
    · exact scalar_tail_erased c slack c.count fr p (by simp) hu isErased
    · exact scalar_tail_unit c slack c.count fr p (by simp) hu

-- The result of the actual tail includes the complete final source
-- frame and final prover, provided the actual projection reads verify
-- the cell-free unit/erased case. No argument can mutate the cell-free
-- tail frame because the emitted contend branch is not reached.
theorem actual_scalar_tail_return {c fuel fr p ret after out}
    (plan : ScalarTailCompletion c fuel fr p)
    (run : afterWriteback c fuel fr p=some (ret,after,out)) :
    (ret,after,out)=(unit,p,fr) :=
  Option.some.inj (run.symm.trans (actual_scalar_tail_unit plan))

end Vesper
#print axioms Vesper.scalar_tail_read_loop
#print axioms Vesper.actual_scalar_tail_unit
#print axioms Vesper.actual_scalar_tail_return

namespace Vesper

-- Full source-return bridge for the direct ordinary cell-free unit case.
-- The source itself identifies the actual terminal state and the exact
-- residual fuel. The local completion condition is attached to these
-- returned witnesses, not to a caller-selected event list or frame.
theorem actual_direct_inout_scalar_unit_return
    {c : PrepContext} {p : Prover} {fr : Frame} {writeFuel : Nat}
    (entryPlan : DirectEntryPlan c)
    (readPlan : InoutSourceReadPlan c p fr (allInoutPrepSlack c writeFuel))
    (pre : InoutAbsentPrePlan c) (preHook : InoutAcceptedPreHook c)
    (nonempty : 0<c.count) :
    ∃ prepared : PrepState,
      prepared.p=p ∧ prepared.fr=fr ∧
      (∀ i : UInt64, i<c.count → InoutSnapshotAt c p fr prepared i) ∧
      (∀ approved : Prover,
        «call_places$fuel» (m:=Option) (allInoutAdmissionFuel c writeFuel) c.a prepared.p prepared.fr
          c.passed prepared.old prepared.moved=some (true,approved) →
        ∃ ready : PrepState,
          ready.old=prepared.old ∧ ready.moved=prepared.moved ∧ ready.fr=fr ∧
          (∀ ret after out,
            «apply_function$fuel» (m:=Option) (entryFuel c (allInoutStartFuel c writeFuel+1))
              c.a p fr c.entry c.e c.f c.owner none c.depth=some (ret,after,out) →
            ret.kind≠5 →
            ∃ events tailFuel finalFr finalP,
              SourceTrace (preparedWritebackContext c ready) c.count writeFuel 0 ready.fr ready.p
                events (.tail tailFuel c.count finalFr finalP) ∧
              afterWriteback (preparedWritebackContext c ready) tailFuel finalFr finalP=some (ret,after,out) ∧
              events.length=c.count.toNat ∧
              (ScalarTailCompletion (preparedWritebackContext c ready) tailFuel finalFr finalP →
                ret=unit ∧ after=finalP ∧ out=events.foldl replayEventFrame fr))) := by
  obtain ⟨prepared,hp,hfr,snapshot,next⟩:=
    actual_direct_inout_known_return entryPlan readPlan pre preHook nonempty
  refine ⟨prepared,hp,hfr,snapshot,?_⟩
  intro approved accepted
  obtain ⟨ready,old,moved,frame,inv⟩:=next approved accepted
  refine ⟨ready,old,moved,frame,?_⟩
  intro ret after out run known
  obtain ⟨events,tailFuel,finalFr,finalP,trace,tailRun,count,finalFrame⟩:=inv ret after out run known
  refine ⟨events,tailFuel,finalFr,finalP,trace,tailRun,count,?_⟩
  intro tailPlan
  have actual:=actual_scalar_tail_return tailPlan tailRun
  have retEq := congrArg Prod.fst actual
  have afterEq := congrArg (fun t => t.2.1) actual
  have outEq : out=finalFr := congrArg (fun t => t.2.2) actual
  refine ⟨retEq,afterEq,?_⟩
  rw [outEq,finalFrame,frame]

end Vesper
#print axioms Vesper.actual_direct_inout_scalar_unit_return
