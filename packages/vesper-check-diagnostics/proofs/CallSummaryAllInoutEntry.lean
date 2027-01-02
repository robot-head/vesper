import AllInoutBoundary
namespace Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

-- The direct, receiver-free ordinary call entry envelope.
def entryParamLoop (c : PrepContext) (p : Prover) (fr : Frame)
    (fuel : Nat) (i : UInt64) (rows : Array ParamNode) :=
  «$block_apply_function_1$fuel» (m:=Option) fuel i (list_len c.a c.f.params) rows
    c.a c.depth c.e c.entry c.f fr c.owner p none

def entryArgLoop (c : PrepContext) (p : Prover) (fr : Frame)
    (fuel : Nat) (i : UInt64) (params : Array ParamNode) (rows : Array ArgNode) :=
  «$block_apply_function_25$fuel» (m:=Option) fuel i (list_len c.a c.e.c) params rows
    c.a c.depth c.e c.entry c.f fr c.owner p

def emittedParam (c : PrepContext) (i : UInt64) :=
  c.a.params[(UInt64.ofInt (Int.ofNat (list_at c.a c.f.params i).toNat)).toNat]?

def emittedArg (c : PrepContext) (i : UInt64) :=
  c.a.args[(UInt64.ofInt (Int.ofNat (list_at c.a c.e.c i).toNat)).toNat]?

theorem entry_param_step (c : PrepContext) (p : Prover) (fr : Frame)
    (n : Nat) (i : UInt64) (rows : Array ParamNode) (pm : ParamNode)
    (active : i<list_len c.a c.f.params) (read : emittedParam c i=some pm)
    (owner : c.owner=none) :
    entryParamLoop c p fr (n+11) i rows=entryParamLoop c p fr n (i+1) (rows.push pm) := by
  unfold emittedParam at read
  by_cases zero : i=0
  · subst i
    simp only [entryParamLoop,«$block_apply_function_1$fuel»,active,decide_true,ite_true,
      «$block_apply_function_2$fuel»,read,«$block_apply_function_5$fuel»,«$block_apply_function_4$fuel»,
      BEq.rfl,«$block_apply_function_8$fuel»,owner,bne_self_eq_false,«$block_apply_function_10$fuel»,
      Bool.false_eq_true,ite_false,«$block_apply_function_12$fuel»,«$block_apply_function_13$fuel»,
      «$block_apply_function_15$fuel»,«$block_apply_function_16$fuel»,«$block_apply_function_17$fuel»]
  · simp only [entryParamLoop,«$block_apply_function_1$fuel»,active,decide_true,ite_true,
      «$block_apply_function_2$fuel»,read,«$block_apply_function_5$fuel»,«$block_apply_function_4$fuel»,
      beq_iff_eq,zero,ite_false,«$block_apply_function_9$fuel»,«$block_apply_function_10$fuel»,
      Bool.false_eq_true,«$block_apply_function_12$fuel»,«$block_apply_function_13$fuel»,
      «$block_apply_function_15$fuel»,«$block_apply_function_16$fuel»,«$block_apply_function_17$fuel»]

theorem entry_arg_step (c : PrepContext) (p : Prover) (fr : Frame)
    (n : Nat) (i : UInt64) (params : Array ParamNode) (rows : Array ArgNode) (arg : ArgNode)
    (active : i<list_len c.a c.e.c) (read : emittedArg c i=some arg) :
    entryArgLoop c p fr (n+5) i params rows=entryArgLoop c p fr n (i+1) params (rows.push arg) := by
  unfold emittedArg at read
  simp only [entryArgLoop,«$block_apply_function_25$fuel»,active,decide_true,ite_true,
    «$block_apply_function_26$fuel»,read,«$block_apply_function_29$fuel»,«$block_apply_function_28$fuel»,
    «$block_apply_function_32$fuel»]

theorem entry_params_done (c : PrepContext) (p : Prover) (fr : Frame)
    (n : Nat) (i : UInt64) (rows : Array ParamNode)
    (done : ¬i<list_len c.a c.f.params) :
    entryParamLoop c p fr (n+4) i rows=entryArgLoop c p fr n 0 rows #[] := by
  simp only [entryParamLoop,«$block_apply_function_1$fuel»,done,decide_false, Bool.false_eq_true,ite_false,
    «$block_apply_function_3$fuel»,bne_self_eq_false,«$block_apply_function_19$fuel»,
    «$block_apply_function_20$fuel»,entryArgLoop]
  rfl

theorem entry_args_done (c : PrepContext) (p : Prover) (fr : Frame) (n : Nat)
    (done : ¬c.count<list_len c.a c.e.c)
    (generics : list_len c.a c.f.generics=0) (row : followed_row c.a c.f false=true)
    (params : c.params.size.toUInt64=c.count) (args : c.passed.size.toUInt64=c.count) :
    entryArgLoop c p fr (n+7) c.count c.params c.passed=prepInit c n fr p := by
  simp only [entryArgLoop,«$block_apply_function_25$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_27$fuel»,args,generics,bne_self_eq_false,«$block_apply_function_34$fuel»,row,
    Bool.not_true,«$block_apply_function_35$fuel»,«$block_apply_function_37$fuel»,params,
    «$block_apply_function_38$fuel»,«$block_apply_function_40$fuel»,prepInit]

theorem entry_start (c : PrepContext) (p : Prover) (fr : Frame) (n : Nat) :
    «apply_function$fuel» (m:=Option) (n+2) c.a p fr c.entry c.e c.f c.owner none c.depth=
      entryParamLoop c p fr n 0 #[] := by
  simp only [«apply_function$fuel»,«$block_apply_function_0$fuel»,entryParamLoop]
  rfl

end Vesper
#print axioms Vesper.entry_param_step
#print axioms Vesper.entry_arg_step
#print axioms Vesper.entry_params_done
#print axioms Vesper.entry_args_done
#print axioms Vesper.entry_start

namespace Vesper
-- Actual source list lookup sequence agrees with the declared rows; no
-- synthetic parameter/argument loop trace or indexed prefix is supplied.
structure DirectEntryPlan (c : PrepContext) : Prop where
  owner : c.owner=none
  paramCount : list_len c.a c.f.params=c.count
  argCount : list_len c.a c.e.c=c.count
  paramSize : c.params.size=c.count.toNat
  argSize : c.passed.size=c.count.toNat
  paramRead : ∀ i : UInt64, i<c.count → emittedParam c i=c.params[i.toNat]?
  argRead : ∀ i : UInt64, i<c.count → emittedArg c i=c.passed[i.toNat]?
  generics : list_len c.a c.f.generics=0
  row : followed_row c.a c.f false=true

theorem entry_param_rows {c : PrepContext} (plan : DirectEntryPlan c)
    (p : Prover) (fr : Frame) (tail : Nat) :
    ∀ (remaining : Nat) (i : UInt64), i.toNat+remaining=c.count.toNat →
    entryParamLoop c p fr (tail+11*remaining) i (c.params.extract 0 i.toNat)=
      entryParamLoop c p fr tail c.count c.params := by
  intro remaining
  induction remaining with
  | zero =>
    intro i bound
    have same:i=c.count:=UInt64.toNat_inj.mp (by simpa using bound)
    subst i
    simp [←plan.paramSize,Array.extract_size]
  | succ remaining ih =>
    intro i bound
    have active : i<c.count:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:=prep_index_succ active
    have inside : i.toNat<c.params.size := by rw [plan.paramSize]; exact UInt64.lt_iff_toNat_lt.mp active
    have actual : emittedParam c i=some c.params[i.toNat] :=
      (plan.paramRead i active).trans (Array.getElem?_eq_getElem inside)
    let n:=tail+11*remaining
    have here:=entry_param_step c p fr n i (c.params.extract 0 i.toNat) c.params[i.toNat]
      (by rw [plan.paramCount]; exact active) actual plan.owner
    have prefixRows : c.params.extract 0 (i+1).toNat=(c.params.extract 0 i.toNat).push c.params[i.toNat] := by
      rw [next,Array.extract_succ_right (by omega) inside]
    have rest:=ih (i+1) (by rw [next]; omega)
    rw [prefixRows] at rest
    simpa only [n,show tail+11*(remaining+1)=tail+11*remaining+11 by omega] using here.trans rest

theorem entry_arg_rows {c : PrepContext} (plan : DirectEntryPlan c)
    (p : Prover) (fr : Frame) (tail : Nat) :
    ∀ (remaining : Nat) (i : UInt64), i.toNat+remaining=c.count.toNat →
    entryArgLoop c p fr (tail+5*remaining) i c.params (c.passed.extract 0 i.toNat)=
      entryArgLoop c p fr tail c.count c.params c.passed := by
  intro remaining
  induction remaining with
  | zero =>
    intro i bound
    have same:i=c.count:=UInt64.toNat_inj.mp (by simpa using bound)
    subst i
    simp [←plan.argSize,Array.extract_size]
  | succ remaining ih =>
    intro i bound
    have active : i<c.count:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:=prep_index_succ active
    have inside : i.toNat<c.passed.size := by rw [plan.argSize]; exact UInt64.lt_iff_toNat_lt.mp active
    have actual : emittedArg c i=some c.passed[i.toNat] :=
      (plan.argRead i active).trans (Array.getElem?_eq_getElem inside)
    let n:=tail+5*remaining
    have here:=entry_arg_step c p fr n i c.params (c.passed.extract 0 i.toNat) c.passed[i.toNat]
      (by rw [plan.argCount]; exact active) actual
    have prefixRows : c.passed.extract 0 (i+1).toNat=(c.passed.extract 0 i.toNat).push c.passed[i.toNat] := by
      rw [next,Array.extract_succ_right (by omega) inside]
    have rest:=ih (i+1) (by rw [next]; omega)
    rw [prefixRows] at rest
    simpa only [n,show tail+5*(remaining+1)=tail+5*remaining+5 by omega] using here.trans rest

def entryFuel (c : PrepContext) (n : Nat) : Nat :=
  n+7+5*c.count.toNat+4+11*c.count.toNat+2

theorem actual_direct_entry {c : PrepContext} (plan : DirectEntryPlan c)
    (p : Prover) (fr : Frame) (n : Nat) :
    «apply_function$fuel» (m:=Option) (entryFuel c n) c.a p fr c.entry c.e c.f c.owner none c.depth=
      prepInit c n fr p := by
  have paramRows:=entry_param_rows plan p fr (n+7+5*c.count.toNat+4) c.count.toNat 0 (by simp)
  have argRows:=entry_arg_rows plan p fr (n+7) c.count.toNat 0 (by simp)
  simp only [UInt64.toNat_zero,Array.extract_zero] at paramRows argRows
  have paramCount:c.params.size.toUInt64=c.count := by rw [plan.paramSize]; simp
  have argCount:c.passed.size.toUInt64=c.count := by rw [plan.argSize]; simp
  unfold entryFuel
  rw [entry_start,paramRows,entry_params_done _ _ _ _ _ _ (by rw [plan.paramCount]; simp),
      argRows,entry_args_done c p fr n (by rw [plan.argCount]; simp) plan.generics plan.row paramCount argCount]

-- A malformed indexed declaration or argument aborts before admission.
theorem entry_missing_param (c : PrepContext) (p : Prover) (fr : Frame)
    (n : Nat) (i : UInt64) (rows : Array ParamNode)
    (active : i<list_len c.a c.f.params) (missing : emittedParam c i=Option.none) :
    entryParamLoop c p fr (n+3) i rows=some (unknown,p,fr) := by
  unfold emittedParam at missing
  simp only [entryParamLoop,«$block_apply_function_1$fuel»,active,decide_true,ite_true,
    «$block_apply_function_2$fuel»,missing,«$block_apply_function_6$fuel»]
  rfl

theorem entry_missing_arg (c : PrepContext) (p : Prover) (fr : Frame)
    (n : Nat) (i : UInt64) (params : Array ParamNode) (rows : Array ArgNode)
    (active : i<list_len c.a c.e.c) (missing : emittedArg c i=Option.none) :
    entryArgLoop c p fr (n+3) i params rows=some (unknown,p,fr) := by
  unfold emittedArg at missing
  simp only [entryArgLoop,«$block_apply_function_25$fuel»,active,decide_true,ite_true,
    «$block_apply_function_26$fuel»,missing,«$block_apply_function_30$fuel»]
  rfl

-- Join source-entry collection, actual pointwise snapshots, admission,
-- precheck, and known-return inversion. The actual terminal continuation
-- remains visible, and the complete pre-tail event list and final frame
-- are consequences of the full emitted function's known returned result.
theorem actual_direct_inout_known_return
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
              events.length=c.count.toNat ∧ finalFr=events.foldl replayEventFrame ready.fr)) := by
  obtain ⟨prepared,hp,hfr,snapshot,next⟩:=all_inout_known_return_from_reads readPlan pre preHook nonempty
  refine ⟨prepared,hp,hfr,snapshot,?_⟩
  intro approved accepted
  obtain ⟨ready,old,moved,frame,inv⟩:=next approved accepted
  refine ⟨ready,old,moved,frame,?_⟩
  intro ret after out run known
  rw [actual_direct_entry entryPlan p fr] at run
  exact inv ret after out run known

end Vesper
#print axioms Vesper.entry_param_rows
#print axioms Vesper.entry_arg_rows
#print axioms Vesper.actual_direct_entry
#print axioms Vesper.entry_missing_param
#print axioms Vesper.entry_missing_arg
#print axioms Vesper.actual_direct_inout_known_return
