import AllInoutPlan
import WritebackInverseOuter
namespace Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

-- A successful precheck changes only the prover, irrespective of which
-- accepted source predicate branch is traversed.
theorem precheck_trace_preserves_rows {c n i s final j out}
    (h : PrecheckTrace c n i s final j out) :
    out.old=s.old ∧ out.moved=s.moved ∧ out.writes=s.writes ∧ out.fr=s.fr := by
  induction h with
  | stop => exact ⟨rfl,rfl,rfl,rfl⟩
  | step step rest ih =>
    cases step <;> exact ih

-- Derive the exact old formal-name/value rows and admission gate from
-- successful pointwise actual reads. The accepted real call_places
-- observation is explicit; the subsequent source replay is an equality
-- of the actual original prepInit and original writeback invocation.
theorem all_inout_writeback_from_reads
    {c : PrepContext} {p : Prover} {fr : Frame} {writeFuel : Nat}
    (plan : InoutSourceReadPlan c p fr (allInoutPrepSlack c writeFuel))
    (pre : InoutAbsentPrePlan c)
    (preHook : InoutAcceptedPreHook c)
    (nonempty : 0<c.count) :
    ∃ prepared : PrepState,
      prepared.p=p ∧ prepared.fr=fr ∧ prepared.writes=true ∧
      (∀ i : UInt64, i<c.count → InoutSnapshotAt c p fr prepared i) ∧
      (∀ i : Nat, i<c.count.toNat → prepared.moved[i]?=some true) ∧
      prepared.old.size=c.count.toNat ∧
      (∀ approved : Prover,
        «call_places$fuel» (m:=Option) (allInoutAdmissionFuel c writeFuel) c.a prepared.p prepared.fr
          c.passed prepared.old prepared.moved=some (true,approved) →
        ∃ ready : PrepState,
          ready.old=prepared.old ∧ ready.moved=prepared.moved ∧ ready.fr=fr ∧
          prepInit c (allInoutStartFuel c writeFuel+1) fr p=
            writebackLoop (preparedWritebackContext c ready) writeFuel 0 c.count ready.fr ready.p) := by
  obtain ⟨prepared,first,hp,hfr,oldCount,_,read⟩:=
    build_all_inout_trace plan c.count.toNat 0 (initialPrep c fr p) (by simp) rfl rfl (by simp [initialPrep])
  have first' : PrepTrace c (allInoutStartFuel c writeFuel) 0 (initialPrep c fr p)
      (allInoutCheckFuel c writeFuel+2) c.count prepared := first
  have flags:=prep_trace_flags first' (init_prep_flags c fr p)
  obtain ⟨pm,arg,pmRead,argRead,notErased,mode,pass⟩:=inout_plan_rows plan (i:=0) nonempty
  have gate : prepared.writes=true :=
    prep_inout_gate_true flags (by simpa using UInt64.lt_iff_toNat_lt.mp nonempty) pmRead notErased mode
  refine ⟨prepared,hp,hfr,gate,fun i hi=>read i (by simp) hi,?_,oldCount,?_⟩
  · intro i hi
    have wi : i.toUInt64.toNat=i := by
      change i%2^64=i
      exact Nat.mod_eq_of_lt (Nat.lt_trans hi c.count.toNat_lt)
    have hit : i.toUInt64<c.count:=UInt64.lt_iff_toNat_lt.mpr (by rw [wi]; exact hi)
    obtain ⟨other,arg,otherRead,_,he,hm,_⟩:=inout_plan_rows plan hit
    rw [wi] at otherRead
    exact prep_publication_moved flags hi otherRead he (Or.inl hm)
  · intro approved accepted
    have second : RecheckTrace c (allInoutCheckFuel c writeFuel) 0 prepared
        (allInoutPreFuel c writeFuel+6) c.count prepared :=
      build_nonshared_recheck plan prepared (allInoutPreFuel c writeFuel+6)
        c.count.toNat 0 (by simp)
    obtain ⟨ready,third,oldEq,frameEq⟩:=
      build_absent_precheck plan pre preHook (writeFuel+2) c.count.toNat 0
        {prepared with p:=approved} (by simp) oldCount
    have third' : PrecheckTrace c (allInoutPreFuel c writeFuel) 0 {prepared with p:=approved}
        (writeFuel+2) c.count ready := third
    have rowsEq:=precheck_trace_preserves_rows third'
    refine ⟨ready,oldEq,rowsEq.2.1,frameEq.trans hfr,?_⟩
    calc
      prepInit c (allInoutStartFuel c writeFuel+1) fr p =
        recheckLoop c (allInoutCheckFuel c writeFuel) prepared :=
          actual_preparation_recheck first' (by simp)
      _ = recheckAt c (allInoutCheckFuel c writeFuel) 0 prepared := rfl
      _ = recheckAt c (allInoutPreFuel c writeFuel+6) c.count prepared := recheck_trace_replay second
      _ = precheckAt c (allInoutPreFuel c writeFuel) 0 {prepared with p:=approved} :=
          recheck_gate_accepted c _ _ prepared approved (by simp) gate accepted
      _ = precheckAt c (writeFuel+2) c.count ready := precheck_trace_replay third'
      _ = writebackLoop (preparedWritebackContext c ready) writeFuel 0 c.count ready.fr ready.p :=
          actual_precheck_exit c _ _ ready (by simp)

-- From the actual known returned value, invert the emitted writeback
-- execution: its exact ordered events and final pre-tail caller frame
-- are derived rather than supplied by the caller. The actual tail
-- continuation is retained, not asserted to preserve the frame.
theorem all_inout_known_return_from_reads
    {c : PrepContext} {p : Prover} {fr : Frame} {writeFuel : Nat}
    (plan : InoutSourceReadPlan c p fr (allInoutPrepSlack c writeFuel))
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
            prepInit c (allInoutStartFuel c writeFuel+1) fr p=some (ret,after,out) →
            ret.kind≠5 →
            ∃ events tailFuel finalFr finalP,
              SourceTrace (preparedWritebackContext c ready) c.count writeFuel 0 ready.fr ready.p
                events (.tail tailFuel c.count finalFr finalP) ∧
              afterWriteback (preparedWritebackContext c ready) tailFuel finalFr finalP=some (ret,after,out) ∧
              events.length=c.count.toNat ∧ finalFr=events.foldl replayEventFrame ready.fr)) := by
  obtain ⟨prepared,hp,hfr,_,snapshot,_,_,next⟩:=all_inout_writeback_from_reads plan pre preHook nonempty
  refine ⟨prepared,hp,hfr,snapshot,?_⟩
  intro approved accepted
  obtain ⟨ready,old,moved,frame,replay⟩:=next approved accepted
  refine ⟨ready,old,moved,frame,?_⟩
  intro ret after out run known
  rw [replay] at run
  obtain ⟨events,tailFuel,finalFr,finalP,trace,tailRun,count,finalFrame⟩:=
    actual_known_writeback_complete run known (by simp)
  exact ⟨events,tailFuel,finalFr,finalP,trace,tailRun,by simpa using count,finalFrame⟩

end Vesper
#print axioms Vesper.precheck_trace_preserves_rows
#print axioms Vesper.all_inout_writeback_from_reads
#print axioms Vesper.all_inout_known_return_from_reads
