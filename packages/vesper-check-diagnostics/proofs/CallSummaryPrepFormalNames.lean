import Recheck
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

-- Actual first-loop branches all append precisely the declared formal
-- name, including erased, out, inout and evaluated ordinary arguments.
theorem prep_step_named_old {c i bound s n m t} (h : PrepStep c i bound s n m t) :
    ∃ pm : ParamNode, ∃ l : Local, c.params[i.toNat]?=some pm ∧
      l.name=pm.name ∧ t.old=s.old.push l := by
  cases h with
  | ghost n pm arg h he ho => exact ⟨pm,⟨pm.name,unit⟩,h.parameter,rfl,rfl⟩
  | out n pm arg h he hm ha hs hp => exact ⟨pm,⟨pm.name,unknown⟩,h.parameter,rfl,rfl⟩
  | inout n pm arg v h he hm ha hs href hr hc hg =>
    exact ⟨pm,⟨pm.name,v⟩,h.parameter,rfl,rfl⟩
  | ordinary n pm arg v value p1 p2 fr h he hm ha hs ev hc hg =>
    exact ⟨pm,⟨pm.name,value⟩,h.parameter,rfl,rfl⟩
  | unmarkedSink n pm arg v value p1 p2 fr h he hm ha hs ev hc hg =>
    exact ⟨pm,⟨pm.name,value⟩,h.parameter,rfl,rfl⟩
#print axioms prep_step_named_old

def NamedOldPrefix (c : PrepContext) (i : UInt64) (s : PrepState) : Prop :=
  s.old.size=i.toNat ∧ ∀ j<i.toNat,
    (s.old[j]?.map Local.name)=(c.params[j]?.map ParamNode.name)

theorem initial_named_old (c : PrepContext) (fr : Frame) (p : Prover) :
    NamedOldPrefix c 0 (initialPrep c fr p) := by simp [NamedOldPrefix,initialPrep]
#print axioms initial_named_old

theorem named_old_step {c i s n m t} (h : PrepStep c i c.count s n m t)
    (prior : NamedOldPrefix c i s) : NamedOldPrefix c (i+1) t := by
  obtain ⟨pm,l,row,name,append⟩:=prep_step_named_old h
  have active: i<c.count:=(prep_step_effect h).1
  have next:=prep_index_succ active
  refine ⟨by rw [append,next,Array.size_push,prior.1],?_⟩
  intro j inside
  rw [next] at inside
  by_cases old:j<i.toNat
  · have hb:j<s.old.size:=by rw [prior.1]; exact old
    rw [append,Array.getElem?_push]
    simpa [hb,show j≠s.old.size by omega] using prior.2 j old
  · have hj:j=i.toNat:=by omega
    subst j
    rw [append,Array.getElem?_push,prior.1,row]
    simp [name]
#print axioms named_old_step

theorem named_old_trace {c n i s final j out} (trace : PrepTrace c n i s final j out)
    (prior : NamedOldPrefix c i s) : NamedOldPrefix c j out := by
  induction trace with
  | stop => exact prior
  | step step rest ih => exact ih (named_old_step step prior)
#print axioms named_old_trace

-- Actual rechecking preserves all formal names while allowing a
-- shared descriptor to renew. This does not prove that real
-- precondition solver callbacks preserve arbitrary state.
theorem rechecked_named_old
    {c startFuel checkFuel preFuel j k fr p prepared recheckedState}
    (first : PrepTrace c startFuel 0 (initialPrep c fr p) (checkFuel+2) j prepared)
    (firstDone : ¬j<c.count)
    (second : RecheckTrace c checkFuel 0 prepared (preFuel+6) k recheckedState) :
    ∀ i : UInt64, i<c.count → ∀ pm : ParamNode, c.params[i.toNat]?=some pm →
      ∀ row : Local, recheckedState.old[i.toNat]?=some row → row.name=pm.name := by
  intro i active pm parameter row old
  have named:=named_old_trace first (initial_named_old c fr p)
  obtain ⟨_,done,_⟩:=prep_complete_flags first firstDone
  have inside:i.toNat<j.toNat:=by rw [done]; exact UInt64.lt_iff_toNat_lt.mp active
  have h:=named.2 i.toNat inside
  rw [parameter] at h
  have recheck:=recheck_trace_metadata second
  have selected:=congrArg (fun a : Array UInt32=>a[i.toNat]?) recheck.oldNames
  simp only [Array.getElem?_map,old,Option.map_some] at selected
  rw [h] at selected
  exact Option.some.inj selected
#print axioms rechecked_named_old
end Vesper
