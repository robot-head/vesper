import PrepFlags
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

-- Exact same normal-emitted Summary Full blocks 121–145.
def recheckAt (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) :=
  «$block_apply_function_121$fuel» (m:=Option) n i c.count c.count s.old s.moved s.writes c.params c.passed c.a c.e c.f s.fr c.owner s.p

def rechecked (i : UInt64) (s : PrepState) (held : Local) (current : Val) : PrepState :=
  {s with old:=s.old.setIfInBounds i.toNat ⟨held.name,current⟩}

theorem unwrap_local_present (held fallback : Local) : «Option::unwrap_or» (some held) fallback=held := rfl

theorem recheck_nonshared_step (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (arg : ArgNode)
    (hi : i<c.count) (ha : c.passed[i.toNat]?=some arg) (hm : arg.pass≠0) :
    recheckAt c (n+9) i s=recheckAt c n (i+1) s := by
  simp only [recheckAt, «$block_apply_function_121$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_122$fuel»,ha,«$block_apply_function_125$fuel»,«$block_apply_function_124$fuel»,
    beq_iff_eq,hm,ite_false,«$block_apply_function_129$fuel»,Bool.false_eq_true,«$block_apply_function_130$fuel»,
    «$block_apply_function_132$fuel»,«$block_apply_function_133$fuel»,«$block_apply_function_145$fuel»]
  try rfl

theorem recheck_shared_unchanged_step (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (arg : ArgNode) (held : Local)
    (hi : i<c.count) (ha : c.passed[i.toNat]?=some arg) (ho : s.old[i.toNat]?=some held)
    (hm : arg.pass=0) (hc : «has_cell$fuel» (m:=Option) (n+4) s.p held.val 0=some false) :
    recheckAt c (n+9) i s=recheckAt c n (i+1) s := by
  simp only [recheckAt, «$block_apply_function_121$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_122$fuel»,ha,«$block_apply_function_125$fuel»,«$block_apply_function_124$fuel»,
    ho,unwrap_local_present,hm,beq_self_eq_true,«$block_apply_function_128$fuel»,hc,
    «$block_apply_function_130$fuel»,
    «$block_apply_function_132$fuel»,«$block_apply_function_133$fuel»,«$block_apply_function_145$fuel»]
  try rfl

theorem recheck_shared_renew_step (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (arg : ArgNode) (held : Local) (current : Val)
    (hi : i<c.count) (ha : c.passed[i.toNat]?=some arg) (ho : s.old[i.toNat]?=some held)
    (hb : i.toNat<s.old.size) (hm : arg.pass=0)
    (hc : «has_cell$fuel» (m:=Option) (n+10) s.p held.val 0=some true)
    (hr : «read_place$fuel» (m:=Option) (n+8) c.a s.p s.fr arg.expr=some current)
    (hk : current.kind≠5) (hs : current.kind=held.val.kind) :
    recheckAt c (n+15) i s=recheckAt c n (i+1) (rechecked i s held current) := by
  simp only [recheckAt, «$block_apply_function_121$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_122$fuel»,ha,«$block_apply_function_125$fuel»,«$block_apply_function_124$fuel»,
    ho,unwrap_local_present,hm,beq_self_eq_true,«$block_apply_function_128$fuel»,hc,
    «$block_apply_function_130$fuel»,«$block_apply_function_131$fuel»,hr,beq_iff_eq,ite_false,
    «$block_apply_function_135$fuel»,bne,Bool.not_true,Bool.false_eq_true,
    «$block_apply_function_136$fuel»,«$block_apply_function_138$fuel»,«$block_apply_function_139$fuel»,hb,
    «$block_apply_function_142$fuel»,«$block_apply_function_143$fuel»,
    «$block_apply_function_133$fuel»,«$block_apply_function_145$fuel»,rechecked]
  change (if current.kind=5 then _ else if (! (current.kind==held.val.kind))=true then _ else _) = _
  have hk' : held.val.kind≠5 := by rw [←hs]; exact hk
  simp only [hs,hk',ite_false,beq_self_eq_true,Bool.not_true,Bool.false_eq_true]

inductive RecheckStep (c : PrepContext) (i : UInt64) (s : PrepState) : Nat → Nat → PrepState → Prop where
  | nonshared (n) (arg : ArgNode)
      (hi : i<c.count) (ha : c.passed[i.toNat]?=some arg) (hm : arg.pass≠0) :
      RecheckStep c i s (n+9) n s
  | sharedUnchanged (n) (arg : ArgNode) (held : Local)
      (hi : i<c.count) (ha : c.passed[i.toNat]?=some arg) (ho : s.old[i.toNat]?=some held)
      (hm : arg.pass=0) (hc : «has_cell$fuel» (m:=Option) (n+4) s.p held.val 0=some false) :
      RecheckStep c i s (n+9) n s
  | sharedRenew (n) (arg : ArgNode) (held : Local) (current : Val)
      (hi : i<c.count) (ha : c.passed[i.toNat]?=some arg) (ho : s.old[i.toNat]?=some held)
      (hb : i.toNat<s.old.size) (hm : arg.pass=0)
      (hc : «has_cell$fuel» (m:=Option) (n+10) s.p held.val 0=some true)
      (hr : «read_place$fuel» (m:=Option) (n+8) c.a s.p s.fr arg.expr=some current)
      (hk : current.kind≠5) (hs : current.kind=held.val.kind) :
      RecheckStep c i s (n+15) n (rechecked i s held current)

theorem recheck_step_replay {c i s n m t} (h : RecheckStep c i s n m t) :
    recheckAt c n i s=recheckAt c m (i+1) t := by
  cases h
  · apply recheck_nonshared_step <;> assumption
  · apply recheck_shared_unchanged_step <;> assumption
  · apply recheck_shared_renew_step <;> assumption

structure RecheckMetadata (s t : PrepState) : Prop where
  oldCount : t.old.size=s.old.size
  oldNames : t.old.map Local.name=s.old.map Local.name
  moved : t.moved=s.moved
  gate : t.writes=s.writes
  caller : t.fr=s.fr
  prover : t.p=s.p

theorem recheck_meta_refl (s : PrepState) : RecheckMetadata s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recheck_meta_trans {s t u : PrepState} (a : RecheckMetadata s t) (b : RecheckMetadata t u) : RecheckMetadata s u :=
  ⟨b.oldCount.trans a.oldCount,b.oldNames.trans a.oldNames,b.moved.trans a.moved,b.gate.trans a.gate,b.caller.trans a.caller,b.prover.trans a.prover⟩

theorem recheck_renew_names (xs : Array Local) (i : Nat) (held : Local) (current : Val)
    (hb : i<xs.size) (ho : xs[i]?=some held) :
    (xs.setIfInBounds i ⟨held.name,current⟩).map Local.name=xs.map Local.name := by
  apply Array.ext
  · simp [Array.setIfInBounds,hb]
  · intro j hj hk
    by_cases he : j=i
    · subst j
      have hrow : xs[i]=held := by rw [Array.getElem?_eq_getElem hb] at ho; exact Option.some.inj ho
      simp [Array.setIfInBounds,hb,hrow]
    · simp [Array.setIfInBounds,hb,Array.getElem_set,Ne.symm he]

theorem recheck_step_metadata {c i s n m t} (h : RecheckStep c i s n m t) :
    RecheckMetadata s t := by
  cases h with
  | nonshared => exact recheck_meta_refl _
  | sharedUnchanged => exact recheck_meta_refl _
  | sharedRenew n arg held current hi ha ho hb hm hc hr hk hs =>
    exact ⟨by simp [rechecked,Array.setIfInBounds,hb],recheck_renew_names s.old i.toNat held current hb ho,rfl,rfl,rfl,rfl⟩

inductive RecheckTrace (c : PrepContext) : Nat → UInt64 → PrepState → Nat → UInt64 → PrepState → Prop where
  | stop (n i s) : RecheckTrace c n i s n i s
  | step {n m final i j s t out} :
      RecheckStep c i s n m t →
      RecheckTrace c m (i+1) t final j out →
      RecheckTrace c n i s final j out

theorem recheck_trace_replay {c n i s final j out} (h : RecheckTrace c n i s final j out) :
    recheckAt c n i s=recheckAt c final j out := by
  induction h with
  | stop => rfl
  | step step rest ih => exact (recheck_step_replay step).trans ih

theorem recheck_trace_metadata {c n i s final j out} (h : RecheckTrace c n i s final j out) :
    RecheckMetadata s out := by
  induction h with
  | stop => exact recheck_meta_refl _
  | step step rest ih => exact recheck_meta_trans (recheck_step_metadata step) ih

end Vesper
#print axioms Vesper.unwrap_local_present
#print axioms Vesper.recheck_nonshared_step
#print axioms Vesper.recheck_shared_unchanged_step
#print axioms Vesper.recheck_shared_renew_step
#print axioms Vesper.recheck_step_replay
#print axioms Vesper.recheck_meta_refl
#print axioms Vesper.recheck_meta_trans
#print axioms Vesper.recheck_renew_names
#print axioms Vesper.recheck_step_metadata
#print axioms Vesper.recheck_trace_replay
#print axioms Vesper.recheck_trace_metadata
