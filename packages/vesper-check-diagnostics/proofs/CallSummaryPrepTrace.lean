import PrepSteps
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

inductive PrepStep (c : PrepContext) (i bound : UInt64) (s : PrepState) : Nat → Nat → PrepState → Prop where
  | ghost (n) (pm : ParamNode) (arg : ArgNode)
      (h : PrepLookup c i bound s (n+7) pm arg)
      (he : erased c.a pm.ty=true)
      (ho : obligation_within c.a (expr_at c.a arg.expr).start (expr_at c.a arg.expr).end=false) :
      PrepStep c i bound s (n+13) n (ghostState s pm)
  | out (n) (pm : ParamNode) (arg : ArgNode)
      (h : PrepLookup c i bound s (n+27) pm arg)
      (he : erased c.a pm.ty=false) (hm : pm.pass=3) (ha : arg.pass=pm.pass)
      (hs : supported (prepShape c pm)=true) (hp : (pred_of c.a (before c.a pm.ty)).state=0) :
      PrepStep c i bound s (n+33) n (outState s i pm)
  | inout (n) (pm : ParamNode) (arg : ArgNode) (v : Val)
      (h : PrepLookup c i bound s (n+32) pm arg)
      (he : erased c.a pm.ty=false) (hm : pm.pass=1) (ha : arg.pass=pm.pass)
      (hs : supported (prepShape c pm)=true) (href : refined_update c.a pm.ty=false)
      (hr : «read_place$fuel» (m:=Option) (n+7) c.a s.p s.fr arg.expr=some v)
      (hc : compatible v (prepShape c pm)=true)
      (hg : «concrete$fuel» (m:=Option) (n+5) s.p v=some true) :
      PrepStep c i bound s (n+38) n (inoutState s i pm v)
  | ordinary (n) (pm : ParamNode) (arg : ArgNode)
      (v value : Val) (p1 p2 : Prover) (fr : Frame)
      (h : PrepLookup c i bound s (n+34) pm arg)
      (he : erased c.a pm.ty=false) (hm : pm.pass=0 ∨ pm.pass=2) (ha : arg.pass=pm.pass)
      (hs : supported (prepShape c pm)=true)
      (ev : PrepEval c s pm arg (n+9) v value p1 p2 fr)
      (hc : compatible value (prepShape c pm)=true)
      (hg : «concrete$fuel» (m:=Option) (n+5) p2 value=some true) :
      PrepStep c i bound s (n+40) n (ordinaryState s i pm value p2 fr)
  | unmarkedSink (n) (pm : ParamNode) (arg : ArgNode)
      (v value : Val) (p1 p2 : Prover) (fr : Frame)
      (h : PrepLookup c i bound s (n+36) pm arg)
      (he : erased c.a pm.ty=false) (hm : pm.pass=2) (ha : arg.pass=0)
      (hs : supported (prepShape c pm)=true)
      (ev : PrepEval c s pm arg (n+9) v value p1 p2 fr)
      (hc : compatible value (prepShape c pm)=true)
      (hg : «concrete$fuel» (m:=Option) (n+5) p2 value=some true) :
      PrepStep c i bound s (n+42) n (ordinaryState s i pm value p2 fr)

theorem prep_step_replay {c i bound s n m t} (h : PrepStep c i bound s n m t) :
    prepLoop c n i bound s=prepLoop c m (i+1) bound t := by
  cases h
  · apply prep_ghost_step <;> assumption
  · apply prep_out_step <;> assumption
  · apply prep_inout_step <;> assumption
  · apply prep_ordinary_step <;> assumption
  · apply prep_unmarked_sink_step <;> assumption

def prepBit (c : PrepContext) (pm : ParamNode) : Bool :=
  !erased c.a pm.ty && ((pm.pass==1)||(pm.pass==3))

def prepGate (c : PrepContext) (pm : ParamNode) : Bool :=
  !erased c.a pm.ty && (pm.pass==1)

-- Source branch classification is a consequence of the guards and exact state constructor.
theorem prep_step_effect {c i bound s n m t} (h : PrepStep c i bound s n m t) :
    i<bound ∧ ∃ pm : ParamNode, c.params[i.toNat]?=some pm ∧
      t.old.size=s.old.size+1 ∧
      t.writes=(s.writes || prepGate c pm) ∧
      t.moved=(if erased c.a pm.ty then s.moved else s.moved.setIfInBounds i.toNat (prepBit c pm)) := by
  cases h with
  | ghost n pm arg h he ho =>
    exact ⟨h.active,pm,h.parameter,by simp [ghostState],by simp [ghostState,prepGate,he],by simp [ghostState,he]⟩
  | out n pm arg h he hm ha hs hp =>
    exact ⟨h.active,pm,h.parameter,by simp [outState],by simp [outState,prepGate,he,hm],by simp [outState,prepBit,he,hm]⟩
  | inout n pm arg v h he hm ha hs href hr hc hg =>
    exact ⟨h.active,pm,h.parameter,by simp [inoutState],by simp [inoutState,prepGate,he,hm],by simp [inoutState,prepBit,he,hm]⟩
  | ordinary n pm arg v value p1 p2 fr h he hm ha hs ev hc hg =>
    refine ⟨h.active,pm,h.parameter,by simp [ordinaryState],?_,?_⟩
    · rcases hm with h|h <;> simp [ordinaryState,prepGate,he,h]
    · rcases hm with h|h <;> simp [ordinaryState,prepBit,he,h]
  | unmarkedSink n pm arg v value p1 p2 fr h he hm ha hs ev hc hg =>
    exact ⟨h.active,pm,h.parameter,by simp [ordinaryState],by simp [ordinaryState,prepGate,he,hm],by simp [ordinaryState,prepBit,he,hm]⟩

-- Exact finite trace of admitted original loop branches. Terminal is the
-- original recheck block with the resulting state, not an assumed final result.
inductive PrepTrace (c : PrepContext) : Nat → UInt64 → PrepState → Nat → UInt64 → PrepState → Prop where
  | stop (n i s) : PrepTrace c n i s n i s
  | step {n m final i j s t out} :
    PrepStep c i c.count s n m t →
    PrepTrace c m (i+1) t final j out →
    PrepTrace c n i s final j out

theorem prep_trace_replay {c n i s final j out} (h : PrepTrace c n i s final j out) :
    prepLoop c n i c.count s=prepLoop c final j c.count out := by
  induction h with
  | stop => rfl
  | step next rest ih => exact (prep_step_replay next).trans ih

def initialPrep (c : PrepContext) (fr : Frame) (p : Prover) : PrepState :=
  ⟨#[],Array.replicate c.count.toNat false,false,fr,p⟩

theorem actual_preparation_recheck {c n final j fr p out}
    (trace : PrepTrace c n 0 (initialPrep c fr p) (final+2) j out)
    (done : ¬j<c.count) :
    prepInit c (n+1) fr p=recheckLoop c final out := by
  rw [actual_prep_init, ← show initialPrep c fr p=⟨#[],Array.replicate c.count.toNat false,false,fr,p⟩ from rfl,
    prep_trace_replay trace,actual_prep_exit c final j c.count out done]

end Vesper
#print axioms Vesper.prep_step_replay
#print axioms Vesper.prep_step_effect
#print axioms Vesper.prep_trace_replay
#print axioms Vesper.actual_preparation_recheck
