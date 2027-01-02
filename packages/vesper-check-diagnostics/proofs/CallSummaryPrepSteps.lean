import PrepTypeGuard
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def prepShape (c : PrepContext) (pm : ParamNode) := type_shape c.a (before c.a pm.ty)

structure PrepLookup (c : PrepContext) (i bound : UInt64) (s : PrepState) (n : Nat) (pm : ParamNode) (arg : ArgNode) : Prop where
  active : i<bound
  parameter : c.params[i.toNat]?=some pm
  argument : c.passed[i.toNat]?=some arg
  unpacking : «reaches_unpacking$fuel» (m:=Option) n c.a s.p arg.expr=some false

structure PrepEval (c : PrepContext) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (n : Nat) (v value : Val) (p1 p2 : Prover) (fr : Frame) : Prop where
  evaluate : «evaluate$fuel» (m:=Option) n c.a s.p s.fr c.entry arg.expr ((type_shape c.a (before c.a pm.ty))) c.depth=some (v,p1,fr)
  accepted : p1.declined=false
  settle : settle c.a p1 v (before c.a pm.ty) 0=(value,p2)

def ghostState (s : PrepState) (pm : ParamNode) : PrepState :=
  {s with old:=s.old.push ⟨pm.name,unit⟩}

def outState (s : PrepState) (i : UInt64) (pm : ParamNode) : PrepState :=
  {s with old:=s.old.push ⟨pm.name,unknown⟩,moved:=s.moved.setIfInBounds i.toNat true}

def inoutState (s : PrepState) (i : UInt64) (pm : ParamNode) (v : Val) : PrepState :=
  {s with writes:=true, old:=s.old.push ⟨pm.name,v⟩,moved:=s.moved.setIfInBounds i.toNat true}

def ordinaryState (s : PrepState) (i : UInt64) (pm : ParamNode) (v : Val) (p : Prover) (fr : Frame) : PrepState :=
  {s with fr:=fr,p:=p,old:=s.old.push ⟨pm.name,v⟩,moved:=s.moved.setIfInBounds i.toNat false}

theorem prep_ghost_step (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (h : PrepLookup c i bound s (n+7) pm arg)
    (he : erased c.a pm.ty=true)
    (ho : obligation_within c.a (expr_at c.a arg.expr).start (expr_at c.a arg.expr).end=false) :
    prepLoop c (n+13) i bound s=prepLoop c n (i+1) bound (ghostState s pm) := by
  rw [actual_prep_dispatch c (n+6) i bound s pm arg h.active h.parameter h.argument h.unpacking,
    actual_ghost_guard c (n+3) i bound s pm arg he ho, actual_ghost_end]
  rfl

theorem prep_out_step (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (h : PrepLookup c i bound s (n+27) pm arg)
    (he : erased c.a pm.ty=false) (hm : pm.pass=3) (ha : arg.pass=pm.pass)
    (hs : supported ((type_shape c.a (before c.a pm.ty)))=true) (hp : (pred_of c.a (before c.a pm.ty)).state=0) :
    prepLoop c (n+33) i bound s=prepLoop c n (i+1) bound (outState s i pm) := by
  rw [actual_prep_dispatch c (n+26) i bound s pm arg h.active h.parameter h.argument h.unpacking,
    actual_non_erased_dispatch c (n+24) i bound s pm arg he,
    actual_real_guard_matched c (n+6) i bound s pm arg hs ha (Or.inr (Or.inr (Or.inr hm))) (by intro k; simp [hm] at k),
    actual_out_guard c (n+3) i bound s pm arg _ hm hp, actual_out_end]
  rfl

theorem prep_inout_step (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (v : Val)
    (h : PrepLookup c i bound s (n+32) pm arg)
    (he : erased c.a pm.ty=false) (hm : pm.pass=1) (ha : arg.pass=pm.pass)
    (hs : supported ((type_shape c.a (before c.a pm.ty)))=true) (href : refined_update c.a pm.ty=false)
    (hr : «read_place$fuel» (m:=Option) (n+7) c.a s.p s.fr arg.expr=some v)
    (hc : compatible v ((type_shape c.a (before c.a pm.ty)))=true)
    (hg : «concrete$fuel» (m:=Option) (n+5) s.p v=some true) :
    prepLoop c (n+38) i bound s=prepLoop c n (i+1) bound (inoutState s i pm v) := by
  rw [actual_prep_dispatch c (n+31) i bound s pm arg h.active h.parameter h.argument h.unpacking,
    actual_non_erased_dispatch c (n+29) i bound s pm arg he,
    actual_real_guard_matched c (n+11) i bound s pm arg hs ha (Or.inr (Or.inl hm)) (fun _ => href),
    actual_nonout_guard c (n+9) i bound s pm arg _ (by simp [hm]),
    actual_inout_dispatch c (n+8) i bound s pm arg _ hm,
    actual_prep_inout_gate c (n+7) i bound s pm arg _ v hr,
    actual_prep_value_guard c (n+3) i bound {s with writes:=true} pm _ v hc hg,
    actual_value_end]
  simp [inoutState,hm]

theorem prep_ordinary_step (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (v value : Val) (p1 p2 : Prover) (fr : Frame)
    (h : PrepLookup c i bound s (n+34) pm arg)
    (he : erased c.a pm.ty=false) (hm : pm.pass=0 ∨ pm.pass=2) (ha : arg.pass=pm.pass)
    (hs : supported ((type_shape c.a (before c.a pm.ty)))=true)
    (ev : PrepEval c s pm arg (n+9) v value p1 p2 fr)
    (hc : compatible value ((type_shape c.a (before c.a pm.ty)))=true)
    (hg : «concrete$fuel» (m:=Option) (n+5) p2 value=some true) :
    prepLoop c (n+40) i bound s=prepLoop c n (i+1) bound (ordinaryState s i pm value p2 fr) := by
  have h1 : pm.pass≠1 := by rcases hm with h|h <;> simp [h]
  have h3 : pm.pass≠3 := by rcases hm with h|h <;> simp [h]
  have hall : pm.pass=0 ∨ pm.pass=1 ∨ pm.pass=2 ∨ pm.pass=3 := by
    rcases hm with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  rw [actual_prep_dispatch c (n+33) i bound s pm arg h.active h.parameter h.argument h.unpacking,
    actual_non_erased_dispatch c (n+31) i bound s pm arg he,
    actual_real_guard_matched c (n+13) i bound s pm arg hs ha hall (fun h => False.elim (h1 h)),
    actual_nonout_guard c (n+11) i bound s pm arg _ h3,
    actual_noninout_dispatch c (n+10) i bound s pm arg _ h1,
    actual_evaluated_prep c (n+7) i bound s pm arg _ v value p1 p2 fr ev.evaluate ev.accepted ev.settle,
    actual_prep_value_guard c (n+3) i bound {s with fr:=fr,p:=p2} pm _ value hc hg,
    actual_value_end]
  rcases hm with h|h <;> simp [ordinaryState,h]

theorem prep_unmarked_sink_step (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (v value : Val) (p1 p2 : Prover) (fr : Frame)
    (h : PrepLookup c i bound s (n+36) pm arg)
    (he : erased c.a pm.ty=false) (hm : pm.pass=2) (ha : arg.pass=0)
    (hs : supported ((type_shape c.a (before c.a pm.ty)))=true)
    (ev : PrepEval c s pm arg (n+9) v value p1 p2 fr)
    (hc : compatible value ((type_shape c.a (before c.a pm.ty)))=true)
    (hg : «concrete$fuel» (m:=Option) (n+5) p2 value=some true) :
    prepLoop c (n+42) i bound s=prepLoop c n (i+1) bound (ordinaryState s i pm value p2 fr) := by
  rw [actual_prep_dispatch c (n+35) i bound s pm arg h.active h.parameter h.argument h.unpacking,
    actual_non_erased_dispatch c (n+33) i bound s pm arg he,
    actual_real_guard_sink_unmarked c (n+13) i bound s pm arg hs hm ha,
    actual_nonout_guard c (n+11) i bound s pm arg _ (by simp [hm]),
    actual_noninout_dispatch c (n+10) i bound s pm arg _ (by simp [hm]),
    actual_evaluated_prep c (n+7) i bound s pm arg _ v value p1 p2 fr ev.evaluate ev.accepted ev.settle,
    actual_prep_value_guard c (n+3) i bound {s with fr:=fr,p:=p2} pm _ value hc hg,
    actual_value_end]
  simp [ordinaryState,hm]

end Vesper
#print axioms Vesper.prep_ghost_step
#print axioms Vesper.prep_out_step
#print axioms Vesper.prep_inout_step
#print axioms Vesper.prep_ordinary_step
#print axioms Vesper.prep_unmarked_sink_step
