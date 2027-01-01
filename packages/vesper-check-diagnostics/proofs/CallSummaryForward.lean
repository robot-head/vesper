import Admitted
namespace Vesper
set_option maxHeartbeats 200000
set_option maxRecDepth 12000

-- Actual admitted writable iteration. No final frame or whole-loop
-- equality is supplied; each field is an actual source cutpoint fact.
structure PublicationFacts (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) where
  pm : ParamNode
  arg : ArgNode
  root : UInt32
  steps : Array Step
  slot : UInt64
  renewed : Val
  whole : Val
  holder : Local
  owed : Bool
  p1 : Prover
  p2 : Prover
  p3 : Prover
  p4 : Prover
  p5 : Prover
  inRange : i<bound
  parameter : c.params[i.toNat]?=some pm
  argument : c.passed[i.toNat]?=some arg
  notErased : erased c.a pm.ty=false
  mode : pm.pass=1 ∨ pm.pass=3
  rootRead : «place_root$fuel» (m:=Option) (n+22) c.a arg.expr #[]=some (root,steps)
  slotRead : «lookup$fuel» (m:=Option) (n+22) fr.locals root=some slot
  freshRead : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1)
  freshKnown : renewed.kind≠5
  fieldRead : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2)
  postRead : PostPass c pm fr renewed p2 p3
  invariantRead : keeps_field_invariant c.a p3 fr.reach steps renewed c.e=(true,p4)
  holderRead : fr.locals[slot.toNat]?=some holder
  updateRead : «update$fuel» (m:=Option) (n+8) p4 holder.val steps 0 renewed=some (whole,p5)
  updateKnown : whole.kind≠5
  owedRead : «post_slot$fuel» (m:=Option) (n+4) p5 slot=some owed

def PublicationFacts.event {c n i bound fr p} (f : PublicationFacts c n i bound fr p) : WriteEvent :=
  .published i f.pm.pass f.root f.slot f.steps f.holder f.renewed f.whole f.owed

def PublicationFacts.frame {c n i bound fr p} (f : PublicationFacts c n i bound fr p) : Frame :=
  publishedFrame fr f.slot f.holder f.whole

def PublicationFacts.state {c n i bound fr p} (f : PublicationFacts c n i bound fr p) : Prover :=
  dirtyAfter f.p5 f.owed

theorem publication_replay {c n i bound fr p} (f : PublicationFacts c n i bound fr p) :
    writebackLoop c (n+34) i bound fr p =
      writebackLoop c n (i+1) bound f.frame f.state :=
  actual_publish_iteration c n i bound f.slot f.pm f.arg f.root f.steps f.renewed f.whole f.holder f.owed fr
    p f.p1 f.p2 f.p3 f.p4 f.p5 f.inRange f.parameter f.argument f.notErased f.mode f.rootRead f.slotRead
    f.freshRead f.freshKnown f.fieldRead f.postRead f.invariantRead f.holderRead f.updateRead f.updateKnown f.owedRead
#print axioms publication_replay

structure PostRefusalFacts (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) where
  pm : ParamNode
  arg : ArgNode
  root : UInt32
  steps : Array Step
  slot : UInt64
  renewed : Val
  p1 : Prover
  p2 : Prover
  p3 : Prover
  post : Pred
  inRange : i<bound
  parameter : c.params[i.toNat]?=some pm
  argument : c.passed[i.toNat]?=some arg
  notErased : erased c.a pm.ty=false
  mode : pm.pass=1 ∨ pm.pass=3
  rootRead : «place_root$fuel» (m:=Option) (n+22) c.a arg.expr #[]=some (root,steps)
  slotRead : «lookup$fuel» (m:=Option) (n+22) fr.locals root=some slot
  freshRead : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1)
  freshKnown : renewed.kind≠5
  fieldRead : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2)
  postRead : pred_of c.a (after c.a pm.ty)=post
  postPresent : post.state=1
  postFailed : assume_pred c.a p2 fr.reach post renewed c.old=(false,p3)

theorem post_refusal_replay {c n i bound fr p} (f : PostRefusalFacts c n i bound fr p) :
    writebackLoop c (n+34) i bound fr p=some (unknown,f.p3,fr) :=
  actual_post_refusal_iteration c n i bound f.slot f.pm f.arg f.root f.steps f.renewed fr p f.p1 f.p2 f.p3
    f.post f.inRange f.parameter f.argument f.notErased f.mode f.rootRead f.slotRead f.freshRead f.freshKnown
    f.fieldRead f.postRead f.postPresent f.postFailed
#print axioms post_refusal_replay

-- Each trace event has exact residual fuel and actual unchanged or
-- published frame. This is a forward admitted trace, not exhaustive.
inductive SourceNext (c : WritebackContext) (bound : UInt64) :
    Nat → UInt64 → Frame → Prover → Nat → WriteEvent → Frame → Prover → Prop where
  | ghost {n i fr p pm}
      (hi : i<bound) (hm : c.params[i.toNat]?=some pm)
      (he : erased c.a pm.ty=true) :
      SourceNext c bound (n+9) i fr p n (.skipped i pm.pass true) fr p
  | readonly {n i fr p pm}
      (hi : i<bound) (hm : c.params[i.toNat]?=some pm)
      (he : erased c.a pm.ty=false) (h1 : pm.pass≠1) (h3 : pm.pass≠3) :
      SourceNext c bound (n+11) i fr p n (.skipped i pm.pass false) fr p
  | publish {n i fr p} (f : PublicationFacts c n i bound fr p) :
      SourceNext c bound (n+34) i fr p n f.event f.frame f.state

theorem source_next_replay {c bound fuel i fr p remaining ev out q}
    (h : SourceNext c bound fuel i fr p remaining ev out q) :
    writebackLoop c fuel i bound fr p = writebackLoop c remaining (i+1) bound out q := by
  cases h with
  | ghost hi hm he => exact writeback_erased_skip _ _ _ _ _ _ _ hi hm he
  | readonly hi hm he h1 h3 => exact writeback_readonly_skip _ _ _ _ _ _ _ hi hm he h1 h3
  | publish f => exact publication_replay f
#print axioms source_next_replay

def WriteEvent.index : WriteEvent→UInt64
  | .skipped i _ _ => i
  | .published i _ _ _ _ _ _ _ _ => i

def WriteEvent.touches (j : Nat) : WriteEvent→Prop
  | .skipped .. => False
  | .published _ _ _ slot _ _ _ _ _ => slot.toNat=j

theorem source_next_metadata {c bound fuel i fr p remaining ev out q}
    (h : SourceNext c bound fuel i fr p remaining ev out q) :
    i<bound ∧ remaining<fuel ∧ ev.index=i ∧ out.locals.map Local.name=fr.locals.map Local.name ∧ out.reach=fr.reach := by
  cases h with
  | ghost hi hm he => exact ⟨hi,by omega,rfl,rfl,rfl⟩
  | readonly hi hm he h1 h3 => exact ⟨hi,by omega,rfl,rfl,rfl⟩
  | publish f => exact ⟨f.inRange,by omega,rfl,published_names _ _ _ _ f.holderRead,rfl⟩
#print axioms source_next_metadata

theorem source_next_other {c bound fuel i fr p remaining ev out q j}
    (h : SourceNext c bound fuel i fr p remaining ev out q) (hj : ¬ ev.touches j) :
    out.locals[j]?=fr.locals[j]? := by
  cases h with
  | ghost hi hm he => rfl
  | readonly hi hm he h1 h3 => rfl
  | publish f =>
    apply published_other
    exact fun h => hj h.symm
#print axioms source_next_other

inductive SourceTerminal where
  | tail (fuel : Nat) (index : UInt64) (fr : Frame) (p : Prover)
  | refusal (index : UInt64) (why : WriteRefusal) (fr : Frame) (p : Prover)

def SourceTerminal.index : SourceTerminal→UInt64
  | .tail _ i _ _ => i
  | .refusal i _ _ _ => i

def SourceTerminal.frame : SourceTerminal→Frame
  | .tail _ _ fr _ => fr
  | .refusal _ _ fr _ => fr

def sourceTerminalResult (c : WritebackContext) : SourceTerminal→Option (Val × Prover × Frame)
  | .tail fuel _ fr p => afterWriteback c fuel fr p
  | .refusal _ _ fr p => some (unknown,p,fr)

inductive SourceTrace (c : WritebackContext) (bound : UInt64) :
    Nat → UInt64 → Frame → Prover → List WriteEvent → SourceTerminal → Prop where
  | tail {n i fr p} (h : ¬ i<bound) :
      SourceTrace c bound (n+1) i fr p [] (.tail n i fr p)
  | missingParameter {n i fr p} (hi : i<bound) (hm : c.params[i.toNat]?=Option.none) :
      SourceTrace c bound (n+3) i fr p [] (.refusal i .missingParameter fr p)
  | missingArgument {n i fr p pm} (hi : i<bound) (hm : c.params[i.toNat]?=some pm)
      (ha : c.passed[i.toNat]?=Option.none) (he : erased c.a pm.ty=false) (hmode : pm.pass=1 ∨ pm.pass=3) :
      SourceTrace c bound (n+11) i fr p [] (.refusal i .missingArgument fr p)
  | postRefusal {n i fr p} (f : PostRefusalFacts c n i bound fr p) :
      SourceTrace c bound (n+34) i fr p [] (.refusal i .post fr f.p3)
  | next {fuel i fr p remaining ev next q events terminal}
      (h : SourceNext c bound fuel i fr p remaining ev next q)
      (rest : SourceTrace c bound remaining (i+1) next q events terminal) :
      SourceTrace c bound fuel i fr p (ev::events) terminal

theorem source_trace_replay {c bound fuel i fr p events terminal}
    (h : SourceTrace c bound fuel i fr p events terminal) :
    writebackLoop c fuel i bound fr p=sourceTerminalResult c terminal := by
  induction h with
  | tail he => exact writeback_exit _ _ _ _ _ _ he
  | missingParameter hi hm => exact writeback_no_parameter _ _ _ _ _ _ hi hm
  | missingArgument hi hm ha he hmode => exact actual_missing_argument _ _ _ _ _ _ _ hi hm ha he hmode
  | postRefusal f => exact post_refusal_replay f
  | next h rest ih => rw [source_next_replay h,ih]
#print axioms source_trace_replay

theorem source_trace_index_step (i bound : UInt64) (hi : i<bound) :
    (i+1).toNat=i.toNat+1 := by
  have hlt := UInt64.lt_iff_toNat_lt.mp hi
  have hb := bound.toNat_lt
  have hfit : i.toNat+1<2^64 := by omega
  simp [UInt64.toNat_add,Nat.mod_eq_of_lt hfit]
#print axioms source_trace_index_step

theorem source_trace_names_reach {c bound fuel i fr p events terminal}
    (h : SourceTrace c bound fuel i fr p events terminal) :
    terminal.frame.locals.map Local.name=fr.locals.map Local.name ∧ terminal.frame.reach=fr.reach := by
  induction h with
  | tail he => exact ⟨rfl,rfl⟩
  | missingParameter hi hm => exact ⟨rfl,rfl⟩
  | missingArgument hi hm ha he mode => exact ⟨rfl,rfl⟩
  | postRefusal f => exact ⟨rfl,rfl⟩
  | next h rest ih =>
    obtain ⟨_,_,_,hn,hr⟩ := source_next_metadata h
    exact ⟨ih.1.trans hn,ih.2.trans hr⟩
#print axioms source_trace_names_reach

theorem source_trace_other {c bound fuel i fr p events terminal j}
    (h : SourceTrace c bound fuel i fr p events terminal)
    (hj : ∀ ev ∈ events, ¬ ev.touches j) :
    terminal.frame.locals[j]?=fr.locals[j]? := by
  induction h with
  | tail he => rfl
  | missingParameter hi hm => rfl
  | missingArgument hi hm ha he mode => rfl
  | postRefusal f => rfl
  | @next fuel i fr p remaining ev next q events terminal h rest ih =>
    have hcur := source_next_other h (hj ev (by simp))
    have hrest := ih (fun e he => hj e (by simp [he]))
    exact hrest.trans hcur
#print axioms source_trace_other

theorem source_trace_order {c bound fuel i fr p events terminal}
    (h : SourceTrace c bound fuel i fr p events terminal) :
    ∀ j, ∀ hj : j<events.length, (events[j]'hj).index.toNat=i.toNat+j := by
  induction h with
  | tail he => intro j hj; simp at hj
  | missingParameter hi hm => intro j hj; simp at hj
  | missingArgument hi hm ha he mode => intro j hj; simp at hj
  | postRefusal f => intro j hj; simp at hj
  | @next fuel i fr p remaining ev next q events terminal h rest ih =>
    obtain ⟨hi,_,he,_,_⟩ := source_next_metadata h
    intro j hj
    cases j with
    | zero => simpa [he]
    | succ j =>
      have hh := ih j (by simpa using hj)
      rw [source_trace_index_step i bound hi] at hh
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using hh
#print axioms source_trace_order

theorem source_trace_count {c bound fuel i fr p events terminal}
    (h : SourceTrace c bound fuel i fr p events terminal) (hb : i≤bound) :
    terminal.index.toNat=i.toNat+events.length ∧ terminal.index≤bound := by
  induction h with
  | tail he => simp [SourceTerminal.index,hb]
  | missingParameter hi hm => simp [SourceTerminal.index,hb]
  | missingArgument hi hm ha he mode => simp [SourceTerminal.index,hb]
  | postRefusal f => simp [SourceTerminal.index,hb]
  | @next fuel i fr p remaining ev next q events terminal h rest ih =>
    have hi := (source_next_metadata h).1
    have hi' : i+1≤bound := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [source_trace_index_step i bound hi]
      exact UInt64.lt_iff_toNat_lt.mp hi
    obtain ⟨hc,hb'⟩ := ih hi'
    rw [source_trace_index_step i bound hi] at hc
    exact ⟨by simp only [List.length_cons]; omega,hb'⟩
#print axioms source_trace_count

def replayEventFrame (fr : Frame) : WriteEvent → Frame
  | .skipped .. => fr
  | .published _ _ _ slot _ holder _ whole _ => publishedFrame fr slot holder whole

theorem source_next_frame {c bound fuel i fr p remaining ev out q}
    (h : SourceNext c bound fuel i fr p remaining ev out q) :
    out=replayEventFrame fr ev := by cases h <;> rfl
#print axioms source_next_frame

theorem source_trace_frame {c bound fuel i fr p events terminal}
    (h : SourceTrace c bound fuel i fr p events terminal) :
    terminal.frame=events.foldl replayEventFrame fr := by
  induction h with
  | tail he => rfl
  | missingParameter hi hm => rfl
  | missingArgument hi hm ha he mode => rfl
  | postRefusal f => rfl
  | next h rest ih => rw [ih,source_next_frame h]; rfl
#print axioms source_trace_frame

def sourceTerminalBoundary (bound : UInt64) : SourceTerminal → Prop
  | .tail _ i _ _ => ¬ i<bound
  | .refusal i _ _ _ => i<bound

theorem source_trace_terminal_boundary {c bound fuel i fr p events terminal}
    (h : SourceTrace c bound fuel i fr p events terminal) :
    sourceTerminalBoundary bound terminal := by
  induction h with
  | tail hn => exact hn
  | missingParameter hi hm => exact hi
  | missingArgument hi hm ha he mode => exact hi
  | postRefusal f => exact f.inRange
  | next h rest ih => exact ih
#print axioms source_trace_terminal_boundary

theorem source_trace_tail_complete {c bound fuel i fr p events n last finalFrame finalP}
    (h : SourceTrace c bound fuel i fr p events (.tail n last finalFrame finalP))
    (hb : i≤bound) : last=bound ∧ events.length=bound.toNat-i.toNat := by
  have hcount := source_trace_count h hb
  have hstop : ¬ last<bound := source_trace_terminal_boundary h
  have hlast : last=bound := by
    apply UInt64.toNat_inj.mp
    have hle : last.toNat≤bound.toNat := UInt64.le_iff_toNat_le.mp hcount.2
    have hge : ¬ last.toNat<bound.toNat := by simpa [UInt64.lt_iff_toNat_lt] using hstop
    omega
  have hc := hcount.1
  change last.toNat=i.toNat+events.length at hc
  rw [hlast] at hc
  exact ⟨hlast,by omega⟩
#print axioms source_trace_tail_complete

theorem source_trace_refusal_preserves_prefix {c bound fuel i fr p events last why denied q}
    (h : SourceTrace c bound fuel i fr p events (.refusal last why denied q)) :
    writebackLoop c fuel i bound fr p=some (unknown,q,events.foldl replayEventFrame fr) ∧ last<bound := by
  have hrun := source_trace_replay h
  have hframe : denied=events.foldl replayEventFrame fr := source_trace_frame h
  exact ⟨by simpa [sourceTerminalResult,hframe] using hrun,source_trace_terminal_boundary h⟩
#print axioms source_trace_refusal_preserves_prefix
end Vesper
