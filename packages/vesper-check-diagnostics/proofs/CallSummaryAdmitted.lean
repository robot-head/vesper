import Hooks
namespace Vesper
set_option maxHeartbeats 200000
set_option maxRecDepth 12000

theorem actual_missing_argument (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (pm : ParamNode) (hi : i<bound)
    (hm : c.params[i.toNat]?=some pm) (ha : c.passed[i.toNat]?=Option.none)
    (herased : erased c.a pm.ty=false) (hmode : pm.pass=1 ∨ pm.pass=3) :
    writebackLoop c (n+11) i bound fr p=some (unknown,p,fr) := by
  rcases hmode with hmode|hmode
  · simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
      «$block_apply_function_177$fuel»,hm,«$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,
      herased,Bool.false_eq_true,ite_false,«$block_apply_function_184$fuel»,hmode,beq_self_eq_true,bne,
      Bool.not_true,Bool.false_eq_true,ite_false,«$block_apply_function_187$fuel»,
      «$block_apply_function_188$fuel»,«$block_apply_function_185$fuel»,Bool.false_eq_true,ite_false,
      «$block_apply_function_190$fuel»,«$block_apply_function_191$fuel»,ha,«$block_apply_function_195$fuel»]
    rfl
  · simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
      «$block_apply_function_177$fuel»,hm,«$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,
      herased,Bool.false_eq_true,ite_false,«$block_apply_function_184$fuel»,hmode,
      show ((3:UInt8)!=1)=true by decide, show ((3:UInt8)!=3)=false by decide,ite_true,ite_false,
      «$block_apply_function_186$fuel»,«$block_apply_function_188$fuel»,«$block_apply_function_185$fuel»,
      Bool.false_eq_true,ite_false,«$block_apply_function_190$fuel»,«$block_apply_function_191$fuel»,ha,
      «$block_apply_function_195$fuel»]
    rfl
#print axioms actual_missing_argument

theorem actual_write_mode (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (pm : ParamNode) (arg : ArgNode) (hi : i<bound)
    (hm : c.params[i.toNat]?=some pm) (ha : c.passed[i.toNat]?=some arg)
    (he : erased c.a pm.ty=false) (hmode : pm.pass=1 ∨ pm.pass=3) :
    writebackLoop c (n+11) i bound fr p=writebackResolve c n i bound pm arg fr p := by
  rcases hmode with h|h
  · exact writeback_inout_argument c n i bound fr p pm arg hi hm ha he h
  · exact writeback_mode_out_argument c n i bound fr p pm arg hi hm ha he h
#print axioms actual_write_mode

-- Actual postcondition check either invokes the same captured old
-- snapshot or takes the actual no-predicate branch; malformed stays refused.
inductive PostPass (c : WritebackContext) (pm : ParamNode) (fr : Frame)
    (renewed : Val) (p : Prover) : Prover → Prop where
  | present {post q}
      (hp : pred_of c.a (after c.a pm.ty)=post) (hs : post.state=1)
      (h : assume_pred c.a p fr.reach post renewed c.old=(true,q)) : PostPass c pm fr renewed p q
  | absent {post}
      (hp : pred_of c.a (after c.a pm.ty)=post) (h1 : post.state≠1) (h2 : post.state≠2) :
      PostPass c pm fr renewed p p

theorem actual_post_pass (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p q : Prover)
    (h : PostPass c pm fr renewed p q) :
    «$block_apply_function_202$fuel» (m:=Option) (n+6) i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p =
      «$block_apply_function_213$fuel» (m:=Option) n i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner q := by
  cases h with
  | present hp hs h =>
    rw [writeback_good_post_dispatch c (n+3) i bound slot pm steps renewed fr p _ hp hs]
    exact writeback_post_guard_pass c n i bound slot steps renewed fr p _ _ h
  | absent hp h1 h2 => exact actual_no_predicate_dispatch c n i bound slot pm steps renewed fr p _ hp h1 h2
#print axioms actual_post_pass

-- Full actual admitted source publication, for either writable mode.
theorem actual_publish_iteration (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed whole : Val) (holder : Local) (owed : Bool) (fr : Frame) (p p1 p2 p3 p4 p5 : Prover)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (hat : c.passed[i.toNat]?=some arg)
    (he : erased c.a pm.ty=false) (hmode : pm.pass=1 ∨ pm.pass=3)
    (hr : «place_root$fuel» (m:=Option) (n+22) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m:=Option) (n+22) fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1)) (hk : renewed.kind≠5)
    (ha : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2))
    (hp : PostPass c pm fr renewed p2 p3)
    (hinv : keeps_field_invariant c.a p3 fr.reach steps renewed c.e=(true,p4))
    (hholder : fr.locals[slot.toNat]?=some holder)
    (hu : «update$fuel» (m:=Option) (n+8) p4 holder.val steps 0 renewed=some (whole,p5))
    (hw : whole.kind≠5) (hd : «post_slot$fuel» (m:=Option) (n+4) p5 slot=some owed) :
    writebackLoop c (n+34) i bound fr p =
      writebackLoop c n (i+1) bound (publishedFrame fr slot holder whole) (dirtyAfter p5 owed) := by
  rw [actual_write_mode c (n+23) i bound fr p pm arg hi hm hat he hmode]
  rw [writeback_root_resolution c (n+22) i bound slot pm arg root steps renewed fr p p1 hr hl hf hk]
  change writebackGuards c (n+22) i bound slot pm steps renewed fr p1=_
  rw [writeback_fields_pass c (n+19) i bound slot pm steps renewed fr p1 p2 ha]
  rw [actual_post_pass c (n+13) i bound slot pm steps renewed fr p2 p3 hp]
  rw [writeback_field_invariant_pass c (n+11) i bound slot steps renewed fr p3 p4 hinv]
  exact writeback_publishes c n i bound slot steps renewed fr p4 p5 holder whole owed hholder hu hw hd
#print axioms actual_publish_iteration

theorem actual_post_refusal_iteration (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p p1 p2 p3 : Prover) (post : Pred)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (hat : c.passed[i.toNat]?=some arg)
    (he : erased c.a pm.ty=false) (hmode : pm.pass=1 ∨ pm.pass=3)
    (hr : «place_root$fuel» (m:=Option) (n+22) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m:=Option) (n+22) fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1)) (hk : renewed.kind≠5)
    (ha : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2))
    (hpost : pred_of c.a (after c.a pm.ty)=post) (hg : post.state=1)
    (hp : assume_pred c.a p2 fr.reach post renewed c.old=(false,p3)) :
    writebackLoop c (n+34) i bound fr p=some (unknown,p3,fr) := by
  rw [actual_write_mode c (n+23) i bound fr p pm arg hi hm hat he hmode]
  rw [writeback_root_resolution c (n+22) i bound slot pm arg root steps renewed fr p p1 hr hl hf hk]
  change writebackGuards c (n+22) i bound slot pm steps renewed fr p1=_
  rw [writeback_fields_pass c (n+19) i bound slot pm steps renewed fr p1 p2 ha]
  rw [writeback_good_post_dispatch c (n+16) i bound slot pm steps renewed fr p2 post hpost hg]
  exact writeback_post_guard_refuses c (n+13) i bound slot steps renewed fr p2 p3 post hp
#print axioms actual_post_refusal_iteration
end Vesper
