import Full
namespace Vesper
structure WritebackContext where
  a : Ast
  e : ExprNode
  f : FnNode
  owner : UInt32
  count : UInt64
  old : Array Local
  moved : Array Bool
  params : Array ParamNode
  passed : Array ArgNode

def writebackLoop (c : WritebackContext) (n : Nat) (i bound : UInt64) (fr : Frame) (p : Prover) :=
  «$block_apply_function_176$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed c.a c.e c.f fr c.owner p

def writebackHolder (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (steps : Array Step) (slot : UInt64) (renewed : Val) (fr : Frame) (p : Prover) :=
  «$block_apply_function_217$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p

def publishedFrame (fr : Frame) (slot : UInt64) (holder : Local) (whole : Val) : Frame :=
  {fr with locals := fr.locals.setIfInBounds slot.toNat ⟨holder.name,whole⟩}

def dirtyAfter (p : Prover) (owed : Bool) : Prover := if owed then {p with dirty:=true} else p

theorem writeback_missing_holder (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover)
    (h : fr.locals[slot.toNat]?=Option.none) :
    writebackHolder c (n+2) i bound steps slot renewed fr p = some (unknown,p,fr) := by
  simp [writebackHolder,«$block_apply_function_217$fuel»,h,«$block_apply_function_221$fuel»]
#print axioms writeback_missing_holder

theorem writeback_unknown_update (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p after : Prover) (holder : Local) (whole : Val)
    (hl : fr.locals[slot.toNat]?=some holder)
    (hu : «update$fuel» (m := Option) (n+3) p holder.val steps 0 renewed=some (whole,after))
    (hk : whole.kind=5) :
    writebackHolder c (n+6) i bound steps slot renewed fr p = some (unknown,after,fr) := by
  simp [writebackHolder,«$block_apply_function_217$fuel»,hl,«$block_apply_function_220$fuel»,
    «$block_apply_function_219$fuel»,hu,hk,«$block_apply_function_223$fuel»,
    «$block_apply_function_225$fuel»,«$block_apply_function_226$fuel»]
#print axioms writeback_unknown_update

theorem writeback_publishes (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p after : Prover) (holder : Local) (whole : Val) (owed : Bool)
    (hl : fr.locals[slot.toNat]?=some holder)
    (hu : «update$fuel» (m := Option) (n+8) p holder.val steps 0 renewed=some (whole,after))
    (hk : whole.kind≠5)
    (hp : «post_slot$fuel» (m := Option) (n+4) after slot=some owed) :
    writebackHolder c (n+11) i bound steps slot renewed fr p =
      writebackLoop c n (i+1) bound (publishedFrame fr slot holder whole) (dirtyAfter after owed) := by
  have hi : slot.toNat<fr.locals.size := by
    by_cases hlt : slot.toNat<fr.locals.size
    · exact hlt
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt hlt)] at hl
  have hholder : fr.locals[slot.toNat]'hi=holder := by
    rw [Array.getElem?_eq_getElem hi] at hl
    exact Option.some.inj hl
  cases owed <;> simp [writebackHolder,«$block_apply_function_217$fuel»,«$block_apply_function_220$fuel»,
    «$block_apply_function_219$fuel»,hholder,hu,hk,«$block_apply_function_224$fuel»,hi,
    «$block_apply_function_225$fuel»,«$block_apply_function_227$fuel»,«$block_apply_function_228$fuel»,hp,
    «$block_apply_function_230$fuel»,«$block_apply_function_231$fuel»,«$block_apply_function_232$fuel»,
    «$block_apply_function_233$fuel»,«$block_apply_function_234$fuel»,writebackLoop,publishedFrame,dirtyAfter]
#print axioms writeback_publishes

theorem published_names (fr : Frame) (slot : UInt64) (holder : Local) (whole : Val)
    (hl : fr.locals[slot.toNat]?=some holder) :
    (publishedFrame fr slot holder whole).locals.map Local.name = fr.locals.map Local.name := by
  apply Array.ext
  · simp [publishedFrame]
  · intro i h1 h2
    simp only [publishedFrame,Array.getElem_map]
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i heq
      subst i
      have hhsize : slot.toNat<fr.locals.size := by simpa using h2
      have hh : fr.locals[slot.toNat]'hhsize=holder := by
        rw [Array.getElem?_eq_getElem hhsize] at hl; exact Option.some.inj hl
      simp [hh]
    · rfl
#print axioms published_names

theorem published_selected (fr : Frame) (slot : UInt64) (holder : Local) (whole : Val)
    (hl : fr.locals[slot.toNat]?=some holder) :
    (publishedFrame fr slot holder whole).locals[slot.toNat]?=some ⟨holder.name,whole⟩ := by
  have hi : slot.toNat<fr.locals.size := by
    by_cases hlt : slot.toNat<fr.locals.size
    · exact hlt
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt hlt)] at hl
  simp [publishedFrame,hi]
#print axioms published_selected

theorem published_other (fr : Frame) (slot : UInt64) (holder : Local) (whole : Val) (j : Nat)
    (hj : j≠slot.toNat) :
    (publishedFrame fr slot holder whole).locals[j]?=fr.locals[j]? := by simp [publishedFrame,Ne.symm hj]
#print axioms published_other
def writebackResolve (c : WritebackContext) (n : Nat) (i bound : UInt64) (pm : ParamNode)
    (arg : ArgNode) (fr : Frame) (p : Prover) :=
  «$block_apply_function_193$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed pm c.a c.e c.f fr c.owner p arg

theorem writeback_root_resolution (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p p1 : Prover)
    (hr : «place_root$fuel» (m := Option) n c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m := Option) n fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1))
    (hk : renewed.kind≠5) :
    writebackResolve c (n+1) i bound pm arg fr p =
      «$block_apply_function_198$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed
        pm steps slot renewed c.a c.e c.f fr c.owner p1 := by
  simp only [writebackResolve,«$block_apply_function_193$fuel»]
  rw [show Array.emptyWithCapacity 0 = (#[] : Array Step) from rfl, hr]
  change (do
    let idx ← «lookup$fuel» (m := Option) n fr.locals root
    if (fresh_typed c.a p (before c.a pm.ty) 0).1.kind == 5 then
      «$block_apply_function_197$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed pm steps idx
        (fresh_typed c.a p (before c.a pm.ty) 0).1 c.a c.e c.f fr c.owner (fresh_typed c.a p (before c.a pm.ty) 0).2
    else
      «$block_apply_function_198$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed pm steps idx
        (fresh_typed c.a p (before c.a pm.ty) 0).1 c.a c.e c.f fr c.owner (fresh_typed c.a p (before c.a pm.ty) 0).2) = _
  rw [hl,hf]
  change (if renewed.kind == 5 then _ else _) = _
  simp only [beq_iff_eq,hk,ite_false]
#print axioms writeback_root_resolution
def writebackGuards (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover) :=
  «$block_apply_function_198$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p

theorem writeback_fields_pass (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover)
    (ha : assume_fields c.a p fr.reach renewed (before c.a pm.ty) 0=(true,p2)) :
    writebackGuards c (n+3) i bound slot pm steps renewed fr p =
      «$block_apply_function_202$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p2 := by
  simp only [writebackGuards,«$block_apply_function_198$fuel»,ha]
  rfl
#print axioms writeback_fields_pass

theorem writeback_bad_post_refuses (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover) (post : Pred)
    (hpost : pred_of c.a (after c.a pm.ty)=post) (hbad : post.state=2) :
    «$block_apply_function_202$fuel» (m := Option) (n+2) i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p =some (unknown,p,fr) := by
  simp only [«$block_apply_function_202$fuel»,hpost,hbad]
  rfl
#print axioms writeback_bad_post_refuses

theorem writeback_post_guard_calls_old (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover) (post : Pred) (ok : Bool)
    (hp : assume_pred c.a p fr.reach post renewed c.old=(ok,p2)) :
    «$block_apply_function_208$fuel» (m := Option) (n+1) i bound c.count c.old c.moved c.params c.passed steps slot renewed post c.a c.e c.f fr c.owner p =
      «$block_apply_function_210$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p2 (!ok) := by
  simp only [«$block_apply_function_208$fuel»,hp]
#print axioms writeback_post_guard_calls_old

theorem writeback_post_guard_refuses (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover) (post : Pred)
    (hp : assume_pred c.a p fr.reach post renewed c.old=(false,p2)) :
    «$block_apply_function_208$fuel» (m := Option) (n+3) i bound c.count c.old c.moved c.params c.passed steps slot renewed post c.a c.e c.f fr c.owner p = some (unknown,p2,fr) := by
  rw [writeback_post_guard_calls_old c (n+2) i bound slot steps renewed fr p p2 post false hp]
  rfl
#print axioms writeback_post_guard_refuses

theorem writeback_field_invariant_pass (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover)
    (hi : keeps_field_invariant c.a p fr.reach steps renewed c.e=(true,p2)) :
    «$block_apply_function_213$fuel» (m := Option) (n+2) i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p =
      writebackHolder c n i bound steps slot renewed fr p2 := by
  simp only [«$block_apply_function_213$fuel»,hi]
  rfl
#print axioms writeback_field_invariant_pass
theorem writeback_good_post_dispatch (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover) (post : Pred)
    (hpost : pred_of c.a (after c.a pm.ty)=post) (hgood : post.state=1) :
    «$block_apply_function_202$fuel» (m := Option) (n+3) i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p =
      «$block_apply_function_208$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed steps slot renewed post c.a c.e c.f fr c.owner p := by
  simp only [«$block_apply_function_202$fuel»,hpost,beq_iff_eq,show (1:UInt64)≠2 by decide,ite_false,
    «$block_apply_function_205$fuel»,«$block_apply_function_206$fuel»,hgood,ite_true]
#print axioms writeback_good_post_dispatch

theorem writeback_post_guard_pass (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover) (post : Pred)
    (hp : assume_pred c.a p fr.reach post renewed c.old=(true,p2)) :
    «$block_apply_function_208$fuel» (m := Option) (n+3) i bound c.count c.old c.moved c.params c.passed steps slot renewed post c.a c.e c.f fr c.owner p =
      «$block_apply_function_213$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p2 := by
  rw [writeback_post_guard_calls_old c (n+2) i bound slot steps renewed fr p p2 post true hp]
  rfl
#print axioms writeback_post_guard_pass

theorem writeback_resolved_post (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p p1 p2 p3 p4 : Prover) (post : Pred)
    (hr : «place_root$fuel» (m := Option) (n+11) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m := Option) (n+11) fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1))
    (hk : renewed.kind≠5)
    (ha : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2))
    (hpost : pred_of c.a (after c.a pm.ty)=post)
    (hgood : post.state=1)
    (hp : assume_pred c.a p2 fr.reach post renewed c.old=(true,p3))
    (hi : keeps_field_invariant c.a p3 fr.reach steps renewed c.e=(true,p4)) :
    writebackResolve c (n+12) i bound pm arg fr p =
      writebackHolder c n i bound steps slot renewed fr p4 := by
  rw [writeback_root_resolution c (n+11) i bound slot pm arg root steps renewed fr p p1 hr hl hf hk]
  change writebackGuards c (n+11) i bound slot pm steps renewed fr p1 = _
  rw [writeback_fields_pass c (n+8) i bound slot pm steps renewed fr p1 p2 ha]
  rw [writeback_good_post_dispatch c (n+5) i bound slot pm steps renewed fr p2 post hpost hgood]
  rw [writeback_post_guard_pass c (n+2) i bound slot steps renewed fr p2 p3 post hp]
  exact writeback_field_invariant_pass c n i bound slot steps renewed fr p3 p4 hi
#print axioms writeback_resolved_post

theorem writeback_actual_post_publication (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p p1 p2 p3 p4 p5 : Prover) (post : Pred)
    (holder : Local) (whole : Val) (owed : Bool)
    (hr : «place_root$fuel» (m := Option) (n+22) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m := Option) (n+22) fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1))
    (hk : renewed.kind≠5)
    (ha : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2))
    (hpost : pred_of c.a (after c.a pm.ty)=post)
    (hgood : post.state=1)
    (hp : assume_pred c.a p2 fr.reach post renewed c.old=(true,p3))
    (hi : keeps_field_invariant c.a p3 fr.reach steps renewed c.e=(true,p4))
    (hholder : fr.locals[slot.toNat]?=some holder)
    (hu : «update$fuel» (m := Option) (n+8) p4 holder.val steps 0 renewed=some (whole,p5))
    (hw : whole.kind≠5)
    (hd : «post_slot$fuel» (m := Option) (n+4) p5 slot=some owed) :
    writebackResolve c (n+23) i bound pm arg fr p =
      writebackLoop c n (i+1) bound (publishedFrame fr slot holder whole) (dirtyAfter p5 owed) := by
  rw [writeback_resolved_post c (n+11) i bound slot pm arg root steps renewed fr p p1 p2 p3 p4 post hr hl hf hk ha hpost hgood hp hi]
  exact writeback_publishes c n i bound slot steps renewed fr p4 p5 holder whole owed hholder hu hw hd
#print axioms writeback_actual_post_publication
theorem writeback_inout_argument (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (pm : ParamNode) (arg : ArgNode)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (ha : c.passed[i.toNat]?=some arg)
    (herased : erased c.a pm.ty=false) (hmode : pm.pass=1) :
    writebackLoop c (n+11) i bound fr p =writebackResolve c n i bound pm arg fr p := by
  simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_177$fuel»,hm,«$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,
    herased,Bool.false_eq_true,ite_false,«$block_apply_function_184$fuel»,hmode,beq_self_eq_true,
    bne, Bool.not_true, Bool.false_eq_true,ite_false,«$block_apply_function_187$fuel»,
    «$block_apply_function_188$fuel»,«$block_apply_function_185$fuel»,Bool.false_eq_true,ite_false,
    «$block_apply_function_190$fuel»,«$block_apply_function_191$fuel»,ha,«$block_apply_function_194$fuel»,writebackResolve]
#print axioms writeback_inout_argument
theorem writeback_actual_inout_iteration (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p p1 p2 p3 p4 p5 : Prover) (post : Pred)
    (holder : Local) (whole : Val) (owed : Bool)
    (hidx : i<bound) (hpm : c.params[i.toNat]?=some pm) (harg : c.passed[i.toNat]?=some arg)
    (herased : erased c.a pm.ty=false) (hmode : pm.pass=1)
    (hr : «place_root$fuel» (m := Option) (n+22) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m := Option) (n+22) fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1))
    (hk : renewed.kind≠5)
    (ha : assume_fields c.a p1 fr.reach renewed (before c.a pm.ty) 0=(true,p2))
    (hpost : pred_of c.a (after c.a pm.ty)=post)
    (hgood : post.state=1)
    (hp : assume_pred c.a p2 fr.reach post renewed c.old=(true,p3))
    (hi : keeps_field_invariant c.a p3 fr.reach steps renewed c.e=(true,p4))
    (hholder : fr.locals[slot.toNat]?=some holder)
    (hu : «update$fuel» (m := Option) (n+8) p4 holder.val steps 0 renewed=some (whole,p5))
    (hw : whole.kind≠5)
    (hd : «post_slot$fuel» (m := Option) (n+4) p5 slot=some owed) :
    writebackLoop c (n+34) i bound fr p =
      writebackLoop c n (i+1) bound (publishedFrame fr slot holder whole) (dirtyAfter p5 owed) := by
  rw [writeback_inout_argument c (n+23) i bound fr p pm arg hidx hpm harg herased hmode]
  exact writeback_actual_post_publication c n i bound slot pm arg root steps renewed fr p p1 p2 p3 p4 p5 post holder whole owed hr hl hf hk ha hpost hgood hp hi hholder hu hw hd
#print axioms writeback_actual_inout_iteration
end Vesper
