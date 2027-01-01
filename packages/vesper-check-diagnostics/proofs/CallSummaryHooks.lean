import Holder
namespace Vesper
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
-- Fresh descriptor refusal is a real emitted prefix return, not
-- a modification of the caller frame.
theorem actual_fresh_unknown (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p p1 : Prover)
    (hr : «place_root$fuel» (m := Option) (n+22) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m := Option) (n+22) fr.locals root=some slot)
    (hf : fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1))
    (hk : renewed.kind=5) :
    writebackResolve c (n+23) i bound pm arg fr p=some (unknown,p1,fr) := by
  simp only [writebackResolve,«$block_apply_function_193$fuel»]
  rw [show Array.emptyWithCapacity 0 = (#[] : Array Step) from rfl,hr]
  change (do
    let idx ← «lookup$fuel» (m := Option) (n+22) fr.locals root
    if (fresh_typed c.a p (before c.a pm.ty) 0).1.kind == 5 then
      «$block_apply_function_197$fuel» (m := Option) (n+22) i bound c.count c.old c.moved c.params c.passed pm steps idx
        (fresh_typed c.a p (before c.a pm.ty) 0).1 c.a c.e c.f fr c.owner (fresh_typed c.a p (before c.a pm.ty) 0).2
    else
      «$block_apply_function_198$fuel» (m := Option) (n+22) i bound c.count c.old c.moved c.params c.passed pm steps idx
        (fresh_typed c.a p (before c.a pm.ty) 0).1 c.a c.e c.f fr c.owner (fresh_typed c.a p (before c.a pm.ty) 0).2) = _
  rw [hl,hf]
  change (if renewed.kind == 5 then _ else _) = _
  rw [hk]
  rfl
#print axioms actual_fresh_unknown

theorem actual_fields_refuse (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover)
    (ha : assume_fields c.a p fr.reach renewed (before c.a pm.ty) 0=(false,p2)) :
    writebackGuards c (n+3) i bound slot pm steps renewed fr p=some (unknown,p2,fr) := by
  simp only [writebackGuards,«$block_apply_function_198$fuel»,ha]
  rfl
#print axioms actual_fields_refuse

theorem actual_no_predicate_dispatch (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover) (post : Pred)
    (hpost : pred_of c.a (after c.a pm.ty)=post) (h1 : post.state≠1) (h2 : post.state≠2) :
    «$block_apply_function_202$fuel» (m := Option) (n+6) i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p =
      «$block_apply_function_213$fuel» (m := Option) n i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p := by
  simp only [«$block_apply_function_202$fuel»,hpost,beq_iff_eq,h2,ite_false,
    «$block_apply_function_205$fuel»,«$block_apply_function_206$fuel»,h1,ite_false]
  rfl
#print axioms actual_no_predicate_dispatch

theorem actual_invariant_refuses (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p p2 : Prover)
    (hi : keeps_field_invariant c.a p fr.reach steps renewed c.e=(false,p2)) :
    «$block_apply_function_213$fuel» (m := Option) (n+2) i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p =
      some (unknown,p2,fr) := by
  simp only [«$block_apply_function_213$fuel»,hi]
  rfl
#print axioms actual_invariant_refuses

theorem actual_resolution_none_root (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (pm : ParamNode) (arg : ArgNode) (fr : Frame) (p : Prover)
    (hr : «place_root$fuel» (m := Option) (n+22) c.a arg.expr #[]=Option.none) :
    writebackResolve c (n+23) i bound pm arg fr p=Option.none := by
  simp only [writebackResolve,«$block_apply_function_193$fuel»]
  rw [show Array.emptyWithCapacity 0 = (#[] : Array Step) from rfl,hr]
  rfl
#print axioms actual_resolution_none_root

theorem actual_resolution_none_lookup (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (pm : ParamNode) (arg : ArgNode) (root : UInt32) (steps : Array Step) (fr : Frame) (p : Prover)
    (hr : «place_root$fuel» (m := Option) (n+22) c.a arg.expr #[]=some (root,steps))
    (hl : «lookup$fuel» (m := Option) (n+22) fr.locals root=Option.none) :
    writebackResolve c (n+23) i bound pm arg fr p=Option.none := by
  simp only [writebackResolve,«$block_apply_function_193$fuel»]
  rw [show Array.emptyWithCapacity 0 = (#[] : Array Step) from rfl,hr]
  change (do let idx ← «lookup$fuel» (m := Option) (n+22) fr.locals root; _) = _
  rw [hl]
  rfl
#print axioms actual_resolution_none_lookup

end Vesper
