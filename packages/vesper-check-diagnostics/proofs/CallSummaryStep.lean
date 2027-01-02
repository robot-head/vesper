import Symbolic
namespace Vesper

inductive WriteRefusal where
  | missingParameter | missingArgument | freshUnknown | fields | malformedPost
  | post | fieldInvariant | missingHolder | updateUnknown
  deriving Repr, DecidableEq

inductive WriteEvent where
  | skipped (index : UInt64) (mode : UInt8) (erased : Bool)
  | published (index : UInt64) (mode : UInt8) (root : UInt32) (slot : UInt64)
      (steps : Array Step) (holder : Local) (renewed whole : Val) (owed : Bool)

inductive WriteDecision where
  | next (fuel : Nat) (event : WriteEvent) (fr : Frame) (p : Prover)
  | refuse (why : WriteRefusal) (fr : Frame) (p : Prover)

def continueWrite (c : WritebackContext) (i bound : UInt64) (d : WriteDecision) :
    Option (Val × Prover × Frame) :=
  match d with
  | .next fuel _ fr p => writebackLoop c fuel (i+1) bound fr p
  | .refuse _ fr p => some (unknown,p,fr)

-- The exact remaining fuel of block 217 is n+11. This is a cutpoint
-- semantics of the original holder/recursive update/publication blocks.
def decideHolder (n : Nat) (i : UInt64) (mode : UInt8) (root : UInt32)
    (steps : Array Step) (slot : UInt64) (renewed : Val) (fr : Frame) (p : Prover) :
    Option WriteDecision :=
  match fr.locals[slot.toNat]? with
  | Option.none => some (.refuse .missingHolder fr p)
  | some holder =>
    match «update$fuel» (m := Option) (n+8) p holder.val steps 0 renewed with
    | Option.none => Option.none
    | some (whole,p1) =>
      if whole.kind == 5 then some (.refuse .updateUnknown fr p1)
      else match «post_slot$fuel» (m := Option) (n+4) p1 slot with
      | Option.none => Option.none
      | some owed => some (.next n (.published i mode root slot steps holder renewed whole owed)
          (publishedFrame fr slot holder whole) (dirtyAfter p1 owed))

def afterWriteback (c : WritebackContext) (fuel : Nat) (fr : Frame) (p : Prover) :
    Option (Val × Prover × Frame) :=
  «$block_apply_function_178$fuel» (m := Option) fuel c.count c.old c.moved c.passed c.a c.f fr c.owner p

theorem writeback_exit (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (h : ¬ i<bound) :
    writebackLoop c (n+1) i bound fr p =afterWriteback c n fr p := by
  simp only [writebackLoop,«$block_apply_function_176$fuel»,h,decide_false,Bool.false_eq_true,ite_false,afterWriteback]
#print axioms writeback_exit

theorem writeback_mode_out_argument (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (pm : ParamNode) (arg : ArgNode)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (ha : c.passed[i.toNat]?=some arg)
    (herased : erased c.a pm.ty=false) (hmode : pm.pass=3) :
    writebackLoop c (n+11) i bound fr p =writebackResolve c n i bound pm arg fr p := by
  simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_177$fuel»,hm,«$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,
    herased,Bool.false_eq_true,ite_false,«$block_apply_function_184$fuel»,hmode,
    show ((3:UInt8)!=1)=true by decide,show ((3:UInt8)!=3)=false by decide,
    Bool.not_false,Bool.not_true,ite_true,ite_false,«$block_apply_function_186$fuel»,
    «$block_apply_function_188$fuel»,«$block_apply_function_185$fuel»,Bool.false_eq_true,ite_false,
    «$block_apply_function_190$fuel»,«$block_apply_function_191$fuel»,ha,«$block_apply_function_194$fuel»,writebackResolve]
#print axioms writeback_mode_out_argument

theorem writeback_erased_skip (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (pm : ParamNode)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (herased : erased c.a pm.ty=true) :
    writebackLoop c (n+9) i bound fr p=writebackLoop c n (i+1) bound fr p := by
  simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_177$fuel»,hm,«$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,
    herased,ite_true,«$block_apply_function_183$fuel»,«$block_apply_function_185$fuel»,ite_true,
    «$block_apply_function_189$fuel»,«$block_apply_function_233$fuel»,«$block_apply_function_234$fuel»]
#print axioms writeback_erased_skip

theorem writeback_readonly_skip (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (pm : ParamNode)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (herased : erased c.a pm.ty=false)
    (h1 : pm.pass≠1) (h3 : pm.pass≠3) :
    writebackLoop c (n+11) i bound fr p=writebackLoop c n (i+1) bound fr p := by
  have h1b : (pm.pass !=1)=true := by simpa using h1
  have h3b : (pm.pass !=3)=true := by simpa using h3
  simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_177$fuel»,hm,«$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,
    herased,Bool.false_eq_true,ite_false,«$block_apply_function_184$fuel»,h1b,h3b,
    Bool.not_false,ite_true,«$block_apply_function_186$fuel»,«$block_apply_function_188$fuel»,
    «$block_apply_function_185$fuel»,ite_true,«$block_apply_function_189$fuel»,
    «$block_apply_function_233$fuel»,«$block_apply_function_234$fuel»]
#print axioms writeback_readonly_skip

theorem writeback_no_parameter (c : WritebackContext) (n : Nat) (i bound : UInt64)
    (fr : Frame) (p : Prover) (hi : i<bound) (hm : c.params[i.toNat]?=Option.none) :
    writebackLoop c (n+3) i bound fr p=some (unknown,p,fr) := by
  simp only [writebackLoop,«$block_apply_function_176$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_177$fuel»,hm,«$block_apply_function_181$fuel»]
  rfl
#print axioms writeback_no_parameter

end Vesper
