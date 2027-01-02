import WritebackInverseHolder
namespace Vesper
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

def writebackPost (c : WritebackContext) (fuel : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover) :=
  «$block_apply_function_202$fuel» (m:=Option) fuel i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p

def writebackInvariant (c : WritebackContext) (fuel : Nat) (i bound slot : UInt64)
    (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover) :=
  «$block_apply_function_213$fuel» (m:=Option) fuel i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p

theorem invariant_known_inverse {c fuel i bound slot steps renewed fr p ret after out}
    (run : writebackInvariant c fuel i bound slot steps renewed fr p=some (ret,after,out))
    (known : ret.kind≠5) :
    ∃ n p4, fuel=n+2 ∧
      keeps_field_invariant c.a p fr.reach steps renewed c.e=(true,p4) ∧
      writebackHolder c n i bound steps slot renewed fr p4=some (ret,after,out) := by
  have enough:2≤fuel:=by
    by_cases en:2≤fuel
    · exact en
    · have small:fuel<2:=by omega
      rcases fuel with _ | ⟨_ | n⟩
      all_goals try omega
      all_goals simp only [writebackInvariant,«$block_apply_function_213$fuel»,«$block_apply_function_215$fuel»,«$block_apply_function_216$fuel»,ite_self] at run
      all_goals contradiction
  let n:=fuel-2
  have feq:fuel=n+2:=by omega
  rw [feq] at run
  cases h : keeps_field_invariant c.a p fr.reach steps renewed c.e with
  | mk ok p4 =>
    cases ok
    · change «$block_apply_function_213$fuel» (m:=Option) (n+2) i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p=some (ret,after,out) at run
      rw [actual_invariant_refuses c n i bound slot steps renewed fr p p4 h] at run
      exact False.elim (returned_unknown_impossible run known)
    · change «$block_apply_function_213$fuel» (m:=Option) (n+2) i bound c.count c.old c.moved c.params c.passed steps slot renewed c.a c.e c.f fr c.owner p=some (ret,after,out) at run
      rw [writeback_field_invariant_pass c n i bound slot steps renewed fr p p4 h] at run
      exact ⟨n,p4,feq,rfl,run⟩
#print axioms invariant_known_inverse

theorem fields_known_inverse {c fuel i bound slot pm steps renewed fr p ret after out}
    (run : writebackGuards c fuel i bound slot pm steps renewed fr p=some (ret,after,out))
    (known : ret.kind≠5) :
    ∃ n p2, fuel=n+3 ∧
      assume_fields c.a p fr.reach renewed (before c.a pm.ty) 0=(true,p2) ∧
      writebackPost c n i bound slot pm steps renewed fr p2=some (ret,after,out) := by
  have enough:3≤fuel:=by
    by_cases en:3≤fuel
    · exact en
    · have small:fuel<3:=by omega
      rcases fuel with _ | ⟨_ | ⟨_ | n⟩⟩
      all_goals try omega
      all_goals simp only [writebackGuards,«$block_apply_function_198$fuel»,«$block_apply_function_199$fuel»,«$block_apply_function_200$fuel»,«$block_apply_function_201$fuel»,«$block_apply_function_202$fuel»,ite_self] at run
      all_goals contradiction
  let n:=fuel-3
  have feq:fuel=n+3:=by omega
  rw [feq] at run
  cases h : assume_fields c.a p fr.reach renewed (before c.a pm.ty) 0 with
  | mk ok p2 =>
    cases ok
    · rw [actual_fields_refuse c n i bound slot pm steps renewed fr p p2 h] at run
      exact False.elim (returned_unknown_impossible run known)
    · rw [writeback_fields_pass c n i bound slot pm steps renewed fr p p2 h] at run
      exact ⟨n,p2,feq,rfl,run⟩
#print axioms fields_known_inverse

end Vesper
