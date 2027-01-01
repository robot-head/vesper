import Step
namespace Vesper
set_option maxHeartbeats 400000
set_option maxRecDepth 16000

def resumeDecision (c : WritebackContext) (i bound : UInt64) :
    Option WriteDecision → Option (Val × Prover × Frame)
  | Option.none => Option.none
  | some d => continueWrite c i bound d

-- Holder boundary: every returned result comes either from the exact
-- refused prefix state or from the original next loop continuation.
theorem actual_holder_decision (c : WritebackContext) (n : Nat) (i bound slot : UInt64)
    (mode : UInt8) (root : UInt32) (steps : Array Step)
    (renewed : Val) (fr : Frame) (p : Prover) :
    writebackHolder c (n+11) i bound steps slot renewed fr p =
      resumeDecision c i bound (decideHolder n i mode root steps slot renewed fr p) := by
  cases hl : fr.locals[slot.toNat]? with
  | none =>
    rw [writeback_missing_holder c (n+9) i bound slot steps renewed fr p hl]
    simp only [decideHolder,hl,resumeDecision,continueWrite]
  | some holder =>
    cases hu : «update$fuel» (m := Option) (n+8) p holder.val steps 0 renewed with
    | none =>
      simp only [writebackHolder,«$block_apply_function_217$fuel»,hl,«$block_apply_function_220$fuel»,
        «$block_apply_function_219$fuel»,hu,decideHolder,resumeDecision]
      rfl
    | some pair =>
      obtain ⟨whole,p1⟩ := pair
      by_cases hw : whole.kind=5
      · rw [writeback_unknown_update c (n+5) i bound slot steps renewed fr p p1 holder whole hl hu hw]
        simp only [decideHolder,hl,hu,hw,beq_self_eq_true,ite_true,resumeDecision,continueWrite]
      · cases hd : «post_slot$fuel» (m := Option) (n+4) p1 slot with
        | none =>
          have hi : slot.toNat<fr.locals.size := by
            by_cases h : slot.toNat<fr.locals.size
            · exact h
            · simp [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at hl
          have hholder : fr.locals[slot.toNat]'hi=holder := by
            rw [Array.getElem?_eq_getElem hi] at hl
            exact Option.some.inj hl
          simp only [writebackHolder,«$block_apply_function_217$fuel»,hl,«$block_apply_function_220$fuel»,
            «$block_apply_function_219$fuel»,hu,beq_iff_eq,hw,ite_false,«$block_apply_function_224$fuel»,hi,decide_true,Bool.not_true,Bool.false_eq_true,
            «$block_apply_function_225$fuel»,«$block_apply_function_227$fuel»,«$block_apply_function_228$fuel»,hd,
            decideHolder,resumeDecision]
          change (if whole.kind=5 then _ else _) = _
          rw [if_neg hw]
          change (do let owed ← «post_slot$fuel» (m:=Option) (n+4) p1 slot; _) = _
          rw [hd]
          rfl
        | some owed =>
          rw [writeback_publishes c n i bound slot steps renewed fr p p1 holder whole owed hl hu hw hd]
          simp only [decideHolder,hl,hu,beq_iff_eq,hw,ite_false,hd,resumeDecision,continueWrite]
#print axioms actual_holder_decision

end Vesper
