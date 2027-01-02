import Recheck
import Forward
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def precheckAt (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) :=
  «$block_apply_function_153$fuel» (m:=Option) n i c.count c.count s.old s.moved c.params c.passed c.a c.e c.f s.fr c.owner s.p

def preparedWritebackContext (c : PrepContext) (s : PrepState) : WritebackContext :=
  ⟨c.a,c.e,c.f,c.owner,c.count,s.old,s.moved,c.params,c.passed⟩

theorem recheck_gate_skipped (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState)
    (done : ¬i<c.count) (gate : s.writes=false) :
    recheckAt c (n+6) i s=precheckAt c n 0 s := by
  simp only [recheckAt,«$block_apply_function_121$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_123$fuel»,gate,«$block_apply_function_147$fuel»,«$block_apply_function_148$fuel»,
    «$block_apply_function_150$fuel»,«$block_apply_function_151$fuel»,precheckAt]

theorem recheck_gate_accepted (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (approved : Prover)
    (done : ¬i<c.count) (gate : s.writes=true)
    (ha : «call_places$fuel» (m:=Option) (n+3) c.a s.p s.fr c.passed s.old s.moved=some (true,approved)) :
    recheckAt c (n+6) i s=precheckAt c n 0 {s with p:=approved} := by
  simp only [recheckAt,«$block_apply_function_121$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_123$fuel»,gate,ite_true,«$block_apply_function_146$fuel»,ha,
    «$block_apply_function_148$fuel»,«$block_apply_function_150$fuel»,«$block_apply_function_151$fuel»,precheckAt]
  try rfl

theorem recheck_gate_refused (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (refused : Prover)
    (done : ¬i<c.count) (gate : s.writes=true)
    (ha : «call_places$fuel» (m:=Option) (n+1) c.a s.p s.fr c.passed s.old s.moved=some (false,refused)) :
    recheckAt c (n+4) i s=«$block_apply_function_149$fuel» (m:=Option) n c.a s.fr refused := by
  simp only [recheckAt,«$block_apply_function_121$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_123$fuel»,gate,ite_true,«$block_apply_function_146$fuel»,ha,
    «$block_apply_function_148$fuel»]
  try rfl

-- Real original precondition loop exits directly into the same original
-- writeback block 176 used by PublicationFacts and SourceTrace.
theorem actual_precheck_exit (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState)
    (done : ¬i<c.count) :
    precheckAt c (n+2) i s=writebackLoop (preparedWritebackContext c s) n 0 c.count s.fr s.p := by
  simp only [precheckAt,«$block_apply_function_153$fuel»,done,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_155$fuel»,writebackLoop,preparedWritebackContext]

theorem precheck_absent_step (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (pm : ParamNode) (held : Local) (q : Prover)
    (hi : i<c.count) (hm : c.params[i.toNat]?=some pm) (ho : s.old[i.toNat]?=some held)
    (hb : (pred_of c.a (before c.a pm.ty)).state≠2)
    (hn : (pred_of c.a (before c.a pm.ty)).state≠1)
    (hc : check_option c.a s.p s.fr.reach held.val (before c.a pm.ty) s.old c.e.start c.e.end=(true,q)) :
    precheckAt c (n+11) i s=precheckAt c n (i+1) {s with p:=q} := by
  simp only [precheckAt,«$block_apply_function_153$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_154$fuel»,hm,«$block_apply_function_157$fuel»,«$block_apply_function_156$fuel»,
    beq_iff_eq,hb,ite_false,«$block_apply_function_161$fuel»,«$block_apply_function_162$fuel»,hn,
    «$block_apply_function_165$fuel»,«$block_apply_function_166$fuel»,ho,unwrap_local_present,hc,
    Bool.not_true,Bool.false_eq_true,«$block_apply_function_172$fuel»,«$block_apply_function_173$fuel»,«$block_apply_function_175$fuel»]
  try rfl

theorem precheck_present_step (c : PrepContext) (n : Nat) (i : UInt64) (s : PrepState) (pm : ParamNode) (held : Local)
    (mid q : Prover)
    (hi : i<c.count) (hm : c.params[i.toNat]?=some pm) (ho : s.old[i.toNat]?=some held)
    (hp : (pred_of c.a (before c.a pm.ty)).state=1)
    (hc : check c.a s.p s.fr.reach (pred_of c.a (before c.a pm.ty)) held.val s.old c.e.start c.e.end=(true,mid))
    (hopt : check_option c.a mid s.fr.reach held.val (before c.a pm.ty) s.old c.e.start c.e.end=(true,q)) :
    precheckAt c (n+13) i s=precheckAt c n (i+1) {s with p:=q} := by
  simp only [precheckAt,«$block_apply_function_153$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_154$fuel»,hm,«$block_apply_function_157$fuel»,«$block_apply_function_156$fuel»,
    hp,beq_iff_eq,show (1:UInt64)≠2 by decide,ite_false,«$block_apply_function_161$fuel»,«$block_apply_function_162$fuel»,
    beq_self_eq_true,«$block_apply_function_164$fuel»,ho,unwrap_local_present,hc,
    Bool.not_true,Bool.false_eq_true,«$block_apply_function_168$fuel»,«$block_apply_function_169$fuel»,
    «$block_apply_function_166$fuel»,hopt,«$block_apply_function_172$fuel»,«$block_apply_function_173$fuel»,«$block_apply_function_175$fuel»]
  try rfl

inductive PrecheckStep (c : PrepContext) (i : UInt64) (s : PrepState) : Nat → Nat → PrepState → Prop where
  | absent (n) (pm : ParamNode) (held : Local) (q : Prover)
      (hi : i<c.count) (hm : c.params[i.toNat]?=some pm) (ho : s.old[i.toNat]?=some held)
      (hb : (pred_of c.a (before c.a pm.ty)).state≠2)
      (hn : (pred_of c.a (before c.a pm.ty)).state≠1)
      (hc : check_option c.a s.p s.fr.reach held.val (before c.a pm.ty) s.old c.e.start c.e.end=(true,q)) :
      PrecheckStep c i s (n+11) n {s with p:=q}
  | present (n) (pm : ParamNode) (held : Local) (mid q : Prover)
      (hi : i<c.count) (hm : c.params[i.toNat]?=some pm) (ho : s.old[i.toNat]?=some held)
      (hp : (pred_of c.a (before c.a pm.ty)).state=1)
      (hc : check c.a s.p s.fr.reach (pred_of c.a (before c.a pm.ty)) held.val s.old c.e.start c.e.end=(true,mid))
      (hopt : check_option c.a mid s.fr.reach held.val (before c.a pm.ty) s.old c.e.start c.e.end=(true,q)) :
      PrecheckStep c i s (n+13) n {s with p:=q}

theorem precheck_step_replay {c i s n m t} (h : PrecheckStep c i s n m t) :
    precheckAt c n i s=precheckAt c m (i+1) t := by
  cases h
  · apply precheck_absent_step <;> assumption
  · apply precheck_present_step <;> assumption

inductive PrecheckTrace (c : PrepContext) : Nat → UInt64 → PrepState → Nat → UInt64 → PrepState → Prop where
  | stop (n i s) : PrecheckTrace c n i s n i s
  | step {n m final i j s t out} :
      PrecheckStep c i s n m t →
      PrecheckTrace c m (i+1) t final j out →
      PrecheckTrace c n i s final j out

theorem precheck_trace_replay {c n i s final j out} (h : PrecheckTrace c n i s final j out) :
    precheckAt c n i s=precheckAt c final j out := by
  induction h with
  | stop => rfl
  | step step rest ih => exact (precheck_step_replay step).trans ih

end Vesper
#print axioms Vesper.recheck_gate_skipped
#print axioms Vesper.recheck_gate_accepted
#print axioms Vesper.recheck_gate_refused
#print axioms Vesper.actual_precheck_exit
#print axioms Vesper.precheck_absent_step
#print axioms Vesper.precheck_present_step
#print axioms Vesper.precheck_step_replay
#print axioms Vesper.precheck_trace_replay
