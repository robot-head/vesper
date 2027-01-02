import PrepCuts
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def prepDispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) :=
  «$block_apply_function_56$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params arg c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_prep_dispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (ha : c.passed[i.toNat]?=some arg)
    (hu : «reaches_unpacking$fuel» (m:=Option) (n+1) c.a s.p arg.expr=some false) :
    prepLoop c (n+7) i bound s=prepDispatch c n i bound s pm arg := by
  simp only [prepLoop,«$block_apply_function_43$fuel»,hi,decide_true,ite_true,
    «$block_apply_function_44$fuel»,hm,«$block_apply_function_47$fuel»,«$block_apply_function_46$fuel»,ha,
    «$block_apply_function_51$fuel»,«$block_apply_function_50$fuel»,hu,«$block_apply_function_55$fuel»,prepDispatch]
  rfl

theorem actual_ghost_guard (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (he : erased c.a pm.ty=true)
    (ho : obligation_within c.a (expr_at c.a arg.expr).start (expr_at c.a arg.expr).end=false) :
    prepDispatch c (n+3) i bound s pm arg=ghostEnd c n i bound s pm := by
  simp only [prepDispatch,«$block_apply_function_56$fuel»,he,ite_true,
    «$block_apply_function_58$fuel»,ho,Bool.false_eq_true,ite_false,«$block_apply_function_62$fuel»,ghostEnd]

def realTypeGuard (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) :=
  «$block_apply_function_60$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params arg c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_non_erased_dispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (he : erased c.a pm.ty=false) :
    prepDispatch c (n+2) i bound s pm arg=realTypeGuard c n i bound s pm arg := by
  simp only [prepDispatch,«$block_apply_function_56$fuel»,he,Bool.false_eq_true,ite_false,
    «$block_apply_function_59$fuel»,realTypeGuard]

def outDispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape) :=
  «$block_apply_function_95$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params arg shape c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

def valueDispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape) :=
  «$block_apply_function_99$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params arg shape c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_out_guard (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape)
    (hm : pm.pass=3) (hp : (pred_of c.a (before c.a pm.ty)).state=0) :
    outDispatch c (n+3) i bound s pm arg shape=outEnd c n i bound s pm := by
  simp only [outDispatch,«$block_apply_function_95$fuel»,hm,beq_self_eq_true,ite_true,
    «$block_apply_function_97$fuel»,hp,bne,Bool.not_true,Bool.false_eq_true,ite_false,
    «$block_apply_function_101$fuel»,outEnd]

theorem actual_nonout_guard (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape)
    (hm : pm.pass≠3) :
    outDispatch c (n+2) i bound s pm arg shape=valueDispatch c n i bound s pm arg shape := by
  simp only [outDispatch,«$block_apply_function_95$fuel»,beq_iff_eq,hm,ite_false,
    «$block_apply_function_98$fuel»,valueDispatch]

def noninoutEval (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape) :=
  «$block_apply_function_106$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params arg shape c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_inout_dispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape)
    (hm : pm.pass=1) :
    valueDispatch c (n+1) i bound s pm arg shape=inoutRead c n i bound s pm arg shape := by
  simp only [valueDispatch,«$block_apply_function_99$fuel»,hm,beq_self_eq_true,ite_true,inoutRead]

theorem actual_noninout_dispatch (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape)
    (hm : pm.pass≠1) :
    valueDispatch c (n+1) i bound s pm arg shape=noninoutEval c n i bound s pm arg shape := by
  simp only [valueDispatch,«$block_apply_function_99$fuel»,beq_iff_eq,hm,ite_false,noninoutEval]

theorem actual_evaluated_prep (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape)
    (v value : Val) (p1 p2 : Prover) (fr : Frame)
    (heval : «evaluate$fuel» (m:=Option) (n+2) c.a s.p s.fr c.entry arg.expr shape c.depth=some (v,p1,fr))
    (hdeclined : p1.declined=false)
    (hsettle : settle c.a p1 v (before c.a pm.ty) 0=(value,p2)) :
    noninoutEval c (n+3) i bound s pm arg shape=
      valueGuard c n i bound {s with fr:=fr,p:=p2} pm shape value := by
  simp only [noninoutEval,«$block_apply_function_106$fuel»,heval,
    «$block_apply_function_109$fuel»,«$block_apply_function_110$fuel»,valueGuard]
  change (if p1.declined then _ else _) = _
  simp only [hdeclined,Bool.false_eq_true,ite_false,hsettle]

end Vesper
#print axioms Vesper.actual_prep_dispatch
#print axioms Vesper.actual_ghost_guard
#print axioms Vesper.actual_non_erased_dispatch
#print axioms Vesper.actual_out_guard
#print axioms Vesper.actual_nonout_guard
#print axioms Vesper.actual_inout_dispatch
#print axioms Vesper.actual_noninout_dispatch
#print axioms Vesper.actual_evaluated_prep
