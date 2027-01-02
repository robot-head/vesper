import PrepGuards
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000
theorem actual_real_guard_matched (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (hc : supported (type_shape c.a (before c.a pm.ty))=true)
    (ha : arg.pass=pm.pass)
    (hm : pm.pass=0 ∨ pm.pass=1 ∨ pm.pass=2 ∨ pm.pass=3)
    (hr : pm.pass=1 → refined_update c.a pm.ty=false) :
    realTypeGuard c (n+18) i bound s pm arg=
      outDispatch c n i bound s pm arg (type_shape c.a (before c.a pm.ty)) := by
  rcases hm with h|h|h|h
  · simp [realTypeGuard, «$block_apply_function_60$fuel», «$block_apply_function_67$fuel», «$block_apply_function_70$fuel», «$block_apply_function_71$fuel», «$block_apply_function_68$fuel», «$block_apply_function_76$fuel», «$block_apply_function_79$fuel», «$block_apply_function_80$fuel», «$block_apply_function_82$fuel», «$block_apply_function_83$fuel», «$block_apply_function_85$fuel», «$block_apply_function_86$fuel», «$block_apply_function_77$fuel», «$block_apply_function_88$fuel», «$block_apply_function_91$fuel», «$block_apply_function_92$fuel», «$block_apply_function_89$fuel», «$block_apply_function_94$fuel»,hc,ha,h,outDispatch]
  · have hrf:=hr h
    simp [realTypeGuard, «$block_apply_function_60$fuel», «$block_apply_function_67$fuel», «$block_apply_function_70$fuel», «$block_apply_function_71$fuel», «$block_apply_function_68$fuel», «$block_apply_function_76$fuel», «$block_apply_function_78$fuel», «$block_apply_function_80$fuel», «$block_apply_function_82$fuel», «$block_apply_function_83$fuel», «$block_apply_function_85$fuel», «$block_apply_function_86$fuel», «$block_apply_function_77$fuel», «$block_apply_function_88$fuel», «$block_apply_function_90$fuel», «$block_apply_function_92$fuel», «$block_apply_function_89$fuel», «$block_apply_function_94$fuel»,hc,ha,h,hrf,outDispatch]
  · simp [realTypeGuard, «$block_apply_function_60$fuel», «$block_apply_function_67$fuel», «$block_apply_function_70$fuel», «$block_apply_function_71$fuel», «$block_apply_function_68$fuel», «$block_apply_function_76$fuel», «$block_apply_function_78$fuel», «$block_apply_function_80$fuel», «$block_apply_function_81$fuel», «$block_apply_function_83$fuel», «$block_apply_function_84$fuel», «$block_apply_function_86$fuel», «$block_apply_function_77$fuel», «$block_apply_function_88$fuel», «$block_apply_function_91$fuel», «$block_apply_function_92$fuel», «$block_apply_function_89$fuel», «$block_apply_function_94$fuel»,hc,ha,h,outDispatch]
  · simp [realTypeGuard, «$block_apply_function_60$fuel», «$block_apply_function_67$fuel», «$block_apply_function_70$fuel», «$block_apply_function_71$fuel», «$block_apply_function_68$fuel», «$block_apply_function_76$fuel», «$block_apply_function_78$fuel», «$block_apply_function_80$fuel», «$block_apply_function_81$fuel», «$block_apply_function_83$fuel», «$block_apply_function_85$fuel», «$block_apply_function_86$fuel», «$block_apply_function_77$fuel», «$block_apply_function_88$fuel», «$block_apply_function_91$fuel», «$block_apply_function_92$fuel», «$block_apply_function_89$fuel», «$block_apply_function_94$fuel»,hc,ha,h,outDispatch]

theorem actual_real_guard_sink_unmarked (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode)
    (hc : supported (type_shape c.a (before c.a pm.ty))=true)
    (hm : pm.pass=2) (ha : arg.pass=0) :
    realTypeGuard c (n+20) i bound s pm arg=
      outDispatch c n i bound s pm arg (type_shape c.a (before c.a pm.ty)) := by
  simp [realTypeGuard, «$block_apply_function_60$fuel», «$block_apply_function_67$fuel», «$block_apply_function_69$fuel», «$block_apply_function_72$fuel», «$block_apply_function_74$fuel», «$block_apply_function_71$fuel», «$block_apply_function_68$fuel», «$block_apply_function_76$fuel», «$block_apply_function_78$fuel», «$block_apply_function_80$fuel», «$block_apply_function_81$fuel», «$block_apply_function_83$fuel», «$block_apply_function_84$fuel», «$block_apply_function_86$fuel», «$block_apply_function_77$fuel», «$block_apply_function_88$fuel», «$block_apply_function_91$fuel», «$block_apply_function_92$fuel», «$block_apply_function_89$fuel», «$block_apply_function_94$fuel»,hc,hm,ha,outDispatch]

end Vesper
#print axioms Vesper.actual_real_guard_matched
#print axioms Vesper.actual_real_guard_sink_unmarked
