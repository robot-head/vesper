import Full
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

structure PrepContext where
  count : UInt64
  params : Array ParamNode
  passed : Array ArgNode
  a : Ast
  depth : UInt64
  e : ExprNode
  entry : Array Local
  f : FnNode
  owner : UInt32

structure PrepState where
  old : Array Local
  moved : Array Bool
  writes : Bool
  fr : Frame
  p : Prover

def prepLoop (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) :=
  «$block_apply_function_43$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes c.params c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

def prepNext (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) :=
  «$block_apply_function_119$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes c.params c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

def prepInit (c : PrepContext) (n : Nat) (fr : Frame) (p : Prover) :=
  «$block_apply_function_41$fuel» (m:=Option) n c.count c.params c.passed c.a c.depth c.e c.entry c.f fr c.owner p

def recheckLoop (c : PrepContext) (n : Nat) (s : PrepState) :=
  «$block_apply_function_121$fuel» (m:=Option) n 0 c.count c.count s.old s.moved s.writes c.params c.passed c.a c.e c.f s.fr c.owner s.p

theorem actual_prep_init (c : PrepContext) (n : Nat) (fr : Frame) (p : Prover) :
    prepInit c (n+1) fr p =
      prepLoop c n 0 c.count ⟨#[],Array.replicate c.count.toNat false,false,fr,p⟩ := by
  simp [prepInit,prepLoop,«$block_apply_function_41$fuel»]
  try rfl

theorem actual_prep_exit (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (h : ¬ i<bound) :
    prepLoop c (n+2) i bound s=recheckLoop c n s := by
  simp only [prepLoop,«$block_apply_function_43$fuel»,h,decide_false,Bool.false_eq_true,ite_false,
    «$block_apply_function_45$fuel»,recheckLoop]

theorem actual_prep_next (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) :
    prepNext c (n+2) i bound s=prepLoop c n (i+1) bound s := by
  simp only [prepNext,«$block_apply_function_119$fuel»,«$block_apply_function_120$fuel»,prepLoop]

-- Actual terminal branch after erased parameter's accepted obligation.
def ghostEnd (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) :=
  «$block_apply_function_63$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes pm c.params c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_ghost_end (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) :
    ghostEnd c (n+3) i bound s pm=prepLoop c n (i+1) bound {s with old:=s.old.push ⟨pm.name,unit⟩} := by
  simp only [ghostEnd,«$block_apply_function_63$fuel»]
  exact actual_prep_next c n i bound {s with old:=s.old.push ⟨pm.name,unit⟩}

-- Out branch sets its own bit, but not the inout-only global gate.
def outEnd (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) :=
  «$block_apply_function_102$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_out_end (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) :
    outEnd c (n+3) i bound s pm=
      prepLoop c n (i+1) bound {s with old:=s.old.push ⟨pm.name,unknown⟩,moved:=s.moved.setIfInBounds i.toNat true} := by
  simp only [outEnd,«$block_apply_function_102$fuel»]
  exact actual_prep_next c n i bound {s with old:=s.old.push ⟨pm.name,unknown⟩,moved:=s.moved.setIfInBounds i.toNat true}

def valueEnd (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (v : Val) :=
  «$block_apply_function_117$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params v c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_value_end (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (v : Val) :
    valueEnd c (n+3) i bound s pm v=
      prepLoop c n (i+1) bound {s with old:=s.old.push ⟨pm.name,v⟩,moved:=s.moved.setIfInBounds i.toNat (pm.pass==1)} := by
  simp only [valueEnd,«$block_apply_function_117$fuel»]
  exact actual_prep_next c n i bound {s with old:=s.old.push ⟨pm.name,v⟩,moved:=s.moved.setIfInBounds i.toNat (pm.pass==1)}

def valueGuard (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (shape : Shape) (v : Val) :=
  «$block_apply_function_107$fuel» (m:=Option) n i bound c.count s.old s.moved s.writes i pm c.params shape v c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_prep_value_guard (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (shape : Shape) (v : Val)
    (hc : compatible v shape=true) (hg : «concrete$fuel» (m:=Option) (n+2) s.p v=some true) :
    valueGuard c (n+4) i bound s pm shape v=valueEnd c n i bound s pm v := by
  simp only [valueGuard,«$block_apply_function_107$fuel»,hc,Bool.not_true,Bool.false_eq_true,ite_false,
    «$block_apply_function_113$fuel»,hg,«$block_apply_function_114$fuel»,«$block_apply_function_116$fuel»,valueEnd]
  try rfl

def inoutRead (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape) :=
  «$block_apply_function_105$fuel» (m:=Option) n i bound c.count s.old s.moved i pm c.params arg shape c.passed c.a c.depth c.e c.entry c.f s.fr c.owner s.p

theorem actual_prep_inout_gate (c : PrepContext) (n : Nat) (i bound : UInt64) (s : PrepState) (pm : ParamNode) (arg : ArgNode) (shape : Shape) (v : Val)
    (hr : «read_place$fuel» (m:=Option) n c.a s.p s.fr arg.expr=some v) :
    inoutRead c (n+1) i bound s pm arg shape =
      valueGuard c n i bound {s with writes:=true} pm shape v := by
  simp only [inoutRead,«$block_apply_function_105$fuel»,hr,valueGuard]
  rfl

end Vesper
#print axioms Vesper.actual_prep_init
#print axioms Vesper.actual_prep_exit
#print axioms Vesper.actual_prep_next
#print axioms Vesper.actual_ghost_end
#print axioms Vesper.actual_out_end
#print axioms Vesper.actual_value_end
#print axioms Vesper.actual_prep_value_guard
#print axioms Vesper.actual_prep_inout_gate
