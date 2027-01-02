import Extract
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Vesper.LinearCfg

theorem slot_word_exact (slot : UInt32) :
    «slot_word» slot = UInt64.ofInt (Int.ofNat slot.toNat) / 64 := by rfl

theorem word_at_exact (set : Array UInt64) (i : UInt64) :
    «word_at» set i = (set[i.toNat]?).getD 0 := by rfl

theorem has_exact (set : Array UInt64) (slot : UInt32) :
    «has» set slot = ((«word_at» set («slot_word» slot) &&& «slot_mask» slot) != 0) := by rfl

theorem flip_exact (set : Array UInt64) (slot : UInt32) :
    «flip» set slot = ((), set.setIfInBounds («slot_word» slot).toNat
      («word_at» set («slot_word» slot) ^^^ «slot_mask» slot)) := by rfl

-- This record only abbreviates the existing emitted dispatch/continuation
-- argument list. It does not implement linear semantics or a new CFG.
structure DispatchState where
  i : UInt64
  bound : UInt64
  queue : Array UInt64
  tail : UInt64
  head : UInt64
  bi : UInt64
  blk : LinearCfgBlock
  words : UInt64
  atExit : Array UInt64
  n : UInt64
  visited : Array Bool
  incoming : Array UInt64
  live : Array UInt64
  used : Array UInt64
  blocks : Array LinearCfgBlock
  observed : Array UInt64
  ops : Array SemLinearOp
  succs : Array UInt64

def dispatch (fuel : Nat) (s : DispatchState) (op : SemLinearOp) :=
  «$block_check_and_observe_25$fuel» (m:=Option) fuel
    s.i s.bound s.queue s.tail s.head s.bi s.blk s.words s.atExit s.n
    s.visited s.incoming s.live s.used s.blocks s.observed s.ops s.succs op

def continuation (fuel : Nat) (s : DispatchState) :=
  «$block_check_and_observe_29$fuel» (m:=Option) fuel
    s.i s.bound s.queue s.tail s.head s.bi s.blk s.words s.atExit s.n
    s.visited s.incoming s.live s.used s.blocks s.observed s.ops s.succs

theorem observe_replaces (s : DispatchState) (fuel : Nat) :
    dispatch (fuel+2) s .SemObserveLinear =
      continuation fuel {s with observed := s.live} := by
  simp [dispatch, continuation, «$block_check_and_observe_25$fuel», «$block_check_and_observe_30$fuel»]

theorem bind_refuses_live (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = true) :
    dispatch (fuel+3) s (.SemBindLinear slot) =
      some (.LinIrBindOverLive s.bi slot,s.observed) := by
  simp [dispatch, «$block_check_and_observe_25$fuel», «$block_check_and_observe_31$fuel», live]

theorem bind_changes_live (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = false) :
    dispatch (fuel+4) s (.SemBindLinear slot) =
      continuation fuel {s with live := («flip» s.live slot).2} := by
  simp [dispatch, continuation, «$block_check_and_observe_25$fuel», «$block_check_and_observe_31$fuel», «$block_check_and_observe_36$fuel», «$block_check_and_observe_37$fuel», live]

theorem borrow_refuses_missing (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = false) :
    dispatch (fuel+3) s (.SemBorrowLinear slot) =
      some (.LinIrUseWithoutLive s.bi slot,s.observed) := by
  simp [dispatch, «$block_check_and_observe_25$fuel», «$block_check_and_observe_32$fuel», live]

theorem borrow_keeps_state (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = true) :
    dispatch (fuel+4) s (.SemBorrowLinear slot) = continuation fuel s := by
  simp [dispatch, continuation, «$block_check_and_observe_25$fuel», «$block_check_and_observe_32$fuel», «$block_check_and_observe_40$fuel», «$block_check_and_observe_41$fuel», live]

theorem use_refuses_missing_first (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = false) :
    dispatch (fuel+3) s (.SemUseLinear slot) =
      some (.LinIrUseWithoutLive s.bi slot,s.observed) := by
  simp [dispatch, «$block_check_and_observe_25$fuel», «$block_check_and_observe_33$fuel», live]

theorem use_refuses_double (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = true) (used : «has» s.used slot = true) :
    dispatch (fuel+5) s (.SemUseLinear slot) =
      some (.LinIrDoubleUse s.bi slot,s.observed) := by
  simp [dispatch, «$block_check_and_observe_25$fuel», «$block_check_and_observe_33$fuel», «$block_check_and_observe_44$fuel», «$block_check_and_observe_45$fuel», live, used]

theorem use_changes_used_only (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = true) (used : «has» s.used slot = false) :
    dispatch (fuel+6) s (.SemUseLinear slot) =
      continuation fuel {s with used := («flip» s.used slot).2} := by
  simp [dispatch, continuation, «$block_check_and_observe_25$fuel», «$block_check_and_observe_33$fuel», «$block_check_and_observe_44$fuel», «$block_check_and_observe_45$fuel», «$block_check_and_observe_48$fuel», «$block_check_and_observe_49$fuel», live, used]

theorem kill_refuses_missing_live (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = false) :
    dispatch (fuel+5) s (.SemKillLinear slot) =
      some (.LinIrKillWithoutUse s.bi slot,s.observed) := by
  simp [dispatch, «$block_check_and_observe_25$fuel», «$block_check_and_observe_34$fuel», «$block_check_and_observe_51$fuel», «$block_check_and_observe_53$fuel», live]

theorem kill_refuses_missing_use (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = true) (used : «has» s.used slot = false) :
    dispatch (fuel+5) s (.SemKillLinear slot) =
      some (.LinIrKillWithoutUse s.bi slot,s.observed) := by
  simp [dispatch, «$block_check_and_observe_25$fuel», «$block_check_and_observe_34$fuel», «$block_check_and_observe_52$fuel», «$block_check_and_observe_53$fuel», live, used]

theorem kill_changes_both (s : DispatchState) (slot : UInt32) (fuel : Nat)
    (live : «has» s.live slot = true) (used : «has» s.used slot = true) :
    dispatch (fuel+6) s (.SemKillLinear slot) =
      continuation fuel {s with live := («flip» s.live slot).2, used := («flip» s.used slot).2} := by
  simp [dispatch, continuation, «$block_check_and_observe_25$fuel», «$block_check_and_observe_34$fuel», «$block_check_and_observe_52$fuel», «$block_check_and_observe_53$fuel», «$block_check_and_observe_55$fuel», «$block_check_and_observe_56$fuel», live, used]

#print axioms slot_word_exact
#print axioms word_at_exact
#print axioms has_exact
#print axioms flip_exact
#print axioms observe_replaces
#print axioms bind_refuses_live
#print axioms bind_changes_live
#print axioms borrow_refuses_missing
#print axioms borrow_keeps_state
#print axioms use_refuses_missing_first
#print axioms use_refuses_double
#print axioms use_changes_used_only
#print axioms kill_refuses_missing_live
#print axioms kill_refuses_missing_use
#print axioms kill_changes_both
end Vesper.LinearCfg
