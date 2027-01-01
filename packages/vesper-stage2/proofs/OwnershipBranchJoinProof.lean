import OwnershipJoinOnlyExtract
open Vesper
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace OwnershipJoin
def replayFuel : Nat := 3000

theorem equal_state (a : UInt64) (s r t : Bool) : join_states a a s r t = (a,false) := by
  simp [join_states,Id.run,pure]
theorem required_known_mismatch (a b : UInt64) (s t : Bool) (h : a ≠ b) (x : a ≠ 2) (y : b ≠ 2) :
    join_states a b s true t = (2,true) := by simp [join_states,Id.run,pure,h,x,y]
theorem required_unknown_left (b : UInt64) (s t : Bool) (h : b ≠ 2) :
    join_states 2 b s true t = (2,false) := by
  have h' : (2 : UInt64) ≠ b := Ne.symm h
  simp [join_states,Id.run,pure,h']
theorem required_unknown_right (a : UInt64) (s t : Bool) (h : a ≠ 2) :
    join_states a 2 s true t = (2,false) := by simp [join_states,Id.run,pure,h]
theorem stream_moved_left (b : UInt64) (t : Bool) : join_states 1 b true false t = (1,false) := by
  by_cases h : (1 : UInt64) = b <;> simp [join_states,Id.run,pure,h]
theorem stream_moved_right (a : UInt64) (t : Bool) : join_states a 1 true false t = (1,false) := by
  by_cases h : a = 1 <;> simp [join_states,Id.run,pure,h]
theorem tracked_known (a b : UInt64) (h : a ≠ b) (x : a ≠ 2) (y : b ≠ 2) :
    join_states a b false false true = (1,false) := by simp [join_states,Id.run,pure,h,x,y]
theorem untracked_mismatch (a b : UInt64) (h : a ≠ b) :
    join_states a b false false false = (2,false) := by simp [join_states,Id.run,pure,h]
theorem report_probe (lc : Lc) (code : UInt8) (b : Lb) (p : lc.sequence_probe = true) (c : code ≠ 11) :
    report lc code b = ((),lc) := by simp [report,Id.run,pure,p,c]
theorem report_existing (lc : Lc) (code : UInt8) (b : Lb) (h : lc.fault.code ≠ 0) :
    report lc code b = ((),lc) := by
  cases p : lc.sequence_probe <;> by_cases c : code = 11 <;> simp [report,Id.run,pure,p,c,h]
theorem report_first (lc : Lc) (code : UInt8) (b : Lb) (h : lc.fault.code = 0)
    (p : lc.sequence_probe = false ∨ code = 11) :
    report lc code b = ((),{lc with fault := ⟨code,b.name,b.owner_type,b.s0,b.s1,lc.func⟩}) := by
  rcases p with p | p
  · simp [report,Id.run,pure,p,h]
  · cases q : lc.sequence_probe <;> simp [report,Id.run,pure,p,q,h]
theorem join_done (lc : Lc) (into other : Snapshot) (i limit : UInt64) (d : UInt8) (fuel : Nat) (h : ¬ i < limit) :
    «$block_join_paths_8$fuel» (m := Option) (fuel+2) i limit d into lc other = some ((),lc,into) := by
  simp [«$block_join_paths_8$fuel»,h]
theorem observed_join_observe_0 : «join_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_join_observe_1 : «join_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_join_observe_2 : «join_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_join_observe_3 : «join_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_join_observe_4 : «join_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_join_observe_5 : «join_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_join_observe_6 : «join_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_join_observe_7 : «join_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_join_observe_8 : «join_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_join_observe_9 : «join_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem observed_join_observe_10 : «join_observe$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem observed_join_observe_11 : «join_observe$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem observed_join_observe_12 : «join_observe$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem observed_join_observe_13 : «join_observe$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel
theorem observed_join_observe_14 : «join_observe$fuel» (m := Option) replayFuel 14 = some true := by decide +kernel
theorem observed_join_observe_15 : «join_observe$fuel» (m := Option) replayFuel 15 = some true := by decide +kernel
end OwnershipJoin
#print axioms OwnershipJoin.equal_state
#print axioms OwnershipJoin.required_known_mismatch
#print axioms OwnershipJoin.required_unknown_left
#print axioms OwnershipJoin.required_unknown_right
#print axioms OwnershipJoin.stream_moved_left
#print axioms OwnershipJoin.stream_moved_right
#print axioms OwnershipJoin.tracked_known
#print axioms OwnershipJoin.untracked_mismatch
#print axioms OwnershipJoin.report_probe
#print axioms OwnershipJoin.report_existing
#print axioms OwnershipJoin.report_first
#print axioms OwnershipJoin.join_done
#print axioms OwnershipJoin.observed_join_observe_0
#print axioms OwnershipJoin.observed_join_observe_1
#print axioms OwnershipJoin.observed_join_observe_2
#print axioms OwnershipJoin.observed_join_observe_3
#print axioms OwnershipJoin.observed_join_observe_4
#print axioms OwnershipJoin.observed_join_observe_5
#print axioms OwnershipJoin.observed_join_observe_6
#print axioms OwnershipJoin.observed_join_observe_7
#print axioms OwnershipJoin.observed_join_observe_8
#print axioms OwnershipJoin.observed_join_observe_9
#print axioms OwnershipJoin.observed_join_observe_10
#print axioms OwnershipJoin.observed_join_observe_11
#print axioms OwnershipJoin.observed_join_observe_12
#print axioms OwnershipJoin.observed_join_observe_13
#print axioms OwnershipJoin.observed_join_observe_14
#print axioms OwnershipJoin.observed_join_observe_15
