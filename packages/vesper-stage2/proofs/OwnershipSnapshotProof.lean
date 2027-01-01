import OwnershipSnapshotExtract
open Vesper
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace OwnershipJoin
def replayFuel : Nat := 3000

theorem fill_exact (a b : UInt64) : join_fill a b = if a = 0 ∨ b = 0 then 0 else if b < a then a else b := by
  by_cases x : a = 0 <;> by_cases y : b = 0 <;> by_cases h : b < a <;> simp [join_fill,Id.run,pure,x,y,h]
theorem fill_left_unknown (b : UInt64) : join_fill 0 b = 0 := by simp [fill_exact]
theorem fill_right_unknown (a : UInt64) : join_fill a 0 = 0 := by simp [fill_exact]
theorem fill_known_left (a b : UInt64) (x : a ≠ 0) (y : b ≠ 0) (h : b < a) :
    join_fill a b = a := by simp [fill_exact,x,y,h]
theorem fill_known_right (a b : UInt64) (x : a ≠ 0) (y : b ≠ 0) (h : ¬ b < a) :
    join_fill a b = b := by simp [fill_exact,x,y,h]
theorem pack_exact (s f : UInt64) : pack_fill s f = (s &&& 281474976710655) ||| wrapping_shl_u64 f 48 := by
  simp [pack_fill,Id.run,pure]
theorem state_exact (w : UInt64) : packed_state w = w &&& 281474976710655 := by simp [packed_state,Id.run,pure]
theorem bound_exact (w : UInt64) : packed_fill w = wrapping_shr_u64 w 48 := by simp [packed_fill,Id.run,pure]
theorem snap_state_step (lc : Lc) (i limit n : UInt64) (rows : Array UInt64) (fuel : Nat) (h : i < limit) :
    «$block_snapshot_1$fuel» (m := Option) (fuel+3) i limit rows lc n =
    «$block_snapshot_1$fuel» (m := Option) fuel (i+1) limit (rows.push (pack_fill (binding lc i).state (binding lc i).fill)) lc n := by
  simp only [«$block_snapshot_1$fuel»,Nat.add_succ,Nat.add_zero,h,decide_true,ite_true]
  simp [«$block_snapshot_2$fuel»,«$block_snapshot_4$fuel»]
theorem snap_state_end (lc : Lc) (i limit n : UInt64) (rows : Array UInt64) (fuel : Nat) (h : ¬ i < limit) :
    «$block_snapshot_1$fuel» (m := Option) (fuel+1) i limit rows lc n =
    «$block_snapshot_3$fuel» (m := Option) fuel rows lc n := by
  simp [«$block_snapshot_1$fuel»,h]
theorem restore_row_step (lc : Lc) (saved : Snapshot) (i limit : UInt64) (fuel : Nat) (h : i < limit)
    (w : UInt64) (row : saved.states[i.toNat]? = some w) :
    «$block_restore_1$fuel» (m := Option) (fuel+3) limit i lc saved =
    «$block_restore_1$fuel» (m := Option) fuel limit (i+1)
      {lc with env := lc.env.setIfInBounds i.toNat {binding lc i with state := packed_state w, fill := packed_fill w}} saved := by
  simp only [«$block_restore_1$fuel»,Nat.add_succ,Nat.add_zero,h,decide_true,ite_true]
  simp [«$block_restore_2$fuel»,«$block_restore_4$fuel»,row,«Option::unwrap_or»]
theorem restore_row_end (lc : Lc) (saved : Snapshot) (i limit : UInt64) (fuel : Nat) (h : ¬ i < limit) :
    «$block_restore_1$fuel» (m := Option) (fuel+2) limit i lc saved = some ((),lc) := by
  simp [«$block_restore_1$fuel»,h]
theorem observed_pack_observe_0 : pack_observe 0 = true := by decide +kernel
theorem observed_pack_observe_1 : pack_observe 1 = true := by decide +kernel
theorem observed_pack_observe_2 : pack_observe 2 = true := by decide +kernel
theorem observed_pack_observe_3 : pack_observe 3 = true := by decide +kernel
theorem observed_pack_observe_4 : pack_observe 4 = true := by decide +kernel
theorem observed_pack_observe_5 : pack_observe 5 = true := by decide +kernel
theorem observed_pack_observe_6 : pack_observe 6 = true := by decide +kernel
theorem observed_snap_observe_0 : «snap_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_snap_observe_1 : «snap_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_snap_observe_2 : «snap_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_snap_observe_3 : «snap_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_snap_observe_4 : «snap_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_snap_observe_5 : «snap_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_snap_observe_6 : «snap_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
end OwnershipJoin
#print axioms OwnershipJoin.fill_exact
#print axioms OwnershipJoin.fill_left_unknown
#print axioms OwnershipJoin.fill_right_unknown
#print axioms OwnershipJoin.fill_known_left
#print axioms OwnershipJoin.fill_known_right
#print axioms OwnershipJoin.pack_exact
#print axioms OwnershipJoin.state_exact
#print axioms OwnershipJoin.bound_exact
#print axioms OwnershipJoin.snap_state_step
#print axioms OwnershipJoin.snap_state_end
#print axioms OwnershipJoin.restore_row_step
#print axioms OwnershipJoin.restore_row_end
#print axioms OwnershipJoin.observed_pack_observe_0
#print axioms OwnershipJoin.observed_pack_observe_1
#print axioms OwnershipJoin.observed_pack_observe_2
#print axioms OwnershipJoin.observed_pack_observe_3
#print axioms OwnershipJoin.observed_pack_observe_4
#print axioms OwnershipJoin.observed_pack_observe_5
#print axioms OwnershipJoin.observed_pack_observe_6
#print axioms OwnershipJoin.observed_snap_observe_0
#print axioms OwnershipJoin.observed_snap_observe_1
#print axioms OwnershipJoin.observed_snap_observe_2
#print axioms OwnershipJoin.observed_snap_observe_3
#print axioms OwnershipJoin.observed_snap_observe_4
#print axioms OwnershipJoin.observed_snap_observe_5
#print axioms OwnershipJoin.observed_snap_observe_6
