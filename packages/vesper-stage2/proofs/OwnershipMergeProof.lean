import OwnershipMergeOnlyExtract
open Vesper
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace OwnershipJoin
def replayFuel : Nat := 3000

theorem both_dead (lc : Lc) (joined : Snapshot) (n : UInt64) (h : lc.dead = true) :
    merge lc joined true n = ((),lc,joined) := by simp [merge,Id.run,pure,h]
theorem first_dead (lc : Lc) (joined : Snapshot) (n : UInt64) (h : lc.dead = false) :
    merge lc joined true n = ((),lc,joined) := by simp [merge,Id.run,pure,h]
theorem second_dead (lc : Lc) (joined : Snapshot) (n : UInt64) (h : lc.dead = true) :
    merge lc joined false n = ((),{(restore lc joined).2 with dead := false},joined) := by
  simp [merge,Id.run,pure,h]
theorem both_live (lc : Lc) (joined : Snapshot) (n : UInt64) (h : lc.dead = false) :
    merge lc joined false n =
      let next := join_into lc joined (snapshot lc n)
      ((),(restore next.2.1 next.2.2).2,next.2.2) := by
  simp [merge,Id.run,pure,h]
theorem join_selector (lc : Lc) (a b : Snapshot) :
    join_into lc a b = join_paths lc a b 3 := by simp [join_into,Id.run,pure]
theorem observed_merge_observe_0 : «merge_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_merge_observe_1 : «merge_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_merge_observe_2 : «merge_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_merge_observe_3 : «merge_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_merge_observe_4 : «merge_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_merge_observe_5 : «merge_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_merge_observe_6 : «merge_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
end OwnershipJoin
#print axioms OwnershipJoin.both_dead
#print axioms OwnershipJoin.first_dead
#print axioms OwnershipJoin.second_dead
#print axioms OwnershipJoin.both_live
#print axioms OwnershipJoin.join_selector
#print axioms OwnershipJoin.observed_merge_observe_0
#print axioms OwnershipJoin.observed_merge_observe_1
#print axioms OwnershipJoin.observed_merge_observe_2
#print axioms OwnershipJoin.observed_merge_observe_3
#print axioms OwnershipJoin.observed_merge_observe_4
#print axioms OwnershipJoin.observed_merge_observe_5
#print axioms OwnershipJoin.observed_merge_observe_6
