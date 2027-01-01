import LoopLiveExtract
open Vesper
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace LoopEdge
def replayFuel : Nat := 3000

theorem live_scan_end (lc : Lc) (i limit : UInt64) (fuel : Nat) (h : ¬ i < limit) :
    «$block_check_live_23$fuel» (m := Option) (fuel+2) i limit lc = some ((),lc) := by
  simp [«$block_check_live_23$fuel»,h]
theorem live_row_advance (lc : Lc) (i limit : UInt64) (fuel : Nat) (h : i < limit)
    (required : (binding lc i).required = false) :
    «$block_check_live_23$fuel» (m := Option) (fuel+7) i limit lc =
    «$block_check_live_23$fuel» (m := Option) fuel (i+1) limit lc := by
  simp [«$block_check_live_23$fuel»,«$block_check_live_24$fuel»,«$block_check_live_27$fuel»,«$block_check_live_28$fuel»,
    «$block_check_live_30$fuel»,«$block_check_live_31$fuel»,«$block_check_live_32$fuel»,h,required]
theorem live_debt_report (lc : Lc) (i limit : UInt64) (fuel : Nat) (h : i < limit)
    (required : (binding lc i).required = true) (debt : owed lc (binding lc i).state = true) :
    «$block_check_live_23$fuel» (m := Option) (fuel+7) i limit lc =
    let after := (report lc 1 (binding lc i)).2
    «$block_check_live_23$fuel» (m := Option) fuel (i+1) limit
      {lc with fault := after.fault,func := after.func,sequence_probe := after.sequence_probe} := by
  simp [«$block_check_live_23$fuel»,«$block_check_live_24$fuel»,«$block_check_live_26$fuel»,«$block_check_live_28$fuel»,
    «$block_check_live_29$fuel»,«$block_check_live_31$fuel»,«$block_check_live_32$fuel»,h,required,debt]
theorem origin_owner (lc : Lc) (i limit mark : UInt64) (item : ChildLoan) (fuel : Nat) (h : item.pending = 0) :
    «$block_check_live_16$fuel» (m := Option) (fuel+2) i limit item mark lc =
    «$block_check_live_21$fuel» (m := Option) fuel i limit mark lc item.owner := by
  simp [«$block_check_live_16$fuel»,«$block_check_live_19$fuel»,h]
theorem origin_pending (lc : Lc) (i limit mark : UInt64) (item : ChildLoan) (fuel : Nat) (h : item.pending ≠ 0) :
    «$block_check_live_16$fuel» (m := Option) (fuel+2) i limit item mark lc =
    «$block_check_live_21$fuel» (m := Option) fuel i limit mark lc item.loan.binding := by
  simp [«$block_check_live_16$fuel»,«$block_check_live_20$fuel»,h]
theorem observed_live_0 : «live_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_live_1 : «live_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_live_2 : «live_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_live_3 : «live_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_live_4 : «live_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_live_5 : «live_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_live_6 : «live_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_live_7 : «live_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
end LoopEdge
#print axioms LoopEdge.live_scan_end
#print axioms LoopEdge.live_row_advance
#print axioms LoopEdge.live_debt_report
#print axioms LoopEdge.origin_owner
#print axioms LoopEdge.origin_pending
#print axioms LoopEdge.observed_live_0
#print axioms LoopEdge.observed_live_1
#print axioms LoopEdge.observed_live_2
#print axioms LoopEdge.observed_live_3
#print axioms LoopEdge.observed_live_4
#print axioms LoopEdge.observed_live_5
#print axioms LoopEdge.observed_live_6
#print axioms LoopEdge.observed_live_7
