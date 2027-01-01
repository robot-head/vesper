import LoopBackExtract
open Vesper
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace LoopEdge
def replayFuel : Nat := 3000

theorem back_done (lc : Lc) (frame : Lp) (now : Snapshot) (i limit : UInt64) (fuel : Nat) (h : ¬ i < limit) :
    «$block_leave_loop_42$fuel» (m := Option) (fuel+4) i limit frame now lc =
      some ((),{lc with loops := lc.loops.push frame,dead := true}) := by
  simp [«$block_leave_loop_42$fuel»,h]
theorem back_skip_increment (lc : Lc) (frame : Lp) (now : Snapshot) (i limit : UInt64) (fuel : Nat) :
    «$block_leave_loop_58$fuel» (m := Option) (fuel+3) i limit frame now lc =
    «$block_leave_loop_42$fuel» (m := Option) fuel (i+1) limit frame now lc := by
  simp [«$block_leave_loop_58$fuel»,«$block_leave_loop_59$fuel»,«$block_leave_loop_63$fuel»]
theorem back_report_required (lc : Lc) (frame : Lp) (now : Snapshot) (b : Lb) (i limit : UInt64) (fuel : Nat) (h : b.required = true) :
    «$block_leave_loop_57$fuel» (m := Option) (fuel+5) i limit b frame now lc =
    let after := (report lc 2 b).2
    «$block_leave_loop_42$fuel» (m := Option) fuel (i+1) limit frame now
      {lc with fault := after.fault, func := after.func, sequence_probe := after.sequence_probe} := by
  simp [«$block_leave_loop_57$fuel»,«$block_leave_loop_60$fuel»,«$block_leave_loop_62$fuel»,
    «$block_leave_loop_59$fuel»,«$block_leave_loop_63$fuel»,h]
theorem back_report_nonrequired (lc : Lc) (frame : Lp) (now : Snapshot) (b : Lb) (i limit : UInt64) (fuel : Nat) (h : b.required = false) :
    «$block_leave_loop_57$fuel» (m := Option) (fuel+5) i limit b frame now lc =
    let after := (report lc 4 b).2
    «$block_leave_loop_42$fuel» (m := Option) fuel (i+1) limit frame now
      {lc with fault := after.fault, func := after.func, sequence_probe := after.sequence_probe} := by
  simp [«$block_leave_loop_57$fuel»,«$block_leave_loop_61$fuel»,«$block_leave_loop_62$fuel»,
    «$block_leave_loop_59$fuel»,«$block_leave_loop_63$fuel»,h]
theorem back_moved_gate (lc : Lc) (frame : Lp) (now : Snapshot) (b : Lb) (i limit : UInt64) (fuel : Nat) :
    «$block_leave_loop_51$fuel» (m := Option) (fuel+4) i limit b frame 1 now lc =
    «$block_leave_loop_57$fuel» (m := Option) fuel i limit b frame now lc := by
  simp [«$block_leave_loop_51$fuel»,«$block_leave_loop_54$fuel»,«$block_leave_loop_56$fuel»,«$block_leave_loop_53$fuel»]
theorem back_split_gate (lc : Lc) (frame : Lp) (now : Snapshot) (b : Lb) (i limit s : UInt64) (fuel : Nat) (h : 3 ≤ s) (ne : s ≠ 1) :
    «$block_leave_loop_51$fuel» (m := Option) (fuel+4) i limit b frame s now lc =
    «$block_leave_loop_57$fuel» (m := Option) fuel i limit b frame now lc := by
  simp [«$block_leave_loop_51$fuel»,«$block_leave_loop_55$fuel»,«$block_leave_loop_56$fuel»,«$block_leave_loop_53$fuel»,h,ne]
theorem observed_back_0 : «back_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_back_1 : «back_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_back_2 : «back_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_back_3 : «back_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_back_4 : «back_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_back_5 : «back_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_back_6 : «back_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_back_7 : «back_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_back_8 : «back_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
end LoopEdge
#print axioms LoopEdge.back_done
#print axioms LoopEdge.back_skip_increment
#print axioms LoopEdge.back_report_required
#print axioms LoopEdge.back_report_nonrequired
#print axioms LoopEdge.back_moved_gate
#print axioms LoopEdge.back_split_gate
#print axioms LoopEdge.observed_back_0
#print axioms LoopEdge.observed_back_1
#print axioms LoopEdge.observed_back_2
#print axioms LoopEdge.observed_back_3
#print axioms LoopEdge.observed_back_4
#print axioms LoopEdge.observed_back_5
#print axioms LoopEdge.observed_back_6
#print axioms LoopEdge.observed_back_7
#print axioms LoopEdge.observed_back_8
