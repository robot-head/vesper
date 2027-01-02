import LoopExitExtract
open Vesper
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace LoopEdge
def replayFuel : Nat := 3000

theorem dead_unchanged (lc : Lc) (site : Ex) (toExit : Bool) (h : lc.dead = true) :
    leave_loop lc toExit site = ((),lc) := by simp [leave_loop,Id.run,pure,h]
theorem no_frame (lc : Lc) (site : Ex) (toExit : Bool) (h : lc.dead = false) (empty : lc.loops.back? = none) :
    leave_loop lc toExit site = ((),{lc with loops := lc.loops.pop, dead := true}) := by
  simp [leave_loop,Id.run,pure,h,empty]
theorem push_final_frame (lc : Lc) (frame : Lp) :
    «$block_leave_loop_16» frame lc = ((),{lc with loops := lc.loops.push frame, dead := true}) := by
  simp [Id.run,pure]
theorem first_exit_install (lc : Lc) (frame : Lp) (now : Snapshot) (h : frame.has_exit = false) :
    «$block_leave_loop_14» frame now lc =
      ((),{lc with loops := lc.loops.push {frame with exit := now, has_exit := true}, dead := true}) := by
  simp [Id.run,pure,h]
theorem later_exit_join (lc : Lc) (frame : Lp) (now : Snapshot) (h : frame.has_exit = true) :
    «$block_leave_loop_14» frame now lc =
      let next := join_into lc frame.exit now
      ((),{next.2.1 with loops := next.2.1.loops.push {frame with exit := next.2.2},dead := true}) := by
  simp [Id.run,pure,h]
theorem stream_first_report (lc : Lc) (code : UInt8) (site : Ex) (h : lc.fault.code = 0) :
    report_stream_control lc code site = ((),{lc with fault := ⟨code,4294967295,0,site.s0,site.s1,lc.func⟩}) := by
  simp [report_stream_control,Id.run,pure,h]
theorem stream_existing_report (lc : Lc) (code : UInt8) (site : Ex) (h : lc.fault.code ≠ 0) :
    report_stream_control lc code site = ((),lc) := by simp [report_stream_control,Id.run,pure,h]
theorem observed_exit_0 : «exit_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_exit_1 : «exit_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_exit_2 : «exit_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_exit_3 : «exit_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_exit_4 : «exit_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_exit_5 : «exit_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_exit_6 : «exit_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_exit_7 : «exit_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_exit_8 : «exit_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_exit_9 : «exit_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
end LoopEdge
#print axioms LoopEdge.dead_unchanged
#print axioms LoopEdge.no_frame
#print axioms LoopEdge.push_final_frame
#print axioms LoopEdge.first_exit_install
#print axioms LoopEdge.later_exit_join
#print axioms LoopEdge.stream_first_report
#print axioms LoopEdge.stream_existing_report
#print axioms LoopEdge.observed_exit_0
#print axioms LoopEdge.observed_exit_1
#print axioms LoopEdge.observed_exit_2
#print axioms LoopEdge.observed_exit_3
#print axioms LoopEdge.observed_exit_4
#print axioms LoopEdge.observed_exit_5
#print axioms LoopEdge.observed_exit_6
#print axioms LoopEdge.observed_exit_7
#print axioms LoopEdge.observed_exit_8
#print axioms LoopEdge.observed_exit_9
