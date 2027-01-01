import LoopCustodyExtract
open Vesper
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace LoopEdge
def replayFuel : Nat := 3000

theorem head_attach_transition (lc : Lc) (frame : Lp) (now : Snapshot) (child : ChildLoan)
    (i limit : UInt64) (fuel : Nat) (rows : Array ChildLoan)
    (a : «attach_child$fuel» (m := Option) fuel frame.head.children child = some ((),rows)) :
    «$block_leave_loop_29$fuel» (m := Option) (fuel+1) i limit frame now child lc =
      if frame.head.children.size.toUInt64 ≠ rows.size.toUInt64 then
        «$block_leave_loop_32$fuel» (m := Option) fuel i limit {frame with head := {frame.head with children := rows}} now child lc
      else «$block_leave_loop_33$fuel» (m := Option) fuel i limit {frame with head := {frame.head with children := rows}} now child lc := by
  by_cases h : frame.head.children.size.toUInt64 = rows.size.toUInt64 <;> simp [«$block_leave_loop_29$fuel»,a,h]
theorem added_non_scope (lc : Lc) (frame : Lp) (now : Snapshot) (child : ChildLoan)
    (i limit : UInt64) (fuel : Nat) (h : child.loan.kind ≠ 3) :
    «$block_leave_loop_32$fuel» (m := Option) (fuel+3) i limit frame now child lc =
    «$block_leave_loop_37$fuel» (m := Option) fuel i limit {frame with revisit := true} now child lc := by
  simp [«$block_leave_loop_32$fuel»,«$block_leave_loop_34$fuel»,«$block_leave_loop_35$fuel»,h]
theorem added_scope (lc : Lc) (frame : Lp) (now : Snapshot) (child : ChildLoan)
    (i limit : UInt64) (fuel : Nat) (h : child.loan.kind = 3) :
    «$block_leave_loop_32$fuel» (m := Option) (fuel+3) i limit frame now child lc =
    «$block_leave_loop_37$fuel» (m := Option) fuel i limit frame now child lc := by
  simp [«$block_leave_loop_32$fuel»,«$block_leave_loop_34$fuel»,«$block_leave_loop_36$fuel»,h]
theorem duplicate_no_revisit (lc : Lc) (frame : Lp) (now : Snapshot) (child : ChildLoan)
    (i limit : UInt64) (fuel : Nat) :
    «$block_leave_loop_33$fuel» (m := Option) (fuel+3) i limit frame now child lc =
    «$block_leave_loop_37$fuel» (m := Option) fuel i limit frame now child lc := by
  simp [«$block_leave_loop_33$fuel»,«$block_leave_loop_34$fuel»,«$block_leave_loop_36$fuel»]
theorem may_skip_attach (lc : Lc) (frame : Lp) (now : Snapshot) (child : ChildLoan)
    (i limit : UInt64) (fuel : Nat) (rows : Array ChildLoan) (h : frame.may_skip = true)
    (a : «attach_child$fuel» (m := Option) fuel frame.exit.children child = some ((),rows)) :
    «$block_leave_loop_37$fuel» (m := Option) (fuel+2) i limit frame now child lc =
    «$block_leave_loop_40$fuel» (m := Option) fuel i limit {frame with exit := {frame.exit with children := rows}} now lc := by
  simp [«$block_leave_loop_37$fuel»,«$block_leave_loop_38$fuel»,h,a]
theorem no_skip_exit (lc : Lc) (frame : Lp) (now : Snapshot) (child : ChildLoan)
    (i limit : UInt64) (fuel : Nat) (h : frame.may_skip = false) :
    «$block_leave_loop_37$fuel» (m := Option) (fuel+2) i limit frame now child lc =
    «$block_leave_loop_40$fuel» (m := Option) fuel i limit frame now lc := by
  simp [«$block_leave_loop_37$fuel»,«$block_leave_loop_39$fuel»,h]
theorem observed_custody_0 : «custody_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_custody_1 : «custody_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_custody_2 : «custody_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_custody_3 : «custody_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_custody_4 : «custody_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_custody_5 : «custody_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_custody_6 : «custody_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_custody_7 : «custody_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_custody_8 : «custody_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
end LoopEdge
#print axioms LoopEdge.head_attach_transition
#print axioms LoopEdge.added_non_scope
#print axioms LoopEdge.added_scope
#print axioms LoopEdge.duplicate_no_revisit
#print axioms LoopEdge.may_skip_attach
#print axioms LoopEdge.no_skip_exit
#print axioms LoopEdge.observed_custody_0
#print axioms LoopEdge.observed_custody_1
#print axioms LoopEdge.observed_custody_2
#print axioms LoopEdge.observed_custody_3
#print axioms LoopEdge.observed_custody_4
#print axioms LoopEdge.observed_custody_5
#print axioms LoopEdge.observed_custody_6
#print axioms LoopEdge.observed_custody_7
#print axioms LoopEdge.observed_custody_8
