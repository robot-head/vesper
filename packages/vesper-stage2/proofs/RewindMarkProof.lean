import RewindMarkExtract

set_option maxHeartbeats 2000000
open Vesper
namespace RewindMarkProof
set_option autoImplicit false
set_option linter.unusedSimpArgs false

def replayFuel : Nat := 3000

theorem option_names (a b : Option UInt32) :
    same_name a b = (match a,b with | some x, some y => x == y | _,_ => false) := by
  cases a <;> cases b <;> rfl

theorem clear_scan_done (n : Nat) (i bound : UInt64) (flow : BlockFlow) (name : UInt32)
    (h : ¬ i < bound) :
    «$block_clear_dead_1$fuel» (m := Option) (n+2) i bound flow name = some ((), flow) := by
  simp only [«$block_clear_dead_1$fuel», Nat.add_succ, Nat.add_zero, h, decide_false, Bool.false_eq_true, ite_false, «$block_clear_dead_3$fuel»]
  rfl

theorem clear_row (n : Nat) (i bound slot : UInt64) (flow : BlockFlow) (name : UInt32) (row : Discarded) :
    «$block_clear_dead_4$fuel» (m := Option) (n+4) i bound slot flow name row =
    «$block_clear_dead_13$fuel» (m := Option) n i bound
      (if row.live && row.name == name then
        {flow with dead := flow.dead.setIfInBounds slot.toNat {row with live := false},
                   live_dead := flow.live_dead - 1} else flow) name := by
  cases h : row.live <;> cases he : (row.name == name) <;>
    simp only [«$block_clear_dead_4$fuel», «$block_clear_dead_8$fuel», «$block_clear_dead_9$fuel»,
      «$block_clear_dead_10$fuel», «$block_clear_dead_11$fuel», «$block_clear_dead_12$fuel»,
      Nat.add_succ, Nat.add_zero, h, he, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem shadow_mark_row (n : Nat) (i bound slot : UInt64) (flow : BlockFlow) (name : UInt32) (row : Mark) :
    «$block_shadow_4$fuel» (m := Option) (n+4) i bound slot flow name row =
    «$block_shadow_13$fuel» (m := Option) n i bound
      (if row.live && row.name == name then
        {flow with marks := flow.marks.setIfInBounds slot.toNat {row with live := false}} else flow) name := by
  cases h : row.live <;> cases he : (row.name == name) <;>
    simp only [«$block_shadow_4$fuel», «$block_shadow_8$fuel», «$block_shadow_9$fuel»,
      «$block_shadow_10$fuel», «$block_shadow_11$fuel», «$block_shadow_12$fuel»,
      Nat.add_succ, Nat.add_zero, h, he, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem shadow_box_row (n : Nat) (i bound slot : UInt64) (flow : BlockFlow) (name : UInt32) (row : Allocated) :
    «$block_shadow_19$fuel» (m := Option) (n+4) i bound slot flow name row =
    «$block_shadow_28$fuel» (m := Option) n i bound
      (if row.live && row.name == name then
        {flow with boxes := flow.boxes.setIfInBounds slot.toNat {row with live := false}} else flow) name := by
  cases h : row.live <;> cases he : (row.name == name) <;>
    simp only [«$block_shadow_19$fuel», «$block_shadow_23$fuel», «$block_shadow_24$fuel»,
      «$block_shadow_25$fuel», «$block_shadow_26$fuel», «$block_shadow_27$fuel»,
      Nat.add_succ, Nat.add_zero, h, he, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem no_mark (n : Nat) (flow : BlockFlow) (site : Ex) (discard : Bool) :
    «close_mark$fuel» (m := Option) (n+3) flow site none discard = some (none,flow) := by
  rfl

theorem close_scan_done (n : Nat) (i bound : UInt64) (name : UInt32)
    (discard : Bool) (flow : BlockFlow) (site : Ex) (h : ¬ i < bound) :
    «$block_close_mark_5$fuel» (m := Option) (n+2) i bound name discard flow site = some (none, flow) := by
  simp only [«$block_close_mark_5$fuel», Nat.add_succ, Nat.add_zero, h, decide_false, Bool.false_eq_true, ite_false, «$block_close_mark_7$fuel»]
  rfl

theorem close_mark_row (n : Nat) (i bound slot : UInt64) (name : UInt32)
    (discard : Bool) (flow : BlockFlow) (site : Ex) (row : Mark) :
    «$block_close_mark_8$fuel» (m := Option) (n+3) i bound slot name discard flow site row =
    (if row.live && row.name == name then
      «$block_close_mark_15$fuel» (m := Option) n slot row discard flow site
     else «$block_close_mark_16$fuel» (m := Option) n i bound name discard flow site) := by
  cases h : row.live <;> cases he : (row.name == name) <;>
    simp only [«$block_close_mark_8$fuel», «$block_close_mark_12$fuel», «$block_close_mark_13$fuel»,
      «$block_close_mark_14$fuel», Nat.add_succ, Nat.add_zero, h, he, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem commit_mark_row (n : Nat) (slot : UInt64) (row : Mark) (flow : BlockFlow) (site : Ex) :
    «$block_close_mark_15$fuel» (m := Option) (n+2) slot row false flow site =
    some (none, {flow with marks := flow.marks.setIfInBounds slot.toNat {row with live := false}}) := by
  rfl

theorem rewind_mark_row (n : Nat) (slot : UInt64) (row : Mark) (flow : BlockFlow) (site : Ex) :
    «$block_close_mark_15$fuel» (m := Option) (n+3) slot row true flow site =
    «$block_close_mark_22$fuel» (m := Option) n 0 flow.boxes.size.toUInt64 slot {row with live := false}
      {flow with marks := flow.marks.setIfInBounds slot.toNat {row with live := false}} site := by
  rfl

theorem rewind_box_row (n : Nat) (i bound slot : UInt64) (mark : Mark)
    (flow : BlockFlow) (site : Ex) (row : Allocated) :
    «$block_close_mark_25$fuel» (m := Option) (n+3) i bound slot mark flow site row =
    (if row.live && row.mark == slot then
      «$block_close_mark_32$fuel» (m := Option) n i bound slot mark row flow site
     else «$block_close_mark_33$fuel» (m := Option) n i bound slot mark flow site) := by
  cases h : row.live <;> cases he : (row.mark == slot) <;>
    simp only [«$block_close_mark_25$fuel», «$block_close_mark_29$fuel», «$block_close_mark_30$fuel»,
      «$block_close_mark_31$fuel», Nat.add_succ, Nat.add_zero, h, he, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

theorem rewind_append (n : Nat) (i bound slot : UInt64) (mark : Mark)
    (row : Allocated) (flow next : BlockFlow) (site : Ex)
    (h : «clear_dead$fuel» (m := Option) n flow row.name = some ((),next)) :
    «$block_close_mark_32$fuel» (m := Option) (n+1) i bound slot mark row flow site =
    «$block_close_mark_34$fuel» (m := Option) n i bound slot mark
      {flow with dead := next.dead.push (Discarded.mk row.name site true), live_dead := inc next.live_dead} site := by
  simp only [«$block_close_mark_32$fuel», Nat.add_succ, Nat.add_zero, h]
  rfl

theorem rewind_scan_done (n : Nat) (i bound slot : UInt64) (mark : Mark)
    (flow : BlockFlow) (site : Ex) (h : ¬ i < bound) :
    «$block_close_mark_22$fuel» (m := Option) (n+2) i bound slot mark flow site =
    some (some mark,flow) := by
  simp only [«$block_close_mark_22$fuel», Nat.add_succ, Nat.add_zero, h, decide_false, Bool.false_eq_true, ite_false, «$block_close_mark_24$fuel»]
  rfl

theorem name_case_0 : name_observe 0 = true := by decide +kernel
theorem name_case_1 : name_observe 1 = true := by decide +kernel
theorem name_case_2 : name_observe 2 = true := by decide +kernel
theorem name_case_3 : name_observe 3 = true := by decide +kernel
theorem name_case_4 : name_observe 4 = true := by decide +kernel
theorem shadow_case_0 : «shadow_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem shadow_case_1 : «shadow_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem shadow_case_2 : «shadow_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem shadow_case_3 : «shadow_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem shadow_case_4 : «shadow_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem shadow_case_5 : «shadow_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem shadow_case_6 : «shadow_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem shadow_case_7 : «shadow_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem shadow_case_8 : «shadow_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem close_case_0 : «close_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem close_case_1 : «close_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem close_case_2 : «close_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem close_case_3 : «close_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem close_case_4 : «close_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem close_case_5 : «close_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem close_case_6 : «close_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem close_case_7 : «close_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem close_case_8 : «close_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem close_case_9 : «close_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem close_case_10 : «close_observe$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem close_case_11 : «close_observe$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem close_case_12 : «close_observe$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem close_case_13 : «close_observe$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel
theorem close_case_14 : «close_observe$fuel» (m := Option) replayFuel 14 = some true := by decide +kernel

#print axioms option_names
#print axioms clear_scan_done
#print axioms clear_row
#print axioms shadow_mark_row
#print axioms shadow_box_row
#print axioms no_mark
#print axioms close_scan_done
#print axioms close_mark_row
#print axioms commit_mark_row
#print axioms rewind_mark_row
#print axioms rewind_box_row
#print axioms rewind_append
#print axioms rewind_scan_done
#print axioms name_case_0
#print axioms name_case_1
#print axioms name_case_2
#print axioms name_case_3
#print axioms name_case_4
#print axioms shadow_case_0
#print axioms shadow_case_1
#print axioms shadow_case_2
#print axioms shadow_case_3
#print axioms shadow_case_4
#print axioms shadow_case_5
#print axioms shadow_case_6
#print axioms shadow_case_7
#print axioms shadow_case_8
#print axioms close_case_0
#print axioms close_case_1
#print axioms close_case_2
#print axioms close_case_3
#print axioms close_case_4
#print axioms close_case_5
#print axioms close_case_6
#print axioms close_case_7
#print axioms close_case_8
#print axioms close_case_9
#print axioms close_case_10
#print axioms close_case_11
#print axioms close_case_12
#print axioms close_case_13
#print axioms close_case_14
end RewindMarkProof
