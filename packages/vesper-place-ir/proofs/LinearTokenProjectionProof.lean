import Extract
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Vesper.LinearTokens

theorem name_slot_exact (named : Array UInt32) (name : UInt64) :
    «name_slot» named name = (named[name.toNat]?).getD 4294967295 := by rfl

theorem value_slot_exact (b : Body) (value : UInt64) :
    «value_slot» b value = (b.valued[value.toNat]?).getD 4294967295 := by rfl

-- The actual emitted parts scan selects the first row with both keys.
inductive PartScan (parts : Array Part) (parent name : UInt32) (bound : UInt64) :
    UInt64 → UInt32 → Nat → Prop
| exhausted {i} (h : ¬ i < bound) : PartScan parts parent name bound i 4294967295 2
| hit {i row} (h : i < bound) (read : parts[i.toNat]? = some row)
    (p : row.parent = parent) (n : row.name = name) :
    PartScan parts parent name bound i row.slot 6
| missing {i result cost} (h : i < bound) (read : parts[i.toNat]? = none)
    (rest : PartScan parts parent name bound (i+1) result cost) :
    PartScan parts parent name bound i result (cost+5)
| skip {i row result cost} (h : i < bound) (read : parts[i.toNat]? = some row)
    (diff : row.parent ≠ parent ∨ row.name ≠ name)
    (rest : PartScan parts parent name bound (i+1) result cost) :
    PartScan parts parent name bound i result (cost+9)

theorem part_scan (parts : Array Part) (parent name : UInt32) (bound i : UInt64)
    (result : UInt32) (cost : Nat) (cert : PartScan parts parent name bound i result cost) (fuel : Nat) :
    «$block_part_slot_1$fuel» (m:=Option) (fuel+cost) i bound name parent parts = some result := by
  induction cert with
  | exhausted h => simp [«$block_part_slot_1$fuel», h]
  | hit h read p n =>
    simp [«$block_part_slot_1$fuel», «$block_part_slot_2$fuel», «$block_part_slot_5$fuel», «$block_part_slot_7$fuel», «$block_part_slot_9$fuel», h, read, p, n]
  | @missing i result cost h read rest ih =>
    rw [show fuel+(cost+5)=(fuel+cost)+5 by omega]
    simp [«$block_part_slot_1$fuel», «$block_part_slot_2$fuel», «$block_part_slot_6$fuel», «$block_part_slot_4$fuel», «$block_part_slot_14$fuel», h, read, ih]
  | @skip i row result cost h read diff rest ih =>
    rw [show fuel+(cost+9)=(fuel+cost)+9 by omega]
    by_cases hp : row.parent = parent
    · have hn : row.name ≠ name := diff.resolve_left (fun h => h hp)
      simp [«$block_part_slot_1$fuel», «$block_part_slot_2$fuel», «$block_part_slot_5$fuel», «$block_part_slot_7$fuel», «$block_part_slot_9$fuel», «$block_part_slot_11$fuel», «$block_part_slot_12$fuel», «$block_part_slot_4$fuel», «$block_part_slot_14$fuel», h, read, hp, hn, ih]
    · simp [«$block_part_slot_1$fuel», «$block_part_slot_2$fuel», «$block_part_slot_5$fuel», «$block_part_slot_8$fuel», «$block_part_slot_9$fuel», «$block_part_slot_11$fuel», «$block_part_slot_12$fuel», «$block_part_slot_4$fuel», «$block_part_slot_14$fuel», h, read, hp, ih]

theorem part_result (parts : Array Part) (parent name result : UInt32) (cost fuel : Nat)
    (cert : PartScan parts parent name parts.size.toUInt64 0 result cost) :
    «part_slot$fuel» (m:=Option) (fuel+cost+2) parts parent name = some result := by
  simpa [«part_slot$fuel»] using part_scan parts parent name parts.size.toUInt64 0 result cost cert fuel

-- Actual successful path step passes the selected child, not the root,
-- to the actual emitted continuation; the finite part scan is supplied.
theorem projected_step (parts : Array Part) (p : Program) (path i bound : UInt64)
    (slot next : UInt32) (borrow : Bool) (fuel : Nat)
    (h : i < bound) (present : next ≠ 4294967295)
    (lookup : «part_slot$fuel» (m:=Option) (fuel+3) parts slot («Program::path_name» p path i) = some next) :
    «$block_projected_slot_1$fuel» (m:=Option) (fuel+5) i bound slot borrow p parts path =
      «$block_projected_slot_1$fuel» (m:=Option) fuel (i+1) bound next borrow p parts path := by
  simp [«$block_projected_slot_1$fuel», «$block_projected_slot_2$fuel», «$block_projected_slot_5$fuel», «$block_projected_slot_6$fuel», «$block_projected_slot_23$fuel», h, lookup, present]

theorem projected_exhausted (parts : Array Part) (p : Program) (path i bound : UInt64)
    (slot : UInt32) (borrow : Bool) (fuel : Nat) (h : ¬ i < bound) :
    «$block_projected_slot_1$fuel» (m:=Option) (fuel+2) i bound slot borrow p parts path = some slot := by
  simp [«$block_projected_slot_1$fuel», h]

theorem projected_move_missing (parts : Array Part) (p : Program) (path i bound : UInt64)
    (slot : UInt32) (fuel : Nat) (h : i < bound)
    (lookup : «part_slot$fuel» (m:=Option) (fuel+2) parts slot («Program::path_name» p path i) = some 4294967295) :
    «$block_projected_slot_1$fuel» (m:=Option) (fuel+4) i bound slot false p parts path = some 4294967295 := by
  simp [«$block_projected_slot_1$fuel», «$block_projected_slot_2$fuel», h, lookup]

#print axioms name_slot_exact
#print axioms value_slot_exact
#print axioms part_scan
#print axioms part_result
#print axioms projected_step
#print axioms projected_exhausted
#print axioms projected_move_missing
end Vesper.LinearTokens
