import ExtractedReceiptBounds
import KernelReceipt.Decode
import KernelReceipt.RUP

/-! ExtractedReceiptBounds is compiled directly from the production
    Vesper source for each check. This proof quantifies over the emitted
    CFG (including its return type, both branches and modular arithmetic).
    No copy of the implementation or generated Lean is stored here. -/
namespace Vesper.Kernel.SourceBounds

-- `UInt64.toNat_sub_of_le` and `omega` rest on `Classical.choice`, which the
-- axiom guard below excludes.
private theorem toNat_sub_within (a b : UInt64) (h : b ≤ a) :
    (a - b).toNat = a.toNat - b.toNat := by
  have le : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp h
  have wrap : 2^64 - b.toNat + a.toNat = a.toNat - b.toNat + 2^64 := by
    rw [Nat.add_comm, ← Nat.add_sub_assoc (Nat.le_of_lt b.toNat_lt), Nat.add_comm,
      Nat.add_sub_assoc le, Nat.add_comm]
  rw [UInt64.toNat_sub, wrap, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.toNat_lt)

theorem checked_payload_end_exact (len start size : UInt64) :
    (Vesper.checked_payload_end len start size).map UInt64.toNat =
      (if start.toNat + size.toNat ≤ len.toNat then some (start.toNat + size.toNat) else none) := by
  by_cases enough : start ≤ len
  · have init := toNat_sub_within len start enough
    have le : start.toNat ≤ len.toNat := UInt64.le_iff_toNat_le.mp enough
    have startInRange : ¬ len < start := fun lt =>
      Nat.not_lt.mpr le (UInt64.lt_iff_toNat_lt.mp lt)
    by_cases fits : size ≤ len - start
    · have inRange : start.toNat + size.toNat ≤ len.toNat := by
        rw [Nat.add_comm]
        exact Nat.add_le_of_le_sub le (init ▸ UInt64.le_iff_toNat_le.mp fits)
      have noWrap : start.toNat + size.toNat < 2^64 :=
        Nat.lt_of_le_of_lt inRange len.toNat_lt
      have sizeInRange : ¬ len - start < size := fun lt =>
        Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp fits) (UInt64.lt_iff_toNat_lt.mp lt)
      simp [Vesper.checked_payload_end, startInRange, sizeInRange,
        inRange, UInt64.toNat_add, Nat.mod_eq_of_lt noWrap]
    · have past : len - start < size :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr fits))
      have noFit : ¬ start.toNat + size.toNat ≤ len.toNat := fun sum => by
        rw [Nat.add_comm] at sum
        exact Nat.not_lt.mpr (Nat.le_sub_of_add_le sum) (init ▸ UInt64.lt_iff_toNat_lt.mp past)
      simp [Vesper.checked_payload_end, startInRange, past, noFit]
  · have past : len < start :=
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr enough))
    have noFit : ¬ start.toNat + size.toNat ≤ len.toNat := fun sum =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) sum) (UInt64.lt_iff_toNat_lt.mp past)
    simp [Vesper.checked_payload_end, past, noFit]

/-- info: 'Vesper.Kernel.SourceBounds.checked_payload_end_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms checked_payload_end_exact

theorem input_clause_id_exact (i : UInt64) (fit : i.toNat + 1 < 2^64) :
    (Vesper.input_clause_id i).toNat = i.toNat + 1 := by
  change (i + 1).toNat = _
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt fit

theorem signed_magnitude_exact (n : UInt64) :
    (Vesper.signed_magnitude n).toNat = n.toNat / 2 := by
  change (n >>> 1).toNat = _
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

open Vesper.KernelReceipt (payloadBits retainedBits digitRadix overflowUnit)

theorem varint_overflow_exact (high : UInt64) :
    (Vesper.varint_overflow_bits high).toNat = high.toNat / overflowUnit := by
  change (high >>> retainedBits.toUInt64).toNat = _
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem varint_digit_exact (high byte : UInt64) :
    (Vesper.append_varint_digit high byte).toNat =
      (high.toNat * digitRadix + byte.toNat % digitRadix) % 2^64 := by
  change ((high <<< payloadBits.toUInt64) + (byte &&& (digitRadix-1).toUInt64)).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_and, Nat.shiftLeft_eq, Nat.mod_add_mod]
  change (high.toNat * digitRadix + (byte.toNat &&& (2^payloadBits - 1))) % 2^64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Composing the extracted guard and join with the bounded recursive
reader accepts exactly a canonical field, leaving the suffix untouched. -/
theorem varint_exact (fuel : Nat) (input rest : List UInt8) (v : UInt64) :
    KernelReceipt.sourceVarint Vesper.varint_overflow_bits Vesper.append_varint_digit
        fuel input = some (v,rest) ↔
      ∃ field, input = field ++ rest ∧ field.length ≤ fuel ∧
        KernelReceipt.EncodesWord field v.toNat :=
  KernelReceipt.sourceVarint_iff varint_overflow_exact varint_digit_exact fuel input rest v

theorem occurrence_exact (s f c : Bool) :
    Vesper.rup_occurrence_allowed s f c = (!s && (f || !c)) := by
  cases s <;> cases f <;> cases c <;> rfl

/-- Each submitted clause follows from the database at that step, using
the emitted helper for every occurrence in every hint. -/
theorem rup_sound {db : Array RUP.Clause} {c : RUP.Clause} {slots : List Nat}
    (ok : RUP.sourceCheck Vesper.rup_occurrence_allowed db c slots = true)
    (a : Nat → Bool) (model : ∀ d ∈ db, RUP.holds a d) : RUP.holds a c :=
  RUP.sourceCheck_sound occurrence_exact ok a model

theorem model_lookup_exact (model : Array UInt64) (i fallback : UInt64)
    (fits : model.size < 2^64) :
    (Vesper.read_model_assignment model i fallback : Except Vesper.RuntimeError UInt64) =
      .ok (model[i.toNat]?.getD fallback) := by
  have len : model.size.toUInt64.toNat = model.size := Nat.mod_eq_of_lt fits
  by_cases h : i.toNat < model.size
  · have small : i < model.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, len]; exact h
    simp [Vesper.read_model_assignment, small, h]
    rfl
  · have past : ¬ i < model.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, len]; exact h
    simp [Vesper.read_model_assignment, past, Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl


end Vesper.Kernel.SourceBounds
