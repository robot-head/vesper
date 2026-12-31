import RecordBoundsExtracted

namespace Vesper.RecordBoundsCorrespondence

theorem header_exact (start finish size header : UInt64) :
    header_fits start finish size header = true ↔
      start.toNat + header.toNat ≤ finish.toNat ∧ finish.toNat ≤ size.toNat := by
  simp [header_fits, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

theorem payload_exact (base finish len api : UInt64) (ordered : base ≤ finish) :
    payload_fits base finish len api = true ↔
      0 < len.toNat ∧ 0 < api.toNat ∧ base.toNat + len.toNat + api.toNat ≤ finish.toNat := by
  have nonzero (x : UInt64) : x ≠ 0 ↔ 0 < x.toNat := by
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
    omega
  simp [payload_fits, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

-- These are the exact arithmetic endpoints used by recover. The two
-- successful guards exclude wraparound; the half-open intervals touch
-- at the same endpoint and each contains at least one byte.
theorem recovered_ranges (start finish size header len api : UInt64)
    (h : header_fits start finish size header = true)
    (p : payload_fits (start + header) finish len api = true) :
    (start + header).toNat = start.toNat + header.toNat ∧
    (start + header + len).toNat = start.toNat + header.toNat + len.toNat ∧
    (start + header + len + api).toNat =
      start.toNat + header.toNat + len.toNat + api.toNat ∧
    (start + header) < (start + header + len) ∧
    (start + header + len) < (start + header + len + api) ∧
    (start + header + len + api) ≤ finish ∧ finish ≤ size := by
  have ⟨hfit, hsize⟩ := (header_exact start finish size header).mp h
  have lim := finish.toNat_lt
  have b : (start + header).toNat = start.toNat + header.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have ordered : start + header ≤ finish := by
    rw [UInt64.le_iff_toNat_le, b]
    exact hfit
  have ⟨hn, ha, hp⟩ := (payload_exact (start + header) finish len api ordered).mp p
  have n : (start + header + len).toNat = start.toNat + header.toNat + len.toNat := by
    rw [UInt64.toNat_add, b, Nat.mod_eq_of_lt (by omega)]
  have a : (start + header + len + api).toNat =
      start.toNat + header.toNat + len.toNat + api.toNat := by
    rw [UInt64.toNat_add, n, Nat.mod_eq_of_lt (by omega)]
  refine ⟨b, n, a, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, b, n]
    omega
  · rw [UInt64.lt_iff_toNat_lt, n, a]
    omega
  · rw [UInt64.le_iff_toNat_le, a]
    omega
  · exact UInt64.le_iff_toNat_le.mpr hsize

-- Actual header size: 25 magic bytes, 32 digest bytes, two 8-byte
-- lengths. These offsets follow the arithmetic in record.recover.
theorem record_header (start finish size : UInt64)
    (h : header_fits start finish size 73 = true) :
    (start + 25 + 32).toNat = start.toNat + 57 ∧
    (start + 25 + 40).toNat = start.toNat + 65 ∧
    (start + 25 + 48).toNat = start.toNat + 73 ∧
    (start + 25 + 48) = start + 73 ∧
    (start + 25 + 48) ≤ finish := by
  have ⟨hfit, _⟩ := (header_exact start finish size 73).mp h
  have lim := finish.toNat_lt
  change start.toNat + 73 ≤ finish.toNat at hfit
  have slot : (start + 25).toNat = start.toNat + 25 := by
    rw [UInt64.toNat_add]
    change (start.toNat + 25) % 2^64 = _
    omega
  have n : (start + 25 + 32).toNat = start.toNat + 57 := by
    rw [UInt64.toNat_add, slot]
    change (start.toNat + 25 + 32) % 2^64 = _
    omega
  have a : (start + 25 + 40).toNat = start.toNat + 65 := by
    rw [UInt64.toNat_add, slot]
    change (start.toNat + 25 + 40) % 2^64 = _
    omega
  have b : (start + 25 + 48).toNat = start.toNat + 73 := by
    rw [UInt64.toNat_add, slot]
    change (start.toNat + 25 + 48) % 2^64 = _
    omega
  refine ⟨n, a, b, ?_, ?_⟩
  · rw [← UInt64.toNat_inj, b, UInt64.toNat_add]
    change start.toNat + 73 = (start.toNat + 73) % 2^64
    omega
  · rw [UInt64.le_iff_toNat_le, b]
    exact hfit

-- Closed boundary and malformed-input controls against actual extraction.
example : header_fits 10 83 83 73 = true := by decide
example : header_fits 10 82 83 73 = false := by decide
example : header_fits 84 83 83 73 = false := by decide
example : header_fits 10 83 82 73 = false := by decide
example : payload_fits 73 75 0 1 = false := by decide
example : payload_fits 73 75 1 0 = false := by decide
example : payload_fits 73 75 2 1 = false := by decide
example : payload_fits 73 75 18446744073709551615 1 = false := by decide
example : payload_fits 18446744073709551613 18446744073709551615 1 1 = true := by decide

#print axioms recovered_ranges
#print axioms record_header

end Vesper.RecordBoundsCorrespondence
