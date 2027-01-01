import LeafExtract

namespace Vesper.ObjectCoverageProof

theorem span_exact (start len size : UInt64) :
    span_in_bounds start len size = true ↔
      start.toNat + len.toNat ≤ size.toNat := by
  simp [span_in_bounds, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

theorem table_exact (start count entry size : UInt64) :
    table_in_bounds start count entry size = true ↔
      0 < entry.toNat ∧ start.toNat + count.toNat * entry.toNat ≤ size.toNat := by
  have nonzero (x : UInt64) : x ≠ 0 ↔ 0 < x.toNat := by
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
    omega
  simp [table_in_bounds, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_div, nonzero] <;> try omega
  all_goals rw [Nat.le_div_iff_mul_le (by assumption)] <;> omega

theorem selected_exact (selection : Symbols) (code external : Bool) :
    selected selection code external =
      match selection with
      | .ObjectFunctions => code
      | .ObjectExportedCode => code && external
      | .ObjectExportedData => !code && external
      | .ObjectLocalData => !code && !external := by
  cases selection <;> cases code <;> cases external <;> rfl

theorem field_exact (rows : Array UInt64) (row column : UInt64)
    (hsize : rows.size < 2 ^ 64) (hrow : row.toNat < rows.size / 5)
    (hcolumn : column.toNat < 5) :
    object_field rows row column = rows[row.toNat * 5 + column.toNat]'(by omega) := by
  have hm : (row * 5).toNat = row.toNat * 5 := by
    rw [UInt64.toNat_mul]
    change (row.toNat * 5) % 2^64 = _
    omega
  have ha : (row * 5 + column).toNat = row.toNat * 5 + column.toNat := by
    rw [UInt64.toNat_add, hm]
    change (row.toNat * 5 + column.toNat) % 2^64 = _
    omega
  have hi : row.toNat * 5 + column.toNat < rows.size := by omega
  simp [object_field, «Option::unwrap_or», Id.run, pure, ha]
  rw [getElem?_pos rows _ hi]

-- Boundary, malformed table and visibility controls against generated terms.
example : span_in_bounds 18446744073709551615 1 18446744073709551615 = false := by decide
example : span_in_bounds 18446744073709551614 1 18446744073709551615 = true := by decide
example : table_in_bounds 10 3 4 22 = true := by decide
example : table_in_bounds 10 3 4 21 = false := by decide
example : table_in_bounds 10 0 0 10 = false := by decide
example : table_in_bounds 11 0 1 10 = false := by decide
example : table_in_bounds 0 18446744073709551615 2 18446744073709551615 = false := by decide
example : selected .ObjectExportedCode true false = false := by decide
example : selected .ObjectLocalData false false = true := by decide
example : object_field #[11,12,13,14,15,21,22,23,24,25] 1 3 = 24 := by decide

#print axioms span_exact
#print axioms table_exact
#print axioms selected_exact
#print axioms field_exact

end Vesper.ObjectCoverageProof
