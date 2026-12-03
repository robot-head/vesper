namespace BTreeSearch
open Vesper

private theorem scan_window (keys : Array K) (base count : UInt64) (stop : K → Bool)
    (answer : UInt64)
    (observed : ∀ (i : UInt64), i < count → ∃ x,
      keys[(base + i).toNat]? = some x ∧
      (i < answer → stop x = false) ∧ (i = answer → stop x = true))
    (fuel : Nat) (lo hi : UInt64) (valid : lo ≤ hi) (inside : hi ≤ count)
    (start : lo ≤ answer) (enough : hi.toNat - lo.toNat < fuel) :
    «row_bound$fuel» (m := Option) fuel keys base count lo hi stop =
      some (if answer < hi then answer else hi) := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ f ih =>
    by_cases equal : lo = hi
    · subst hi
      simp [«row_bound$fuel», UInt64.not_lt.mpr start]
    have nonempty : lo < hi := Nat.lt_of_le_of_ne valid (fun h => equal (UInt64.toNat_inj.mp h))
    have wordWidth : (hi - lo).toNat = hi.toNat - lo.toNat :=
      UInt64.toNat_sub_of_le _ _ valid
    by_cases one : hi - lo = 1
    · have widthOne : hi.toNat - lo.toNat = 1 := by rw [← wordWidth, one]; rfl
      obtain ⟨x, atIndex, before, hit⟩ := observed lo (Nat.lt_of_lt_of_le nonempty inside)
      simp only [UInt64.toNat_add] at atIndex
      by_cases found : lo = answer
      · subst answer
        simp [«row_bound$fuel», UInt64.not_le.mpr nonempty, one, atIndex, hit rfl, nonempty]
      · have smaller : lo < answer := Nat.lt_of_le_of_ne start (fun h => found (UInt64.toNat_inj.mp h))
        have endLe : hi ≤ answer := by
          change hi.toNat ≤ answer.toNat
          change lo.toNat < answer.toNat at smaller
          omega
        simp [«row_bound$fuel», UInt64.not_le.mpr nonempty, one, atIndex, before smaller, UInt64.not_lt.mpr endLe]
    · let mid := lo + (hi - lo) / 2
      have hiFits := hi.toNat_lt_size
      have loLt : lo.toNat < hi.toNat := nonempty
      have widthGt : 1 < hi.toNat - lo.toNat := by
        apply Classical.byContradiction
        intro h
        have e : (hi - lo).toNat = (1 : UInt64).toNat := by rw [wordWidth]; change _ = 1; omega
        exact one (UInt64.toNat_inj.mp e)
      have midVal : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        dsimp [mid]
        rw [UInt64.toNat_add, UInt64.toNat_div, wordWidth]
        change _ % UInt64.size = _
        apply Nat.mod_eq_of_lt
        change lo.toNat + (hi.toNat - lo.toNat) / 2 < UInt64.size
        omega
      have left : lo < mid := by change lo.toNat < mid.toNat; omega
      have right : mid < hi := by change mid.toNat < hi.toNat; omega
      have h₁ := ih lo mid (UInt64.le_of_lt left) (UInt64.le_trans (UInt64.le_of_lt right) inside) start (by omega)
      by_cases prior : answer < mid
      · rw [ite_eq_left prior] at h₁
        have small := UInt64.lt_trans prior right
        have neq : answer ≠ mid := fun e => (UInt64.lt_irrefl _ (e ▸ prior))
        dsimp [mid] at h₁ neq
        simp [«row_bound$fuel», UInt64.not_le.mpr nonempty, one, h₁, neq, small]
      · have beyond : mid ≤ answer := UInt64.not_lt.mp prior
        rw [ite_eq_right prior] at h₁
        have h₂ := ih mid hi (UInt64.le_of_lt right) inside beyond (by omega)
        dsimp [mid] at h₁ h₂
        simp [«row_bound$fuel», UInt64.not_le.mpr nonempty, one, h₁, h₂]

-- An occupied arena row refines the list supplied to leafPos or route.
-- The result is the first selected position, or the count if there is none.
theorem first_selected (keys : Array K) (base count : UInt64) (row : List K)
    (stop : K → Bool) (size : row.length = count.toNat)
    (occupied : ∀ i : UInt64, i < count → keys[(base + i).toNat]? = row[i.toNat]?) :
    «row_bound$fuel» (m := Option) (count.toNat + 1) keys base count 0 count stop =
      some (row.findIdx stop).toUInt64 := by
  let a := (row.findIdx stop).toUInt64
  have bound : row.findIdx stop ≤ count.toNat := size ▸ List.findIdx_le_length
  have fits : row.findIdx stop < UInt64.size := Nat.lt_of_le_of_lt bound count.toNat_lt_size
  have aNat : a.toNat = row.findIdx stop := Nat.mod_eq_of_lt fits
  have selected : ∀ i : UInt64, i < count → ∃ x, keys[(base + i).toNat]? = some x ∧
      (i < a → stop x = false) ∧ (i = a → stop x = true) := by
    intro i inside
    have iRow : i.toNat < row.length := size ▸ inside
    refine ⟨row[i.toNat], (occupied i inside).trans (List.getElem?_eq_getElem iRow), ?_, ?_⟩
    · intro less
      have before : i.toNat < row.findIdx stop := aNat ▸ less
      exact List.not_of_lt_findIdx before
    · intro eq
      subst i
      apply List.findIdx_of_getElem?_eq_some (xs := row)
      rw [← aNat]
      exact List.getElem?_eq_getElem iRow
  have checked := scan_window keys base count stop a selected (count.toNat + 1)
    0 count (by change 0 ≤ count.toNat; omega) (UInt64.le_rfl)
    (by change 0 ≤ a.toNat; omega) (by simp)
  by_cases before : a < count
  · simpa [before, a] using checked
  · have same : a = count := UInt64.toNat_inj.mp (by
      have le := UInt64.not_lt.mp before
      change count.toNat ≤ a.toNat at le
      omega)
    simpa [same, a] using checked

theorem leaf_slot (keys : Array K) (base count : UInt64) (row : List K) (key : K)
    (less : K → K → Bool) (size : row.length = count.toNat)
    (occupied : ∀ i : UInt64, i < count → keys[(base + i).toNat]? = row[i.toNat]?) :
    «leaf_bound$fuel» (m := Option) (count.toNat + 2) keys base count key less =
      some (row.findIdx fun x => !less x key).toUInt64 := by
  simpa [«leaf_bound$fuel»] using first_selected keys base count row (fun x => !less x key) size occupied

theorem child_slot (keys : Array K) (base count : UInt64) (row : List K) (key : K)
    (less : K → K → Bool) (size : row.length = count.toNat)
    (occupied : ∀ i : UInt64, i < count → keys[(base + i).toNat]? = row[i.toNat]?) :
    «child_bound$fuel» (m := Option) (count.toNat + 2) keys base count key less =
      some (row.findIdx fun x => less key x).toUInt64 := by
  simpa [«child_bound$fuel»] using first_selected keys base count row (fun x => less key x) size occupied

end BTreeSearch
