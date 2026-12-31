import GateFullExtracted

namespace Vesper.GateSearch
open Vesper

def radix : Nat := 2

theorem operands (a b gate : UInt64) :
    gate_operands a b gate = true ↔
      2 ≤ a.toNat ∧ 2 ≤ b.toNat ∧ a.toNat / radix < gate.toNat ∧ b.toNat / radix < gate.toNat := by
  simp [gate_operands, radix, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, Id.run, pure]
  split <;> simp_all
  · split <;> simp_all
    · split <;> simp_all <;> omega
    · omega
  · omega

theorem first (inputs a b : UInt64) :
    (first_consumer inputs a b).toNat =
      max (a.toNat / radix) (b.toNat / radix) - inputs.toNat := by
  by_cases ab : b < a
  · have natAB := UInt64.lt_iff_toNat_lt.mp ab
    have maxAB : max (a.toNat / radix) (b.toNat / radix) = a.toNat / radix := by
      apply Nat.max_eq_left
      unfold radix
      omega
    rw [maxAB]
    by_cases h : inputs < a / 2
    · have natH := UInt64.lt_iff_toNat_lt.mp h
      have bound := UInt64.toNat_lt inputs
      have boundA := UInt64.toNat_lt a
      simp [first_consumer, ab, h, UInt64.toNat_sub, UInt64.toNat_div, radix] at *
      omega
    · have natH := UInt64.not_lt.mp h
      simp [first_consumer, ab, h, UInt64.toNat_div, radix, UInt64.le_iff_toNat_le] at *
      omega
  · have natAB := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ab)
    have maxAB : max (a.toNat / radix) (b.toNat / radix) = b.toNat / radix := by
      apply Nat.max_eq_right
      unfold radix
      omega
    rw [maxAB]
    by_cases h : inputs < b / 2
    · have natH := UInt64.lt_iff_toNat_lt.mp h
      have bound := UInt64.toNat_lt inputs
      have boundB := UInt64.toNat_lt b
      simp [first_consumer, ab, h, UInt64.toNat_sub, UInt64.toNat_div, radix] at *
      omega
    · have natH := UInt64.not_lt.mp h
      simp [first_consumer, ab, h, UInt64.toNat_div, radix, UInt64.le_iff_toNat_le] at *
      omega

theorem index_iff (inputs a b index : UInt64)
    (ha : 2 ≤ a.toNat) (hb : 2 ≤ b.toNat)
    (fit : inputs.toNat + index.toNat + 1 < 2^64) :
    gate_operands a b (inputs + index + 1) = true ↔
      (first_consumer inputs a b).toNat ≤ index.toNat := by
  rw [operands, first]
  have gateNat : (inputs + index + 1).toNat = inputs.toNat + index.toNat + 1 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega
  rw [gateNat]
  simp only [ha, hb, true_and, radix]
  omega

theorem before_first_has_no_gate (inputs a b index : UInt64)
    (ha : 2 ≤ a.toNat) (hb : 2 ≤ b.toNat)
    (fit : inputs.toNat + index.toNat + 1 < 2^64)
    (before : index.toNat < (first_consumer inputs a b).toNat) :
    gate_operands a b (inputs + index + 1) = false := by
  cases h : gate_operands a b (inputs + index + 1)
  · rfl
  · exact False.elim (by have := (index_iff inputs a b index ha hb fit).mp h; omega)

private def wordRename (inputs : UInt64) (mapping : Array UInt64) (literal : UInt64) :
    Option UInt64 :=
  if literal / 2 = 0 then none
  else if literal / 2 ≤ inputs then some literal
  else
    let index := (literal / 2 - inputs - 1).toNat
    let target := (mapping[index]?).getD 0
    if target ≤ inputs ∨ inputs + UInt64.ofNat mapping.size < target then none
    else some (target * 2 + (literal &&& 1))

private theorem rename_eq (inputs : UInt64) (mapping : Array UInt64) (literal : UInt64) :
    renamed inputs mapping literal = wordRename inputs mapping literal := by
  simp [renamed, wordRename, «Option::unwrap_or», Id.run, pure]
  cases h : mapping[(literal / 2 - inputs - 1).toNat]? <;> simp [Option.getD]
  rename_i target
  by_cases t : target ≤ inputs <;> simp [t]

/-- The dense-cone map is interpreted through natural indices and exact
    polarity-preserving words, under a no-wrap bound on its variable range. -/
def renameSpec (inputs : UInt64) (mapping : Array UInt64) (literal : UInt64) :
    Option Nat :=
  let v := literal.toNat / 2
  if v = 0 then none
  else if v ≤ inputs.toNat then some literal.toNat
  else
    let target := (mapping[v - inputs.toNat - 1]?).getD 0
    if target.toNat ≤ inputs.toNat ∨ inputs.toNat + mapping.size < target.toNat then none
    else some (2 * target.toNat + literal.toNat % 2)

theorem rename_exact (inputs : UInt64) (mapping : Array UInt64) (literal : UInt64)
    (fit : inputs.toNat + mapping.size < 2^63) :
    (renamed inputs mapping literal).map UInt64.toNat = renameSpec inputs mapping literal := by
  rw [rename_eq]
  have vNat : (literal / 2).toNat = literal.toNat / 2 := by simp [UInt64.toNat_div]
  have inputBound := UInt64.toNat_lt inputs
  have litBound := UInt64.toNat_lt literal
  have mapBound : (inputs + UInt64.ofNat mapping.size).toNat = inputs.toNat + mapping.size := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  by_cases vzero : literal.toNat / 2 = 0
  · have zero : literal / 2 = 0 := UInt64.toNat_inj.mp (by simpa [vNat] using vzero)
    simp [wordRename, renameSpec, zero, vzero]
  · have nonzero : literal / 2 ≠ 0 := fun equal => vzero (by simpa [vNat] using congrArg UInt64.toNat equal)
    by_cases vin : literal.toNat / 2 ≤ inputs.toNat
    · have inWord : literal / 2 ≤ inputs := UInt64.le_iff_toNat_le.mpr (by rwa [vNat])
      simp [wordRename, renameSpec, nonzero, vzero, inWord, vin]
    · have notInWord : ¬ literal / 2 ≤ inputs := fun le => vin (by simpa [vNat] using UInt64.le_iff_toNat_le.mp le)
      have idxNat : (literal / 2 - inputs - 1).toNat = literal.toNat / 2 - inputs.toNat - 1 := by
        simp [UInt64.toNat_sub, vNat]
        omega
      let target := (mapping[literal.toNat / 2 - inputs.toNat - 1]?).getD 0
      have guard : target ≤ inputs ∨ inputs + UInt64.ofNat mapping.size < target ↔
        target.toNat ≤ inputs.toNat ∨ inputs.toNat + mapping.size < target.toNat := by
        simp [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, mapBound]
      by_cases bad : target.toNat ≤ inputs.toNat ∨ inputs.toNat + mapping.size < target.toNat
      · have badWord := guard.mpr bad
        simp [wordRename, renameSpec, nonzero, vzero, notInWord, vin, idxNat, badWord, bad, target]
      · have goodWord : ¬ (target ≤ inputs ∨ inputs + UInt64.ofNat mapping.size < target) := fun q => bad (guard.mp q)
        simp [wordRename, renameSpec, nonzero, vzero, notInWord, vin, idxNat, goodWord, bad, target]
        change (target.toNat * 2 + literal.toNat % 2) % 2^64 =
          2 * target.toNat + literal.toNat % 2
        omega

theorem rename_preserves (inputs : UInt64) (mapping : Array UInt64) (literal output : UInt64)
    (fit : inputs.toNat + mapping.size < 2^63)
    (accepted : renamed inputs mapping literal = some output) :
    0 < output.toNat / 2 ∧ output.toNat / 2 ≤ inputs.toNat + mapping.size ∧
      output.toNat % 2 = literal.toNat % 2 := by
  have eq := rename_exact inputs mapping literal fit
  rw [accepted] at eq
  simp only [Option.map_some, renameSpec] at eq
  by_cases vz : literal.toNat / 2 = 0
  · simp [vz] at eq
  · by_cases primary : literal.toNat / 2 ≤ inputs.toNat
    · simp [vz, primary] at eq
      rw [eq]
      omega
    · let target := (mapping[literal.toNat / 2 - inputs.toNat - 1]?).getD 0
      by_cases reject : target.toNat ≤ inputs.toNat ∨ inputs.toNat + mapping.size < target.toNat
      · simp [vz, primary, target, reject] at eq
      · simp [vz, primary, target, reject] at eq
        change output.toNat = 2 * target.toNat + literal.toNat % 2 at eq
        rw [eq]
        omega

theorem omitted_or_outside_rejected (inputs : UInt64) (mapping : Array UInt64) (literal : UInt64)
    (fit : inputs.toNat + mapping.size < 2^63)
    (gate : inputs.toNat < literal.toNat / 2)
    (empty : (mapping[literal.toNat / 2 - inputs.toNat - 1]?).getD 0 = 0) :
    renamed inputs mapping literal = none := by
  have h := rename_exact inputs mapping literal fit
  have bad : renameSpec inputs mapping literal = none := by
    simp [renameSpec, show ¬ literal.toNat / 2 = 0 by omega,
      show ¬ literal.toNat / 2 ≤ inputs.toNat by omega, empty]
  rw [bad] at h
  cases e : renamed inputs mapping literal <;> simp_all

private def rowMatches (left right : Array UInt64) (a b i : UInt64) : Prop :=
  ((left[i.toNat]?.getD 0 = a ∧ right[i.toNat]?.getD 0 = b) ∨
   (left[i.toNat]?.getD 0 = b ∧ right[i.toNat]?.getD 0 = a))

private instance (left right : Array UInt64) (a b i : UInt64) : Decidable (rowMatches left right a b i) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def scan (inputs : UInt64) (left right : Array UInt64) (a b : UInt64) : Nat → UInt64 → UInt64
  | 0, _ => 0
  | n+1, i => if rowMatches left right a b i then (inputs + i + 1) * 2
               else scan inputs left right a b n (i + 1)

private theorem word_at_exact (values : Array UInt64) (index : UInt64) :
    word_at values index = values[index.toNat]?.getD 0 := by
  simp [word_at, «Option::unwrap_or», Id.run, pure]
  cases values[index.toNat]? <;> rfl

theorem scan_fuel (inputs : UInt64) (left right : Array UInt64) (a b i bound : UInt64)
    (n extra : Nat) (fit : i.toNat + n = bound.toNat) :
    «$block_and_gate_12$fuel» (m := Option) (extra + 11*n + 10) i bound a b inputs left right =
      some (scan inputs left right a b n i) := by
  induction n generalizing i with
  | zero =>
    have same : i = bound := UInt64.toNat_inj.mp (by simpa using fit)
    subst i
    simp [scan, «$block_and_gate_12$fuel», «$block_and_gate_14$fuel», pure]
  | succ n ih =>
    have lt : i < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have step : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := UInt64.toNat_lt bound; omega)
    rw [show extra + 11*(n+1) + 10 = extra + 11*n + 10 + 11 by omega, scan]
    rw [«$block_and_gate_12$fuel»]
    simp only [decide_eq_true lt, ite_true, «$block_and_gate_13$fuel», word_at_exact]
    by_cases la : left[i.toNat]?.getD 0 = a <;>
      by_cases rb : right[i.toNat]?.getD 0 = b <;>
      by_cases lb : left[i.toNat]?.getD 0 = b <;>
      by_cases ra : right[i.toNat]?.getD 0 = a <;>
      simp [la, rb, lb, ra, rowMatches, «$block_and_gate_15$fuel», «$block_and_gate_16$fuel»,
        «$block_and_gate_17$fuel», «$block_and_gate_18$fuel», «$block_and_gate_19$fuel»,
        «$block_and_gate_20$fuel», «$block_and_gate_21$fuel», «$block_and_gate_22$fuel»,
        «$block_and_gate_23$fuel», «$block_and_gate_24$fuel», «$block_and_gate_25$fuel»,
        «$block_and_gate_26$fuel», «$block_and_gate_28$fuel», pure, ih (i+1) (by omega)]
    all_goals split <;> simp_all

#print axioms scan_fuel
#print axioms rename_exact
#print axioms rename_preserves
#print axioms omitted_or_outside_rejected
#print axioms operands
#print axioms first
#print axioms index_iff
#print axioms before_first_has_no_gate

end Vesper.GateSearch
