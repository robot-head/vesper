import DisjointUnionExtracted

open Vesper
namespace Vesper.DisjointUnion
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

def rows (falsity : UInt64) (a b : Array UInt64) : Nat → UInt64 → Array UInt64 → Option (Array UInt64)
  | 0, _, word => some word
  | n+1, i, word =>
    match a[i.toNat]?, b[i.toNat]? with
    | some x, some y =>
      if x = falsity then rows falsity a b n (i+1) (word.push y)
      else if y = falsity then rows falsity a b n (i+1) (word.push x)
      else none
    | _, _ => none

theorem loop_fuel (falsity : UInt64) (a b word : Array UInt64) (i bound : UInt64)
    (n extra : Nat) (fit : i.toNat + n = bound.toNat) :
    «$block_disjoint_union_1$fuel» (m := Option) (extra + 11*n + 2)
      i bound word a b falsity = some (rows falsity a b n i word) := by
  induction n generalizing i word extra with
  | zero =>
    have same : i = bound := UInt64.toNat_inj.mp (by simpa using fit)
    subst i
    simp [rows, «$block_disjoint_union_1$fuel», pure]
  | succ n ih =>
    have lt : i < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have step : (i+1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := UInt64.toNat_lt bound; omega)
    rw [show extra + 11*(n+1) + 2 = extra + 11*n + 2 + 11 by omega, rows]
    rw [«$block_disjoint_union_1$fuel»]
    simp only [decide_eq_true lt, ite_true, «$block_disjoint_union_2$fuel»]
    cases ha : a[i.toNat]? with
    | none => simp [pure]
    | some x =>
      simp only [«$block_disjoint_union_5$fuel», «$block_disjoint_union_4$fuel»]
      cases hb : b[i.toNat]? with
      | none => simp [pure]
      | some y =>
        by_cases xf : x = falsity
        · simp [xf, «$block_disjoint_union_9$fuel», «$block_disjoint_union_8$fuel»,
            «$block_disjoint_union_12$fuel», «$block_disjoint_union_14$fuel»,
            «$block_disjoint_union_19$fuel»]
          have ihStep := ih (word.push y) (i+1) (extra+2) (by omega)
          rw [show extra + 11*n + 4 = extra + 2 + 11*n + 2 by omega]
          exact ihStep
        · by_cases yf : y = falsity <;>
            simp [xf, yf, «$block_disjoint_union_9$fuel», «$block_disjoint_union_8$fuel»,
              «$block_disjoint_union_13$fuel», «$block_disjoint_union_15$fuel»,
              «$block_disjoint_union_17$fuel», «$block_disjoint_union_14$fuel»,
              «$block_disjoint_union_19$fuel», pure]
          exact ih (word.push x) (i+1) extra (by omega)

theorem exact (falsity : UInt64) (a b : Array UInt64) (extra : Nat) (size : a.size < 2^64) :
    «disjoint_union$fuel» (m := Option) (extra + 11*a.size + 4) falsity a b =
      some (rows falsity a b a.size 0 #[]) := by
  rw [show extra + 11*a.size + 4 = extra + 11*a.size + 2 + 2 by omega]
  simp [«disjoint_union$fuel»]
  exact loop_fuel falsity a b #[] 0 (UInt64.ofNat a.size) a.size extra
    (by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt size])

def GoodRow (falsity : UInt64) (a b result : Array UInt64) (k : Nat) : Prop :=
  ∃ x y, a[k]? = some x ∧ b[k]? = some y ∧ (x = falsity ∨ y = falsity) ∧
    result[k]? = some (if x = falsity then y else x)

theorem rows_properties (falsity : UInt64) (a b word result : Array UInt64) (i : UInt64) (n : Nat)
    (prefixSize : word.size = i.toNat) (bound : i.toNat + n < 2^64)
    (accepted : rows falsity a b n i word = some result) :
    result.size = word.size + n ∧
      (∀ k < word.size, result[k]? = word[k]?) ∧
      (∀ k, i.toNat ≤ k → k < i.toNat + n → GoodRow falsity a b result k) := by
  induction n generalizing word i with
  | zero =>
    simp [rows] at accepted
    subst result
    refine ⟨by simp, fun _ _ => rfl, ?_⟩
    intro k low high
    omega
  | succ n ih =>
    have step : (i+1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    unfold rows at accepted
    cases ha : a[i.toNat]? with
    | none => simp [ha] at accepted
    | some x =>
      cases hb : b[i.toNat]? with
      | none => simp [ha, hb] at accepted
      | some y =>
        simp only [ha, hb] at accepted
        have chosen : ∃ z, (x = falsity ∨ y = falsity) ∧
            z = (if x = falsity then y else x) ∧
            rows falsity a b n (i+1) (word.push z) = some result := by
          by_cases xf : x = falsity
          · refine ⟨y, Or.inl xf, by simp [xf], ?_⟩
            simpa [xf] using accepted
          · by_cases yf : y = falsity
            · refine ⟨x, Or.inr yf, by simp [xf], ?_⟩
              simpa [xf, yf] using accepted
            · simp [xf, yf] at accepted
        obtain ⟨z, disjoint, z_eq, rest⟩ := chosen
        have nextSize : (word.push z).size = (i+1).toNat := by simp [Array.size_push, prefixSize, step]
        obtain ⟨len, prior, later⟩ := ih (word.push z) (i+1) nextSize (by omega) rest
        refine ⟨by simp [Array.size_push] at len; omega, ?_, ?_⟩
        · intro k hk
          rw [prior k (by simp [Array.size_push]; omega), Array.getElem?_push]
          simp [show k ≠ word.size by omega]
        · intro k lo hi
          by_cases atStart : k = i.toNat
          · subst k
            refine ⟨x, y, ha, hb, disjoint, ?_⟩
            rw [prior i.toNat (by simp [Array.size_push, prefixSize])]
            rw [← prefixSize, Array.getElem?_push_size, z_eq]
          · exact later k (by omega) (by omega)

theorem result_rows (falsity : UInt64) (a b result : Array UInt64)
    (size : a.size < 2^64) (accepted : rows falsity a b a.size 0 #[] = some result) :
    result.size = a.size ∧ ∀ k < a.size, GoodRow falsity a b result k := by
  obtain ⟨len, _, good⟩ := rows_properties falsity a b #[] result 0 a.size (by simp) (by simpa using size) accepted
  exact ⟨by simpa using len, fun k h => good k (by simp) (by simpa using h)⟩

def wireBit (valuation : UInt64 → Bool) (falsity : UInt64) (word : Array UInt64) (k : Nat) : Nat :=
  (valuation (word[k]?.getD falsity)).toNat

theorem row_bit_sum (valuation : UInt64 → Bool) (falsity : UInt64)
    (a b result : Array UInt64) (k : Nat) (knownFalse : valuation falsity = false)
    (row : GoodRow falsity a b result k) :
    wireBit valuation falsity result k =
      wireBit valuation falsity a k + wireBit valuation falsity b k := by
  obtain ⟨x, y, ha, hb, apart, hr⟩ := row
  rcases apart with xf | yf
  · subst x
    simp [wireBit, ha, hb, hr, knownFalse]
  · subst y
    by_cases xf : x = falsity <;> simp [wireBit, ha, hb, hr, xf, knownFalse]

def unsignedValue (valuation : UInt64 → Bool) (falsity : UInt64) (word : Array UInt64) : Nat → Nat
  | 0 => 0
  | n+1 => unsignedValue valuation falsity word n + 2^n * wireBit valuation falsity word n

theorem unsigned_bound (valuation : UInt64 → Bool) (falsity : UInt64) (word : Array UInt64)
    (n : Nat) : unsignedValue valuation falsity word n < 2^n := by
  induction n with
  | zero => simp [unsignedValue]
  | succ n ih =>
    cases h : valuation (word[n]?.getD falsity) <;>
      simp [unsignedValue, wireBit, h, Nat.pow_succ] <;> omega

theorem value_sum (valuation : UInt64 → Bool) (falsity : UInt64) (a b result : Array UInt64)
    (n : Nat) (knownFalse : valuation falsity = false)
    (good : ∀ k < n, GoodRow falsity a b result k) :
    unsignedValue valuation falsity result n =
      unsignedValue valuation falsity a n + unsignedValue valuation falsity b n := by
  induction n with
  | zero => simp [unsignedValue]
  | succ n ih =>
    have earlier := ih (fun k hk => good k (by omega))
    have bit := row_bit_sum valuation falsity a b result n knownFalse (good n (by omega))
    simp only [unsignedValue, earlier, bit, Nat.mul_add]
    omega

theorem unsigned_fold (valuation : UInt64 → Bool) (falsity : UInt64) (a b result : Array UInt64)
    (extra : Nat) (size : a.size < 2^64) (width : a.size = b.size)
    (knownFalse : valuation falsity = false)
    (accepted : «disjoint_union$fuel» (m := Option) (extra + 11*a.size + 4) falsity a b = some (some result)) :
    result.size = a.size ∧
      unsignedValue valuation falsity result result.size =
      unsignedValue valuation falsity a a.size + unsignedValue valuation falsity b b.size ∧
      unsignedValue valuation falsity result result.size < 2^a.size := by
  rw [exact falsity a b extra size] at accepted
  simp at accepted
  obtain ⟨len, good⟩ := result_rows falsity a b result size accepted
  exact ⟨len, by rw [len, ← width]; exact value_sum valuation falsity a b result a.size knownFalse good,
    by rw [len]; exact unsigned_bound valuation falsity result a.size⟩

def signedValue (valuation : UInt64 → Bool) (falsity : UInt64) (word : Array UInt64) : Nat → Int
  | 0 => 0
  | n+1 => Int.ofNat (unsignedValue valuation falsity word n) -
      Int.ofNat (2^n * wireBit valuation falsity word n)

theorem signed_bound (valuation : UInt64 → Bool) (falsity : UInt64) (word : Array UInt64) (n : Nat) :
    -Int.ofNat (2^n) ≤ signedValue valuation falsity word (n+1) ∧
      signedValue valuation falsity word (n+1) < Int.ofNat (2^n) := by
  have bound := unsigned_bound valuation falsity word n
  have boundInt : (↑(unsignedValue valuation falsity word n) : Int) < 2^n := by
    simpa using Int.ofNat_lt.mpr bound
  have powPos : (0 : Int) < 2^n := Int.pow_pos (by decide)
  cases h : valuation (word[n]?.getD falsity) <;>
    simp [signedValue, wireBit, h] <;> omega

theorem signed_value_sum (valuation : UInt64 → Bool) (falsity : UInt64)
    (a b result : Array UInt64) (n : Nat) (knownFalse : valuation falsity = false)
    (good : ∀ k < n+1, GoodRow falsity a b result k) :
    signedValue valuation falsity result (n+1) =
      signedValue valuation falsity a (n+1) + signedValue valuation falsity b (n+1) := by
  have prior := value_sum valuation falsity a b result n knownFalse (fun k hk => good k (by omega))
  have sign := row_bit_sum valuation falsity a b result n knownFalse (good n (by omega))
  simp only [signedValue, prior, sign, Nat.mul_add, Int.ofNat_eq_natCast, Int.natCast_add]
  omega

theorem signed_fold (valuation : UInt64 → Bool) (falsity : UInt64) (a b result : Array UInt64)
    (extra n : Nat) (size : a.size < 2^64) (width : a.size = n+1) (sameWidth : a.size = b.size)
    (knownFalse : valuation falsity = false)
    (accepted : «disjoint_union$fuel» (m := Option) (extra + 11*a.size + 4) falsity a b = some (some result)) :
    result.size = a.size ∧
      signedValue valuation falsity result result.size =
      signedValue valuation falsity a a.size + signedValue valuation falsity b b.size ∧
      -Int.ofNat (2^n) ≤ signedValue valuation falsity result result.size ∧
      signedValue valuation falsity result result.size < Int.ofNat (2^n) := by
  rw [exact falsity a b extra size] at accepted
  simp at accepted
  obtain ⟨len, good⟩ := result_rows falsity a b result size accepted
  refine ⟨len, ?_, ?_⟩
  · rw [len, ← sameWidth, width]
    exact signed_value_sum valuation falsity a b result n knownFalse (fun k hk => good k (by omega))
  · rw [len, width]
    exact signed_bound valuation falsity result n

theorem rejects_missing (falsity : UInt64) (a b : Array UInt64) (extra k : Nat)
    (size : a.size < 2^64) (within : k < a.size) (missing : b[k]? = none) :
    «disjoint_union$fuel» (m := Option) (extra + 11*a.size + 4) falsity a b = some none := by
  rw [exact falsity a b extra size]
  cases h : rows falsity a b a.size 0 #[] with
  | none => rfl
  | some result =>
    have good := (result_rows falsity a b result size h).2 k within
    obtain ⟨_, _, _, hb, _, _⟩ := good
    rw [missing] at hb
    contradiction

theorem rejects_overlap (falsity : UInt64) (a b : Array UInt64) (extra k : Nat)
    (size : a.size < 2^64) (within : k < a.size) (x y : UInt64)
    (ha : a[k]? = some x) (hb : b[k]? = some y) (nx : x ≠ falsity) (ny : y ≠ falsity) :
    «disjoint_union$fuel» (m := Option) (extra + 11*a.size + 4) falsity a b = some none := by
  rw [exact falsity a b extra size]
  cases h : rows falsity a b a.size 0 #[] with
  | none => rfl
  | some result =>
    have good := (result_rows falsity a b result size h).2 k within
    obtain ⟨p, q, hp, hq, disjoint, _⟩ := good
    rw [ha] at hp
    rw [hb] at hq
    simp at hp hq
    subst p q
    rcases disjoint with hx | hy
    · exact False.elim (nx hx)
    · exact False.elim (ny hy)

#print axioms rejects_overlap
#print axioms rejects_missing
#print axioms signed_fold
#print axioms signed_value_sum
#print axioms signed_bound
#print axioms unsigned_fold
#print axioms value_sum
#print axioms unsigned_bound
#print axioms row_bit_sum
#print axioms result_rows
#print axioms rows_properties
#print axioms loop_fuel
#print axioms exact
end Vesper.DisjointUnion
