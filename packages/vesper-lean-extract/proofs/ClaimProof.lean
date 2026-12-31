import ClaimExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def claimModel (start bound : UInt64) (expr : UInt32) : Nat → UInt64 → Writes → (Option UInt64 × Writes)
  | 0, _, w => (some (bound - start), w)
  | n+1, i, w =>
    match w.initialized[i.toNat]? with
    | none => (none, w)
    | some bit => if bit != 0 then (none, {w with duplicate := expr})
      else claimModel start bound expr n (i+1) {w with initialized := w.initialized.setIfInBounds i.toNat 1}

theorem claim_loop (n extra : Nat) (i start bound : UInt64) (expr : UInt32) (t : Layout) (w : Writes)
    (hr : i.toNat + n = bound.toNat) :
    «$block_claim_leaves_9$fuel» (m := Option) (extra+2+7*n) i bound start bound expr t w =
      some (claimModel start bound expr n i w) := by
  induction n generalizing i w with
  | zero =>
    have h : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_claim_leaves_9$fuel», h, «$block_claim_leaves_11$fuel», claimModel]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat + n = bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show extra+2+7*(n+1) = (extra+2+7*n)+7 by omega]
    simp only [«$block_claim_leaves_9$fuel», h, decide_true, ite_true]
    rw [«$block_claim_leaves_10$fuel»]
    cases hb : w.initialized[i.toNat]? with
    | none =>
      simp [hb, «$block_claim_leaves_14$fuel», claimModel]
    | some bit =>
      simp only [hb, «$block_claim_leaves_13$fuel», «$block_claim_leaves_12$fuel», claimModel]
      by_cases hz : bit = 0
      · simp [hz, «$block_claim_leaves_17$fuel», «$block_claim_leaves_18$fuel», «$block_claim_leaves_20$fuel», ih _ _ hi]
      · simp [hz, «$block_claim_leaves_16$fuel»]

#print axioms claim_loop
theorem claim_entry (n extra : Nat) (start bound node : UInt64) (expr : UInt32)
    (t : Layout) (w : Writes)
    (hf : t.first[node.toNat]? = some start) (hl : t.limit[node.toNat]? = some bound)
    (hr : start.toNat + n = bound.toNat) :
    «claim_leaves$fuel» (m := Option) (extra+8+7*n) t node w expr =
      some (claimModel start bound expr n start w) := by
  rw [show extra+8+7*n = (extra+2+7*n)+6 by omega]
  simp only [«claim_leaves$fuel», «$block_claim_leaves_0$fuel», hf, «$block_claim_leaves_2$fuel»,
    «$block_claim_leaves_1$fuel», hl, «$block_claim_leaves_6$fuel», «$block_claim_leaves_5$fuel»]
  exact claim_loop n extra start start bound expr t w hr

def prefixWrite : Nat → UInt64 → Writes → Writes
  | 0, _, w => w
  | k+1, i, w => prefixWrite k (i+1) {w with initialized := w.initialized.setIfInBounds i.toNat 1}

theorem claim_prefix (k n : Nat) (i start bound : UInt64) (expr : UInt32) (w : Writes)
    (hr : i.toNat + k + n = bound.toNat)
    (hz : ∀ j, i.toNat ≤ j → j < i.toNat+k → w.initialized[j]? = some 0) :
    claimModel start bound expr (k+n) i w =
      claimModel start bound expr n (UInt64.ofNat (i.toNat+k)) (prefixWrite k i w) := by
  induction k generalizing i w with
  | zero => simp [prefixWrite]
  | succ k ih =>
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [show k+1+n = (k+n)+1 by omega]
    simp only [claimModel, hz i.toNat (by omega) (by omega), bne_self_eq_false, Bool.false_eq_true, ite_false, prefixWrite]
    have hz' : ∀ j, (i+1).toNat ≤ j → j < (i+1).toNat+k →
      (w.initialized.setIfInBounds i.toNat 1)[j]? = some 0 := by
      intro j h1 h2
      rw [Array.getElem?_setIfInBounds]
      simp [show i.toNat ≠ j by omega, hz j (by omega) (by omega)]
    rw [ih (i+1) _ (by omega) hz']
    rw [hi, show i.toNat+1+k = i.toNat+(k+1) by omega]

theorem claim_all_zero (n : Nat) (start bound : UInt64) (expr : UInt32) (w : Writes)
    (hr : start.toNat+n = bound.toNat)
    (hz : ∀ j, start.toNat ≤ j → j < bound.toNat → w.initialized[j]? = some 0) :
    claimModel start bound expr n start w = (some (bound-start), prefixWrite n start w) := by
  simpa [claimModel] using claim_prefix n 0 start start bound expr w (by omega)
    (fun j h1 h2 => hz j h1 (by omega))

#print axioms claim_entry
#print axioms claim_prefix
#print axioms claim_all_zero

theorem prefix_outside (k : Nat) (i : UInt64) (w : Writes) (j : Nat)
    (hbound : i.toNat+k < 18446744073709551616)
    (hout : j < i.toNat ∨ i.toNat+k ≤ j) :
    (prefixWrite k i w).initialized[j]? = w.initialized[j]? := by
  induction k generalizing i w with
  | zero => rfl
  | succ k ih =>
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    simp only [prefixWrite]
    rw [ih (i+1) _ (by omega) (by omega), Array.getElem?_setIfInBounds]
    simp [show i.toNat ≠ j by omega]

theorem claim_first_duplicate (k n : Nat) (i start bound : UInt64) (expr : UInt32) (w : Writes)
    (bit : UInt8) (hr : i.toNat+k+(n+1) = bound.toNat)
    (hz : ∀ j, i.toNat ≤ j → j < i.toNat+k → w.initialized[j]? = some 0)
    (hb : w.initialized[i.toNat+k]? = some bit) (hn : bit ≠ 0) :
    claimModel start bound expr (k+(n+1)) i w =
      (none, {prefixWrite k i w with duplicate := expr}) := by
  rw [claim_prefix k (n+1) i start bound expr w hr hz]
  have hbound : i.toNat+k < 18446744073709551616 := by have := bound.toNat_lt; omega
  have hj : (UInt64.ofNat (i.toNat+k)).toNat = i.toNat+k := by
    change (i.toNat+k) % 18446744073709551616 = i.toNat+k
    exact Nat.mod_eq_of_lt hbound
  simp only [claimModel, hj, prefix_outside k i w (i.toNat+k) hbound (Or.inr (by omega)), hb]
  simp [hn]

theorem prefix_marker (k : Nat) (i : UInt64) (w : Writes) :
    (prefixWrite k i w).duplicate = w.duplicate := by
  induction k generalizing i w with
  | zero => rfl
  | succ k ih => exact ih (i+1) _

#print axioms prefix_outside
#print axioms claim_first_duplicate
#print axioms prefix_marker

theorem prefix_inside (k : Nat) (i : UInt64) (w : Writes) (j : Nat)
    (hbound : i.toNat+k < 18446744073709551616)
    (hsize : i.toNat+k ≤ w.initialized.size)
    (hin : i.toNat ≤ j ∧ j < i.toNat+k) :
    (prefixWrite k i w).initialized[j]? = some 1 := by
  induction k generalizing i w with
  | zero => omega
  | succ k ih =>
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    simp only [prefixWrite]
    by_cases he : i.toNat = j
    · rw [prefix_outside k (i+1) _ j (by omega) (Or.inl (by omega))]
      rw [Array.getElem?_setIfInBounds]
      simp [he, show j < w.initialized.size by omega]
    · apply ih
      · omega
      · simp [Array.size_setIfInBounds]; omega
      · omega

#print axioms prefix_inside

def sampleLayout (first limit : Array UInt64) : Layout :=
  ⟨false,false,none,true,0,0,0,#[],#[],first,limit,#[],0,#[],#[]⟩

def sampleWrites (bits : Array UInt8) : Writes :=
  ⟨#[7],bits,#[8],#[9],99,12,13,14,#[15],#[],#[16],17,#[18],#[19]⟩

def observe (first limit : Array UInt64) (node : UInt64) (bits : Array UInt8) :
    Option (Option UInt64 × Array UInt8 × UInt32 × UInt32 × Array UInt32) :=
  match «claim_leaves$fuel» (m := Option) 100 (sampleLayout first limit) node (sampleWrites bits) 42 with
  | none => none
  | some (r,w) => some (r,w.initialized,w.duplicate,w.incomplete,w.approved)

theorem successful_range : observe #[1] #[3] 0 #[3,0,0,2] =
    some (some 2,#[3,1,1,2],99,12,#[8]) := by decide
theorem duplicate_partial_prefix : observe #[1] #[4] 0 #[3,0,2,0,3] =
    some (none,#[3,1,2,0,3],42,12,#[8]) := by decide
theorem foreign_duplicate : observe #[1] #[3] 0 #[0,3,0] =
    some (none,#[0,3,0],42,12,#[8]) := by decide
theorem invalid_first : observe #[] #[1] 0 #[0] =
    some (none,#[0],99,12,#[8]) := by decide
theorem invalid_limit : observe #[0] #[] 0 #[0] =
    some (none,#[0],99,12,#[8]) := by decide
theorem invalid_leaf_partial_prefix : observe #[1] #[4] 0 #[0,0,0] =
    some (none,#[0,1,1],99,12,#[8]) := by decide
theorem empty_interval : observe #[1] #[1] 0 #[0,0] =
    some (some 0,#[0,0],99,12,#[8]) := by decide
#print axioms successful_range
#print axioms duplicate_partial_prefix
#print axioms foreign_duplicate
#print axioms invalid_first
#print axioms invalid_limit
#print axioms invalid_leaf_partial_prefix
#print axioms empty_interval
end Vesper

