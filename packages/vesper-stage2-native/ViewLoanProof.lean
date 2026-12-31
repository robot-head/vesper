import ViewLoanExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace ViewLoan

def replayFuel : Nat := 4096

def mkLoan (own : UInt32) (r : Option StaticRange) (w : Bool) : CallLoan := ⟨own,r,w⟩
def range (lo hi : UInt64) : StaticRange := ⟨lo,hi⟩

theorem separate_other_owner (a b : CallLoan) (h : a.owner ≠ b.owner) : separate a b = true := by
  simp [separate, h]

theorem separate_shared (a b : CallLoan) (ha : a.writable = false) (hb : b.writable = false) : separate a b = true := by
  simp [separate, ha, hb]

theorem separate_unknown_left (a b : CallLoan) (own : a.owner = b.owner) (write : a.writable = true ∨ b.writable = true) (h : a.range = none) : separate a b = false := by
  rcases write with hw | hw <;> simp [separate, own, hw, h]

theorem separate_unknown_right (a b : CallLoan) (own : a.owner = b.owner) (write : a.writable = true ∨ b.writable = true) (h : b.range = none) : separate a b = false := by
  cases ha : a.range <;> rcases write with hw | hw <;> simp [separate, own, hw, h, ha]

theorem separate_ranges (a b : CallLoan) (ar br : StaticRange)
    (own : a.owner = b.owner) (write : a.writable = true ∨ b.writable = true)
    (ha : a.range = some ar) (hb : b.range = some br) :
    separate a b = true ↔ ar.start = ar.«end» ∨ br.start = br.«end» ∨ ar.«end» ≤ br.start ∨ br.«end» ≤ ar.start := by
  rcases write with hw | hw <;> simp [separate, own, hw, ha, hb] <;> grind

theorem half_open_no_point (ar br : StaticRange) (ha : ar.start ≤ ar.«end») (hb : br.start ≤ br.«end») :
    (ar.start = ar.«end» ∨ br.start = br.«end» ∨ ar.«end» ≤ br.start ∨ br.«end» ≤ ar.start) ↔
    ¬ ∃ x : UInt64, ar.start ≤ x ∧ x < ar.«end» ∧ br.start ≤ x ∧ x < br.«end» := by
  constructor
  · intro h hx; obtain ⟨x,h1,h2,h3,h4⟩ := hx
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    rcases h with h | h | h | h
    · rw [h] at h1; omega
    · rw [h] at h3; omega
    · omega
    · omega
  · intro h
    by_cases hp : ar.start = ar.«end» ∨ br.start = br.«end» ∨ ar.«end» ≤ br.start ∨ br.«end» ≤ ar.start
    · exact hp
    simp only [not_or] at hp
    exfalso
    apply h
    by_cases order : ar.start ≤ br.start
    · refine ⟨br.start,order,?_,UInt64.le_iff_toNat_le.mpr (Nat.le_refl _),?_⟩
      · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *; omega
      · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at * 
        have ne : br.start.toNat ≠ br.«end».toNat := fun he => hp.2.1 (UInt64.toNat_inj.mp he)
        omega
    · refine ⟨ar.start,UInt64.le_refl _,?_,?_,?_⟩
      · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
        have ne : ar.start.toNat ≠ ar.«end».toNat := fun he => hp.1 (UInt64.toNat_inj.mp he)
        omega
      · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *; omega
      · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *; omega

theorem actual_separation (a b : CallLoan) (ar br : StaticRange)
    (own : a.owner = b.owner) (write : a.writable = true ∨ b.writable = true)
    (ha : a.range = some ar) (hb : b.range = some br)
    (oa : ar.start ≤ ar.«end») (ob : br.start ≤ br.«end») :
    separate a b = true ↔ ¬ ∃ x : UInt64, ar.start ≤ x ∧ x < ar.«end» ∧ br.start ≤ x ∧ x < br.«end» :=
  (separate_ranges a b ar br own write ha hb).trans (half_open_no_point ar br oa ob)

/-- A common valid owner/stride projects its certified element intervals into
byte intervals; distinct owner aliasing is a separate native ABI premise. -/
theorem actual_same_owner_byte_disjoint (a b : CallLoan) (ar br : StaticRange)
    (own : a.owner = b.owner) (write : a.writable = true ∨ b.writable = true)
    (ha : a.range = some ar) (hb : b.range = some br)
    (oa : ar.start ≤ ar.«end») (ob : br.start ≤ br.«end»)
    (admitted : separate a b = true)
    (base stride da db : Nat) (x y : UInt64)
    (hx0 : ar.start ≤ x) (hx1 : x < ar.«end»)
    (hy0 : br.start ≤ y) (hy1 : y < br.«end»)
    (dx : da < stride) (dy : db < stride) :
    base + x.toNat * stride + da ≠ base + y.toNat * stride + db := by
  have disjoint := (actual_separation a b ar br own write ha hb oa ob).mp admitted
  intro equal
  have neq : x ≠ y := by
    intro same
    subst y
    exact disjoint ⟨x,hx0,hx1,hy0,hy1⟩
  have nneq : x.toNat ≠ y.toNat := fun h => neq (UInt64.toNat_inj.mp h)
  rcases Nat.lt_or_gt_of_ne nneq with h | h
  · have hm := Nat.mul_le_mul_right stride (show x.toNat+1 ≤ y.toNat by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  · have hm := Nat.mul_le_mul_right stride (show y.toNat+1 ≤ x.toNat by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

theorem separate_symmetric (a b : CallLoan) : separate a b = separate b a := by
  cases a with | mk ao ar aw =>
    cases b with | mk bo br bw =>
      by_cases h : ao = bo
      · subst bo
        cases ar <;> cases br <;> cases aw <;> cases bw <;> simp [separate] <;> grind
      · have hr : bo ≠ ao := Ne.symm h
        cases ar <;> cases br <;> cases aw <;> cases bw <;> simp [separate, h, hr]

structure Admission where
  i : UInt64
  bound : UInt64
  callee : FnR
  prior : Array CallLoan
  caller : FnR
  frame : SequenceFrame
  inst : InstRow
  low : L
  row : FnRow

abbrev pairScan (f : Nat) (j b : UInt64) (loan : CallLoan) (s : Admission) :=
  «$block_disjoint_view_call_83$fuel» (m := Option) f j b s.i s.bound loan s.callee s.prior s.caller s.frame s.inst s.low s.row
abbrev nextArg (f : Nat) (loan : CallLoan) (s : Admission) :=
  «$block_disjoint_view_call_18$fuel» (m := Option) f (s.i+1) s.bound s.callee (s.prior.push loan) s.caller s.frame s.inst s.low s.row

theorem pair_done (f : Nat) (j b : UInt64) (loan : CallLoan) (s : Admission) (h : ¬ j < b) :
    pairScan (f+4) j b loan s = nextArg f loan s := by
  simp [pairScan, nextArg, «$block_disjoint_view_call_83$fuel», «$block_disjoint_view_call_85$fuel», «$block_disjoint_view_call_94$fuel», «$block_disjoint_view_call_95$fuel», h]

theorem pair_refuse (f : Nat) (j b : UInt64) (loan other : CallLoan) (s : Admission) (h : j < b)
    (hr : s.prior[j.toNat]? = some other) (bad : separate loan other = false) :
    pairScan (f+4) j b loan s = some false := by
  simp [pairScan, «$block_disjoint_view_call_83$fuel», «$block_disjoint_view_call_84$fuel», «$block_disjoint_view_call_87$fuel», h, hr, bad]

theorem pair_next (f : Nat) (j b : UInt64) (loan other : CallLoan) (s : Admission) (h : j < b)
    (hr : s.prior[j.toNat]? = some other) (safe : separate loan other = true) :
    pairScan (f+7) j b loan s = pairScan f (j+1) b loan s := by
  simp [pairScan, «$block_disjoint_view_call_83$fuel», «$block_disjoint_view_call_84$fuel», «$block_disjoint_view_call_87$fuel», «$block_disjoint_view_call_90$fuel», «$block_disjoint_view_call_91$fuel», «$block_disjoint_view_call_86$fuel», «$block_disjoint_view_call_93$fuel», h, hr, safe]

theorem pair_missing (f : Nat) (j b : UInt64) (loan : CallLoan) (s : Admission) (h : j < b)
    (hr : s.prior[j.toNat]? = none) :
    pairScan (f+5) j b loan s = pairScan f (j+1) b loan s := by
  simp [pairScan, «$block_disjoint_view_call_83$fuel», «$block_disjoint_view_call_84$fuel», «$block_disjoint_view_call_88$fuel», «$block_disjoint_view_call_86$fuel», «$block_disjoint_view_call_93$fuel», h, hr]

def scanSafe (s : Admission) (loan : CallLoan) (j : UInt64) : Nat → Bool
  | 0 => true
  | k+1 => (match s.prior[j.toNat]? with | some other => separate loan other | none => true) &&
      scanSafe s loan (j+1) k

theorem pair_scan (s : Admission) (loan : CallLoan) (j b : UInt64) (k f : Nat)
    (bound : j.toNat+k = b.toNat)
    (rows : ∀ v : UInt64, v < b → ∃ other, s.prior[v.toNat]? = some other) :
    pairScan (f+4+7*k) j b loan s = if scanSafe s loan j k then nextArg f loan s else some false := by
  induction k generalizing j with
  | zero =>
    have h : ¬ j < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    simpa [scanSafe] using pair_done f j b loan s h
  | succ k ih =>
    have h : j < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    obtain ⟨other,hr⟩ := rows j h
    cases sep : separate loan other
    · rw [show f+4+7*(k+1) = (f+7*(k+1))+4 by omega, pair_refuse _ _ _ _ _ _ h hr sep]
      simp [scanSafe, hr, sep]
    · rw [show f+4+7*(k+1) = (f+4+7*k)+7 by omega, pair_next _ _ _ _ _ _ h hr sep]
      have hn : (j+1).toNat = j.toNat+1 := by
        rw [UInt64.toNat_add]
        have hb := b.toNat_lt
        simp only [UInt64.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hb : (j+1).toNat+k = b.toNat := by omega
      rw [ih (j+1) hb]
      simp [scanSafe, hr, sep]

theorem pair_entry (s : Admission) (loan : CallLoan) (f : Nat)
    (bound : s.prior.size < 2^64) :
    pairScan (f+4+7*s.prior.size) 0 s.prior.size.toUInt64 loan s =
      if scanSafe s loan 0 s.prior.size then nextArg f loan s else some false := by
  apply pair_scan
  · simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt bound]
  · intro v hv
    rw [UInt64.lt_iff_toNat_lt] at hv
    simp [Nat.toUInt64, Nat.mod_eq_of_lt bound] at hv
    exact ⟨s.prior[v.toNat], Array.getElem?_eq_getElem hv⟩

abbrev candidateEntry (f : Nat) (loan : CallLoan) (s : Admission) :=
  «$block_disjoint_view_call_48$fuel» (m := Option) f s.i s.bound s.callee s.prior s.caller s.frame s.inst s.low s.row loan

theorem candidate_entry (s : Admission) (loan : CallLoan) (f : Nat) (bound : s.prior.size < 2^64) :
    candidateEntry ((f+4+7*s.prior.size)+1) loan s =
      if scanSafe s loan 0 s.prior.size then nextArg f loan s else some false := by
  change pairScan (f+4+7*s.prior.size) 0 s.prior.size.toUInt64 loan s = _
  exact pair_entry s loan f bound

theorem scanSafe_iff (s : Admission) (loan : CallLoan) (j b : UInt64) (k : Nat)
    (bound : j.toNat+k = b.toNat) :
    scanSafe s loan j k = true ↔
      ∀ t : Nat, j.toNat ≤ t → t < b.toNat → ∀ other, s.prior[t]? = some other → separate loan other = true := by
  induction k generalizing j with
  | zero => simp [scanSafe]; omega
  | succ k ih =>
    have hn : (j+1).toNat = j.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := b.toNat_lt
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hb : (j+1).toNat+k = b.toNat := by omega
    simp only [scanSafe, Bool.and_eq_true, ih (j+1) hb]
    constructor
    · rintro ⟨head,tail⟩ t ht he other hr
      by_cases eq : t = j.toNat
      · subst t; simpa [hr] using head
      · exact tail t (by omega) he other hr
    · intro all
      constructor
      · cases he : s.prior[j.toNat]? with
        | none => rfl
        | some other => exact all j.toNat (by omega) (by omega) other he
      · intro t ht he other hr
        exact all t (by omega) he other hr

theorem complete_screen (s : Admission) (loan : CallLoan) (f : Nat) (bound : s.prior.size < 2^64) :
    (candidateEntry ((f+4+7*s.prior.size)+1) loan s =
      (if scanSafe s loan 0 s.prior.size then nextArg f loan s else some false)) ∧
    (scanSafe s loan 0 s.prior.size = true ↔
      ∀ t : Nat, t < s.prior.size → ∀ other, s.prior[t]? = some other → separate loan other = true) := by
  -- Parenthesize the actual continuation equation independently of the scan predicate.
  constructor
  · exact candidate_entry s loan f bound
  · have h := scanSafe_iff s loan 0 s.prior.size.toUInt64 s.prior.size (by simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt bound])
    simpa [Nat.toUInt64, Nat.mod_eq_of_lt bound] using h

def pairwise (loans : Array CallLoan) : Prop :=
  ∀ i j : Nat, i < j → j < loans.size → ∀ a b,
    loans[i]? = some a → loans[j]? = some b → separate a b = true

theorem append_pairwise (s : Admission) (loan : CallLoan)
    (prior : pairwise s.prior)
    (screen : ∀ t : Nat, t < s.prior.size → ∀ other, s.prior[t]? = some other → separate loan other = true) :
    pairwise (s.prior.push loan) := by
  intro i j hij hsize a b ha hb
  have hi : i < s.prior.size := by simp at hsize; omega
  rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi] at ha
  by_cases hj : j < s.prior.size
  · rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj] at hb
    exact prior i j hij hj a b ha hb
  · have eq : j = s.prior.size := by simp at hsize; omega
    subst j
    rw [Array.getElem?_push_size] at hb
    cases hb
    rw [separate_symmetric]
    exact screen i hi a ha

theorem candidate_preserves_pairwise (s : Admission) (loan : CallLoan) (f : Nat)
    (bound : s.prior.size < 2^64) (prior : pairwise s.prior)
    (screen : scanSafe s loan 0 s.prior.size = true) :
    candidateEntry ((f+4+7*s.prior.size)+1) loan s = nextArg f loan s ∧ pairwise (s.prior.push loan) := by
  have hs := complete_screen s loan f bound
  constructor
  · simpa [screen] using hs.1
  · exact append_pairwise s loan prior (hs.2.mp screen)

theorem observed_adjacent : «main_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_overlap : «main_observe$fuel» (m := Option) replayFuel 1 = some false := by decide +kernel
theorem observed_empty : «main_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_different_owner : «main_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_shared_overlap : «main_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_unknown_same_owner : «main_observe$fuel» (m := Option) replayFuel 5 = some false := by decide +kernel
theorem observed_unknown_other_owner : «main_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_zero_owner : «main_observe$fuel» (m := Option) replayFuel 7 = some false := by decide +kernel
theorem observed_no_descriptor : «main_observe$fuel» (m := Option) replayFuel 8 = some false := by decide +kernel
theorem observed_wrong_pass : «main_observe$fuel» (m := Option) replayFuel 9 = some false := by decide +kernel
theorem observed_sink_slice : «main_observe$fuel» (m := Option) replayFuel 10 = some false := by decide +kernel
theorem observed_projected_argument : «main_observe$fuel» (m := Option) replayFuel 11 = some false := by decide +kernel
theorem observed_missing_body : «main_observe$fuel» (m := Option) replayFuel 12 = some false := by decide +kernel
theorem observed_effectful : «main_observe$fuel» (m := Option) replayFuel 13 = some false := by decide +kernel
theorem observed_missing_target : «main_observe$fuel» (m := Option) replayFuel 14 = some false := by decide +kernel
theorem observed_malformed_arity : «main_observe$fuel» (m := Option) replayFuel 15 = some false := by decide +kernel
theorem observed_scalar_in : «main_observe$fuel» (m := Option) replayFuel 16 = some true := by decide +kernel
theorem observed_scalar_inout : «main_observe$fuel» (m := Option) replayFuel 17 = some false := by decide +kernel
theorem observed_word_sequence : «main_observe$fuel» (m := Option) replayFuel 18 = some false := by decide +kernel
theorem observed_function : «main_observe$fuel» (m := Option) replayFuel 19 = some false := by decide +kernel
theorem observed_formal_distinct : «main_observe$fuel» (m := Option) replayFuel 20 = some true := by decide +kernel
theorem observed_formal_same : «main_observe$fuel» (m := Option) replayFuel 21 = some false := by decide +kernel
theorem observed_formal_missing_read : «main_observe$fuel» (m := Option) replayFuel 22 = some false := by decide +kernel
theorem observed_formal_wrong_pass : «main_observe$fuel» (m := Option) replayFuel 23 = some false := by decide +kernel
theorem observed_formal_not_writable : «main_observe$fuel» (m := Option) replayFuel 24 = some false := by decide +kernel
theorem observed_formal_projected_read : «main_observe$fuel» (m := Option) replayFuel 25 = some false := by decide +kernel
theorem observed_third_conflict : «main_observe$fuel» (m := Option) replayFuel 26 = some false := by decide +kernel
theorem observed_three_disjoint : «main_observe$fuel» (m := Option) replayFuel 27 = some true := by decide +kernel

end ViewLoan

#print axioms ViewLoan.separate_other_owner
#print axioms ViewLoan.separate_shared
#print axioms ViewLoan.separate_unknown_left
#print axioms ViewLoan.separate_unknown_right
#print axioms ViewLoan.separate_ranges
#print axioms ViewLoan.half_open_no_point
#print axioms ViewLoan.actual_separation
#print axioms ViewLoan.actual_same_owner_byte_disjoint
#print axioms ViewLoan.separate_symmetric
#print axioms ViewLoan.pair_done
#print axioms ViewLoan.pair_refuse
#print axioms ViewLoan.pair_next
#print axioms ViewLoan.pair_missing
#print axioms ViewLoan.pair_scan
#print axioms ViewLoan.pair_entry
#print axioms ViewLoan.candidate_entry
#print axioms ViewLoan.scanSafe_iff
#print axioms ViewLoan.complete_screen
#print axioms ViewLoan.append_pairwise
#print axioms ViewLoan.candidate_preserves_pairwise
#print axioms ViewLoan.observed_adjacent
#print axioms ViewLoan.observed_overlap
#print axioms ViewLoan.observed_empty
#print axioms ViewLoan.observed_different_owner
#print axioms ViewLoan.observed_shared_overlap
#print axioms ViewLoan.observed_unknown_same_owner
#print axioms ViewLoan.observed_unknown_other_owner
#print axioms ViewLoan.observed_zero_owner
#print axioms ViewLoan.observed_no_descriptor
#print axioms ViewLoan.observed_wrong_pass
#print axioms ViewLoan.observed_sink_slice
#print axioms ViewLoan.observed_projected_argument
#print axioms ViewLoan.observed_missing_body
#print axioms ViewLoan.observed_effectful
#print axioms ViewLoan.observed_missing_target
#print axioms ViewLoan.observed_malformed_arity
#print axioms ViewLoan.observed_scalar_in
#print axioms ViewLoan.observed_scalar_inout
#print axioms ViewLoan.observed_word_sequence
#print axioms ViewLoan.observed_function
#print axioms ViewLoan.observed_formal_distinct
#print axioms ViewLoan.observed_formal_same
#print axioms ViewLoan.observed_formal_missing_read
#print axioms ViewLoan.observed_formal_wrong_pass
#print axioms ViewLoan.observed_formal_not_writable
#print axioms ViewLoan.observed_formal_projected_read
#print axioms ViewLoan.observed_third_conflict
#print axioms ViewLoan.observed_three_disjoint
