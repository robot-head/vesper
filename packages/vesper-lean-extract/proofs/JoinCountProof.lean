import JoinCountExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def joinModel (other : Array UInt8) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, a => a
  | n+1, i, a =>
    joinModel other n (i+1) (if a[i]? != other[i]? then a.setIfInBounds i 2 else a)

theorem join_size (other : Array UInt8) (n i : Nat) (a : Array UInt8) :
    (joinModel other n i a).size = a.size := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    simp only [joinModel]
    split <;> simp [ih, Array.size_setIfInBounds]

theorem join_loop (n extra : Nat) (i bound : UInt64) (a other : Array UInt8)
    (hr : i.toNat+n = bound.toNat) :
    «$block_maybe_leaves_1$fuel» (m := Option) (extra+2+5*n) i bound a other =
      some ((), joinModel other n i.toNat a) := by
  induction n generalizing i a with
  | zero =>
    have h : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_maybe_leaves_1$fuel», h, «$block_maybe_leaves_3$fuel», joinModel]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [show extra+2+5*(n+1) = (extra+2+5*n)+5 by omega]
    simp only [«$block_maybe_leaves_1$fuel», h, decide_true, ite_true,
      «$block_maybe_leaves_2$fuel», joinModel]
    by_cases he : a[i.toNat]? = other[i.toNat]?
    · simp [he, «$block_maybe_leaves_5$fuel», «$block_maybe_leaves_6$fuel», «$block_maybe_leaves_7$fuel», ih (i+1) _ (by omega), hi]
    · simp [he, «$block_maybe_leaves_4$fuel», «$block_maybe_leaves_6$fuel», «$block_maybe_leaves_7$fuel», ih (i+1) _ (by omega), hi]

theorem join_entry (extra : Nat) (a other : Array UInt8)
    (ha : a.size < 18446744073709551616) :
    «maybe_leaves$fuel» (m := Option) (extra+4+5*a.size) a other =
      some ((), joinModel other a.size 0 a) := by
  rw [show extra+4+5*a.size = (extra+2+5*a.size)+2 by omega]
  simp only [«maybe_leaves$fuel», «$block_maybe_leaves_0$fuel»]
  exact join_loop a.size extra 0 a.size.toUInt64 a other (by
    change 0 + a.size = a.size % 18446744073709551616
    rw [Nat.zero_add, Nat.mod_eq_of_lt ha])

theorem join_outside (other : Array UInt8) (n i : Nat) (a : Array UInt8) (j : Nat)
    (hout : j < i ∨ i+n ≤ j) :
    (joinModel other n i a)[j]? = a[j]? := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    simp only [joinModel]
    rw [ih (i+1) _ (by omega)]
    split
    · rw [Array.getElem?_setIfInBounds]
      simp [show i ≠ j by omega]
    · rfl

theorem join_inside (other : Array UInt8) (n i : Nat) (a : Array UInt8) (j : Nat)
    (hs : i+n ≤ a.size) (hin : i ≤ j ∧ j < i+n) :
    (joinModel other n i a)[j]? =
      if a[j]? != other[j]? then some 2 else a[j]? := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    simp only [joinModel]
    by_cases h : i = j
    · subst j
      rw [join_outside other n (i+1) _ i (Or.inl (by omega))]
      split
      · rw [Array.getElem?_setIfInBounds]
        simp [show i < a.size by omega]
      · rfl
    · rw [ih (i+1) _ (by split <;> simp_all [Array.size_setIfInBounds] <;> omega) (by omega)]
      split
      · rw [Array.getElem?_setIfInBounds]
        simp [h]
      · rfl

theorem join_entry_observation (extra : Nat) (a other : Array UInt8)
    (ha : a.size < 18446744073709551616) :
    ∃ result : Array UInt8, «maybe_leaves$fuel» (m := Option) (extra+4+5*a.size) a other = some ((),result) ∧
      result.size = a.size ∧ ∀ j, j < a.size →
        result[j]? = if a[j]? != other[j]? then some 2 else a[j]? := by
  refine ⟨joinModel other a.size 0 a, join_entry extra a other ha, join_size other _ _ _, ?_⟩
  intro j hj
  exact join_inside other a.size 0 a j (by omega) (by omega)

#print axioms join_size
#print axioms join_loop
#print axioms join_entry
#print axioms join_outside
#print axioms join_inside
#print axioms join_entry_observation
def definite (bit : UInt8) : Bool := bit == 1 || bit == 3

def countModel (a : Array UInt8) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (if definite (a[i]?.getD 0) then 1 else 0) + countModel a n (i+1)

theorem count_bound (a : Array UInt8) (n i : Nat) : countModel a n i ≤ n := by
  induction n generalizing i with
  | zero => simp [countModel]
  | succ n ih =>
    simp only [countModel]
    split <;> have := ih (i+1) <;> omega

theorem leaf_read (a : Array UInt8) (i : UInt64) :
    leaf_at a i = a[i.toNat]?.getD 0 := by
  cases h : a[i.toNat]? <;> simp [leaf_at, «$block_leaf_at_0», h, «$block_leaf_at_3»]

theorem count_loop (n extra : Nat) (i count : UInt64) (a : Array UInt8)
    (hr : i.toNat+n = a.size) (hs : a.size < 18446744073709551616)
    (hc : count.toNat+n < 18446744073709551616) :
    «$block_initialized_count_1$fuel» (m := Option) (extra+3+7*n) count i a =
      some (UInt64.ofNat (count.toNat+countModel a n i.toNat)) := by
  have hb : a.size.toUInt64.toNat = a.size := by
    change a.size % 18446744073709551616 = a.size
    exact Nat.mod_eq_of_lt hs
  induction n generalizing i count with
  | zero =>
    have h : ¬ i < a.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, hb]; omega
    simp [«$block_initialized_count_1$fuel», h, «$block_initialized_count_4$fuel», «$block_initialized_count_2$fuel», countModel]
  | succ n ih =>
    have h : i < a.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, hb]; omega
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hcount : (count+1).toNat = count.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [show extra+3+7*(n+1) = (extra+3+7*n)+7 by omega]
    simp only [«$block_initialized_count_1$fuel», h, decide_true, ite_true,
      «$block_initialized_count_3$fuel», leaf_read, countModel, definite]
    by_cases h1 : a[i.toNat]?.getD 0 = 1
    · simp [h1, «$block_initialized_count_6$fuel», «$block_initialized_count_8$fuel»,
        «$block_initialized_count_9$fuel», «$block_initialized_count_11$fuel», «$block_initialized_count_5$fuel»,
        ih (i+1) (count+1) (by omega) (by omega), hi, hcount]
      simp [UInt64.add_assoc]
    · by_cases h3 : a[i.toNat]?.getD 0 = 3
      · simp [h3, «$block_initialized_count_7$fuel», «$block_initialized_count_8$fuel»,
          «$block_initialized_count_9$fuel», «$block_initialized_count_11$fuel», «$block_initialized_count_5$fuel»,
          ih (i+1) (count+1) (by omega) (by omega), hi, hcount]
        simp [UInt64.add_assoc]
      · simp [h1, h3, «$block_initialized_count_7$fuel», «$block_initialized_count_8$fuel»,
          «$block_initialized_count_10$fuel», «$block_initialized_count_11$fuel», «$block_initialized_count_5$fuel»,
          ih (i+1) count (by omega) (by omega), hi]

theorem count_entry (extra : Nat) (a : Array UInt8)
    (ha : a.size < 18446744073709551616) :
    «initialized_count$fuel» (m := Option) (extra+5+7*a.size) a =
      some (UInt64.ofNat (countModel a a.size 0)) := by
  rw [show extra+5+7*a.size = (extra+3+7*a.size)+2 by omega]
  simp only [«initialized_count$fuel», «$block_initialized_count_0$fuel»]
  simpa using count_loop a.size extra 0 0 a (by simp) ha (by simpa using ha)

#print axioms count_bound
#print axioms leaf_read
#print axioms count_loop
#print axioms count_entry

theorem count_mono (a b : Array UInt8) (i n : Nat)
    (h : ∀ j, i ≤ j → j < i+n →
       definite (a[j]?.getD 0) = true → definite (b[j]?.getD 0) = true) :
    countModel a n i ≤ countModel b n i := by
  induction n generalizing i with
  | zero => simp [countModel]
  | succ n ih =>
    have htail : countModel a n (i+1) ≤ countModel b n (i+1) :=
      ih (i+1) (fun j hj hj' => h j (by omega) (by omega))
    simp only [countModel]
    by_cases ha : definite (a[i]?.getD 0) = true
    · have hb := h i (by omega) (by omega) ha
      simp [ha,hb,htail]
    · by_cases hb : definite (b[i]?.getD 0) = true <;> simp [ha,hb] <;> omega

theorem join_no_new_definite (a other : Array UInt8) (j : Nat)
    (hj : j < a.size) :
    definite ((joinModel other a.size 0 a)[j]?.getD 0) = true →
      definite (a[j]?.getD 0) = true ∧ definite (other[j]?.getD 0) = true := by
  rw [join_inside other a.size 0 a j (by omega) (by omega)]
  by_cases h : a[j]? = other[j]?
  · simp [h]
  · simp [h, definite]

theorem join_count_bound (a other : Array UInt8) :
    countModel (joinModel other a.size 0 a) a.size 0 ≤ countModel a a.size 0 := by
  apply count_mono
  intro j _ hj h
  exact (join_no_new_definite a other j (by omega) h).1

theorem count_entry_bounded (extra : Nat) (a : Array UInt8)
    (ha : a.size < 18446744073709551616) :
    ∃ result : UInt64, «initialized_count$fuel» (m := Option) (extra+5+7*a.size) a = some result ∧
      result.toNat = countModel a a.size 0 ∧ result.toNat ≤ a.size := by
  refine ⟨UInt64.ofNat (countModel a a.size 0), count_entry extra a ha, ?_, ?_⟩
  · change countModel a a.size 0 % 18446744073709551616 = countModel a a.size 0
    have := count_bound a a.size 0
    exact Nat.mod_eq_of_lt (by omega)
  · change countModel a a.size 0 % 18446744073709551616 ≤ a.size
    have := count_bound a a.size 0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms count_mono
#print axioms join_no_new_definite
#print axioms join_count_bound
#print axioms count_entry_bounded

def observeJoin (a b : Array UInt8) : Option (Array UInt8) :=
  («maybe_leaves$fuel» (m := Option) 100 a b).map Prod.snd

def observeCount (a : Array UInt8) : Option UInt64 :=
  «initialized_count$fuel» (m := Option) 100 a

theorem equal_join : observeJoin #[0,1,2,3] #[0,1,2,3] = some #[0,1,2,3] := by decide
theorem differing_join : observeJoin #[0,1,2,3] #[1,1,3,0] = some #[2,1,2,2] := by decide
theorem shorter_other : observeJoin #[0,1,3] #[0] = some #[0,2,2] := by decide
theorem longer_other : observeJoin #[1] #[1,1,3] = some #[1] := by decide
theorem empty_join : observeJoin #[] #[1,3] = some #[] := by decide
theorem count_mixed : observeCount #[0,1,2,3,2,255,1] = some 3 := by decide
theorem count_foreign : observeCount #[3,3] = some 2 := by decide
theorem count_maybe : observeCount #[2,2] = some 0 := by decide
theorem count_empty : observeCount #[] = some 0 := by decide
theorem joined_count : (observeJoin #[1,3,1,0] #[1,0,3,1] >>= observeCount) = some 1 := by decide
#print axioms equal_join
#print axioms differing_join
#print axioms shorter_other
#print axioms longer_other
#print axioms empty_join
#print axioms count_mixed
#print axioms count_foreign
#print axioms count_maybe
#print axioms count_empty
#print axioms joined_count

end Vesper

