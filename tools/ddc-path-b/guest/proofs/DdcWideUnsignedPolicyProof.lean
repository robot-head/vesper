import WidePolicyExtract

namespace Vesper.DdcWideUnsignedPolicyProof
set_option linter.unusedSimpArgs false

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456

def rank (v : Pair) : Nat := v.lo.toNat + M*v.hi.toNat

theorem rank_bound (v : Pair) : rank v < W := by
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp [rank, M, W] at *
  omega

theorem carry_exact (b : Bool) : (carry b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem low_carry (x y : UInt64) :
    (carry (decide ((x+y) < x))).toNat = (x.toNat+y.toNat)/M := by
  -- convert actual Bool comparison, modular low word, and borrow/carry condition
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp [carry, Id.run, pure, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, M]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] <;> omega

theorem add_exact (a b : Pair) :
    rank (add a b) = (rank a + rank b) % W := by
  have al := a.lo.toNat_lt
  have ah := a.hi.toNat_lt
  have bl := b.lo.toNat_lt
  have bh := b.hi.toNat_lt
  simp [rank, add, pair, Id.run, pure, UInt64.toNat_add, low_carry]
  simp only [M,W] at *
  omega

theorem neg_exact (a : Pair) :
    rank (neg a) = (W-rank a) % W := by
  have al := a.lo.toNat_lt
  have ah := a.hi.toNat_lt
  simp [rank, neg, pair, carry, Id.run, pure, UInt64.toNat_add,
    UInt64.toNat_sub, UInt64.toNat_not]
  (repeat' split) <;> simp_all [← UInt64.toNat_inj, UInt64.size, M, W] <;> omega

theorem sub_exact (a b : Pair) :
    rank (add a (neg b)) = (W+rank a-rank b)%W := by
  rw [add_exact, neg_exact]
  have ha := rank_bound a
  have hb := rank_bound b
  simp only [M,W] at *
  omega

theorem less_exact (a b : Pair) :
    less a b = true ↔ rank a < rank b := by
  have al := a.lo.toNat_lt
  have bl := b.lo.toNat_lt
  simp [less, rank, M, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

theorem add_overflow (a b : Pair) :
    less (add a b) a = true ↔ W ≤ rank a + rank b := by
  rw [less_exact, add_exact]
  have ha := rank_bound a
  have hb := rank_bound b
  simp only [W] at *
  omega

theorem sub_underflow (a b : Pair) :
    less a b = true ↔ rank a < rank b := less_exact a b

theorem checked_add_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 0 2 false lo hi other_lo other_hi fault =
      (add (pair lo hi) (pair other_lo other_hi),
        if less (add (pair lo hi) (pair other_lo other_hi)) (pair lo hi) then 2 else fault) := by
  simp [wide, Id.run, pure]
  split <;> simp_all

theorem checked_sub_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 1 2 false lo hi other_lo other_hi fault =
      (add (pair lo hi) (neg (pair other_lo other_hi)),
        if less (pair lo hi) (pair other_lo other_hi) then 2 else fault) := by
  simp [wide, Id.run, pure]
  split <;> simp_all

theorem sat_add_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 0 1 false lo hi other_lo other_hi fault =
      (if less (add (pair lo hi) (pair other_lo other_hi)) (pair lo hi) then
          pair 18446744073709551615 18446744073709551615
        else add (pair lo hi) (pair other_lo other_hi), fault) := by
  simp [wide, Id.run, pure]
  split <;> simp_all

theorem sat_sub_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 1 1 false lo hi other_lo other_hi fault =
      (if less (pair lo hi) (pair other_lo other_hi) then
          pair 0 0
        else add (pair lo hi) (neg (pair other_lo other_hi)), fault) := by
  simp [wide, Id.run, pure]
  split <;> simp_all

theorem checked_add_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide 0 2 false lo hi other_lo other_hi fault).1 =
      (rank (pair lo hi) + rank (pair other_lo other_hi)) % W ∧
    (wide 0 2 false lo hi other_lo other_hi fault).2 =
      if W ≤ rank (pair lo hi) + rank (pair other_lo other_hi) then 2 else fault := by
  rw [checked_add_dispatch]
  simp [add_exact, add_overflow]

theorem checked_sub_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide 1 2 false lo hi other_lo other_hi fault).1 =
      (W+rank (pair lo hi)-rank (pair other_lo other_hi)) % W ∧
    (wide 1 2 false lo hi other_lo other_hi fault).2 =
      if rank (pair lo hi) < rank (pair other_lo other_hi) then 2 else fault := by
  rw [checked_sub_dispatch]
  simp [sub_exact, sub_underflow]

theorem sat_add_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide 0 1 false lo hi other_lo other_hi fault).1 =
      min (rank (pair lo hi) + rank (pair other_lo other_hi)) (W-1) ∧
    (wide 0 1 false lo hi other_lo other_hi fault).2 = fault := by
  rw [sat_add_dispatch]
  simp only [Prod.fst, Prod.snd, and_true]
  split
  · rename_i overflow
    have h := (add_overflow _ _).mp overflow
    have maxRank : rank (pair 18446744073709551615 18446744073709551615) = W-1 := by decide
    rw [maxRank]
    omega
  · rename_i noOverflow
    have hs : ¬ W ≤ rank (pair lo hi) + rank (pair other_lo other_hi) :=
      fun h => noOverflow ((add_overflow _ _).mpr h)
    rw [add_exact, Nat.mod_eq_of_lt (by omega)]
    omega

theorem sat_sub_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide 1 1 false lo hi other_lo other_hi fault).1 =
      rank (pair lo hi) - rank (pair other_lo other_hi) ∧
    (wide 1 1 false lo hi other_lo other_hi fault).2 = fault := by
  rw [sat_sub_dispatch]
  simp only [Prod.fst, Prod.snd, and_true]
  split
  · rename_i borrow
    have h := (sub_underflow _ _).mp borrow
    have zeroRank : rank (pair 0 0) = 0 := by decide
    rw [zeroRank]
    omega
  · rename_i noBorrow
    have h : ¬ rank (pair lo hi) < rank (pair other_lo other_hi) :=
      fun h => noBorrow ((sub_underflow _ _).mpr h)
    have ha := rank_bound (pair lo hi)
    have hb := rank_bound (pair other_lo other_hi)
    rw [sub_exact]
    simp only [W] at *
    omega
-- Actual emitted unsigned policy branches, including returned wrapped
-- value on checked overflow/borrow and untouched fault on saturation.
example : rank (wide 0 2 false 0 0 0 0 7).1 = 0 ∧ (wide 0 2 false 0 0 0 0 7).2 = 7 := by decide
example : rank (wide 0 2 false 18446744073709551615 0 1 0 7).1 = M ∧ (wide 0 2 false 18446744073709551615 0 1 0 7).2 = 7 := by decide
example : rank (wide 0 2 false 18446744073709551615 18446744073709551615 1 0 7).1 = 0 ∧ (wide 0 2 false 18446744073709551615 18446744073709551615 1 0 7).2 = 2 := by decide
example : rank (wide 0 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1 = W-2 ∧ (wide 0 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 2 := by decide
example : rank (wide 1 2 false 0 0 1 0 7).1 = W-1 ∧ (wide 1 2 false 0 0 1 0 7).2 = 2 := by decide
example : rank (wide 1 2 false 0 1 1 0 7).1 = M-1 ∧ (wide 1 2 false 0 1 1 0 7).2 = 7 := by decide
example : rank (wide 1 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1 = 0 ∧ (wide 1 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : rank (wide 0 1 false 18446744073709551615 0 1 0 7).1 = M ∧ (wide 0 1 false 18446744073709551615 0 1 0 7).2 = 7 := by decide
example : rank (wide 0 1 false 18446744073709551615 18446744073709551615 1 0 7).1 = W-1 ∧ (wide 0 1 false 18446744073709551615 18446744073709551615 1 0 7).2 = 7 := by decide
example : rank (wide 1 1 false 0 0 1 0 7).1 = 0 ∧ (wide 1 1 false 0 0 1 0 7).2 = 7 := by decide
example : rank (wide 1 1 false 0 1 1 0 7).1 = M-1 ∧ (wide 1 1 false 0 1 1 0 7).2 = 7 := by decide
example : rank (wide 1 1 false 0 0 18446744073709551615 18446744073709551615 7).1 = 0 ∧ (wide 1 1 false 0 0 18446744073709551615 18446744073709551615 7).2 = 7 := by decide

#print axioms rank_bound
#print axioms carry_exact
#print axioms low_carry
#print axioms add_exact
#print axioms neg_exact
#print axioms sub_exact
#print axioms less_exact
#print axioms add_overflow
#print axioms sub_underflow
#print axioms checked_add_dispatch
#print axioms checked_sub_dispatch
#print axioms sat_add_dispatch
#print axioms sat_sub_dispatch
#print axioms checked_add_rank
#print axioms checked_sub_rank
#print axioms sat_add_rank
#print axioms sat_sub_rank
end Vesper.DdcWideUnsignedPolicyProof
