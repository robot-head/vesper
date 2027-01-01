import WideAddExtract

namespace Vesper.DdcWideAddProof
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

theorem wrap_add (lo hi other_lo other_hi : UInt64) (sign : Bool) (fault : UInt32) :
    wide 0 0 sign lo hi other_lo other_hi fault =
      (add (pair lo hi) (pair other_lo other_hi), fault) := by
  cases sign <;> simp [wide, Id.run, pure]

theorem wrap_sub (lo hi other_lo other_hi : UInt64) (sign : Bool) (fault : UInt32) :
    wide 1 0 sign lo hi other_lo other_hi fault =
      (add (pair lo hi) (neg (pair other_lo other_hi)), fault) := by
  cases sign <;> simp [wide, Id.run, pure]
theorem wrap_add_rank (lo hi other_lo other_hi : UInt64) (sign : Bool) (fault : UInt32) :
    rank (wide 0 0 sign lo hi other_lo other_hi fault).1 =
      (rank (pair lo hi) + rank (pair other_lo other_hi)) % W ∧
    (wide 0 0 sign lo hi other_lo other_hi fault).2 = fault := by
  rw [wrap_add]
  exact ⟨add_exact _ _, rfl⟩

theorem wrap_sub_rank (lo hi other_lo other_hi : UInt64) (sign : Bool) (fault : UInt32) :
    rank (wide 1 0 sign lo hi other_lo other_hi fault).1 =
      (W+rank (pair lo hi)-rank (pair other_lo other_hi)) % W ∧
    (wide 1 0 sign lo hi other_lo other_hi fault).2 = fault := by
  rw [wrap_sub]
  exact ⟨sub_exact _ _, rfl⟩

-- Closed cases exercise actual emitted dispatch, not just model helpers.
example : rank (wide 0 0 false 0 0 0 0 7).1 = 0 ∧ (wide 0 0 false 0 0 0 0 7).2 = 7 := by decide
example : rank (wide 0 0 false 18446744073709551615 0 1 0 7).1 = M ∧ (wide 0 0 false 18446744073709551615 0 1 0 7).2 = 7 := by decide
example : rank (wide 0 0 false 18446744073709551615 18446744073709551615 1 0 7).1 = 0 ∧ (wide 0 0 false 18446744073709551615 18446744073709551615 1 0 7).2 = 7 := by decide
example : rank (wide 0 0 true 18446744073709551615 9223372036854775807 1 0 7).1 = 2^127 ∧ (wide 0 0 true 18446744073709551615 9223372036854775807 1 0 7).2 = 7 := by decide
example : rank (wide 0 0 true 0 9223372036854775808 18446744073709551615 9223372036854775807 7).1 = W-1 ∧ (wide 0 0 true 0 9223372036854775808 18446744073709551615 9223372036854775807 7).2 = 7 := by decide
example : rank (wide 1 0 false 0 0 1 0 7).1 = W-1 ∧ (wide 1 0 false 0 0 1 0 7).2 = 7 := by decide
example : rank (wide 1 0 false 0 1 1 0 7).1 = M-1 ∧ (wide 1 0 false 0 1 1 0 7).2 = 7 := by decide
example : rank (wide 1 0 true 0 9223372036854775808 1 0 7).1 = 2^127-1 ∧ (wide 1 0 true 0 9223372036854775808 1 0 7).2 = 7 := by decide
example : rank (wide 1 0 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1 = 0 ∧ (wide 1 0 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : rank (wide 1 0 false 0 0 0 1 7).1 = W-M ∧ (wide 1 0 false 0 0 0 1 7).2 = 7 := by decide

#print axioms rank_bound
#print axioms carry_exact
#print axioms low_carry
#print axioms add_exact
#print axioms neg_exact
#print axioms sub_exact
#print axioms wrap_add
#print axioms wrap_sub
#print axioms wrap_add_rank
#print axioms wrap_sub_rank
end Vesper.DdcWideAddProof
