import ScalarWordDivisionExtract

namespace Vesper.DdcScalarWordDivisionProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev divOp : UInt32 := 3
abbrev remOp : UInt32 := 4
abbrev overflowFault : UInt32 := 2
abbrev runtimeFault : UInt32 := 3

theorem shift_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shr_u64 x n).toNat = x.toNat / 2^n.toNat := by
  have keep : n &&& 63 = n := by
    rw [← UInt32.toNat_inj, UInt32.toNat_and]
    change n.toNat &&& (2^6-1) = n.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases zero : n = 0
  · subst n
    simp [wrapping_shr_u64, Id.run, pure]
  · have positive : 0 < n.toNat := by
      rw [← UInt32.toNat_inj] at zero
      simp_all
      omega
    have rem : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hn
    have powPos : 0 < 2^(64-n.toNat) := Nat.two_pow_pos _
    have powLt : 2^(64-n.toNat) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have nPow : 1 < 2^n.toNat := Nat.one_lt_two_pow (by omega)
    have divLt : x.toNat / 2^n.toNat < 2^(64-n.toNat) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      rw [show 64 - n.toNat + n.toNat = 64 by omega]
      exact x.toNat_lt
    simp [wrapping_shr_u64, Id.run, pure, keep, zero, UInt64.toNat_and,
      UInt64.toNat_sub, UInt64.toNat_ofBitVec, rem]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt nPow, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt powLt]
    have maskEq : (18446744073709551615 + 2^(64-n.toNat)) % 18446744073709551616 =
        2^(64-n.toNat)-1 := by omega
    rw [maskEq, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
    have dvd : 2^(64-n.toNat) ∣ 18446744073709551616 := by
      change 2^(64-n.toNat) ∣ 2^64
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mul_mod_left, Nat.or_zero,
      Nat.mod_eq_of_lt divLt]

theorem cast32_nat (n : UInt64) (h : n.toNat < 2^32) :
    (UInt32.ofInt (Int.ofNat n.toNat)).toNat = n.toNat := by
  unfold UInt32.ofInt
  have hn : 0 ≤ Int.ofNat n.toNat := by
    change 0 ≤ (n.toNat : Int)
    omega
  have hlt : Int.ofNat n.toNat < 2^32 := by
    change (n.toNat : Int) < 4294967296
    omega
  rw [Int.emod_eq_of_lt hn hlt]
  simp [Nat.mod_eq_of_lt h]

theorem mask_nat (bits : UInt64) (hb : 0 < bits.toNat) (hb' : bits.toNat ≤ 64) :
    (mask_for bits).toNat = 2^bits.toNat - 1 := by
  have sub : (64 - bits).toNat = 64 - bits.toNat := by
    simp [UInt64.toNat_sub]
    omega
  have cast : (UInt32.ofInt (Int.ofNat (64-bits).toNat)).toNat = 64 - bits.toNat := by
    rw [cast32_nat]
    · exact sub
    · omega
  simp only [mask_for, «$block_mask_for_0», Id.run, Pure.pure]
  rw [shift_nat]
  · rw [cast]
    change (2^64-1) / 2^(64-bits.toNat) = 2^bits.toNat-1
    have hp : 0 < 2^(64-bits.toNat) := Nat.two_pow_pos _
    have product : 2^bits.toNat * 2^(64-bits.toNat) = 2^64 := by
      rw [← Nat.pow_add, show bits.toNat + (64-bits.toNat) = 64 by omega]
    have low : (2^bits.toNat-1)*2^(64-bits.toNat) ≤ 2^64-1 := by
      rw [Nat.sub_mul, product, Nat.one_mul]
      omega
    have high : 2^64-1 < 2^bits.toNat * 2^(64-bits.toNat) := by
      rw [product]
      omega
    have lo := (Nat.le_div_iff_mul_le hp).mpr low
    have hi := (Nat.div_lt_iff_lt_mul hp).mpr high
    omega
  · rw [cast]
    omega

theorem shl_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shl_u64 x n).toNat = (x.toNat * 2^n.toNat) % M := by
  have hp : 2^n.toNat < 2^64 := Nat.pow_lt_pow_right (by decide) hn
  have hr : 1 < 2^(64-n.toNat) := Nat.one_lt_two_pow (by omega)
  simp [wrapping_shl_u64, Id.run, pure, UInt64.toNat_mul, UInt64.toNat_ofBitVec,
    BitVec.toNat_rotateLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hr, M]


def admitted (bits : UInt64) : Prop :=
  bits=1 ∨ bits=2 ∨ bits=4 ∨ bits=8 ∨ bits=16 ∨ bits=32 ∨ bits=64

def badWidth (bits : UInt64) : Prop :=
  bits=0 ∨ 64<bits ∨ bits &&& (bits-1) ≠ 0

theorem admitted_guard (bits : UInt64) (h : admitted bits) : ¬badWidth bits := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> unfold badWidth <;> decide

theorem finite_width_guard :
    ∀ n : Fin 65, ¬badWidth (UInt64.ofNat n.val) ↔ admitted (UInt64.ofNat n.val) := by
  unfold badWidth admitted
  decide

theorem guard_complete (bits : UInt64) :
    ¬badWidth bits ↔ admitted bits := by
  constructor
  · intro h
    have hlt : bits.toNat < 65 := by
      unfold badWidth at h
      have hb : ¬ (64 : UInt64) < bits := by
        intro h'
        exact h (Or.inr (Or.inl h'))
      rw [UInt64.lt_iff_toNat_lt] at hb
      change ¬ 64 < bits.toNat at hb
      omega
    have e : UInt64.ofNat bits.toNat = bits := by
      rw [← UInt64.toNat_inj,UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt bits.toNat_lt
    have he := finite_width_guard ⟨bits.toNat,hlt⟩
    change (¬badWidth (UInt64.ofNat bits.toNat) ↔ admitted (UInt64.ofNat bits.toNat)) at he
    rw [e] at he
    exact he.mp h
  · exact admitted_guard bits

theorem width_bounds (bits : UInt64) (h : admitted bits) :
    0 < bits.toNat ∧ bits.toNat ≤ 64 := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> decide

def W (bits : UInt64) : Nat := 2^bits.toNat
def H (bits : UInt64) : Nat := 2^(bits.toNat-1)

theorem width_powers (bits : UInt64) (h : admitted bits) :
    0 < H bits ∧ W bits=2*H bits ∧ W bits ≤ M ∧ W bits ∣ M := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> decide

def topFor (bits : UInt64) : UInt64 :=
  wrapping_shl_u64 1 (UInt32.ofInt (Int.ofNat (bits-1).toNat))

def narrowed (bits raw : UInt64) : UInt64 := raw &&& mask_for bits

def negNarrow (bits a : UInt64) : UInt64 := (0-a) &&& mask_for bits

def negative (bits a : UInt64) : Bool := (a &&& topFor bits) != 0

def hasSign (bits : UInt64) (sign : Bool) (a : UInt64) : Bool := sign && negative bits a

def magnitude (bits : UInt64) (sign : Bool) (a : UInt64) : UInt64 :=
  if hasSign bits sign a then negNarrow bits a else a

def restore (bits : UInt64) (negate : Bool) (a : UInt64) : UInt64 :=
  if negate then negNarrow bits a else a

def signedRank (bits a : UInt64) : Int :=
  if negative bits a then (a.toNat : Int) - (W bits : Int) else a.toNat

def quotientNeg (bits : UInt64) (sign : Bool) (a b : UInt64) : Bool :=
  hasSign bits sign a != hasSign bits sign b

theorem top_nat (bits : UInt64) (h : admitted bits) :
    (topFor bits).toNat = H bits := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> decide

theorem narrow_rank (bits raw : UInt64) (h : admitted bits) :
    (narrowed bits raw).toNat = raw.toNat % W bits := by
  obtain ⟨hb,hb'⟩ := width_bounds bits h
  unfold narrowed W
  rw [UInt64.toNat_and,mask_nat bits hb hb',Nat.and_two_pow_sub_one_eq_mod]

theorem narrow_bound (bits raw : UInt64) (h : admitted bits) :
    (narrowed bits raw).toNat < W bits := by
  rw [narrow_rank bits raw h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem neg_rank (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    (negNarrow bits a).toNat = (W bits-a.toNat)%W bits := by
  have hm := mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2
  unfold negNarrow
  rw [UInt64.toNat_and,hm,Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_sub]
  change ((M-a.toNat)%M) % W bits = (W bits-a.toNat)%W bits
  rw [Nat.mod_mod_of_dvd _ (width_powers bits h).2.2.2]
  rcases h with h|h|h|h|h|h|h <;> subst bits <;>
    simp [W,M] at * <;> omega

theorem neg_bound (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    (negNarrow bits a).toNat < W bits := by
  rw [neg_rank bits a h ha]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem negative_rank (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    negative bits a = decide (H bits ≤ a.toNat) := by
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  have low : (a.toNat &&& H bits) % H bits = 0 := by
    unfold H
    rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  have high : (a.toNat &&& H bits) / H bits = a.toNat/H bits &&& 1 := by
    unfold H
    rw [Nat.and_div_two_pow,Nat.div_self (Nat.two_pow_pos _)]
  have splitMask := Nat.mod_add_div (a.toNat &&& H bits) (H bits)
  by_cases hn : a.toNat < H bits
  · have z : a.toNat / H bits = 0 := Nat.div_eq_of_lt hn
    rw [z,Nat.zero_and] at high
    have hz : a.toNat &&& H bits = 0 := by
      rw [low,high,Nat.mul_zero,Nat.zero_add] at splitMask
      exact splitMask.symm
    have he : a &&& topFor bits = 0 := by
      rw [← UInt64.toNat_inj,UInt64.toNat_and,top_nat bits h]
      exact hz
    simp [negative,he,show ¬ H bits ≤ a.toNat by omega]
  · have o : a.toNat / H bits = 1 := by
      apply Nat.div_eq_of_lt_le
      · simp; omega
      · change a.toNat < 2*H bits
        omega
    rw [o] at high
    change (a.toNat &&& H bits)/H bits=1 at high
    have hz : a.toNat &&& H bits = H bits := by
      rw [low,high,Nat.mul_one,Nat.zero_add] at splitMask
      exact splitMask.symm
    have he : a &&& topFor bits ≠ 0 := by
      intro e
      have eq := congrArg UInt64.toNat e
      rw [UInt64.toNat_and,top_nat bits h,hz] at eq
      change H bits=0 at eq
      omega
    simp [negative,he,show H bits ≤ a.toNat by omega]

theorem signed_bounds (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    -(H bits : Int) ≤ signedRank bits a ∧ signedRank bits a < H bits := by
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  unfold signedRank
  rw [negative_rank bits a h ha]
  by_cases hs : H bits ≤ a.toNat <;> simp [hs] <;> omega

theorem signed_negative (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    negative bits a = true ↔ signedRank bits a < 0 := by
  unfold signedRank
  cases hn : negative bits a <;> simp [hn] <;> omega

theorem magnitude_rank (bits : UInt64) (sign : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat < W bits) :
    (magnitude bits sign a).toNat = if sign then (signedRank bits a).natAbs else a.toNat := by
  cases sign
  · simp [magnitude,hasSign]
  · cases hn : negative bits a
    · simp [magnitude,hasSign,hn,signedRank]
    · have sg := (signed_negative bits a h ha).mp hn
      have hp := (width_powers bits h).1
      have hw := (width_powers bits h).2.1
      have hh := negative_rank bits a h ha
      simp [hn] at hh
      have hnz : a.toNat > 0 := by omega
      have hm : W bits-a.toNat < W bits := by omega
      have cast := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt sg)
      simp [magnitude,hasSign,hn,neg_rank bits a h ha,Nat.mod_eq_of_lt hm,signedRank] at *
      omega

theorem magnitude_bound (bits : UInt64) (sign : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat < W bits) :
    (magnitude bits sign a).toNat < W bits := by
  unfold magnitude
  split
  · exact neg_bound bits a h ha
  · exact ha

theorem magnitude_zero (bits : UInt64) (sign : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat < W bits) :
    magnitude bits sign a = 0 ↔ a.toNat=0 := by
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  rw [← UInt64.toNat_inj]
  change (magnitude bits sign a).toNat=0 ↔ _
  unfold magnitude
  split
  · rw [neg_rank bits a h ha]
    by_cases hz : a.toNat=0
    · simp [hz]
    · have hm : W bits-a.toNat < W bits := by omega
      rw [Nat.mod_eq_of_lt hm]
      omega
  · rfl

theorem minimum_guard (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    a=topFor bits ↔ signedRank bits a = -(H bits : Int) := by
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  rw [← UInt64.toNat_inj,top_nat bits h]
  unfold signedRank
  rw [negative_rank bits a h ha]
  by_cases hs : H bits ≤ a.toNat <;> simp [hs] <;> omega

theorem minus_one_guard (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    a=mask_for bits ↔ signedRank bits a = -1 := by
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  rw [← UInt64.toNat_inj,mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2]
  change a.toNat = W bits-1 ↔ _
  unfold signedRank
  rw [negative_rank bits a h ha]
  by_cases hs : H bits ≤ a.toNat <;> simp [hs] <;> omega

def overflowCase (bits : UInt64) (sign : Bool) (a b : UInt64) : Prop :=
  sign=true ∧ signedRank bits a = -(H bits : Int) ∧ signedRank bits b = -1

theorem guard_math (bits : UInt64) (sign : Bool) (a b : UInt64)
    (h : admitted bits) (ha : a.toNat < W bits) (hb : b.toNat < W bits) :
    (sign=true ∧ a=topFor bits ∧ b=mask_for bits) ↔ overflowCase bits sign a b := by
  simp only [overflowCase,minimum_guard bits a h ha,minus_one_guard bits b h hb]

theorem invalid_word (op mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : badWidth bits) :
    word op mode bits sign lhs rhs fault = (0,runtimeFault) := by
  unfold badWidth at h
  rcases h with h|h|h <;> simp [word,runtimeFault,h,Id.run,pure] <;>
    (repeat' split) <;> simp_all

theorem quotient_route (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word divOp mode bits sign lhs rhs fault =
      let a := narrowed bits lhs
      let b := narrowed bits rhs
      let x := magnitude bits sign a
      let y := magnitude bits sign b
      if y=0 then (0,runtimeFault)
      else if sign=true ∧ a=topFor bits ∧ b=mask_for bits then (0,overflowFault)
      else (restore bits (quotientNeg bits sign a b) (x/y),fault) := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits ≠ 0 := fun e => hg (Or.inl e)
  have h64 : ¬ (64 : UInt64) < bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1) = 0 := by
    by_cases e : bits &&& (bits-1) = 0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : sign <;>
    by_cases ha : (lhs &&& mask_for bits) &&& topFor bits = 0 <;>
    by_cases hb : (rhs &&& mask_for bits) &&& topFor bits = 0 <;>
    simp [word,divOp,runtimeFault,overflowFault,narrowed,magnitude,hasSign,negative,
      topFor,negNarrow,restore,quotientNeg,Id.run,pure,h0,h64,hm,sg,ha,hb] <;>
    (repeat' split) <;> simp_all [topFor]

theorem remainder_route (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word remOp mode bits sign lhs rhs fault =
      let a := narrowed bits lhs
      let b := narrowed bits rhs
      let x := magnitude bits sign a
      let y := magnitude bits sign b
      if y=0 then (0,runtimeFault)
      else (restore bits (hasSign bits sign a) (x%y),fault) := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits ≠ 0 := fun e => hg (Or.inl e)
  have h64 : ¬ (64 : UInt64) < bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1) = 0 := by
    by_cases e : bits &&& (bits-1) = 0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : sign <;>
    by_cases ha : (lhs &&& mask_for bits) &&& topFor bits = 0 <;>
    by_cases hb : (rhs &&& mask_for bits) &&& topFor bits = 0 <;>
    simp [word,remOp,runtimeFault,overflowFault,narrowed,magnitude,hasSign,negative,
      topFor,negNarrow,restore,Id.run,pure,h0,h64,hm,sg,ha,hb] <;>
    (repeat' split) <;> simp_all [topFor]

theorem signed_magnitude_cast (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    ((magnitude bits true a).toNat : Int) =
      if negative bits a then -signedRank bits a else signedRank bits a := by
  rw [magnitude_rank bits true a h ha]
  cases hn : negative bits a
  · have hz : 0 ≤ signedRank bits a := by
      have hs := signed_negative bits a h ha
      simp [hn] at hs
      omega
    simp only [ite_true,hn,ite_false]
    exact Int.ofNat_natAbs_of_nonneg hz
  · have hz := (signed_negative bits a h ha).mp hn
    simp only [ite_true,hn]
    exact Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hz)

theorem signed_magnitude_bound (bits a : UInt64) (h : admitted bits) (ha : a.toNat < W bits) :
    (magnitude bits true a).toNat ≤ H bits := by
  have hs := signed_bounds bits a h ha
  have hm := signed_magnitude_cast bits a h ha
  cases hn : negative bits a <;> simp [hn] at hm <;> omega

theorem restored_signed (bits : UInt64) (b : Bool) (d : UInt64)
    (h : admitted bits) (hd : d.toNat ≤ H bits) (hp : b=false → d.toNat < H bits) :
    signedRank bits (restore bits b d) =
      if b then -(d.toNat : Int) else (d.toNat : Int) := by
  have hw := (width_powers bits h).2.1
  have hh := (width_powers bits h).1
  have hbound : d.toNat < W bits := by omega
  cases b
  · have hlt := hp rfl
    simp [restore,signedRank,negative_rank bits d h hbound,show ¬ H bits ≤ d.toNat by omega]
  · by_cases hz : d.toNat=0
    · have hn : (negNarrow bits d).toNat=0 := by rw [neg_rank bits d h hbound,hz]; simp
      have hnb := neg_bound bits d h hbound
      simp [restore,signedRank,negative_rank bits (negNarrow bits d) h hnb,hn,hz,show ¬ H bits ≤ 0 by omega]
    · have hn : (negNarrow bits d).toNat = W bits-d.toNat := by
        rw [neg_rank bits d h hbound]
        apply Nat.mod_eq_of_lt
        omega
      have hnb := neg_bound bits d h hbound
      have hs : H bits ≤ (negNarrow bits d).toNat := by rw [hn]; omega
      simp [restore,signedRank,negative_rank bits (negNarrow bits d) h hnb,hs,hn] at *
      omega

theorem signed_quotient_fit (bits a b : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits)
    (hy : 0 < (magnitude bits true b).toNat)
    (ho : ¬ overflowCase bits true a b) :
    (magnitude bits true a).toNat/(magnitude bits true b).toNat ≤ H bits ∧
      (quotientNeg bits true a b = false →
        (magnitude bits true a).toNat/(magnitude bits true b).toNat < H bits) := by
  let x := (magnitude bits true a).toNat
  let y := (magnitude bits true b).toNat
  have ax := signed_magnitude_bound bits a h ha
  have bx := signed_magnitude_bound bits b h hb
  have dq := Nat.div_le_self x y
  change x ≤ H bits at ax
  change y ≤ H bits at bx
  change 0 < y at hy
  change x/y ≤ H bits ∧ (quotientNeg bits true a b = false → x/y < H bits)
  refine ⟨by omega,?_⟩
  intro same
  by_cases hlt : x/y < H bits
  · exact hlt
  · exfalso
    have hx : x = H bits := by omega
    have hy1 : y = 1 := by
      by_cases hh : y = 1
      · exact hh
      · have hdiv := Nat.div_lt_self (n := x) (k := y) (by omega) (by omega)
        omega
    have ca := signed_magnitude_cast bits a h ha
    have cb := signed_magnitude_cast bits b h hb
    have sa := signed_bounds bits a h ha
    have sb := signed_bounds bits b h hb
    change (x:Int) = _ at ca
    change (y:Int) = _ at cb
    cases hna : negative bits a <;> cases hnb : negative bits b <;>
      simp [quotientNeg,hasSign,hna,hnb] at same <;>
      simp [hna,hnb] at ca cb <;>
      unfold overflowCase at ho <;>
      simp only [true_and] at ho <;>
      omega

def truncQuot (a b : Int) : Int :=
  if (a < 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b < 0) then -(Int.ofNat (a.natAbs/b.natAbs))
  else Int.ofNat (a.natAbs/b.natAbs)

def truncRem (a b : Int) : Int :=
  if a < 0 then -(Int.ofNat (a.natAbs%b.natAbs)) else Int.ofNat (a.natAbs%b.natAbs)

theorem quotient_sign_math (bits a b : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits) :
    quotientNeg bits true a b = true ↔
      ((signedRank bits a < 0 ∧ 0 ≤ signedRank bits b) ∨
       (0 ≤ signedRank bits a ∧ signedRank bits b < 0)) := by
  have sa := signed_negative bits a h ha
  have sb := signed_negative bits b h hb
  cases hna : negative bits a <;> cases hnb : negative bits b <;>
    simp [quotientNeg,hasSign,hna,hnb] at * <;> omega

theorem restored_quotient_math (bits a b q : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits)
    (hy : 0 < (magnitude bits true b).toNat) (ho : ¬overflowCase bits true a b)
    (hq : q.toNat = (magnitude bits true a).toNat/(magnitude bits true b).toNat) :
    signedRank bits (restore bits (quotientNeg bits true a b) q) =
      truncQuot (signedRank bits a) (signedRank bits b) := by
  obtain ⟨hf,hp⟩ := signed_quotient_fit bits a b h ha hb hy ho
  rw [restored_signed bits _ _ h (by rw [hq]; exact hf) (by rw [hq]; exact hp)]
  rw [hq,magnitude_rank bits true a h ha,magnitude_rank bits true b h hb]
  simp only [ite_true]
  unfold truncQuot
  by_cases hn : quotientNeg bits true a b = true
  · have hs := (quotient_sign_math bits a b h ha hb).mp hn
    simp [hn,hs]
  · have hs : ¬ ((signedRank bits a < 0 ∧ 0 ≤ signedRank bits b) ∨
      (0 ≤ signedRank bits a ∧ signedRank bits b < 0)) := by
      intro e
      exact hn ((quotient_sign_math bits a b h ha hb).mpr e)
    simp [hn,hs]

theorem restored_remainder_math (bits a b r : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits)
    (hy : 0 < (magnitude bits true b).toNat)
    (hr : r.toNat = (magnitude bits true a).toNat%(magnitude bits true b).toNat) :
    signedRank bits (restore bits (hasSign bits true a) r) =
      truncRem (signedRank bits a) (signedRank bits b) := by
  have hm := Nat.mod_lt (magnitude bits true a).toNat hy
  have hbb := signed_magnitude_bound bits b h hb
  have fit : r.toNat < H bits := by omega
  rw [restored_signed bits _ _ h (by omega) (fun _ => fit)]
  rw [hr,magnitude_rank bits true a h ha,magnitude_rank bits true b h hb]
  simp only [ite_true]
  unfold truncRem
  have hs : hasSign bits true a = true ↔ signedRank bits a < 0 := by
    simp [hasSign,signed_negative bits a h ha]
  by_cases hn : hasSign bits true a = true
  · simp [hn,hs.mp hn]
  · have hh : ¬ signedRank bits a < 0 := fun e => hn (hs.mpr e)
    simp [hn,hh]

theorem quotient_fault_policy (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    ((narrowed bits rhs).toNat=0 → word divOp mode bits sign lhs rhs fault = (0,runtimeFault)) ∧
    ((narrowed bits rhs).toNat≠0 →
      overflowCase bits sign (narrowed bits lhs) (narrowed bits rhs) →
      word divOp mode bits sign lhs rhs fault = (0,overflowFault)) := by
  have ha := narrow_bound bits lhs h
  have hb := narrow_bound bits rhs h
  rw [quotient_route mode bits sign lhs rhs fault h]
  dsimp only
  constructor
  · intro hz
    have e := (magnitude_zero bits sign _ h hb).mpr hz
    rw [if_pos e]
  · intro hz ho
    have e : magnitude bits sign (narrowed bits rhs) ≠ 0 :=
      fun e => hz ((magnitude_zero bits sign _ h hb).mp e)
    have g := (guard_math bits sign _ _ h ha hb).mpr ho
    rw [if_neg e,if_pos g]

theorem remainder_fault_policy (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits)
    (hz : (narrowed bits rhs).toNat=0) :
    word remOp mode bits sign lhs rhs fault = (0,runtimeFault) := by
  rw [remainder_route mode bits sign lhs rhs fault h]
  dsimp only
  have e := (magnitude_zero bits sign _ h (narrow_bound bits rhs h)).mpr hz
  rw [if_pos e]

theorem quotient_arithmetic (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits)
    (hy : (narrowed bits rhs).toNat≠0)
    (ho : ¬ overflowCase bits sign (narrowed bits lhs) (narrowed bits rhs)) :
    ∃ result : UInt64,
      word divOp mode bits sign lhs rhs fault=(result,fault) ∧ result.toNat < W bits ∧
      (if sign then signedRank bits result =
        truncQuot (signedRank bits (narrowed bits lhs)) (signedRank bits (narrowed bits rhs))
       else result.toNat = (lhs.toNat%W bits)/(rhs.toNat%W bits)) := by
  let a := narrowed bits lhs
  let b := narrowed bits rhs
  let x := magnitude bits sign a
  let y := magnitude bits sign b
  let q := x/y
  have ha := narrow_bound bits lhs h
  have hb := narrow_bound bits rhs h
  have hx := magnitude_bound bits sign a h ha
  have hyb := magnitude_bound bits sign b h hb
  have hzero : y ≠ 0 := fun e => hy ((magnitude_zero bits sign b h hb).mp e)
  have hpos : 0 < y.toNat := by
    by_cases e : y.toNat = 0
    · exact False.elim (hzero (UInt64.toNat_inj.mp e))
    · omega
  have hq : q.toNat = x.toNat/y.toNat := UInt64.toNat_div _ _
  have hqb : q.toNat < W bits := by
    rw [hq]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  refine ⟨restore bits (quotientNeg bits sign a b) q,?_,?_,?_⟩
  · rw [quotient_route mode bits sign lhs rhs fault h]
    dsimp only
    have g : ¬ (sign=true ∧ narrowed bits lhs=topFor bits ∧ narrowed bits rhs=mask_for bits) :=
      fun e => ho ((guard_math bits sign _ _ h ha hb).mp e)
    rw [if_neg hzero,if_neg g]
  · unfold restore
    split
    · exact neg_bound bits q h hqb
    · exact hqb
  · cases sign
    · change q.toNat = _
      rw [hq]
      simp [x,y,a,b,magnitude,hasSign,narrow_rank bits lhs h,narrow_rank bits rhs h]
    · exact restored_quotient_math bits a b q h ha hb hpos ho hq

theorem remainder_arithmetic (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits)
    (hy : (narrowed bits rhs).toNat≠0) :
    ∃ result : UInt64,
      word remOp mode bits sign lhs rhs fault=(result,fault) ∧ result.toNat < W bits ∧
      (if sign then signedRank bits result =
        truncRem (signedRank bits (narrowed bits lhs)) (signedRank bits (narrowed bits rhs))
       else result.toNat = (lhs.toNat%W bits)%(rhs.toNat%W bits)) := by
  let a := narrowed bits lhs
  let b := narrowed bits rhs
  let x := magnitude bits sign a
  let y := magnitude bits sign b
  let r := x%y
  have ha := narrow_bound bits lhs h
  have hb := narrow_bound bits rhs h
  have hx := magnitude_bound bits sign a h ha
  have hyb := magnitude_bound bits sign b h hb
  have hzero : y ≠ 0 := fun e => hy ((magnitude_zero bits sign b h hb).mp e)
  have hpos : 0 < y.toNat := by
    by_cases e : y.toNat = 0
    · exact False.elim (hzero (UInt64.toNat_inj.mp e))
    · omega
  have hr : r.toNat = x.toNat%y.toNat := UInt64.toNat_mod _ _
  have hrb : r.toNat < W bits := by
    rw [hr]
    exact Nat.lt_trans (Nat.mod_lt _ hpos) hyb
  refine ⟨restore bits (hasSign bits sign a) r,?_,?_,?_⟩
  · rw [remainder_route mode bits sign lhs rhs fault h]
    dsimp only
    rw [if_neg hzero]
  · unfold restore
    split
    · exact neg_bound bits r h hrb
    · exact hrb
  · cases sign
    · change r.toNat = _
      rw [hr]
      simp [x,y,a,b,magnitude,hasSign,narrow_rank bits lhs h,narrow_rank bits rhs h]
    · exact restored_remainder_math bits a b r h ha hb hpos hr

theorem quotient_mode_independent (mode1 mode2 : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word divOp mode1 bits sign lhs rhs fault = word divOp mode2 bits sign lhs rhs fault := by
  rw [quotient_route mode1 bits sign lhs rhs fault h,quotient_route mode2 bits sign lhs rhs fault h]

theorem remainder_mode_independent (mode1 mode2 : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word remOp mode1 bits sign lhs rhs fault = word remOp mode2 bits sign lhs rhs fault := by
  rw [remainder_route mode1 bits sign lhs rhs fault h,remainder_route mode2 bits sign lhs rhs fault h]

-- Actual scalar reference guest controls.
example : word 3 0 1 false 1 1 7 = (1,7) := by decide
example : word 4 1 1 false 1 1 7 = (0,7) := by decide
example : word 3 2 1 true 1 1 7 = (0,2) := by decide
example : word 4 2 1 true 1 1 7 = (0,7) := by decide
example : word 3 2 1 false 1 0 7 = (0,3) := by decide
example : word 4 2 1 true 1 0 7 = (0,3) := by decide
example : word 3 0 2 false 3 1 7 = (3,7) := by decide
example : word 4 1 2 false 3 1 7 = (0,7) := by decide
example : word 3 2 2 true 2 3 7 = (0,2) := by decide
example : word 4 2 2 true 2 3 7 = (0,7) := by decide
example : word 3 2 2 false 3 0 7 = (0,3) := by decide
example : word 4 2 2 true 2 0 7 = (0,3) := by decide
example : word 3 0 4 false 15 1 7 = (15,7) := by decide
example : word 4 1 4 false 15 1 7 = (0,7) := by decide
example : word 3 2 4 true 8 15 7 = (0,2) := by decide
example : word 4 2 4 true 8 15 7 = (0,7) := by decide
example : word 3 2 4 false 15 0 7 = (0,3) := by decide
example : word 4 2 4 true 8 0 7 = (0,3) := by decide
example : word 3 0 8 false 255 1 7 = (255,7) := by decide
example : word 4 1 8 false 255 1 7 = (0,7) := by decide
example : word 3 2 8 true 128 255 7 = (0,2) := by decide
example : word 4 2 8 true 128 255 7 = (0,7) := by decide
example : word 3 2 8 false 255 0 7 = (0,3) := by decide
example : word 4 2 8 true 128 0 7 = (0,3) := by decide
example : word 3 0 16 false 65535 1 7 = (65535,7) := by decide
example : word 4 1 16 false 65535 1 7 = (0,7) := by decide
example : word 3 2 16 true 32768 65535 7 = (0,2) := by decide
example : word 4 2 16 true 32768 65535 7 = (0,7) := by decide
example : word 3 2 16 false 65535 0 7 = (0,3) := by decide
example : word 4 2 16 true 32768 0 7 = (0,3) := by decide
example : word 3 0 32 false 4294967295 1 7 = (4294967295,7) := by decide
example : word 4 1 32 false 4294967295 1 7 = (0,7) := by decide
example : word 3 2 32 true 2147483648 4294967295 7 = (0,2) := by decide
example : word 4 2 32 true 2147483648 4294967295 7 = (0,7) := by decide
example : word 3 2 32 false 4294967295 0 7 = (0,3) := by decide
example : word 4 2 32 true 2147483648 0 7 = (0,3) := by decide
example : word 3 0 64 false 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 4 1 64 false 18446744073709551615 1 7 = (0,7) := by decide
example : word 3 2 64 true 9223372036854775808 18446744073709551615 7 = (0,2) := by decide
example : word 4 2 64 true 9223372036854775808 18446744073709551615 7 = (0,7) := by decide
example : word 3 2 64 false 18446744073709551615 0 7 = (0,3) := by decide
example : word 4 2 64 true 9223372036854775808 0 7 = (0,3) := by decide
example : word 3 2 8 false 263 259 7 = (2,7) := by decide
example : word 4 0 8 false 263 259 7 = (1,7) := by decide
example : word 3 2 8 true 249 3 7 = (254,7) := by decide
example : word 4 2 8 true 249 3 7 = (255,7) := by decide
example : word 3 1 8 true 7 253 7 = (254,7) := by decide
example : word 4 0 8 true 7 253 7 = (1,7) := by decide
example : word 3 2 8 true 249 253 7 = (2,7) := by decide
example : word 4 2 8 true 249 253 7 = (255,7) := by decide
example : word 3 2 8 false 7 256 7 = (0,3) := by decide
example : word 4 0 8 true 249 256 7 = (0,3) := by decide
example : word 3 2 8 true 128 1 7 = (128,7) := by decide
example : word 3 2 8 true 127 255 7 = (129,7) := by decide
example : word 3 2 8 true 7 128 7 = (0,7) := by decide
example : word 4 2 8 true 7 128 7 = (7,7) := by decide
example : word 3 2 0 false 7 1 7 = (0,3) := by decide
example : word 3 2 3 false 7 1 7 = (0,3) := by decide
example : word 4 0 63 true 7 1 7 = (0,3) := by decide
example : word 3 2 65 false 7 1 7 = (0,3) := by decide
example : word 4 2 18446744073709551615 true 7 1 7 = (0,3) := by decide
example : word 3 4294967295 8 false 7 3 4294967295 = (2,4294967295) := by decide

#print axioms shift_nat
#print axioms cast32_nat
#print axioms mask_nat
#print axioms shl_nat
#print axioms admitted_guard
#print axioms finite_width_guard
#print axioms guard_complete
#print axioms width_bounds
#print axioms width_powers
#print axioms top_nat
#print axioms narrow_rank
#print axioms narrow_bound
#print axioms neg_rank
#print axioms neg_bound
#print axioms negative_rank
#print axioms signed_bounds
#print axioms signed_negative
#print axioms magnitude_rank
#print axioms magnitude_bound
#print axioms magnitude_zero
#print axioms minimum_guard
#print axioms minus_one_guard
#print axioms guard_math
#print axioms invalid_word
#print axioms quotient_route
#print axioms remainder_route
#print axioms signed_magnitude_cast
#print axioms signed_magnitude_bound
#print axioms restored_signed
#print axioms signed_quotient_fit
#print axioms quotient_sign_math
#print axioms restored_quotient_math
#print axioms restored_remainder_math
#print axioms quotient_fault_policy
#print axioms remainder_fault_policy
#print axioms quotient_arithmetic
#print axioms remainder_arithmetic
#print axioms quotient_mode_independent
#print axioms remainder_mode_independent
end Vesper.DdcScalarWordDivisionProof
