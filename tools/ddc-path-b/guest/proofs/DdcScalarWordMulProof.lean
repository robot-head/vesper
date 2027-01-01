import ScalarWordMulExtract

namespace Vesper.DdcScalarWordMulProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev mulOp : UInt32 := 2
abbrev wrapMode : UInt32 := 0
abbrev saturateMode : UInt32 := 1
abbrev checkMode : UInt32 := 2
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

abbrev topFor (bits : UInt64) : UInt64 :=
  wrapping_shl_u64 1 (UInt32.ofInt (Int.ofNat (bits-1).toNat))

abbrev narrowed (bits raw : UInt64) : UInt64 := raw &&& mask_for bits

abbrev negNarrow (bits a : UInt64) : UInt64 := (0-a) &&& mask_for bits

abbrev negative (bits a : UInt64) : Bool := (a &&& topFor bits) != 0

abbrev hasSign (bits : UInt64) (sign : Bool) (a : UInt64) : Bool := sign && negative bits a

abbrev magnitude (bits : UInt64) (sign : Bool) (a : UInt64) : UInt64 :=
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

theorem invalid_word (op mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : badWidth bits) :
    word op mode bits sign lhs rhs fault = (0,runtimeFault) := by
  unfold badWidth at h
  rcases h with h|h|h <;> simp [word,runtimeFault,h,Id.run,pure] <;>
    (repeat' split) <;> simp_all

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

def numberValue (s : Bool) (h w a : Nat) : Int :=
  if s then if h≤a then (a:Int)-w else a else a

def minValue (s : Bool) (h : Nat) : Int := if s then -(h:Int) else 0
def maxValue (s : Bool) (h w : Nat) : Int := if s then (h:Int)-1 else (w:Int)-1

def outside (s : Bool) (h w : Nat) (z : Int) : Prop :=
  z < minValue s h ∨ maxValue s h w < z

def clampValue (s : Bool) (h w : Nat) (z : Int) : Int :=
  if z < minValue s h then minValue s h else if maxValue s h w < z then maxValue s h w else z

def decode (bits : UInt64) (s : Bool) (a : UInt64) : Int :=
  if s then signedRank bits a else a.toNat

theorem decode_exact (bits : UInt64) (s : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) :
    decode bits s a = numberValue s (H bits) (W bits) a.toNat := by
  cases s <;> simp [decode,numberValue,signedRank,negative_rank bits a h ha]

def saturated (bits : UInt64) (s negative : Bool) : UInt64 :=
  if negative then if s then topFor bits else 0
  else if s then topFor bits-1 else mask_for bits

def policy (bits : UInt64) (mode : UInt32) (s overflow negative : Bool)
    (r : UInt64) (fault : UInt32) : UInt64 × UInt32 :=
  (if overflow && (mode == saturateMode) then saturated bits s negative else r,
    if overflow && (mode == checkMode) then overflowFault else fault)

theorem top_minus_one (bits : UInt64) (h : admitted bits) :
    (topFor bits-1).toNat=H bits-1 := by
  have hp := (width_powers bits h).1
  have hh := top_nat bits h
  have hle : (1 : UInt64) ≤ topFor bits := by
    rw [UInt64.le_iff_toNat_le]
    change 1 ≤ (topFor bits).toNat
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle,hh] <;> rfl

theorem saturated_rank (bits : UInt64) (s n : Bool) (h : admitted bits) :
    (saturated bits s n).toNat =
      if n then if s then H bits else 0 else if s then H bits-1 else W bits-1 := by
  cases s <;> cases n <;> simp [saturated,top_nat bits h,top_minus_one bits h,
    mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2,W]

theorem saturated_bound (bits : UInt64) (s n : Bool) (h : admitted bits) :
    (saturated bits s n).toNat < W bits := by
  rw [saturated_rank bits s n h]
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  cases s <;> cases n <;> simp <;> omega

theorem saturated_math (bits : UInt64) (s n : Bool) (h : admitted bits) :
    decode bits s (saturated bits s n) =
      if n then minValue s (H bits) else maxValue s (H bits) (W bits) := by
  rw [decode_exact bits s _ h (saturated_bound bits s n h),saturated_rank bits s n h]
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  cases s <;> cases n <;>
    simp [numberValue,minValue,maxValue] <;> (repeat' split) <;> omega


abbrev mulWrap (bits a b : UInt64) : UInt64 := (a*b) &&& mask_for bits
abbrev mulNegative (bits : UInt64) (s : Bool) (a b : UInt64) : Bool :=
  hasSign bits s a != hasSign bits s b
abbrev mulBound (bits : UInt64) (s n : Bool) : UInt64 :=
  if !s then mask_for bits else if n then topFor bits else topFor bits-1

def mulOverflow (bits : UInt64) (mode : UInt32) (s : Bool) (a b : UInt64) : Bool :=
  let x := magnitude bits s a
  let y := magnitude bits s b
  let bound := mulBound bits s (mulNegative bits s a b)
  if mode != wrapMode && y != 0 then decide (bound/y<x) else false

def productMagnitude (bits : UInt64) (s : Bool) (a b : UInt64) : Nat :=
  (magnitude bits s a).toNat*(magnitude bits s b).toNat

theorem mul_wrap_rank (bits a b : UInt64) (h : admitted bits) :
    (mulWrap bits a b).toNat=(a.toNat*b.toNat)%W bits := by
  unfold mulWrap
  rw [UInt64.toNat_and,mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2,
    Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_mul]
  change ((a.toNat*b.toNat)%M)%W bits = _
  rw [Nat.mod_mod_of_dvd _ (width_powers bits h).2.2.2]

theorem mul_wrap_bound (bits a b : UInt64) (h : admitted bits) :
    (mulWrap bits a b).toNat<W bits := by
  rw [mul_wrap_rank bits a b h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem decode_mod (bits : UInt64) (s : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) :
    decode bits s a%(W bits : Int)=a.toNat := by
  have hm : (a.toNat : Int)%(W bits : Int)=a.toNat :=
    Int.emod_eq_of_lt (by omega) (by omega)
  cases s
  · exact hm
  · cases hn : negative bits a <;>
      simp [decode,signedRank,hn,Int.sub_emod_right,hm]

def wrapProduct (bits : UInt64) (s : Bool) (z : Int) : Int :=
  let u := z%(W bits : Int)
  if s then if H bits≤u then u-W bits else u else u

theorem wrapped_product (bits : UInt64) (s : Bool) (a b : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) (hb : b.toNat<W bits) :
    decode bits s (mulWrap bits a b)=
      wrapProduct bits s (decode bits s a*decode bits s b) := by
  let r := mulWrap bits a b
  have hr := mul_wrap_bound bits a b h
  have hm : (decode bits s a*decode bits s b)%(W bits : Int)=r.toNat := by
    calc
      (decode bits s a*decode bits s b)%(W bits : Int) =
        (decode bits s a%(W bits : Int))*(decode bits s b%(W bits : Int))%(W bits : Int) :=
          Int.mul_emod _ _ _
      _ = ((a.toNat : Int)*(b.toNat : Int))%(W bits : Int) := by
        rw [decode_mod bits s a h ha,decode_mod bits s b h hb]
      _ = r.toNat := by
        rw [← Int.natCast_mul,Int.ofNat_mod_ofNat,mul_wrap_rank bits a b h]
  change decode bits s r=_
  unfold wrapProduct
  rw [hm,decode_exact bits s r h hr]
  cases s <;> simp [numberValue]

theorem decoded_product_sign (bits : UInt64) (s : Bool) (a b : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) (hb : b.toNat<W bits) :
    decode bits s a*decode bits s b =
      if mulNegative bits s a b then -(productMagnitude bits s a b : Int)
      else productMagnitude bits s a b := by
  cases s
  · simp [decode,mulNegative,hasSign,productMagnitude,magnitude]
  · have ca := signed_magnitude_cast bits a h ha
    have cb := signed_magnitude_cast bits b h hb
    cases hna : negative bits a <;> cases hnb : negative bits b <;>
      simp [hna,hnb] at ca cb <;>
      simp [decode,mulNegative,hasSign,hna,hnb,productMagnitude,Int.natCast_mul,ca,cb,
        Int.neg_mul,Int.mul_neg]

theorem mul_bound_rank (bits : UInt64) (s n : Bool) (h : admitted bits) :
    (mulBound bits s n).toNat =
      if !s then W bits-1 else if n then H bits else H bits-1 := by
  cases s <;> cases n <;>
    simp [mulBound,top_nat bits h,top_minus_one bits h,
      mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2,W]

-- The guest tests bound/y < x only for nonzero y and nonwrapping mode.
-- This equivalence is over the exact mathematical magnitude product.
theorem mul_flag_magnitude (bits : UInt64) (mode : UInt32) (s : Bool) (a b : UInt64) :
    mulOverflow bits mode s a b = true ↔
      mode≠wrapMode ∧ (mulBound bits s (mulNegative bits s a b)).toNat < productMagnitude bits s a b := by
  let x := magnitude bits s a
  let y := magnitude bits s b
  let bound := mulBound bits s (mulNegative bits s a b)
  by_cases hm : mode=wrapMode
  · simp [mulOverflow,hm]
  · by_cases hy : y=0
    · have hy' : magnitude bits s b=0 := hy
      simp [mulOverflow,hm,hy',productMagnitude]
    · have hy' : magnitude bits s b≠0 := hy
      have hpos : 0<y.toNat := by
        by_cases hz : y.toNat=0
        · exact False.elim (hy (UInt64.toNat_inj.mp hz))
        · omega
      simp [mulOverflow,hm,hy',UInt64.lt_iff_toNat_lt,UInt64.toNat_div,productMagnitude]
      change bound.toNat/y.toNat<x.toNat ↔ bound.toNat<x.toNat*y.toNat
      exact Nat.div_lt_iff_lt_mul hpos

theorem mul_flag_math (bits : UInt64) (mode : UInt32) (s : Bool) (a b : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) (hb : b.toNat<W bits) :
    mulOverflow bits mode s a b=true ↔
      mode≠wrapMode ∧ outside s (H bits) (W bits) (decode bits s a*decode bits s b) := by
  rw [mul_flag_magnitude,mul_bound_rank bits s _ h,decoded_product_sign bits s a b h ha hb]
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  cases s
  · simp [mulNegative,hasSign,outside,minValue,maxValue]
    omega
  · cases hn : mulNegative bits true a b <;>
      simp [hn,outside,minValue,maxValue] <;> omega

theorem mul_direction_math (bits : UInt64) (s : Bool) (a b : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) (hb : b.toNat<W bits)
    (ho : outside s (H bits) (W bits) (decode bits s a*decode bits s b)) :
    mulNegative bits s a b=true ↔ decode bits s a*decode bits s b<minValue s (H bits) := by
  rw [decoded_product_sign bits s a b h ha hb] at ho ⊢
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  cases s
  · simp [mulNegative,hasSign,minValue]
  · cases hn : mulNegative bits true a b <;>
      simp [hn,outside,minValue,maxValue] at ho ⊢ <;> omega

theorem wrap_product_fit (bits : UInt64) (s : Bool) (z : Int)
    (h : admitted bits) (hl : minValue s (H bits)≤z) (hu : z≤maxValue s (H bits) (W bits)) :
    wrapProduct bits s z=z := by
  have hp := (width_powers bits h).1
  have hw := (width_powers bits h).2.1
  cases s
  · simp [minValue,maxValue] at hl hu
    have hm : z%(W bits : Int)=z := Int.emod_eq_of_lt hl (by omega)
    simp [wrapProduct,hm]
  · simp [minValue,maxValue] at hl hu
    by_cases hz : 0≤z
    · have hm : z%(W bits : Int)=z := Int.emod_eq_of_lt hz (by omega)
      simp [wrapProduct,hm,show ¬ (H bits:Int)≤z by omega]
    · have hm : z%(W bits : Int)=z+W bits := by
        calc z%(W bits : Int)=(z+W bits)%(W bits : Int) := (Int.add_emod_right _ _).symm
          _=z+W bits := Int.emod_eq_of_lt (by omega) (by omega)
      simp [wrapProduct,hm,show (H bits:Int)≤z+W bits by omega]

theorem mul_route (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word mulOp mode bits s lhs rhs fault =
      let a := narrowed bits lhs
      let b := narrowed bits rhs
      let r := mulWrap bits a b
      policy bits mode s (mulOverflow bits mode s a b) (mulNegative bits s a b) r fault := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits≠0 := fun e => hg (Or.inl e)
  have h64 : ¬(64 : UInt64)<bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : s <;>
    by_cases ha : (lhs &&& mask_for bits) &&& topFor bits=0 <;>
    by_cases hb : (rhs &&& mask_for bits) &&& topFor bits=0 <;>
    by_cases hwm : mode=0 <;> by_cases hcm : mode=2 <;> by_cases hsm : mode=1 <;>
    simp [topFor] at ha hb <;>
    simp [word,mulOp,wrapMode,checkMode,saturateMode,overflowFault,narrowed,mulWrap,
      mulOverflow,mulNegative,mulBound,magnitude,negNarrow,hasSign,negative,topFor,policy,saturated,
      Id.run,pure,h0,h64,hm,sg,ha,hb,hwm,hcm,hsm] <;>
    (try simp only [decide_eq_true_eq]) <;> (repeat' split) <;> simp_all

def desiredValue (bits : UInt64) (mode : UInt32) (s : Bool) (z : Int) : Int :=
  if mode=saturateMode then clampValue s (H bits) (W bits) z
  else wrapProduct bits s z

def desiredFault (bits : UInt64) (mode : UInt32) (s : Bool) (z : Int) (fault : UInt32) : UInt32 :=
  if mode=checkMode ∧ (z<minValue s (H bits) ∨ maxValue s (H bits) (W bits)<z)
  then overflowFault else fault

theorem policy_math (bits : UInt64) (mode : UInt32) (s overflow n : Bool) (r : UInt64)
    (fault : UInt32) (z : Int) (h : admitted bits) (hr : r.toNat<W bits)
    (hv : decode bits s r=wrapProduct bits s z)
    (hf : overflow=true ↔ mode≠wrapMode ∧ outside s (H bits) (W bits) z)
    (hd : overflow=true → (n=true ↔ z<minValue s (H bits))) :
    let out := policy bits mode s overflow n r fault
    out.1.toNat<W bits ∧ decode bits s out.1=desiredValue bits mode s z ∧
      out.2=desiredFault bits mode s z fault := by
  cases overflow
  · by_cases hm : mode=wrapMode
    · simp [policy,desiredValue,desiredFault,wrapMode,saturateMode,checkMode,hm,hr,hv]
    · have hn : ¬outside s (H bits) (W bits) z := by
        intro e
        have e' := hf.mpr ⟨hm,e⟩
        cases e'
      have hlo : ¬z<minValue s (H bits) := fun e => hn (Or.inl e)
      have hhi : ¬maxValue s (H bits) (W bits)<z := fun e => hn (Or.inr e)
      have hvr : decode bits s r=z := hv.trans
        (wrap_product_fit bits s z h (by omega) (by omega))
      simp [policy,desiredValue,desiredFault,clampValue,hlo,hhi,hr,hvr,
        wrap_product_fit bits s z h (by omega) (by omega)]
  · have ho := (hf.mp rfl).2
    have hdir := hd rfl
    by_cases hm : mode=saturateMode
    · have hmc : mode≠checkMode := by
        intro e
        rw [hm] at e
        exact (by decide : saturateMode≠checkMode) e
      by_cases hu : z<minValue s (H bits)
      · have hn := hdir.mpr hu
        simp [policy,desiredValue,desiredFault,clampValue,checkMode,saturateMode,hm,hmc,hu,hn,
          saturated_bound bits s true h,saturated_math bits s true h]
      · have hhi : maxValue s (H bits) (W bits)<z := ho.resolve_left hu
        have hn : n≠true := fun e => hu (hdir.mp e)
        simp [policy,desiredValue,desiredFault,clampValue,checkMode,saturateMode,hm,hmc,hu,hhi,hn,
          saturated_bound bits s false h,saturated_math bits s false h]
    · by_cases hc : mode=checkMode
      · have he : z<minValue s (H bits) ∨ maxValue s (H bits) (W bits)<z := ho
        simp [policy,desiredValue,desiredFault,checkMode,saturateMode,hm,hc,hr,hv,he]
      · simp [policy,desiredValue,desiredFault,checkMode,saturateMode,hm,hc,hr,hv]

theorem mul_arithmetic (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    let a := narrowed bits lhs
    let b := narrowed bits rhs
    let z := decode bits s a*decode bits s b
    let out := word mulOp mode bits s lhs rhs fault
    out.1.toNat<W bits ∧ decode bits s out.1=desiredValue bits mode s z ∧
      out.2=desiredFault bits mode s z fault := by
  let a := narrowed bits lhs
  let b := narrowed bits rhs
  let r := mulWrap bits a b
  let z := decode bits s a*decode bits s b
  have ha := narrow_bound bits lhs h
  have hb := narrow_bound bits rhs h
  have hr := mul_wrap_bound bits a b h
  have hv : decode bits s r=wrapProduct bits s z := wrapped_product bits s a b h ha hb
  have hf : mulOverflow bits mode s a b=true ↔ mode≠wrapMode ∧ outside s (H bits) (W bits) z :=
    mul_flag_math bits mode s a b h ha hb
  have hd : mulOverflow bits mode s a b=true →
      (mulNegative bits s a b=true ↔ z<minValue s (H bits)) := by
    intro e
    exact mul_direction_math bits s a b h ha hb (hf.mp e).2
  rw [mul_route mode bits s lhs rhs fault h]
  exact policy_math bits mode s _ _ r fault z h hr hv hf hd

-- Actual emitted scalar multiplication controls.
example : word 2 0 1 false 1 2 7 = (0,7) := by decide
example : word 2 1 1 false 1 2 7 = (0,7) := by decide
example : word 2 2 1 false 1 2 7 = (0,7) := by decide
example : word 2 0 1 true 1 2 7 = (0,7) := by decide
example : word 2 1 1 true 1 2 7 = (0,7) := by decide
example : word 2 2 1 true 1 2 7 = (0,7) := by decide
example : word 2 0 1 false 1 1 7 = (1,7) := by decide
example : word 2 1 1 false 1 1 7 = (1,7) := by decide
example : word 2 2 1 false 1 1 7 = (1,7) := by decide
example : word 2 0 1 true 1 1 7 = (1,7) := by decide
example : word 2 1 1 true 1 1 7 = (0,7) := by decide
example : word 2 2 1 true 1 1 7 = (1,2) := by decide
example : word 2 0 1 false 0 2 7 = (0,7) := by decide
example : word 2 1 1 false 0 2 7 = (0,7) := by decide
example : word 2 2 1 false 0 2 7 = (0,7) := by decide
example : word 2 0 1 true 0 2 7 = (0,7) := by decide
example : word 2 1 1 true 0 2 7 = (0,7) := by decide
example : word 2 2 1 true 0 2 7 = (0,7) := by decide
example : word 2 0 1 false 0 1 7 = (0,7) := by decide
example : word 2 1 1 false 0 1 7 = (0,7) := by decide
example : word 2 2 1 false 0 1 7 = (0,7) := by decide
example : word 2 0 1 true 0 1 7 = (0,7) := by decide
example : word 2 1 1 true 0 1 7 = (0,7) := by decide
example : word 2 2 1 true 0 1 7 = (0,7) := by decide
example : word 2 0 1 false 1 0 7 = (0,7) := by decide
example : word 2 1 1 false 1 0 7 = (0,7) := by decide
example : word 2 2 1 false 1 0 7 = (0,7) := by decide
example : word 2 0 1 true 1 0 7 = (0,7) := by decide
example : word 2 1 1 true 1 0 7 = (0,7) := by decide
example : word 2 2 1 true 1 0 7 = (0,7) := by decide
example : word 2 0 1 false 3 7 7 = (1,7) := by decide
example : word 2 1 1 false 3 7 7 = (1,7) := by decide
example : word 2 2 1 false 3 7 7 = (1,7) := by decide
example : word 2 0 1 true 3 7 7 = (1,7) := by decide
example : word 2 1 1 true 3 7 7 = (0,7) := by decide
example : word 2 2 1 true 3 7 7 = (1,2) := by decide
example : word 2 0 2 false 3 2 7 = (2,7) := by decide
example : word 2 1 2 false 3 2 7 = (3,7) := by decide
example : word 2 2 2 false 3 2 7 = (2,2) := by decide
example : word 2 0 2 true 3 2 7 = (2,7) := by decide
example : word 2 1 2 true 3 2 7 = (1,7) := by decide
example : word 2 2 2 true 3 2 7 = (2,2) := by decide
example : word 2 0 2 false 3 3 7 = (1,7) := by decide
example : word 2 1 2 false 3 3 7 = (3,7) := by decide
example : word 2 2 2 false 3 3 7 = (1,2) := by decide
example : word 2 0 2 true 3 3 7 = (1,7) := by decide
example : word 2 1 2 true 3 3 7 = (1,7) := by decide
example : word 2 2 2 true 3 3 7 = (1,7) := by decide
example : word 2 0 2 false 2 3 7 = (2,7) := by decide
example : word 2 1 2 false 2 3 7 = (3,7) := by decide
example : word 2 2 2 false 2 3 7 = (2,2) := by decide
example : word 2 0 2 true 2 3 7 = (2,7) := by decide
example : word 2 1 2 true 2 3 7 = (1,7) := by decide
example : word 2 2 2 true 2 3 7 = (2,2) := by decide
example : word 2 0 2 false 2 1 7 = (2,7) := by decide
example : word 2 1 2 false 2 1 7 = (2,7) := by decide
example : word 2 2 2 false 2 1 7 = (2,7) := by decide
example : word 2 0 2 true 2 1 7 = (2,7) := by decide
example : word 2 1 2 true 2 1 7 = (2,7) := by decide
example : word 2 2 2 true 2 1 7 = (2,7) := by decide
example : word 2 0 2 false 2 2 7 = (0,7) := by decide
example : word 2 1 2 false 2 2 7 = (3,7) := by decide
example : word 2 2 2 false 2 2 7 = (0,2) := by decide
example : word 2 0 2 true 2 2 7 = (0,7) := by decide
example : word 2 1 2 true 2 2 7 = (1,7) := by decide
example : word 2 2 2 true 2 2 7 = (0,2) := by decide
example : word 2 0 2 false 1 2 7 = (2,7) := by decide
example : word 2 1 2 false 1 2 7 = (2,7) := by decide
example : word 2 2 2 false 1 2 7 = (2,7) := by decide
example : word 2 0 2 true 1 2 7 = (2,7) := by decide
example : word 2 1 2 true 1 2 7 = (2,7) := by decide
example : word 2 2 2 true 1 2 7 = (2,7) := by decide
example : word 2 0 2 false 0 3 7 = (0,7) := by decide
example : word 2 1 2 false 0 3 7 = (0,7) := by decide
example : word 2 2 2 false 0 3 7 = (0,7) := by decide
example : word 2 0 2 true 0 3 7 = (0,7) := by decide
example : word 2 1 2 true 0 3 7 = (0,7) := by decide
example : word 2 2 2 true 0 3 7 = (0,7) := by decide
example : word 2 0 2 false 3 0 7 = (0,7) := by decide
example : word 2 1 2 false 3 0 7 = (0,7) := by decide
example : word 2 2 2 false 3 0 7 = (0,7) := by decide
example : word 2 0 2 true 3 0 7 = (0,7) := by decide
example : word 2 1 2 true 3 0 7 = (0,7) := by decide
example : word 2 2 2 true 3 0 7 = (0,7) := by decide
example : word 2 0 2 false 3 1 7 = (3,7) := by decide
example : word 2 1 2 false 3 1 7 = (3,7) := by decide
example : word 2 2 2 false 3 1 7 = (3,7) := by decide
example : word 2 0 2 true 3 1 7 = (3,7) := by decide
example : word 2 1 2 true 3 1 7 = (3,7) := by decide
example : word 2 2 2 true 3 1 7 = (3,7) := by decide
example : word 2 0 2 false 3 7 7 = (1,7) := by decide
example : word 2 1 2 false 3 7 7 = (3,7) := by decide
example : word 2 2 2 false 3 7 7 = (1,2) := by decide
example : word 2 0 2 true 3 7 7 = (1,7) := by decide
example : word 2 1 2 true 3 7 7 = (1,7) := by decide
example : word 2 2 2 true 3 7 7 = (1,7) := by decide
example : word 2 0 4 false 15 2 7 = (14,7) := by decide
example : word 2 1 4 false 15 2 7 = (15,7) := by decide
example : word 2 2 4 false 15 2 7 = (14,2) := by decide
example : word 2 0 4 true 15 2 7 = (14,7) := by decide
example : word 2 1 4 true 15 2 7 = (14,7) := by decide
example : word 2 2 4 true 15 2 7 = (14,7) := by decide
example : word 2 0 4 false 15 15 7 = (1,7) := by decide
example : word 2 1 4 false 15 15 7 = (15,7) := by decide
example : word 2 2 4 false 15 15 7 = (1,2) := by decide
example : word 2 0 4 true 15 15 7 = (1,7) := by decide
example : word 2 1 4 true 15 15 7 = (1,7) := by decide
example : word 2 2 4 true 15 15 7 = (1,7) := by decide
example : word 2 0 4 false 8 15 7 = (8,7) := by decide
example : word 2 1 4 false 8 15 7 = (15,7) := by decide
example : word 2 2 4 false 8 15 7 = (8,2) := by decide
example : word 2 0 4 true 8 15 7 = (8,7) := by decide
example : word 2 1 4 true 8 15 7 = (7,7) := by decide
example : word 2 2 4 true 8 15 7 = (8,2) := by decide
example : word 2 0 4 false 8 1 7 = (8,7) := by decide
example : word 2 1 4 false 8 1 7 = (8,7) := by decide
example : word 2 2 4 false 8 1 7 = (8,7) := by decide
example : word 2 0 4 true 8 1 7 = (8,7) := by decide
example : word 2 1 4 true 8 1 7 = (8,7) := by decide
example : word 2 2 4 true 8 1 7 = (8,7) := by decide
example : word 2 0 4 false 8 2 7 = (0,7) := by decide
example : word 2 1 4 false 8 2 7 = (15,7) := by decide
example : word 2 2 4 false 8 2 7 = (0,2) := by decide
example : word 2 0 4 true 8 2 7 = (0,7) := by decide
example : word 2 1 4 true 8 2 7 = (8,7) := by decide
example : word 2 2 4 true 8 2 7 = (0,2) := by decide
example : word 2 0 4 false 7 2 7 = (14,7) := by decide
example : word 2 1 4 false 7 2 7 = (14,7) := by decide
example : word 2 2 4 false 7 2 7 = (14,7) := by decide
example : word 2 0 4 true 7 2 7 = (14,7) := by decide
example : word 2 1 4 true 7 2 7 = (7,7) := by decide
example : word 2 2 4 true 7 2 7 = (14,2) := by decide
example : word 2 0 4 false 0 15 7 = (0,7) := by decide
example : word 2 1 4 false 0 15 7 = (0,7) := by decide
example : word 2 2 4 false 0 15 7 = (0,7) := by decide
example : word 2 0 4 true 0 15 7 = (0,7) := by decide
example : word 2 1 4 true 0 15 7 = (0,7) := by decide
example : word 2 2 4 true 0 15 7 = (0,7) := by decide
example : word 2 0 4 false 15 0 7 = (0,7) := by decide
example : word 2 1 4 false 15 0 7 = (0,7) := by decide
example : word 2 2 4 false 15 0 7 = (0,7) := by decide
example : word 2 0 4 true 15 0 7 = (0,7) := by decide
example : word 2 1 4 true 15 0 7 = (0,7) := by decide
example : word 2 2 4 true 15 0 7 = (0,7) := by decide
example : word 2 0 4 false 15 1 7 = (15,7) := by decide
example : word 2 1 4 false 15 1 7 = (15,7) := by decide
example : word 2 2 4 false 15 1 7 = (15,7) := by decide
example : word 2 0 4 true 15 1 7 = (15,7) := by decide
example : word 2 1 4 true 15 1 7 = (15,7) := by decide
example : word 2 2 4 true 15 1 7 = (15,7) := by decide
example : word 2 0 4 false 3 7 7 = (5,7) := by decide
example : word 2 1 4 false 3 7 7 = (15,7) := by decide
example : word 2 2 4 false 3 7 7 = (5,2) := by decide
example : word 2 0 4 true 3 7 7 = (5,7) := by decide
example : word 2 1 4 true 3 7 7 = (7,7) := by decide
example : word 2 2 4 true 3 7 7 = (5,2) := by decide
example : word 2 0 8 false 255 2 7 = (254,7) := by decide
example : word 2 1 8 false 255 2 7 = (255,7) := by decide
example : word 2 2 8 false 255 2 7 = (254,2) := by decide
example : word 2 0 8 true 255 2 7 = (254,7) := by decide
example : word 2 1 8 true 255 2 7 = (254,7) := by decide
example : word 2 2 8 true 255 2 7 = (254,7) := by decide
example : word 2 0 8 false 255 255 7 = (1,7) := by decide
example : word 2 1 8 false 255 255 7 = (255,7) := by decide
example : word 2 2 8 false 255 255 7 = (1,2) := by decide
example : word 2 0 8 true 255 255 7 = (1,7) := by decide
example : word 2 1 8 true 255 255 7 = (1,7) := by decide
example : word 2 2 8 true 255 255 7 = (1,7) := by decide
example : word 2 0 8 false 128 255 7 = (128,7) := by decide
example : word 2 1 8 false 128 255 7 = (255,7) := by decide
example : word 2 2 8 false 128 255 7 = (128,2) := by decide
example : word 2 0 8 true 128 255 7 = (128,7) := by decide
example : word 2 1 8 true 128 255 7 = (127,7) := by decide
example : word 2 2 8 true 128 255 7 = (128,2) := by decide
example : word 2 0 8 false 128 1 7 = (128,7) := by decide
example : word 2 1 8 false 128 1 7 = (128,7) := by decide
example : word 2 2 8 false 128 1 7 = (128,7) := by decide
example : word 2 0 8 true 128 1 7 = (128,7) := by decide
example : word 2 1 8 true 128 1 7 = (128,7) := by decide
example : word 2 2 8 true 128 1 7 = (128,7) := by decide
example : word 2 0 8 false 128 2 7 = (0,7) := by decide
example : word 2 1 8 false 128 2 7 = (255,7) := by decide
example : word 2 2 8 false 128 2 7 = (0,2) := by decide
example : word 2 0 8 true 128 2 7 = (0,7) := by decide
example : word 2 1 8 true 128 2 7 = (128,7) := by decide
example : word 2 2 8 true 128 2 7 = (0,2) := by decide
example : word 2 0 8 false 127 2 7 = (254,7) := by decide
example : word 2 1 8 false 127 2 7 = (254,7) := by decide
example : word 2 2 8 false 127 2 7 = (254,7) := by decide
example : word 2 0 8 true 127 2 7 = (254,7) := by decide
example : word 2 1 8 true 127 2 7 = (127,7) := by decide
example : word 2 2 8 true 127 2 7 = (254,2) := by decide
example : word 2 0 8 false 0 255 7 = (0,7) := by decide
example : word 2 1 8 false 0 255 7 = (0,7) := by decide
example : word 2 2 8 false 0 255 7 = (0,7) := by decide
example : word 2 0 8 true 0 255 7 = (0,7) := by decide
example : word 2 1 8 true 0 255 7 = (0,7) := by decide
example : word 2 2 8 true 0 255 7 = (0,7) := by decide
example : word 2 0 8 false 255 0 7 = (0,7) := by decide
example : word 2 1 8 false 255 0 7 = (0,7) := by decide
example : word 2 2 8 false 255 0 7 = (0,7) := by decide
example : word 2 0 8 true 255 0 7 = (0,7) := by decide
example : word 2 1 8 true 255 0 7 = (0,7) := by decide
example : word 2 2 8 true 255 0 7 = (0,7) := by decide
example : word 2 0 8 false 255 1 7 = (255,7) := by decide
example : word 2 1 8 false 255 1 7 = (255,7) := by decide
example : word 2 2 8 false 255 1 7 = (255,7) := by decide
example : word 2 0 8 true 255 1 7 = (255,7) := by decide
example : word 2 1 8 true 255 1 7 = (255,7) := by decide
example : word 2 2 8 true 255 1 7 = (255,7) := by decide
example : word 2 0 8 false 3 7 7 = (21,7) := by decide
example : word 2 1 8 false 3 7 7 = (21,7) := by decide
example : word 2 2 8 false 3 7 7 = (21,7) := by decide
example : word 2 0 8 true 3 7 7 = (21,7) := by decide
example : word 2 1 8 true 3 7 7 = (21,7) := by decide
example : word 2 2 8 true 3 7 7 = (21,7) := by decide
example : word 2 0 16 false 65535 2 7 = (65534,7) := by decide
example : word 2 1 16 false 65535 2 7 = (65535,7) := by decide
example : word 2 2 16 false 65535 2 7 = (65534,2) := by decide
example : word 2 0 16 true 65535 2 7 = (65534,7) := by decide
example : word 2 1 16 true 65535 2 7 = (65534,7) := by decide
example : word 2 2 16 true 65535 2 7 = (65534,7) := by decide
example : word 2 0 16 false 65535 65535 7 = (1,7) := by decide
example : word 2 1 16 false 65535 65535 7 = (65535,7) := by decide
example : word 2 2 16 false 65535 65535 7 = (1,2) := by decide
example : word 2 0 16 true 65535 65535 7 = (1,7) := by decide
example : word 2 1 16 true 65535 65535 7 = (1,7) := by decide
example : word 2 2 16 true 65535 65535 7 = (1,7) := by decide
example : word 2 0 16 false 32768 65535 7 = (32768,7) := by decide
example : word 2 1 16 false 32768 65535 7 = (65535,7) := by decide
example : word 2 2 16 false 32768 65535 7 = (32768,2) := by decide
example : word 2 0 16 true 32768 65535 7 = (32768,7) := by decide
example : word 2 1 16 true 32768 65535 7 = (32767,7) := by decide
example : word 2 2 16 true 32768 65535 7 = (32768,2) := by decide
example : word 2 0 16 false 32768 1 7 = (32768,7) := by decide
example : word 2 1 16 false 32768 1 7 = (32768,7) := by decide
example : word 2 2 16 false 32768 1 7 = (32768,7) := by decide
example : word 2 0 16 true 32768 1 7 = (32768,7) := by decide
example : word 2 1 16 true 32768 1 7 = (32768,7) := by decide
example : word 2 2 16 true 32768 1 7 = (32768,7) := by decide
example : word 2 0 16 false 32768 2 7 = (0,7) := by decide
example : word 2 1 16 false 32768 2 7 = (65535,7) := by decide
example : word 2 2 16 false 32768 2 7 = (0,2) := by decide
example : word 2 0 16 true 32768 2 7 = (0,7) := by decide
example : word 2 1 16 true 32768 2 7 = (32768,7) := by decide
example : word 2 2 16 true 32768 2 7 = (0,2) := by decide
example : word 2 0 16 false 32767 2 7 = (65534,7) := by decide
example : word 2 1 16 false 32767 2 7 = (65534,7) := by decide
example : word 2 2 16 false 32767 2 7 = (65534,7) := by decide
example : word 2 0 16 true 32767 2 7 = (65534,7) := by decide
example : word 2 1 16 true 32767 2 7 = (32767,7) := by decide
example : word 2 2 16 true 32767 2 7 = (65534,2) := by decide
example : word 2 0 16 false 0 65535 7 = (0,7) := by decide
example : word 2 1 16 false 0 65535 7 = (0,7) := by decide
example : word 2 2 16 false 0 65535 7 = (0,7) := by decide
example : word 2 0 16 true 0 65535 7 = (0,7) := by decide
example : word 2 1 16 true 0 65535 7 = (0,7) := by decide
example : word 2 2 16 true 0 65535 7 = (0,7) := by decide
example : word 2 0 16 false 65535 0 7 = (0,7) := by decide
example : word 2 1 16 false 65535 0 7 = (0,7) := by decide
example : word 2 2 16 false 65535 0 7 = (0,7) := by decide
example : word 2 0 16 true 65535 0 7 = (0,7) := by decide
example : word 2 1 16 true 65535 0 7 = (0,7) := by decide
example : word 2 2 16 true 65535 0 7 = (0,7) := by decide
example : word 2 0 16 false 65535 1 7 = (65535,7) := by decide
example : word 2 1 16 false 65535 1 7 = (65535,7) := by decide
example : word 2 2 16 false 65535 1 7 = (65535,7) := by decide
example : word 2 0 16 true 65535 1 7 = (65535,7) := by decide
example : word 2 1 16 true 65535 1 7 = (65535,7) := by decide
example : word 2 2 16 true 65535 1 7 = (65535,7) := by decide
example : word 2 0 16 false 3 7 7 = (21,7) := by decide
example : word 2 1 16 false 3 7 7 = (21,7) := by decide
example : word 2 2 16 false 3 7 7 = (21,7) := by decide
example : word 2 0 16 true 3 7 7 = (21,7) := by decide
example : word 2 1 16 true 3 7 7 = (21,7) := by decide
example : word 2 2 16 true 3 7 7 = (21,7) := by decide
example : word 2 0 32 false 4294967295 2 7 = (4294967294,7) := by decide
example : word 2 1 32 false 4294967295 2 7 = (4294967295,7) := by decide
example : word 2 2 32 false 4294967295 2 7 = (4294967294,2) := by decide
example : word 2 0 32 true 4294967295 2 7 = (4294967294,7) := by decide
example : word 2 1 32 true 4294967295 2 7 = (4294967294,7) := by decide
example : word 2 2 32 true 4294967295 2 7 = (4294967294,7) := by decide
example : word 2 0 32 false 4294967295 4294967295 7 = (1,7) := by decide
example : word 2 1 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 2 2 32 false 4294967295 4294967295 7 = (1,2) := by decide
example : word 2 0 32 true 4294967295 4294967295 7 = (1,7) := by decide
example : word 2 1 32 true 4294967295 4294967295 7 = (1,7) := by decide
example : word 2 2 32 true 4294967295 4294967295 7 = (1,7) := by decide
example : word 2 0 32 false 2147483648 4294967295 7 = (2147483648,7) := by decide
example : word 2 1 32 false 2147483648 4294967295 7 = (4294967295,7) := by decide
example : word 2 2 32 false 2147483648 4294967295 7 = (2147483648,2) := by decide
example : word 2 0 32 true 2147483648 4294967295 7 = (2147483648,7) := by decide
example : word 2 1 32 true 2147483648 4294967295 7 = (2147483647,7) := by decide
example : word 2 2 32 true 2147483648 4294967295 7 = (2147483648,2) := by decide
example : word 2 0 32 false 2147483648 1 7 = (2147483648,7) := by decide
example : word 2 1 32 false 2147483648 1 7 = (2147483648,7) := by decide
example : word 2 2 32 false 2147483648 1 7 = (2147483648,7) := by decide
example : word 2 0 32 true 2147483648 1 7 = (2147483648,7) := by decide
example : word 2 1 32 true 2147483648 1 7 = (2147483648,7) := by decide
example : word 2 2 32 true 2147483648 1 7 = (2147483648,7) := by decide
example : word 2 0 32 false 2147483648 2 7 = (0,7) := by decide
example : word 2 1 32 false 2147483648 2 7 = (4294967295,7) := by decide
example : word 2 2 32 false 2147483648 2 7 = (0,2) := by decide
example : word 2 0 32 true 2147483648 2 7 = (0,7) := by decide
example : word 2 1 32 true 2147483648 2 7 = (2147483648,7) := by decide
example : word 2 2 32 true 2147483648 2 7 = (0,2) := by decide
example : word 2 0 32 false 2147483647 2 7 = (4294967294,7) := by decide
example : word 2 1 32 false 2147483647 2 7 = (4294967294,7) := by decide
example : word 2 2 32 false 2147483647 2 7 = (4294967294,7) := by decide
example : word 2 0 32 true 2147483647 2 7 = (4294967294,7) := by decide
example : word 2 1 32 true 2147483647 2 7 = (2147483647,7) := by decide
example : word 2 2 32 true 2147483647 2 7 = (4294967294,2) := by decide
example : word 2 0 32 false 0 4294967295 7 = (0,7) := by decide
example : word 2 1 32 false 0 4294967295 7 = (0,7) := by decide
example : word 2 2 32 false 0 4294967295 7 = (0,7) := by decide
example : word 2 0 32 true 0 4294967295 7 = (0,7) := by decide
example : word 2 1 32 true 0 4294967295 7 = (0,7) := by decide
example : word 2 2 32 true 0 4294967295 7 = (0,7) := by decide
example : word 2 0 32 false 4294967295 0 7 = (0,7) := by decide
example : word 2 1 32 false 4294967295 0 7 = (0,7) := by decide
example : word 2 2 32 false 4294967295 0 7 = (0,7) := by decide
example : word 2 0 32 true 4294967295 0 7 = (0,7) := by decide
example : word 2 1 32 true 4294967295 0 7 = (0,7) := by decide
example : word 2 2 32 true 4294967295 0 7 = (0,7) := by decide
example : word 2 0 32 false 4294967295 1 7 = (4294967295,7) := by decide
example : word 2 1 32 false 4294967295 1 7 = (4294967295,7) := by decide
example : word 2 2 32 false 4294967295 1 7 = (4294967295,7) := by decide
example : word 2 0 32 true 4294967295 1 7 = (4294967295,7) := by decide
example : word 2 1 32 true 4294967295 1 7 = (4294967295,7) := by decide
example : word 2 2 32 true 4294967295 1 7 = (4294967295,7) := by decide
example : word 2 0 32 false 3 7 7 = (21,7) := by decide
example : word 2 1 32 false 3 7 7 = (21,7) := by decide
example : word 2 2 32 false 3 7 7 = (21,7) := by decide
example : word 2 0 32 true 3 7 7 = (21,7) := by decide
example : word 2 1 32 true 3 7 7 = (21,7) := by decide
example : word 2 2 32 true 3 7 7 = (21,7) := by decide
example : word 2 0 64 false 18446744073709551615 2 7 = (18446744073709551614,7) := by decide
example : word 2 1 64 false 18446744073709551615 2 7 = (18446744073709551615,7) := by decide
example : word 2 2 64 false 18446744073709551615 2 7 = (18446744073709551614,2) := by decide
example : word 2 0 64 true 18446744073709551615 2 7 = (18446744073709551614,7) := by decide
example : word 2 1 64 true 18446744073709551615 2 7 = (18446744073709551614,7) := by decide
example : word 2 2 64 true 18446744073709551615 2 7 = (18446744073709551614,7) := by decide
example : word 2 0 64 false 18446744073709551615 18446744073709551615 7 = (1,7) := by decide
example : word 2 1 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 2 2 64 false 18446744073709551615 18446744073709551615 7 = (1,2) := by decide
example : word 2 0 64 true 18446744073709551615 18446744073709551615 7 = (1,7) := by decide
example : word 2 1 64 true 18446744073709551615 18446744073709551615 7 = (1,7) := by decide
example : word 2 2 64 true 18446744073709551615 18446744073709551615 7 = (1,7) := by decide
example : word 2 0 64 false 9223372036854775808 18446744073709551615 7 = (9223372036854775808,7) := by decide
example : word 2 1 64 false 9223372036854775808 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 2 2 64 false 9223372036854775808 18446744073709551615 7 = (9223372036854775808,2) := by decide
example : word 2 0 64 true 9223372036854775808 18446744073709551615 7 = (9223372036854775808,7) := by decide
example : word 2 1 64 true 9223372036854775808 18446744073709551615 7 = (9223372036854775807,7) := by decide
example : word 2 2 64 true 9223372036854775808 18446744073709551615 7 = (9223372036854775808,2) := by decide
example : word 2 0 64 false 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 2 1 64 false 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 2 2 64 false 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 2 0 64 true 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 2 1 64 true 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 2 2 64 true 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 2 0 64 false 9223372036854775808 2 7 = (0,7) := by decide
example : word 2 1 64 false 9223372036854775808 2 7 = (18446744073709551615,7) := by decide
example : word 2 2 64 false 9223372036854775808 2 7 = (0,2) := by decide
example : word 2 0 64 true 9223372036854775808 2 7 = (0,7) := by decide
example : word 2 1 64 true 9223372036854775808 2 7 = (9223372036854775808,7) := by decide
example : word 2 2 64 true 9223372036854775808 2 7 = (0,2) := by decide
example : word 2 0 64 false 9223372036854775807 2 7 = (18446744073709551614,7) := by decide
example : word 2 1 64 false 9223372036854775807 2 7 = (18446744073709551614,7) := by decide
example : word 2 2 64 false 9223372036854775807 2 7 = (18446744073709551614,7) := by decide
example : word 2 0 64 true 9223372036854775807 2 7 = (18446744073709551614,7) := by decide
example : word 2 1 64 true 9223372036854775807 2 7 = (9223372036854775807,7) := by decide
example : word 2 2 64 true 9223372036854775807 2 7 = (18446744073709551614,2) := by decide
example : word 2 0 64 false 0 18446744073709551615 7 = (0,7) := by decide
example : word 2 1 64 false 0 18446744073709551615 7 = (0,7) := by decide
example : word 2 2 64 false 0 18446744073709551615 7 = (0,7) := by decide
example : word 2 0 64 true 0 18446744073709551615 7 = (0,7) := by decide
example : word 2 1 64 true 0 18446744073709551615 7 = (0,7) := by decide
example : word 2 2 64 true 0 18446744073709551615 7 = (0,7) := by decide
example : word 2 0 64 false 18446744073709551615 0 7 = (0,7) := by decide
example : word 2 1 64 false 18446744073709551615 0 7 = (0,7) := by decide
example : word 2 2 64 false 18446744073709551615 0 7 = (0,7) := by decide
example : word 2 0 64 true 18446744073709551615 0 7 = (0,7) := by decide
example : word 2 1 64 true 18446744073709551615 0 7 = (0,7) := by decide
example : word 2 2 64 true 18446744073709551615 0 7 = (0,7) := by decide
example : word 2 0 64 false 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 2 1 64 false 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 2 2 64 false 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 2 0 64 true 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 2 1 64 true 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 2 2 64 true 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 2 0 64 false 3 7 7 = (21,7) := by decide
example : word 2 1 64 false 3 7 7 = (21,7) := by decide
example : word 2 2 64 false 3 7 7 = (21,7) := by decide
example : word 2 0 64 true 3 7 7 = (21,7) := by decide
example : word 2 1 64 true 3 7 7 = (21,7) := by decide
example : word 2 2 64 true 3 7 7 = (21,7) := by decide
example : word 2 2 8 false 263 259 7 = (21,7) := by decide
example : word 2 2 8 true 505 259 7 = (235,7) := by decide
example : word 2 2 8 false 20 8 7 = (160,7) := by decide
example : word 2 4294967295 8 true 128 255 4294967295 = (128,4294967295) := by decide
example : word 2 2 8 true 127 1 7 = (127,7) := by decide
example : word 2 2 0 false 3 4 7 = (0,3) := by decide
example : word 2 2 3 false 3 4 7 = (0,3) := by decide
example : word 2 2 65 true 3 4 7 = (0,3) := by decide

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
#print axioms invalid_word
#print axioms signed_magnitude_cast
#print axioms signed_magnitude_bound
#print axioms decode_exact
#print axioms top_minus_one
#print axioms saturated_rank
#print axioms saturated_bound
#print axioms saturated_math
#print axioms mul_wrap_rank
#print axioms mul_wrap_bound
#print axioms decode_mod
#print axioms wrapped_product
#print axioms decoded_product_sign
#print axioms mul_bound_rank
#print axioms mul_flag_magnitude
#print axioms mul_flag_math
#print axioms mul_direction_math
#print axioms wrap_product_fit
#print axioms mul_route
#print axioms policy_math
#print axioms mul_arithmetic
end Vesper.DdcScalarWordMulProof
