import ScalarWordAddSubExtract

namespace Vesper.DdcScalarWordAddSubProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev addOp : UInt32 := 0
abbrev subOp : UInt32 := 1
abbrev checkMode : UInt32 := 2
abbrev saturateMode : UInt32 := 1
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

abbrev narrowed (bits raw : UInt64) : UInt64 := raw &&& mask_for bits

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

theorem invalid_word (op mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : badWidth bits) :
    word op mode bits sign lhs rhs fault = (0,runtimeFault) := by
  unfold badWidth at h
  rcases h with h|h|h <;> simp [word,runtimeFault,h,Id.run,pure] <;>
    (repeat' split) <;> simp_all


abbrev addWrap (bits a b : UInt64) : UInt64 := (a+b) &&& mask_for bits
abbrev subWrap (bits a b : UInt64) : UInt64 := (a-b) &&& mask_for bits

theorem add_wrap_rank (bits a b : UInt64) (h : admitted bits) :
    (addWrap bits a b).toNat = (a.toNat+b.toNat)%W bits := by
  unfold addWrap
  rw [UInt64.toNat_and,mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2,
    Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_add]
  change ((a.toNat+b.toNat)%M)%W bits = _
  rw [Nat.mod_mod_of_dvd _ (width_powers bits h).2.2.2]

theorem sub_wrap_rank (bits a b : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits) :
    (subWrap bits a b).toNat = (W bits+a.toNat-b.toNat)%W bits := by
  unfold subWrap
  rw [UInt64.toNat_and,mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2,
    Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_sub]
  change ((M-b.toNat+a.toNat)%M)%W bits = _
  rw [Nat.mod_mod_of_dvd _ (width_powers bits h).2.2.2]
  rcases h with h|h|h|h|h|h|h <;> subst bits <;>
    simp [W,M] at * <;> omega

theorem add_rank_cases (bits a b : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits) :
    (addWrap bits a b).toNat =
      if a.toNat+b.toNat<W bits then a.toNat+b.toNat else a.toNat+b.toNat-W bits := by
  rw [add_wrap_rank bits a b h]
  by_cases hc : a.toNat+b.toNat<W bits
  · simp [hc,Nat.mod_eq_of_lt hc]
  · have e : a.toNat+b.toNat = W bits+(a.toNat+b.toNat-W bits) := by omega
    rw [if_neg hc]
    calc
      (a.toNat+b.toNat)%W bits = (W bits+(a.toNat+b.toNat-W bits))%W bits :=
        congrArg (fun n : Nat => n % W bits) e
      _ = _ := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem sub_rank_cases (bits a b : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits) :
    (subWrap bits a b).toNat =
      if a.toNat<b.toNat then W bits+a.toNat-b.toNat else a.toNat-b.toNat := by
  rw [sub_wrap_rank bits a b h ha hb]
  by_cases hc : a.toNat<b.toNat
  · have hlt : W bits+a.toNat-b.toNat < W bits := by omega
    simp [hc,Nat.mod_eq_of_lt hlt]
  · have e : W bits+a.toNat-b.toNat = W bits+(a.toNat-b.toNat) := by omega
    rw [e,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    simp [hc]

theorem add_wrap_bound (bits a b : UInt64) (h : admitted bits) :
    (addWrap bits a b).toNat < W bits := by
  rw [add_wrap_rank bits a b h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sub_wrap_bound (bits a b : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hb : b.toNat < W bits) :
    (subWrap bits a b).toNat < W bits := by
  rw [sub_wrap_rank bits a b h ha hb]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

-- Mathematical width-aware interpretation, no source functions in the
-- algebra below. The subsequent bridge supplies exact emitted ranks.
def numberValue (s : Bool) (h w a : Nat) : Int :=
  if s then if h≤a then (a:Int)-w else a else a

def minValue (s : Bool) (h : Nat) : Int := if s then -(h:Int) else 0
def maxValue (s : Bool) (h w : Nat) : Int := if s then (h:Int)-1 else (w:Int)-1

def outside (s : Bool) (h w : Nat) (z : Int) : Prop :=
  z < minValue s h ∨ maxValue s h w < z

def wrapValue (s : Bool) (h w : Nat) (z : Int) : Int :=
  if z < minValue s h then z+w else if maxValue s h w < z then z-w else z

def clampValue (s : Bool) (h w : Nat) (z : Int) : Int :=
  if z < minValue s h then minValue s h else if maxValue s h w < z then maxValue s h w else z

def addFlag (s : Bool) (h a b r : Nat) : Prop :=
  if s then ((h≤a ↔ h≤b) ∧ ¬(h≤a ↔ h≤r)) else r<a

def subFlag (s : Bool) (h a b r : Nat) : Prop :=
  if s then (¬(h≤a ↔ h≤b) ∧ ¬(h≤a ↔ h≤r)) else a<b

def addDirection (s : Bool) (h a : Nat) : Prop := s=true ∧ h≤a
def subDirection (s : Bool) (h a : Nat) : Prop := s=false ∨ h≤a

theorem math_add (s : Bool) (h w a b r : Nat) (hp : 0<h) (hw : w=2*h)
    (ha : a<w) (hb : b<w) (hr : r<w)
    (he : r = if a+b<w then a+b else a+b-w) :
    let z := numberValue s h w a + numberValue s h w b
    numberValue s h w r = wrapValue s h w z ∧
      (addFlag s h a b r ↔ outside s h w z) ∧
      (addFlag s h a b r → (addDirection s h a ↔ z < minValue s h)) := by
  cases s <;> by_cases hs : a+b<w <;> by_cases sa : h≤a <;>
    by_cases sb : h≤b <;> by_cases sr : h≤r <;>
    simp [hs] at he <;>
    simp [numberValue,minValue,maxValue,wrapValue,outside,addFlag,addDirection,
      sa,sb,sr] <;>
    (repeat' split) <;> omega

theorem math_sub (s : Bool) (h w a b r : Nat) (hp : 0<h) (hw : w=2*h)
    (ha : a<w) (hb : b<w) (hr : r<w)
    (he : r = if a<b then w+a-b else a-b) :
    let z := numberValue s h w a - numberValue s h w b
    numberValue s h w r = wrapValue s h w z ∧
      (subFlag s h a b r ↔ outside s h w z) ∧
      (subFlag s h a b r → (subDirection s h a ↔ z < minValue s h)) := by
  cases s <;> by_cases hs : a<b <;> by_cases sa : h≤a <;>
    by_cases sb : h≤b <;> by_cases sr : h≤r <;>
    simp [hs] at he <;>
    simp [numberValue,minValue,maxValue,wrapValue,outside,subFlag,subDirection,
      sa,sb,sr] <;>
    (repeat' split) <;> omega

def decode (bits : UInt64) (s : Bool) (a : UInt64) : Int :=
  if s then signedRank bits a else a.toNat

theorem decode_exact (bits : UInt64) (s : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) :
    decode bits s a = numberValue s (H bits) (W bits) a.toNat := by
  cases s <;> simp [decode,numberValue,signedRank,negative_rank bits a h ha]

def addOverflow (bits : UInt64) (s : Bool) (a b r : UInt64) : Bool :=
  if s then ((hasSign bits s a == hasSign bits s b) &&
    (hasSign bits s a != negative bits r))
  else decide (r<a)

def subOverflow (bits : UInt64) (s : Bool) (a b r : UInt64) : Bool :=
  if s then ((hasSign bits s a != hasSign bits s b) &&
    (hasSign bits s a != negative bits r))
  else decide (a<b)

def addNegative (bits : UInt64) (s : Bool) (a : UInt64) : Bool := hasSign bits s a
def subNegative (bits : UInt64) (s : Bool) (a : UInt64) : Bool := hasSign bits s a || !s

theorem add_flag_exact (bits : UInt64) (s : Bool) (a b r : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) (hb : b.toNat<W bits) (hr : r.toNat<W bits) :
    addOverflow bits s a b r = true ↔ addFlag s (H bits) a.toNat b.toNat r.toNat := by
  cases s <;> by_cases sa : H bits≤a.toNat <;>
    by_cases sb : H bits≤b.toNat <;> by_cases sr : H bits≤r.toNat <;>
    simp [addOverflow,addFlag,hasSign,negative_rank bits a h ha,negative_rank bits b h hb,
      negative_rank bits r h hr,sa,sb,sr,UInt64.lt_iff_toNat_lt]

theorem sub_flag_exact (bits : UInt64) (s : Bool) (a b r : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) (hb : b.toNat<W bits) (hr : r.toNat<W bits) :
    subOverflow bits s a b r = true ↔ subFlag s (H bits) a.toNat b.toNat r.toNat := by
  cases s <;> by_cases sa : H bits≤a.toNat <;>
    by_cases sb : H bits≤b.toNat <;> by_cases sr : H bits≤r.toNat <;>
    simp [subOverflow,subFlag,hasSign,negative_rank bits a h ha,negative_rank bits b h hb,
      negative_rank bits r h hr,sa,sb,sr,UInt64.lt_iff_toNat_lt]

theorem add_direction_exact (bits : UInt64) (s : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) :
    addNegative bits s a = true ↔ addDirection s (H bits) a.toNat := by
  cases s <;> simp [addNegative,addDirection,hasSign,negative_rank bits a h ha]

theorem sub_direction_exact (bits : UInt64) (s : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) :
    subNegative bits s a = true ↔ subDirection s (H bits) a.toNat := by
  cases s <;> simp [subNegative,subDirection,hasSign,negative_rank bits a h ha]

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

theorem add_route (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word addOp mode bits s lhs rhs fault =
      let a := narrowed bits lhs
      let b := narrowed bits rhs
      let r := addWrap bits a b
      policy bits mode s (addOverflow bits s a b r) (addNegative bits s a) r fault := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits ≠ 0 := fun e => hg (Or.inl e)
  have h64 : ¬ (64 : UInt64) < bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : s <;>
    by_cases ha : (lhs &&& mask_for bits) &&& topFor bits=0 <;>
    by_cases hb : (rhs &&& mask_for bits) &&& topFor bits=0 <;>
    by_cases hr : (addWrap bits (narrowed bits lhs) (narrowed bits rhs)) &&& topFor bits=0 <;>
    by_cases hc : addWrap bits (narrowed bits lhs) (narrowed bits rhs) < narrowed bits lhs <;>
    by_cases hcm : mode=2 <;> by_cases hsm : mode=1 <;>
    simp [narrowed,addWrap,topFor] at ha hb hr hc <;>
    simp [word,addOp,checkMode,saturateMode,overflowFault,narrowed,addWrap,
      addOverflow,addNegative,hasSign,negative,topFor,policy,saturated,
      Id.run,pure,h0,h64,hm,sg,ha,hb,hr,hc,hcm,hsm] <;>
    simp_all <;> (try simp only [decide_eq_true_eq]) <;> (repeat' split) <;> simp_all

theorem sub_route (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word subOp mode bits s lhs rhs fault =
      let a := narrowed bits lhs
      let b := narrowed bits rhs
      let r := subWrap bits a b
      policy bits mode s (subOverflow bits s a b r) (subNegative bits s a) r fault := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits ≠ 0 := fun e => hg (Or.inl e)
  have h64 : ¬ (64 : UInt64) < bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : s <;>
    by_cases ha : (lhs &&& mask_for bits) &&& topFor bits=0 <;>
    by_cases hb : (rhs &&& mask_for bits) &&& topFor bits=0 <;>
    by_cases hr : (subWrap bits (narrowed bits lhs) (narrowed bits rhs)) &&& topFor bits=0 <;>
    by_cases hc : narrowed bits lhs < narrowed bits rhs <;>
    by_cases hcm : mode=2 <;> by_cases hsm : mode=1 <;>
    simp [narrowed,subWrap,topFor] at ha hb hr hc <;>
    simp [word,subOp,checkMode,saturateMode,overflowFault,narrowed,subWrap,
      subOverflow,subNegative,hasSign,negative,topFor,policy,saturated,
      Id.run,pure,h0,h64,hm,sg,ha,hb,hr,hc,hcm,hsm] <;>
    simp_all <;> (try simp only [decide_eq_true_eq]) <;> (repeat' split) <;> simp_all

def desiredValue (bits : UInt64) (mode : UInt32) (s : Bool) (z : Int) : Int :=
  if mode=saturateMode then clampValue s (H bits) (W bits) z
  else wrapValue s (H bits) (W bits) z

def desiredFault (bits : UInt64) (mode : UInt32) (s : Bool) (z : Int) (fault : UInt32) : UInt32 :=
  if mode=checkMode ∧ (z<minValue s (H bits) ∨ maxValue s (H bits) (W bits)<z)
  then overflowFault else fault

theorem policy_math (bits : UInt64) (mode : UInt32) (s overflow n : Bool) (r : UInt64)
    (fault : UInt32) (z : Int) (h : admitted bits) (hr : r.toNat<W bits)
    (hv : decode bits s r = wrapValue s (H bits) (W bits) z)
    (hf : overflow=true ↔ outside s (H bits) (W bits) z)
    (hd : overflow=true → (n=true ↔ z<minValue s (H bits))) :
    let out := policy bits mode s overflow n r fault
    out.1.toNat<W bits ∧ decode bits s out.1=desiredValue bits mode s z ∧
      out.2=desiredFault bits mode s z fault := by
  have hsat := saturated_math bits s n h
  have hsb := saturated_bound bits s n h
  cases overflow
  · have hn : ¬outside s (H bits) (W bits) z := by
      intro e
      have f := hf.mpr e
      cases f
    have hlo : ¬z<minValue s (H bits) := fun e => hn (Or.inl e)
    have hhi : ¬maxValue s (H bits) (W bits)<z := fun e => hn (Or.inr e)
    have hvr : decode bits s r=z := by simpa [wrapValue,hlo,hhi] using hv
    simp [policy,desiredValue,desiredFault,wrapValue,clampValue,hlo,hhi,hr,hvr]
  · have ho := hf.mp rfl
    have hdir := hd rfl
    by_cases hm : mode=saturateMode
    · have hmc : mode ≠ checkMode := by
        intro e
        rw [hm] at e
        exact (by decide : saturateMode ≠ checkMode) e
      by_cases hu : z<minValue s (H bits)
      · have hn := hdir.mpr hu
        simp [policy,desiredValue,desiredFault,clampValue,checkMode,saturateMode,hm,hmc,hu,hn,saturated_bound bits s true h,saturated_math bits s true h]
      · have hhi : maxValue s (H bits) (W bits)<z := ho.resolve_left hu
        have hn : n≠true := fun e => hu (hdir.mp e)
        simp [policy,desiredValue,desiredFault,clampValue,checkMode,saturateMode,hm,hmc,hu,hhi,hn,saturated_bound bits s false h,saturated_math bits s false h]
    · by_cases hc : mode=checkMode
      · have he : z<minValue s (H bits) ∨ maxValue s (H bits) (W bits)<z := ho
        simp [policy,desiredValue,desiredFault,checkMode,saturateMode,hm,hc,hr,hv,he]
      · simp [policy,desiredValue,desiredFault,checkMode,saturateMode,hm,hc,hr,hv]

theorem add_arithmetic (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    let a := narrowed bits lhs
    let b := narrowed bits rhs
    let z := decode bits s a+decode bits s b
    let out := word addOp mode bits s lhs rhs fault
    out.1.toNat<W bits ∧ decode bits s out.1=desiredValue bits mode s z ∧
      out.2=desiredFault bits mode s z fault := by
  let a := narrowed bits lhs
  let b := narrowed bits rhs
  let r := addWrap bits a b
  let z := decode bits s a + decode bits s b
  have ha := narrow_bound bits lhs h
  have hb := narrow_bound bits rhs h
  have hr := add_wrap_bound bits a b h
  have hm := math_add s (H bits) (W bits) a.toNat b.toNat r.toNat
    (width_powers bits h).1 (width_powers bits h).2.1 ha hb hr
    (add_rank_cases bits a b h ha hb)
  have hv : decode bits s r=wrapValue s (H bits) (W bits) z := by
    unfold z
    rw [decode_exact bits s r h hr,decode_exact bits s a h ha,decode_exact bits s b h hb]
    exact hm.1
  have hf : addOverflow bits s a b r=true ↔ outside s (H bits) (W bits) z := by
    unfold z
    rw [add_flag_exact bits s a b r h ha hb hr,decode_exact bits s a h ha,decode_exact bits s b h hb]
    exact hm.2.1
  have hd : addOverflow bits s a b r=true →
      (addNegative bits s a=true ↔ z<minValue s (H bits)) := by
    intro e
    unfold z
    rw [add_direction_exact bits s a h ha,decode_exact bits s a h ha,decode_exact bits s b h hb]
    exact hm.2.2 ((add_flag_exact bits s a b r h ha hb hr).mp e)
  rw [add_route mode bits s lhs rhs fault h]
  exact policy_math bits mode s _ _ r fault z h hr hv hf hd

theorem sub_arithmetic (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    let a := narrowed bits lhs
    let b := narrowed bits rhs
    let z := decode bits s a-decode bits s b
    let out := word subOp mode bits s lhs rhs fault
    out.1.toNat<W bits ∧ decode bits s out.1=desiredValue bits mode s z ∧
      out.2=desiredFault bits mode s z fault := by
  let a := narrowed bits lhs
  let b := narrowed bits rhs
  let r := subWrap bits a b
  let z := decode bits s a - decode bits s b
  have ha := narrow_bound bits lhs h
  have hb := narrow_bound bits rhs h
  have hr := sub_wrap_bound bits a b h ha hb
  have hm := math_sub s (H bits) (W bits) a.toNat b.toNat r.toNat
    (width_powers bits h).1 (width_powers bits h).2.1 ha hb hr
    (sub_rank_cases bits a b h ha hb)
  have hv : decode bits s r=wrapValue s (H bits) (W bits) z := by
    unfold z
    rw [decode_exact bits s r h hr,decode_exact bits s a h ha,decode_exact bits s b h hb]
    exact hm.1
  have hf : subOverflow bits s a b r=true ↔ outside s (H bits) (W bits) z := by
    unfold z
    rw [sub_flag_exact bits s a b r h ha hb hr,decode_exact bits s a h ha,decode_exact bits s b h hb]
    exact hm.2.1
  have hd : subOverflow bits s a b r=true →
      (subNegative bits s a=true ↔ z<minValue s (H bits)) := by
    intro e
    unfold z
    rw [sub_direction_exact bits s a h ha,decode_exact bits s a h ha,decode_exact bits s b h hb]
    exact hm.2.2 ((sub_flag_exact bits s a b r h ha hb hr).mp e)
  rw [sub_route mode bits s lhs rhs fault h]
  exact policy_math bits mode s _ _ r fault z h hr hv hf hd

-- Concrete actual emitted scalar add/sub controls.
example : word 0 0 1 false 1 1 7 = (0,7) := by decide
example : word 0 1 1 false 1 1 7 = (1,7) := by decide
example : word 0 2 1 false 1 1 7 = (0,2) := by decide
example : word 1 0 1 false 0 1 7 = (1,7) := by decide
example : word 1 1 1 false 0 1 7 = (0,7) := by decide
example : word 1 2 1 false 0 1 7 = (1,2) := by decide
example : word 0 0 1 true 1 1 7 = (0,7) := by decide
example : word 0 1 1 true 1 1 7 = (1,7) := by decide
example : word 0 2 1 true 1 1 7 = (0,2) := by decide
example : word 1 0 1 true 1 1 7 = (0,7) := by decide
example : word 1 2 1 true 0 1 7 = (1,2) := by decide
example : word 1 1 1 true 0 1 7 = (0,7) := by decide
example : word 0 0 2 false 3 1 7 = (0,7) := by decide
example : word 0 1 2 false 3 1 7 = (3,7) := by decide
example : word 0 2 2 false 3 1 7 = (0,2) := by decide
example : word 1 0 2 false 0 1 7 = (3,7) := by decide
example : word 1 1 2 false 0 1 7 = (0,7) := by decide
example : word 1 2 2 false 0 1 7 = (3,2) := by decide
example : word 0 0 2 true 2 2 7 = (0,7) := by decide
example : word 0 1 2 true 2 2 7 = (2,7) := by decide
example : word 0 2 2 true 2 2 7 = (0,2) := by decide
example : word 1 0 2 true 2 1 7 = (1,7) := by decide
example : word 0 2 2 true 1 1 7 = (2,2) := by decide
example : word 0 1 2 true 1 1 7 = (1,7) := by decide
example : word 1 2 2 true 2 1 7 = (1,2) := by decide
example : word 1 1 2 true 2 1 7 = (2,7) := by decide
example : word 1 2 2 true 1 3 7 = (2,2) := by decide
example : word 1 1 2 true 1 3 7 = (1,7) := by decide
example : word 0 0 4 false 15 1 7 = (0,7) := by decide
example : word 0 1 4 false 15 1 7 = (15,7) := by decide
example : word 0 2 4 false 15 1 7 = (0,2) := by decide
example : word 1 0 4 false 0 1 7 = (15,7) := by decide
example : word 1 1 4 false 0 1 7 = (0,7) := by decide
example : word 1 2 4 false 0 1 7 = (15,2) := by decide
example : word 0 0 4 true 8 8 7 = (0,7) := by decide
example : word 0 1 4 true 8 8 7 = (8,7) := by decide
example : word 0 2 4 true 8 8 7 = (0,2) := by decide
example : word 1 0 4 true 8 1 7 = (7,7) := by decide
example : word 0 2 4 true 7 1 7 = (8,2) := by decide
example : word 0 1 4 true 7 1 7 = (7,7) := by decide
example : word 1 2 4 true 8 1 7 = (7,2) := by decide
example : word 1 1 4 true 8 1 7 = (8,7) := by decide
example : word 1 2 4 true 7 15 7 = (8,2) := by decide
example : word 1 1 4 true 7 15 7 = (7,7) := by decide
example : word 0 0 8 false 255 1 7 = (0,7) := by decide
example : word 0 1 8 false 255 1 7 = (255,7) := by decide
example : word 0 2 8 false 255 1 7 = (0,2) := by decide
example : word 1 0 8 false 0 1 7 = (255,7) := by decide
example : word 1 1 8 false 0 1 7 = (0,7) := by decide
example : word 1 2 8 false 0 1 7 = (255,2) := by decide
example : word 0 0 8 true 128 128 7 = (0,7) := by decide
example : word 0 1 8 true 128 128 7 = (128,7) := by decide
example : word 0 2 8 true 128 128 7 = (0,2) := by decide
example : word 1 0 8 true 128 1 7 = (127,7) := by decide
example : word 0 2 8 true 127 1 7 = (128,2) := by decide
example : word 0 1 8 true 127 1 7 = (127,7) := by decide
example : word 1 2 8 true 128 1 7 = (127,2) := by decide
example : word 1 1 8 true 128 1 7 = (128,7) := by decide
example : word 1 2 8 true 127 255 7 = (128,2) := by decide
example : word 1 1 8 true 127 255 7 = (127,7) := by decide
example : word 0 0 16 false 65535 1 7 = (0,7) := by decide
example : word 0 1 16 false 65535 1 7 = (65535,7) := by decide
example : word 0 2 16 false 65535 1 7 = (0,2) := by decide
example : word 1 0 16 false 0 1 7 = (65535,7) := by decide
example : word 1 1 16 false 0 1 7 = (0,7) := by decide
example : word 1 2 16 false 0 1 7 = (65535,2) := by decide
example : word 0 0 16 true 32768 32768 7 = (0,7) := by decide
example : word 0 1 16 true 32768 32768 7 = (32768,7) := by decide
example : word 0 2 16 true 32768 32768 7 = (0,2) := by decide
example : word 1 0 16 true 32768 1 7 = (32767,7) := by decide
example : word 0 2 16 true 32767 1 7 = (32768,2) := by decide
example : word 0 1 16 true 32767 1 7 = (32767,7) := by decide
example : word 1 2 16 true 32768 1 7 = (32767,2) := by decide
example : word 1 1 16 true 32768 1 7 = (32768,7) := by decide
example : word 1 2 16 true 32767 65535 7 = (32768,2) := by decide
example : word 1 1 16 true 32767 65535 7 = (32767,7) := by decide
example : word 0 0 32 false 4294967295 1 7 = (0,7) := by decide
example : word 0 1 32 false 4294967295 1 7 = (4294967295,7) := by decide
example : word 0 2 32 false 4294967295 1 7 = (0,2) := by decide
example : word 1 0 32 false 0 1 7 = (4294967295,7) := by decide
example : word 1 1 32 false 0 1 7 = (0,7) := by decide
example : word 1 2 32 false 0 1 7 = (4294967295,2) := by decide
example : word 0 0 32 true 2147483648 2147483648 7 = (0,7) := by decide
example : word 0 1 32 true 2147483648 2147483648 7 = (2147483648,7) := by decide
example : word 0 2 32 true 2147483648 2147483648 7 = (0,2) := by decide
example : word 1 0 32 true 2147483648 1 7 = (2147483647,7) := by decide
example : word 0 2 32 true 2147483647 1 7 = (2147483648,2) := by decide
example : word 0 1 32 true 2147483647 1 7 = (2147483647,7) := by decide
example : word 1 2 32 true 2147483648 1 7 = (2147483647,2) := by decide
example : word 1 1 32 true 2147483648 1 7 = (2147483648,7) := by decide
example : word 1 2 32 true 2147483647 4294967295 7 = (2147483648,2) := by decide
example : word 1 1 32 true 2147483647 4294967295 7 = (2147483647,7) := by decide
example : word 0 0 64 false 18446744073709551615 1 7 = (0,7) := by decide
example : word 0 1 64 false 18446744073709551615 1 7 = (18446744073709551615,7) := by decide
example : word 0 2 64 false 18446744073709551615 1 7 = (0,2) := by decide
example : word 1 0 64 false 0 1 7 = (18446744073709551615,7) := by decide
example : word 1 1 64 false 0 1 7 = (0,7) := by decide
example : word 1 2 64 false 0 1 7 = (18446744073709551615,2) := by decide
example : word 0 0 64 true 9223372036854775808 9223372036854775808 7 = (0,7) := by decide
example : word 0 1 64 true 9223372036854775808 9223372036854775808 7 = (9223372036854775808,7) := by decide
example : word 0 2 64 true 9223372036854775808 9223372036854775808 7 = (0,2) := by decide
example : word 1 0 64 true 9223372036854775808 1 7 = (9223372036854775807,7) := by decide
example : word 0 2 64 true 9223372036854775807 1 7 = (9223372036854775808,2) := by decide
example : word 0 1 64 true 9223372036854775807 1 7 = (9223372036854775807,7) := by decide
example : word 1 2 64 true 9223372036854775808 1 7 = (9223372036854775807,2) := by decide
example : word 1 1 64 true 9223372036854775808 1 7 = (9223372036854775808,7) := by decide
example : word 1 2 64 true 9223372036854775807 18446744073709551615 7 = (9223372036854775808,2) := by decide
example : word 1 1 64 true 9223372036854775807 18446744073709551615 7 = (9223372036854775807,7) := by decide
example : word 0 2 8 false 263 259 7 = (10,7) := by decide
example : word 1 2 8 false 263 259 7 = (4,7) := by decide
example : word 0 2 8 true 255 1 7 = (0,7) := by decide
example : word 1 2 8 true 255 255 7 = (0,7) := by decide
example : word 0 4294967295 8 false 255 1 4294967295 = (0,4294967295) := by decide
example : word 1 4294967295 8 true 128 1 4294967295 = (127,4294967295) := by decide
example : word 0 2 3 false 7 1 7 = (0,3) := by decide
example : word 1 1 65 true 7 1 7 = (0,3) := by decide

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
#print axioms invalid_word
#print axioms add_wrap_rank
#print axioms sub_wrap_rank
#print axioms add_rank_cases
#print axioms sub_rank_cases
#print axioms add_wrap_bound
#print axioms sub_wrap_bound
#print axioms math_add
#print axioms math_sub
#print axioms decode_exact
#print axioms add_flag_exact
#print axioms sub_flag_exact
#print axioms add_direction_exact
#print axioms sub_direction_exact
#print axioms top_minus_one
#print axioms saturated_rank
#print axioms saturated_bound
#print axioms saturated_math
#print axioms add_route
#print axioms sub_route
#print axioms policy_math
#print axioms add_arithmetic
#print axioms sub_arithmetic
end Vesper.DdcScalarWordAddSubProof
