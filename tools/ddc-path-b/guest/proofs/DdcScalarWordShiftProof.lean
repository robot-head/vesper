import ScalarWordShiftExtract

namespace Vesper.DdcScalarWordShiftProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev shlOp : UInt32 := 5
abbrev shrOp : UInt32 := 6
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

def negNarrow (bits a : UInt64) : UInt64 := (0-a) &&& mask_for bits

abbrev negative (bits a : UInt64) : Bool := (a &&& topFor bits) != 0

abbrev hasSign (bits : UInt64) (sign : Bool) (a : UInt64) : Bool := sign && negative bits a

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

def numberValue (s : Bool) (h w a : Nat) : Int :=
  if s then if h≤a then (a:Int)-w else a else a

def minValue (s : Bool) (h : Nat) : Int := if s then -(h:Int) else 0
def maxValue (s : Bool) (h w : Nat) : Int := if s then (h:Int)-1 else (w:Int)-1

def outside (s : Bool) (h w : Nat) (z : Int) : Prop :=
  z < minValue s h ∨ maxValue s h w < z

def decode (bits : UInt64) (s : Bool) (a : UInt64) : Int :=
  if s then signedRank bits a else a.toNat

theorem decode_exact (bits : UInt64) (s : Bool) (a : UInt64)
    (h : admitted bits) (ha : a.toNat<W bits) :
    decode bits s a = numberValue s (H bits) (W bits) a.toNat := by
  cases s <;> simp [decode,numberValue,signedRank,negative_rank bits a h ha]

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


abbrev countWord (bits raw : UInt64) : UInt64 := raw &&& (bits-1)
abbrev shiftCount (bits raw : UInt64) : UInt32 :=
  UInt32.ofInt (Int.ofNat (countWord bits raw).toNat)

theorem count_mask_rank (bits raw : UInt64) (h : admitted bits) :
    (countWord bits raw).toNat=raw.toNat%bits.toNat := by
  rcases h with h|h|h|h|h|h|h
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^0-1)=raw.toNat%2^0
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^1-1)=raw.toNat%2^1
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^2-1)=raw.toNat%2^2
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^3-1)=raw.toNat%2^3
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^4-1)=raw.toNat%2^4
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^5-1)=raw.toNat%2^5
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · subst bits
    rw [UInt64.toNat_and]
    change raw.toNat &&& (2^6-1)=raw.toNat%2^6
    exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem count_rank (bits raw : UInt64) (h : admitted bits) :
    (shiftCount bits raw).toNat=raw.toNat%bits.toNat := by
  have ht : (countWord bits raw).toNat<bits.toNat := by
    rw [count_mask_rank bits raw h]
    exact Nat.mod_lt _ (width_bounds bits h).1
  have hc := cast32_nat (countWord bits raw) (by have b := (width_bounds bits h).2; omega)
  unfold shiftCount
  rw [hc,count_mask_rank bits raw h]

theorem count_bound (bits raw : UInt64) (h : admitted bits) :
    (shiftCount bits raw).toNat<bits.toNat := by
  rw [count_rank bits raw h]
  exact Nat.mod_lt _ (width_bounds bits h).1

theorem checked_count (bits raw : UInt64) :
    bits≤raw ↔ bits.toNat≤raw.toNat := UInt64.le_iff_toNat_le

abbrev leftWord (bits a : UInt64) (n : UInt32) : UInt64 :=
  wrapping_shl_u64 a n &&& mask_for bits

abbrev fillWord (bits : UInt64) (n : UInt32) : UInt64 :=
  mask_for bits ^^^ wrapping_shr_u64 (mask_for bits) n

abbrev rightWord (bits : UInt64) (s : Bool) (a : UInt64) (n : UInt32) : UInt64 :=
  wrapping_shr_u64 a n ||| (if hasSign bits s a then fillWord bits n else 0)

theorem left_rank (bits a : UInt64) (n : UInt32)
    (h : admitted bits) (hn : n.toNat<bits.toNat) :
    (leftWord bits a n).toNat=(a.toNat*2^n.toNat)%W bits := by
  have h64 := (width_bounds bits h).2
  unfold leftWord
  rw [UInt64.toNat_and,mask_nat bits (width_bounds bits h).1 h64,
    Nat.and_two_pow_sub_one_eq_mod,shl_nat a n (by omega)]
  change ((a.toNat*2^n.toNat)%M)%W bits=_
  rw [Nat.mod_mod_of_dvd _ (width_powers bits h).2.2.2]

theorem left_bound (bits a : UInt64) (n : UInt32)
    (h : admitted bits) (hn : n.toNat<bits.toNat) :
    (leftWord bits a n).toNat<W bits := by
  rw [left_rank bits a n h hn]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pow_mask_div (m n : Nat) :
    (2^(m+n)-1)/2^n=2^m-1 := by
  have hp : 0<2^n := Nat.two_pow_pos _
  have product : (2^m : Nat)*2^n=2^(m+n) := (Nat.pow_add _ _ _).symm
  have low : (2^m-1)*2^n≤2^(m+n)-1 := by
    rw [Nat.sub_mul,product,Nat.one_mul]
    omega
  have high : 2^(m+n)-1<2^m*2^n := by
    rw [product]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have lo := (Nat.le_div_iff_mul_le hp).mpr low
  have hi := (Nat.div_lt_iff_lt_mul hp).mpr high
  omega

theorem pow_mask_mod (m n : Nat) :
    (2^(m+n)-1)%2^n=2^n-1 := by
  have hc := Nat.mod_add_div (2^(m+n)-1) (2^n)
  rw [pow_mask_div] at hc
  rw [Nat.mul_comm (2^n) (2^m-1),Nat.sub_mul,←Nat.pow_add,Nat.one_mul] at hc
  have hm : 2^n≤(2:Nat)^(m+n) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem xor_fill_nat (m n : Nat) :
    ((2^(m+n)-1) ^^^ (2^n-1)) = 2^(m+n)-2^n := by
  have hlow : ((2^(m+n)-1) ^^^ (2^n-1))%2^n=0 := by
    rw [Nat.xor_mod_two_pow,pow_mask_mod,Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide)),
      Nat.xor_self]
  have hhigh : ((2^(m+n)-1) ^^^ (2^n-1))/2^n=2^m-1 := by
    rw [Nat.xor_div_two_pow,pow_mask_div,Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide)),
      Nat.xor_zero]
  have hc := Nat.mod_add_div ((2^(m+n)-1) ^^^ (2^n-1)) (2^n)
  rw [hlow,hhigh,Nat.zero_add,Nat.mul_comm (2^n) (2^m-1),
    Nat.sub_mul,←Nat.pow_add,Nat.one_mul] at hc
  exact hc.symm

theorem fill_rank (bits : UInt64) (n : UInt32) (h : admitted bits)
    (hn : n.toNat<bits.toNat) :
    (fillWord bits n).toNat=W bits-2^(bits.toNat-n.toNat) := by
  have h64 := (width_bounds bits h).2
  have hd : bits.toNat=(bits.toNat-n.toNat)+n.toNat := by omega
  have hm := mask_nat bits (width_bounds bits h).1 h64
  have hdiv : (2^bits.toNat-1)/2^n.toNat=2^(bits.toNat-n.toNat)-1 := by
    calc (2^bits.toNat-1)/2^n.toNat =
        (2^((bits.toNat-n.toNat)+n.toNat)-1)/2^n.toNat := by
          rw [show bits.toNat-n.toNat+n.toNat=bits.toNat by omega]
      _ = _ := pow_mask_div _ _
  unfold fillWord
  rw [UInt64.toNat_xor,shift_nat _ n (by omega),hm,hdiv]
  unfold W
  have hxor := xor_fill_nat n.toNat (bits.toNat-n.toNat)
  rw [show n.toNat+(bits.toNat-n.toNat)=bits.toNat by omega] at hxor
  exact hxor

theorem or_low (a b n : Nat) (ha : a % 2^n=0) (hb : b<2^n) :
    a ||| b=a+b := by
  have e := Nat.mod_add_div a (2^n)
  rw [ha,Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n)+b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]

theorem quotient_bound (bits a : UInt64) (n : UInt32) (h : admitted bits)
    (ha : a.toNat<W bits) (hn : n.toNat<bits.toNat) :
    a.toNat/2^n.toNat<2^(bits.toNat-n.toNat) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [←Nat.pow_add,show bits.toNat-n.toNat+n.toNat=bits.toNat by omega]
  exact ha

theorem fill_aligned (bits : UInt64) (n : UInt32) (h : admitted bits)
    (hn : n.toNat<bits.toNat) :
    (fillWord bits n).toNat%2^(bits.toNat-n.toNat)=0 := by
  rw [fill_rank bits n h hn]
  have he : W bits-2^(bits.toNat-n.toNat) =
      2^(bits.toNat-n.toNat)*(2^n.toNat-1) := by
    unfold W
    rw [Nat.mul_comm _ (2^n.toNat-1),Nat.sub_mul,Nat.one_mul,←Nat.pow_add,
      show n.toNat+(bits.toNat-n.toNat)=bits.toNat by omega]
  rw [he,Nat.mul_mod_right]

theorem right_rank (bits : UInt64) (s : Bool) (a : UInt64) (n : UInt32)
    (h : admitted bits) (ha : a.toNat<W bits) (hn : n.toNat<bits.toNat) :
    (rightWord bits s a n).toNat =
      a.toNat/2^n.toNat +
        if hasSign bits s a then W bits-2^(bits.toNat-n.toNat) else 0 := by
  have h64 := (width_bounds bits h).2
  unfold rightWord
  rw [UInt64.toNat_or,shift_nat _ n (by omega)]
  cases hs : hasSign bits s a
  · simp [hs]
  · simp only [hs,ite_true]
    rw [Nat.or_comm,or_low _ _ _ (fill_aligned bits n h hn) (quotient_bound bits a n h ha hn),
      fill_rank bits n h hn,Nat.add_comm]

theorem right_bound (bits : UInt64) (s : Bool) (a : UInt64) (n : UInt32)
    (h : admitted bits) (ha : a.toNat<W bits) (hn : n.toNat<bits.toNat) :
    (rightWord bits s a n).toNat<W bits := by
  rw [right_rank bits s a n h ha hn]
  have hq := quotient_bound bits a n h ha hn
  have hp : 2^(bits.toNat-n.toNat)≤W bits := by
    unfold W
    exact Nat.pow_le_pow_right (by decide) (by omega)
  cases hs : hasSign bits s a <;> simp [hs] <;> omega

theorem left_decoded (bits : UInt64) (s : Bool) (a : UInt64) (n : UInt32)
    (h : admitted bits) (ha : a.toNat<W bits) (hn : n.toNat<bits.toNat) :
    decode bits s (leftWord bits a n)=
      wrapProduct bits s (decode bits s a*(2^n.toNat : Nat)) := by
  let r := leftWord bits a n
  have hr := left_bound bits a n h hn
  have hp : (2^n.toNat : Nat)<W bits := by
    unfold W
    exact Nat.pow_lt_pow_right (by decide) hn
  have hmod : (decode bits s a*(2^n.toNat : Nat))%(W bits : Int)=r.toNat := by
    calc
      (decode bits s a*(2^n.toNat : Nat))%(W bits : Int) =
        (decode bits s a%(W bits : Int))*((2^n.toNat : Nat)%(W bits : Int))%(W bits : Int) :=
          Int.mul_emod _ _ _
      _ = ((a.toNat : Int)*(2^n.toNat : Nat))%(W bits : Int) := by
        have he : ((2^n.toNat : Nat):Int)%(W bits:Int)=(2^n.toNat : Nat) :=
          Int.emod_eq_of_lt (Int.ofNat_nonneg _) (Int.ofNat_lt.mpr hp)
        rw [decode_mod bits s a h ha,he]
      _ = r.toNat := by
        rw [←Int.natCast_mul,Int.ofNat_mod_ofNat,left_rank bits a n h hn]
  change decode bits s r=_
  unfold wrapProduct
  rw [hmod,decode_exact bits s r h hr]
  cases s <;> simp [numberValue]

theorem right_decoded (bits : UInt64) (s : Bool) (a : UInt64) (n : UInt32)
    (h : admitted bits) (ha : a.toNat<W bits) (hn : n.toNat<bits.toNat) :
    decode bits s (rightWord bits s a n)=decode bits s a/(2^n.toNat : Nat) := by
  let P : Nat := 2^n.toNat
  let Q : Nat := 2^(bits.toNat-n.toNat)
  have hpos : 0<P := Nat.two_pow_pos _
  have hwp : W bits=Q*P := by
    unfold W Q P
    rw [←Nat.pow_add,show bits.toNat-n.toNat+n.toNat=bits.toNat by omega]
  have hw := (width_powers bits h).2.1
  cases s
  · have hr := right_rank bits false a n h ha hn
    simp [hasSign] at hr
    simp [decode,hr,Int.ofNat_ediv_ofNat]
  · let r := rightWord bits true a n
    have hr := right_bound bits true a n h ha hn
    have hrank := right_rank bits true a n h ha hn
    change r.toNat=_ at hrank
    have hsign := negative_rank bits a h ha
    by_cases hs : H bits≤a.toNat
    · have he : hasSign bits true a=true := by
        simp [hasSign,hsign,hs]
      rw [if_pos he] at hrank
      change r.toNat=a.toNat/P+(W bits-Q) at hrank
      have hq : Q≤W bits := by
        unfold Q W
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hrs : H bits≤r.toNat := by
        by_cases hz : n.toNat=0
        · have hp' : P=1 := by simp [P,hz]
          have hq' : Q=W bits := by simp [Q,W,hz]
          rw [hp',hq',Nat.div_one,Nat.sub_self,Nat.add_zero] at hrank
          omega
        · have hqh : Q≤H bits := by
            unfold Q H
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hh : H bits≤W bits-Q := by omega
          rw [hrank]
          exact Nat.le_trans hh (Nat.le_add_left _ _)
      change decode bits true r=_
      rw [decode_exact bits true r h hr,decode_exact bits true a h ha]
      simp [numberValue,hrs,hs]
      have hcast : (W bits:Int)=(Q:Int)*(P:Int) := by
        rw [←Int.natCast_mul,← hwp]
      change (r.toNat:Int)-W bits=((a.toNat:Int)-W bits)/(P:Int)
      rw [hcast,Int.sub_mul_ediv_right _ _ (by omega),Int.ofNat_ediv_ofNat]
      have hcast' : (Q:Int)*(P:Int)=W bits := hcast.symm
      rw [hcast']
      omega
    · have he : hasSign bits true a=false := by
        simp [hasSign,hsign,hs]
      simp [he] at hrank
      have hlt : r.toNat<H bits := by
        have hle := Nat.div_le_self a.toNat (2^n.toNat)
        omega
      change decode bits true r=_
      rw [decode_exact bits true r h hr,decode_exact bits true a h ha]
      have hq : ¬H bits≤a.toNat/2^n.toNat := by rw [←hrank]; omega
      simp [numberValue,hs,hq,hrank,Int.ofNat_ediv_ofNat]

theorem left_route (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word shlOp mode bits s lhs rhs fault =
      if mode=checkMode ∧ bits≤rhs then (0,overflowFault)
      else (leftWord bits (narrowed bits lhs) (shiftCount bits rhs),fault) := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits≠0 := fun e => hg (Or.inl e)
  have h64 : ¬(64 : UInt64)<bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : s <;>
    by_cases hcm : mode=checkMode <;> by_cases hc : bits≤rhs <;>
    simp [word,shlOp,checkMode,overflowFault,leftWord,shiftCount,countWord,narrowed,
      Id.run,pure,h0,h64,hm,sg,hcm,hc] <;>
    (repeat' split) <;> simp_all [checkMode]

theorem right_route (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word shrOp mode bits s lhs rhs fault =
      if mode=checkMode ∧ bits≤rhs then (0,overflowFault)
      else (rightWord bits s (narrowed bits lhs) (shiftCount bits rhs),fault) := by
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
    by_cases hcm : mode=checkMode <;> by_cases hc : bits≤rhs <;>
    simp [word,shrOp,checkMode,overflowFault,rightWord,fillWord,shiftCount,countWord,narrowed,hasSign,
      negative,topFor,Id.run,pure,h0,h64,hm,sg,ha,hcm,hc] <;>
    (repeat' split) <;> simp_all [topFor,checkMode]

theorem left_checked_fault (bits : UInt64) (s : Bool) (lhs rhs : UInt64)
    (fault : UInt32) (h : admitted bits) (hc : bits.toNat≤rhs.toNat) :
    word shlOp checkMode bits s lhs rhs fault=(0,overflowFault) := by
  rw [left_route checkMode bits s lhs rhs fault h]
  simp [checked_count,hc]

theorem right_checked_fault (bits : UInt64) (s : Bool) (lhs rhs : UInt64)
    (fault : UInt32) (h : admitted bits) (hc : bits.toNat≤rhs.toNat) :
    word shrOp checkMode bits s lhs rhs fault=(0,overflowFault) := by
  rw [right_route checkMode bits s lhs rhs fault h]
  simp [checked_count,hc]

theorem left_arithmetic (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits)
    (hc : ¬(mode=checkMode ∧ bits.toNat≤rhs.toNat)) :
    let a := narrowed bits lhs
    let n := rhs.toNat%bits.toNat
    let out := word shlOp mode bits s lhs rhs fault
    out.1.toNat<W bits ∧
      out.1.toNat=(lhs.toNat*2^n)%W bits ∧
      decode bits s out.1=wrapProduct bits s (decode bits s a*(2^n : Nat)) ∧ out.2=fault := by
  let a := narrowed bits lhs
  let n := shiftCount bits rhs
  have hb := narrow_bound bits lhs h
  have hn := count_bound bits rhs h
  have hnr := count_rank bits rhs h
  have hraw : ¬(mode=checkMode ∧ bits≤rhs) := fun e => hc ⟨e.1,(checked_count bits rhs).mp e.2⟩
  rw [left_route mode bits s lhs rhs fault h,if_neg hraw]
  dsimp only
  refine ⟨left_bound bits a n h hn,?_,?_,rfl⟩
  · rw [left_rank bits a n h hn,hnr]
    change ((narrowed bits lhs).toNat*2^(rhs.toNat%bits.toNat))%W bits=_
    rw [narrow_rank bits lhs h,Nat.mod_mul_mod]
  · have he := left_decoded bits s a n h hb hn
    rw [hnr] at he
    exact he

theorem right_arithmetic (mode : UInt32) (bits : UInt64) (s : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits)
    (hc : ¬(mode=checkMode ∧ bits.toNat≤rhs.toNat)) :
    let a := narrowed bits lhs
    let n := rhs.toNat%bits.toNat
    let out := word shrOp mode bits s lhs rhs fault
    out.1.toNat<W bits ∧
      out.1.toNat=a.toNat/2^n + (if hasSign bits s a then W bits-2^(bits.toNat-n) else 0) ∧
      decode bits s out.1=decode bits s a/(2^n : Nat) ∧ out.2=fault := by
  let a := narrowed bits lhs
  let n := shiftCount bits rhs
  have hb := narrow_bound bits lhs h
  have hn := count_bound bits rhs h
  have hnr := count_rank bits rhs h
  have hraw : ¬(mode=checkMode ∧ bits≤rhs) := fun e => hc ⟨e.1,(checked_count bits rhs).mp e.2⟩
  rw [right_route mode bits s lhs rhs fault h,if_neg hraw]
  dsimp only
  refine ⟨right_bound bits s a n h hb hn,?_,?_,rfl⟩
  · have he := right_rank bits s a n h hb hn
    rw [hnr] at he
    exact he
  · have he := right_decoded bits s a n h hb hn
    rw [hnr] at he
    exact he

-- Concrete actual emitted scalar shift controls.
example : word 5 0 1 false 1 0 7 = (1,7) := by decide
example : word 5 1 1 false 1 0 7 = (1,7) := by decide
example : word 5 2 1 false 1 0 7 = (1,7) := by decide
example : word 5 0 1 true 1 0 7 = (1,7) := by decide
example : word 5 1 1 true 1 0 7 = (1,7) := by decide
example : word 5 2 1 true 1 0 7 = (1,7) := by decide
example : word 6 0 1 false 1 0 7 = (1,7) := by decide
example : word 6 1 1 false 1 0 7 = (1,7) := by decide
example : word 6 2 1 false 1 0 7 = (1,7) := by decide
example : word 6 0 1 true 1 0 7 = (1,7) := by decide
example : word 6 1 1 true 1 0 7 = (1,7) := by decide
example : word 6 2 1 true 1 0 7 = (1,7) := by decide
example : word 5 0 1 false 1 1 7 = (1,7) := by decide
example : word 5 1 1 false 1 1 7 = (1,7) := by decide
example : word 5 2 1 false 1 1 7 = (0,2) := by decide
example : word 5 0 1 true 1 1 7 = (1,7) := by decide
example : word 5 1 1 true 1 1 7 = (1,7) := by decide
example : word 5 2 1 true 1 1 7 = (0,2) := by decide
example : word 6 0 1 false 1 1 7 = (1,7) := by decide
example : word 6 1 1 false 1 1 7 = (1,7) := by decide
example : word 6 2 1 false 1 1 7 = (0,2) := by decide
example : word 6 0 1 true 1 1 7 = (1,7) := by decide
example : word 6 1 1 true 1 1 7 = (1,7) := by decide
example : word 6 2 1 true 1 1 7 = (0,2) := by decide
example : word 5 0 1 false 1 2 7 = (1,7) := by decide
example : word 5 1 1 false 1 2 7 = (1,7) := by decide
example : word 5 2 1 false 1 2 7 = (0,2) := by decide
example : word 5 0 1 true 1 2 7 = (1,7) := by decide
example : word 5 1 1 true 1 2 7 = (1,7) := by decide
example : word 5 2 1 true 1 2 7 = (0,2) := by decide
example : word 6 0 1 false 1 2 7 = (1,7) := by decide
example : word 6 1 1 false 1 2 7 = (1,7) := by decide
example : word 6 2 1 false 1 2 7 = (0,2) := by decide
example : word 6 0 1 true 1 2 7 = (1,7) := by decide
example : word 6 1 1 true 1 2 7 = (1,7) := by decide
example : word 6 2 1 true 1 2 7 = (0,2) := by decide
example : word 5 0 1 false 1 18446744073709551615 7 = (1,7) := by decide
example : word 5 1 1 false 1 18446744073709551615 7 = (1,7) := by decide
example : word 5 2 1 false 1 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 1 true 1 18446744073709551615 7 = (1,7) := by decide
example : word 5 1 1 true 1 18446744073709551615 7 = (1,7) := by decide
example : word 5 2 1 true 1 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 1 false 1 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 1 false 1 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 1 false 1 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 1 true 1 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 1 true 1 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 1 true 1 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 1 false 3 0 7 = (1,7) := by decide
example : word 5 1 1 false 3 0 7 = (1,7) := by decide
example : word 5 2 1 false 3 0 7 = (1,7) := by decide
example : word 5 0 1 true 3 0 7 = (1,7) := by decide
example : word 5 1 1 true 3 0 7 = (1,7) := by decide
example : word 5 2 1 true 3 0 7 = (1,7) := by decide
example : word 6 0 1 false 3 0 7 = (1,7) := by decide
example : word 6 1 1 false 3 0 7 = (1,7) := by decide
example : word 6 2 1 false 3 0 7 = (1,7) := by decide
example : word 6 0 1 true 3 0 7 = (1,7) := by decide
example : word 6 1 1 true 3 0 7 = (1,7) := by decide
example : word 6 2 1 true 3 0 7 = (1,7) := by decide
example : word 5 0 1 false 0 1 7 = (0,7) := by decide
example : word 5 1 1 false 0 1 7 = (0,7) := by decide
example : word 5 2 1 false 0 1 7 = (0,2) := by decide
example : word 5 0 1 true 0 1 7 = (0,7) := by decide
example : word 5 1 1 true 0 1 7 = (0,7) := by decide
example : word 5 2 1 true 0 1 7 = (0,2) := by decide
example : word 6 0 1 false 0 1 7 = (0,7) := by decide
example : word 6 1 1 false 0 1 7 = (0,7) := by decide
example : word 6 2 1 false 0 1 7 = (0,2) := by decide
example : word 6 0 1 true 0 1 7 = (0,7) := by decide
example : word 6 1 1 true 0 1 7 = (0,7) := by decide
example : word 6 2 1 true 0 1 7 = (0,2) := by decide
example : word 5 0 1 false 3 1 7 = (1,7) := by decide
example : word 5 1 1 false 3 1 7 = (1,7) := by decide
example : word 5 2 1 false 3 1 7 = (0,2) := by decide
example : word 5 0 1 true 3 1 7 = (1,7) := by decide
example : word 5 1 1 true 3 1 7 = (1,7) := by decide
example : word 5 2 1 true 3 1 7 = (0,2) := by decide
example : word 6 0 1 false 3 1 7 = (1,7) := by decide
example : word 6 1 1 false 3 1 7 = (1,7) := by decide
example : word 6 2 1 false 3 1 7 = (0,2) := by decide
example : word 6 0 1 true 3 1 7 = (1,7) := by decide
example : word 6 1 1 true 3 1 7 = (1,7) := by decide
example : word 6 2 1 true 3 1 7 = (0,2) := by decide
example : word 5 0 2 false 2 0 7 = (2,7) := by decide
example : word 5 1 2 false 2 0 7 = (2,7) := by decide
example : word 5 2 2 false 2 0 7 = (2,7) := by decide
example : word 5 0 2 true 2 0 7 = (2,7) := by decide
example : word 5 1 2 true 2 0 7 = (2,7) := by decide
example : word 5 2 2 true 2 0 7 = (2,7) := by decide
example : word 6 0 2 false 2 0 7 = (2,7) := by decide
example : word 6 1 2 false 2 0 7 = (2,7) := by decide
example : word 6 2 2 false 2 0 7 = (2,7) := by decide
example : word 6 0 2 true 2 0 7 = (2,7) := by decide
example : word 6 1 2 true 2 0 7 = (2,7) := by decide
example : word 6 2 2 true 2 0 7 = (2,7) := by decide
example : word 5 0 2 false 2 1 7 = (0,7) := by decide
example : word 5 1 2 false 2 1 7 = (0,7) := by decide
example : word 5 2 2 false 2 1 7 = (0,7) := by decide
example : word 5 0 2 true 2 1 7 = (0,7) := by decide
example : word 5 1 2 true 2 1 7 = (0,7) := by decide
example : word 5 2 2 true 2 1 7 = (0,7) := by decide
example : word 6 0 2 false 2 1 7 = (1,7) := by decide
example : word 6 1 2 false 2 1 7 = (1,7) := by decide
example : word 6 2 2 false 2 1 7 = (1,7) := by decide
example : word 6 0 2 true 2 1 7 = (3,7) := by decide
example : word 6 1 2 true 2 1 7 = (3,7) := by decide
example : word 6 2 2 true 2 1 7 = (3,7) := by decide
example : word 5 0 2 false 3 1 7 = (2,7) := by decide
example : word 5 1 2 false 3 1 7 = (2,7) := by decide
example : word 5 2 2 false 3 1 7 = (2,7) := by decide
example : word 5 0 2 true 3 1 7 = (2,7) := by decide
example : word 5 1 2 true 3 1 7 = (2,7) := by decide
example : word 5 2 2 true 3 1 7 = (2,7) := by decide
example : word 6 0 2 false 3 1 7 = (1,7) := by decide
example : word 6 1 2 false 3 1 7 = (1,7) := by decide
example : word 6 2 2 false 3 1 7 = (1,7) := by decide
example : word 6 0 2 true 3 1 7 = (3,7) := by decide
example : word 6 1 2 true 3 1 7 = (3,7) := by decide
example : word 6 2 2 true 3 1 7 = (3,7) := by decide
example : word 5 0 2 false 1 1 7 = (2,7) := by decide
example : word 5 1 2 false 1 1 7 = (2,7) := by decide
example : word 5 2 2 false 1 1 7 = (2,7) := by decide
example : word 5 0 2 true 1 1 7 = (2,7) := by decide
example : word 5 1 2 true 1 1 7 = (2,7) := by decide
example : word 5 2 2 true 1 1 7 = (2,7) := by decide
example : word 6 0 2 false 1 1 7 = (0,7) := by decide
example : word 6 1 2 false 1 1 7 = (0,7) := by decide
example : word 6 2 2 false 1 1 7 = (0,7) := by decide
example : word 6 0 2 true 1 1 7 = (0,7) := by decide
example : word 6 1 2 true 1 1 7 = (0,7) := by decide
example : word 6 2 2 true 1 1 7 = (0,7) := by decide
example : word 5 0 2 false 2 2 7 = (2,7) := by decide
example : word 5 1 2 false 2 2 7 = (2,7) := by decide
example : word 5 2 2 false 2 2 7 = (0,2) := by decide
example : word 5 0 2 true 2 2 7 = (2,7) := by decide
example : word 5 1 2 true 2 2 7 = (2,7) := by decide
example : word 5 2 2 true 2 2 7 = (0,2) := by decide
example : word 6 0 2 false 2 2 7 = (2,7) := by decide
example : word 6 1 2 false 2 2 7 = (2,7) := by decide
example : word 6 2 2 false 2 2 7 = (0,2) := by decide
example : word 6 0 2 true 2 2 7 = (2,7) := by decide
example : word 6 1 2 true 2 2 7 = (2,7) := by decide
example : word 6 2 2 true 2 2 7 = (0,2) := by decide
example : word 5 0 2 false 2 3 7 = (0,7) := by decide
example : word 5 1 2 false 2 3 7 = (0,7) := by decide
example : word 5 2 2 false 2 3 7 = (0,2) := by decide
example : word 5 0 2 true 2 3 7 = (0,7) := by decide
example : word 5 1 2 true 2 3 7 = (0,7) := by decide
example : word 5 2 2 true 2 3 7 = (0,2) := by decide
example : word 6 0 2 false 2 3 7 = (1,7) := by decide
example : word 6 1 2 false 2 3 7 = (1,7) := by decide
example : word 6 2 2 false 2 3 7 = (0,2) := by decide
example : word 6 0 2 true 2 3 7 = (3,7) := by decide
example : word 6 1 2 true 2 3 7 = (3,7) := by decide
example : word 6 2 2 true 2 3 7 = (0,2) := by decide
example : word 5 0 2 false 3 18446744073709551615 7 = (2,7) := by decide
example : word 5 1 2 false 3 18446744073709551615 7 = (2,7) := by decide
example : word 5 2 2 false 3 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 2 true 3 18446744073709551615 7 = (2,7) := by decide
example : word 5 1 2 true 3 18446744073709551615 7 = (2,7) := by decide
example : word 5 2 2 true 3 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 2 false 3 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 2 false 3 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 2 false 3 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 2 true 3 18446744073709551615 7 = (3,7) := by decide
example : word 6 1 2 true 3 18446744073709551615 7 = (3,7) := by decide
example : word 6 2 2 true 3 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 2 false 7 1 7 = (2,7) := by decide
example : word 5 1 2 false 7 1 7 = (2,7) := by decide
example : word 5 2 2 false 7 1 7 = (2,7) := by decide
example : word 5 0 2 true 7 1 7 = (2,7) := by decide
example : word 5 1 2 true 7 1 7 = (2,7) := by decide
example : word 5 2 2 true 7 1 7 = (2,7) := by decide
example : word 6 0 2 false 7 1 7 = (1,7) := by decide
example : word 6 1 2 false 7 1 7 = (1,7) := by decide
example : word 6 2 2 false 7 1 7 = (1,7) := by decide
example : word 6 0 2 true 7 1 7 = (3,7) := by decide
example : word 6 1 2 true 7 1 7 = (3,7) := by decide
example : word 6 2 2 true 7 1 7 = (3,7) := by decide
example : word 5 0 2 false 3 3 7 = (2,7) := by decide
example : word 5 1 2 false 3 3 7 = (2,7) := by decide
example : word 5 2 2 false 3 3 7 = (0,2) := by decide
example : word 5 0 2 true 3 3 7 = (2,7) := by decide
example : word 5 1 2 true 3 3 7 = (2,7) := by decide
example : word 5 2 2 true 3 3 7 = (0,2) := by decide
example : word 6 0 2 false 3 3 7 = (1,7) := by decide
example : word 6 1 2 false 3 3 7 = (1,7) := by decide
example : word 6 2 2 false 3 3 7 = (0,2) := by decide
example : word 6 0 2 true 3 3 7 = (3,7) := by decide
example : word 6 1 2 true 3 3 7 = (3,7) := by decide
example : word 6 2 2 true 3 3 7 = (0,2) := by decide
example : word 5 0 4 false 8 0 7 = (8,7) := by decide
example : word 5 1 4 false 8 0 7 = (8,7) := by decide
example : word 5 2 4 false 8 0 7 = (8,7) := by decide
example : word 5 0 4 true 8 0 7 = (8,7) := by decide
example : word 5 1 4 true 8 0 7 = (8,7) := by decide
example : word 5 2 4 true 8 0 7 = (8,7) := by decide
example : word 6 0 4 false 8 0 7 = (8,7) := by decide
example : word 6 1 4 false 8 0 7 = (8,7) := by decide
example : word 6 2 4 false 8 0 7 = (8,7) := by decide
example : word 6 0 4 true 8 0 7 = (8,7) := by decide
example : word 6 1 4 true 8 0 7 = (8,7) := by decide
example : word 6 2 4 true 8 0 7 = (8,7) := by decide
example : word 5 0 4 false 8 1 7 = (0,7) := by decide
example : word 5 1 4 false 8 1 7 = (0,7) := by decide
example : word 5 2 4 false 8 1 7 = (0,7) := by decide
example : word 5 0 4 true 8 1 7 = (0,7) := by decide
example : word 5 1 4 true 8 1 7 = (0,7) := by decide
example : word 5 2 4 true 8 1 7 = (0,7) := by decide
example : word 6 0 4 false 8 1 7 = (4,7) := by decide
example : word 6 1 4 false 8 1 7 = (4,7) := by decide
example : word 6 2 4 false 8 1 7 = (4,7) := by decide
example : word 6 0 4 true 8 1 7 = (12,7) := by decide
example : word 6 1 4 true 8 1 7 = (12,7) := by decide
example : word 6 2 4 true 8 1 7 = (12,7) := by decide
example : word 5 0 4 false 15 3 7 = (8,7) := by decide
example : word 5 1 4 false 15 3 7 = (8,7) := by decide
example : word 5 2 4 false 15 3 7 = (8,7) := by decide
example : word 5 0 4 true 15 3 7 = (8,7) := by decide
example : word 5 1 4 true 15 3 7 = (8,7) := by decide
example : word 5 2 4 true 15 3 7 = (8,7) := by decide
example : word 6 0 4 false 15 3 7 = (1,7) := by decide
example : word 6 1 4 false 15 3 7 = (1,7) := by decide
example : word 6 2 4 false 15 3 7 = (1,7) := by decide
example : word 6 0 4 true 15 3 7 = (15,7) := by decide
example : word 6 1 4 true 15 3 7 = (15,7) := by decide
example : word 6 2 4 true 15 3 7 = (15,7) := by decide
example : word 5 0 4 false 1 3 7 = (8,7) := by decide
example : word 5 1 4 false 1 3 7 = (8,7) := by decide
example : word 5 2 4 false 1 3 7 = (8,7) := by decide
example : word 5 0 4 true 1 3 7 = (8,7) := by decide
example : word 5 1 4 true 1 3 7 = (8,7) := by decide
example : word 5 2 4 true 1 3 7 = (8,7) := by decide
example : word 6 0 4 false 1 3 7 = (0,7) := by decide
example : word 6 1 4 false 1 3 7 = (0,7) := by decide
example : word 6 2 4 false 1 3 7 = (0,7) := by decide
example : word 6 0 4 true 1 3 7 = (0,7) := by decide
example : word 6 1 4 true 1 3 7 = (0,7) := by decide
example : word 6 2 4 true 1 3 7 = (0,7) := by decide
example : word 5 0 4 false 8 4 7 = (8,7) := by decide
example : word 5 1 4 false 8 4 7 = (8,7) := by decide
example : word 5 2 4 false 8 4 7 = (0,2) := by decide
example : word 5 0 4 true 8 4 7 = (8,7) := by decide
example : word 5 1 4 true 8 4 7 = (8,7) := by decide
example : word 5 2 4 true 8 4 7 = (0,2) := by decide
example : word 6 0 4 false 8 4 7 = (8,7) := by decide
example : word 6 1 4 false 8 4 7 = (8,7) := by decide
example : word 6 2 4 false 8 4 7 = (0,2) := by decide
example : word 6 0 4 true 8 4 7 = (8,7) := by decide
example : word 6 1 4 true 8 4 7 = (8,7) := by decide
example : word 6 2 4 true 8 4 7 = (0,2) := by decide
example : word 5 0 4 false 8 5 7 = (0,7) := by decide
example : word 5 1 4 false 8 5 7 = (0,7) := by decide
example : word 5 2 4 false 8 5 7 = (0,2) := by decide
example : word 5 0 4 true 8 5 7 = (0,7) := by decide
example : word 5 1 4 true 8 5 7 = (0,7) := by decide
example : word 5 2 4 true 8 5 7 = (0,2) := by decide
example : word 6 0 4 false 8 5 7 = (4,7) := by decide
example : word 6 1 4 false 8 5 7 = (4,7) := by decide
example : word 6 2 4 false 8 5 7 = (0,2) := by decide
example : word 6 0 4 true 8 5 7 = (12,7) := by decide
example : word 6 1 4 true 8 5 7 = (12,7) := by decide
example : word 6 2 4 true 8 5 7 = (0,2) := by decide
example : word 5 0 4 false 15 18446744073709551615 7 = (8,7) := by decide
example : word 5 1 4 false 15 18446744073709551615 7 = (8,7) := by decide
example : word 5 2 4 false 15 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 4 true 15 18446744073709551615 7 = (8,7) := by decide
example : word 5 1 4 true 15 18446744073709551615 7 = (8,7) := by decide
example : word 5 2 4 true 15 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 4 false 15 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 4 false 15 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 4 false 15 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 4 true 15 18446744073709551615 7 = (15,7) := by decide
example : word 6 1 4 true 15 18446744073709551615 7 = (15,7) := by decide
example : word 6 2 4 true 15 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 4 false 31 3 7 = (8,7) := by decide
example : word 5 1 4 false 31 3 7 = (8,7) := by decide
example : word 5 2 4 false 31 3 7 = (8,7) := by decide
example : word 5 0 4 true 31 3 7 = (8,7) := by decide
example : word 5 1 4 true 31 3 7 = (8,7) := by decide
example : word 5 2 4 true 31 3 7 = (8,7) := by decide
example : word 6 0 4 false 31 3 7 = (1,7) := by decide
example : word 6 1 4 false 31 3 7 = (1,7) := by decide
example : word 6 2 4 false 31 3 7 = (1,7) := by decide
example : word 6 0 4 true 31 3 7 = (15,7) := by decide
example : word 6 1 4 true 31 3 7 = (15,7) := by decide
example : word 6 2 4 true 31 3 7 = (15,7) := by decide
example : word 5 0 4 false 7 1 7 = (14,7) := by decide
example : word 5 1 4 false 7 1 7 = (14,7) := by decide
example : word 5 2 4 false 7 1 7 = (14,7) := by decide
example : word 5 0 4 true 7 1 7 = (14,7) := by decide
example : word 5 1 4 true 7 1 7 = (14,7) := by decide
example : word 5 2 4 true 7 1 7 = (14,7) := by decide
example : word 6 0 4 false 7 1 7 = (3,7) := by decide
example : word 6 1 4 false 7 1 7 = (3,7) := by decide
example : word 6 2 4 false 7 1 7 = (3,7) := by decide
example : word 6 0 4 true 7 1 7 = (3,7) := by decide
example : word 6 1 4 true 7 1 7 = (3,7) := by decide
example : word 6 2 4 true 7 1 7 = (3,7) := by decide
example : word 5 0 4 false 3 7 7 = (8,7) := by decide
example : word 5 1 4 false 3 7 7 = (8,7) := by decide
example : word 5 2 4 false 3 7 7 = (0,2) := by decide
example : word 5 0 4 true 3 7 7 = (8,7) := by decide
example : word 5 1 4 true 3 7 7 = (8,7) := by decide
example : word 5 2 4 true 3 7 7 = (0,2) := by decide
example : word 6 0 4 false 3 7 7 = (0,7) := by decide
example : word 6 1 4 false 3 7 7 = (0,7) := by decide
example : word 6 2 4 false 3 7 7 = (0,2) := by decide
example : word 6 0 4 true 3 7 7 = (0,7) := by decide
example : word 6 1 4 true 3 7 7 = (0,7) := by decide
example : word 6 2 4 true 3 7 7 = (0,2) := by decide
example : word 5 0 8 false 128 0 7 = (128,7) := by decide
example : word 5 1 8 false 128 0 7 = (128,7) := by decide
example : word 5 2 8 false 128 0 7 = (128,7) := by decide
example : word 5 0 8 true 128 0 7 = (128,7) := by decide
example : word 5 1 8 true 128 0 7 = (128,7) := by decide
example : word 5 2 8 true 128 0 7 = (128,7) := by decide
example : word 6 0 8 false 128 0 7 = (128,7) := by decide
example : word 6 1 8 false 128 0 7 = (128,7) := by decide
example : word 6 2 8 false 128 0 7 = (128,7) := by decide
example : word 6 0 8 true 128 0 7 = (128,7) := by decide
example : word 6 1 8 true 128 0 7 = (128,7) := by decide
example : word 6 2 8 true 128 0 7 = (128,7) := by decide
example : word 5 0 8 false 128 1 7 = (0,7) := by decide
example : word 5 1 8 false 128 1 7 = (0,7) := by decide
example : word 5 2 8 false 128 1 7 = (0,7) := by decide
example : word 5 0 8 true 128 1 7 = (0,7) := by decide
example : word 5 1 8 true 128 1 7 = (0,7) := by decide
example : word 5 2 8 true 128 1 7 = (0,7) := by decide
example : word 6 0 8 false 128 1 7 = (64,7) := by decide
example : word 6 1 8 false 128 1 7 = (64,7) := by decide
example : word 6 2 8 false 128 1 7 = (64,7) := by decide
example : word 6 0 8 true 128 1 7 = (192,7) := by decide
example : word 6 1 8 true 128 1 7 = (192,7) := by decide
example : word 6 2 8 true 128 1 7 = (192,7) := by decide
example : word 5 0 8 false 255 7 7 = (128,7) := by decide
example : word 5 1 8 false 255 7 7 = (128,7) := by decide
example : word 5 2 8 false 255 7 7 = (128,7) := by decide
example : word 5 0 8 true 255 7 7 = (128,7) := by decide
example : word 5 1 8 true 255 7 7 = (128,7) := by decide
example : word 5 2 8 true 255 7 7 = (128,7) := by decide
example : word 6 0 8 false 255 7 7 = (1,7) := by decide
example : word 6 1 8 false 255 7 7 = (1,7) := by decide
example : word 6 2 8 false 255 7 7 = (1,7) := by decide
example : word 6 0 8 true 255 7 7 = (255,7) := by decide
example : word 6 1 8 true 255 7 7 = (255,7) := by decide
example : word 6 2 8 true 255 7 7 = (255,7) := by decide
example : word 5 0 8 false 1 7 7 = (128,7) := by decide
example : word 5 1 8 false 1 7 7 = (128,7) := by decide
example : word 5 2 8 false 1 7 7 = (128,7) := by decide
example : word 5 0 8 true 1 7 7 = (128,7) := by decide
example : word 5 1 8 true 1 7 7 = (128,7) := by decide
example : word 5 2 8 true 1 7 7 = (128,7) := by decide
example : word 6 0 8 false 1 7 7 = (0,7) := by decide
example : word 6 1 8 false 1 7 7 = (0,7) := by decide
example : word 6 2 8 false 1 7 7 = (0,7) := by decide
example : word 6 0 8 true 1 7 7 = (0,7) := by decide
example : word 6 1 8 true 1 7 7 = (0,7) := by decide
example : word 6 2 8 true 1 7 7 = (0,7) := by decide
example : word 5 0 8 false 128 8 7 = (128,7) := by decide
example : word 5 1 8 false 128 8 7 = (128,7) := by decide
example : word 5 2 8 false 128 8 7 = (0,2) := by decide
example : word 5 0 8 true 128 8 7 = (128,7) := by decide
example : word 5 1 8 true 128 8 7 = (128,7) := by decide
example : word 5 2 8 true 128 8 7 = (0,2) := by decide
example : word 6 0 8 false 128 8 7 = (128,7) := by decide
example : word 6 1 8 false 128 8 7 = (128,7) := by decide
example : word 6 2 8 false 128 8 7 = (0,2) := by decide
example : word 6 0 8 true 128 8 7 = (128,7) := by decide
example : word 6 1 8 true 128 8 7 = (128,7) := by decide
example : word 6 2 8 true 128 8 7 = (0,2) := by decide
example : word 5 0 8 false 128 9 7 = (0,7) := by decide
example : word 5 1 8 false 128 9 7 = (0,7) := by decide
example : word 5 2 8 false 128 9 7 = (0,2) := by decide
example : word 5 0 8 true 128 9 7 = (0,7) := by decide
example : word 5 1 8 true 128 9 7 = (0,7) := by decide
example : word 5 2 8 true 128 9 7 = (0,2) := by decide
example : word 6 0 8 false 128 9 7 = (64,7) := by decide
example : word 6 1 8 false 128 9 7 = (64,7) := by decide
example : word 6 2 8 false 128 9 7 = (0,2) := by decide
example : word 6 0 8 true 128 9 7 = (192,7) := by decide
example : word 6 1 8 true 128 9 7 = (192,7) := by decide
example : word 6 2 8 true 128 9 7 = (0,2) := by decide
example : word 5 0 8 false 255 18446744073709551615 7 = (128,7) := by decide
example : word 5 1 8 false 255 18446744073709551615 7 = (128,7) := by decide
example : word 5 2 8 false 255 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 8 true 255 18446744073709551615 7 = (128,7) := by decide
example : word 5 1 8 true 255 18446744073709551615 7 = (128,7) := by decide
example : word 5 2 8 true 255 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 8 false 255 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 8 false 255 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 8 false 255 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 8 true 255 18446744073709551615 7 = (255,7) := by decide
example : word 6 1 8 true 255 18446744073709551615 7 = (255,7) := by decide
example : word 6 2 8 true 255 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 8 false 511 7 7 = (128,7) := by decide
example : word 5 1 8 false 511 7 7 = (128,7) := by decide
example : word 5 2 8 false 511 7 7 = (128,7) := by decide
example : word 5 0 8 true 511 7 7 = (128,7) := by decide
example : word 5 1 8 true 511 7 7 = (128,7) := by decide
example : word 5 2 8 true 511 7 7 = (128,7) := by decide
example : word 6 0 8 false 511 7 7 = (1,7) := by decide
example : word 6 1 8 false 511 7 7 = (1,7) := by decide
example : word 6 2 8 false 511 7 7 = (1,7) := by decide
example : word 6 0 8 true 511 7 7 = (255,7) := by decide
example : word 6 1 8 true 511 7 7 = (255,7) := by decide
example : word 6 2 8 true 511 7 7 = (255,7) := by decide
example : word 5 0 8 false 127 1 7 = (254,7) := by decide
example : word 5 1 8 false 127 1 7 = (254,7) := by decide
example : word 5 2 8 false 127 1 7 = (254,7) := by decide
example : word 5 0 8 true 127 1 7 = (254,7) := by decide
example : word 5 1 8 true 127 1 7 = (254,7) := by decide
example : word 5 2 8 true 127 1 7 = (254,7) := by decide
example : word 6 0 8 false 127 1 7 = (63,7) := by decide
example : word 6 1 8 false 127 1 7 = (63,7) := by decide
example : word 6 2 8 false 127 1 7 = (63,7) := by decide
example : word 6 0 8 true 127 1 7 = (63,7) := by decide
example : word 6 1 8 true 127 1 7 = (63,7) := by decide
example : word 6 2 8 true 127 1 7 = (63,7) := by decide
example : word 5 0 8 false 3 15 7 = (128,7) := by decide
example : word 5 1 8 false 3 15 7 = (128,7) := by decide
example : word 5 2 8 false 3 15 7 = (0,2) := by decide
example : word 5 0 8 true 3 15 7 = (128,7) := by decide
example : word 5 1 8 true 3 15 7 = (128,7) := by decide
example : word 5 2 8 true 3 15 7 = (0,2) := by decide
example : word 6 0 8 false 3 15 7 = (0,7) := by decide
example : word 6 1 8 false 3 15 7 = (0,7) := by decide
example : word 6 2 8 false 3 15 7 = (0,2) := by decide
example : word 6 0 8 true 3 15 7 = (0,7) := by decide
example : word 6 1 8 true 3 15 7 = (0,7) := by decide
example : word 6 2 8 true 3 15 7 = (0,2) := by decide
example : word 5 0 16 false 32768 0 7 = (32768,7) := by decide
example : word 5 1 16 false 32768 0 7 = (32768,7) := by decide
example : word 5 2 16 false 32768 0 7 = (32768,7) := by decide
example : word 5 0 16 true 32768 0 7 = (32768,7) := by decide
example : word 5 1 16 true 32768 0 7 = (32768,7) := by decide
example : word 5 2 16 true 32768 0 7 = (32768,7) := by decide
example : word 6 0 16 false 32768 0 7 = (32768,7) := by decide
example : word 6 1 16 false 32768 0 7 = (32768,7) := by decide
example : word 6 2 16 false 32768 0 7 = (32768,7) := by decide
example : word 6 0 16 true 32768 0 7 = (32768,7) := by decide
example : word 6 1 16 true 32768 0 7 = (32768,7) := by decide
example : word 6 2 16 true 32768 0 7 = (32768,7) := by decide
example : word 5 0 16 false 32768 1 7 = (0,7) := by decide
example : word 5 1 16 false 32768 1 7 = (0,7) := by decide
example : word 5 2 16 false 32768 1 7 = (0,7) := by decide
example : word 5 0 16 true 32768 1 7 = (0,7) := by decide
example : word 5 1 16 true 32768 1 7 = (0,7) := by decide
example : word 5 2 16 true 32768 1 7 = (0,7) := by decide
example : word 6 0 16 false 32768 1 7 = (16384,7) := by decide
example : word 6 1 16 false 32768 1 7 = (16384,7) := by decide
example : word 6 2 16 false 32768 1 7 = (16384,7) := by decide
example : word 6 0 16 true 32768 1 7 = (49152,7) := by decide
example : word 6 1 16 true 32768 1 7 = (49152,7) := by decide
example : word 6 2 16 true 32768 1 7 = (49152,7) := by decide
example : word 5 0 16 false 65535 15 7 = (32768,7) := by decide
example : word 5 1 16 false 65535 15 7 = (32768,7) := by decide
example : word 5 2 16 false 65535 15 7 = (32768,7) := by decide
example : word 5 0 16 true 65535 15 7 = (32768,7) := by decide
example : word 5 1 16 true 65535 15 7 = (32768,7) := by decide
example : word 5 2 16 true 65535 15 7 = (32768,7) := by decide
example : word 6 0 16 false 65535 15 7 = (1,7) := by decide
example : word 6 1 16 false 65535 15 7 = (1,7) := by decide
example : word 6 2 16 false 65535 15 7 = (1,7) := by decide
example : word 6 0 16 true 65535 15 7 = (65535,7) := by decide
example : word 6 1 16 true 65535 15 7 = (65535,7) := by decide
example : word 6 2 16 true 65535 15 7 = (65535,7) := by decide
example : word 5 0 16 false 1 15 7 = (32768,7) := by decide
example : word 5 1 16 false 1 15 7 = (32768,7) := by decide
example : word 5 2 16 false 1 15 7 = (32768,7) := by decide
example : word 5 0 16 true 1 15 7 = (32768,7) := by decide
example : word 5 1 16 true 1 15 7 = (32768,7) := by decide
example : word 5 2 16 true 1 15 7 = (32768,7) := by decide
example : word 6 0 16 false 1 15 7 = (0,7) := by decide
example : word 6 1 16 false 1 15 7 = (0,7) := by decide
example : word 6 2 16 false 1 15 7 = (0,7) := by decide
example : word 6 0 16 true 1 15 7 = (0,7) := by decide
example : word 6 1 16 true 1 15 7 = (0,7) := by decide
example : word 6 2 16 true 1 15 7 = (0,7) := by decide
example : word 5 0 16 false 32768 16 7 = (32768,7) := by decide
example : word 5 1 16 false 32768 16 7 = (32768,7) := by decide
example : word 5 2 16 false 32768 16 7 = (0,2) := by decide
example : word 5 0 16 true 32768 16 7 = (32768,7) := by decide
example : word 5 1 16 true 32768 16 7 = (32768,7) := by decide
example : word 5 2 16 true 32768 16 7 = (0,2) := by decide
example : word 6 0 16 false 32768 16 7 = (32768,7) := by decide
example : word 6 1 16 false 32768 16 7 = (32768,7) := by decide
example : word 6 2 16 false 32768 16 7 = (0,2) := by decide
example : word 6 0 16 true 32768 16 7 = (32768,7) := by decide
example : word 6 1 16 true 32768 16 7 = (32768,7) := by decide
example : word 6 2 16 true 32768 16 7 = (0,2) := by decide
example : word 5 0 16 false 32768 17 7 = (0,7) := by decide
example : word 5 1 16 false 32768 17 7 = (0,7) := by decide
example : word 5 2 16 false 32768 17 7 = (0,2) := by decide
example : word 5 0 16 true 32768 17 7 = (0,7) := by decide
example : word 5 1 16 true 32768 17 7 = (0,7) := by decide
example : word 5 2 16 true 32768 17 7 = (0,2) := by decide
example : word 6 0 16 false 32768 17 7 = (16384,7) := by decide
example : word 6 1 16 false 32768 17 7 = (16384,7) := by decide
example : word 6 2 16 false 32768 17 7 = (0,2) := by decide
example : word 6 0 16 true 32768 17 7 = (49152,7) := by decide
example : word 6 1 16 true 32768 17 7 = (49152,7) := by decide
example : word 6 2 16 true 32768 17 7 = (0,2) := by decide
example : word 5 0 16 false 65535 18446744073709551615 7 = (32768,7) := by decide
example : word 5 1 16 false 65535 18446744073709551615 7 = (32768,7) := by decide
example : word 5 2 16 false 65535 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 16 true 65535 18446744073709551615 7 = (32768,7) := by decide
example : word 5 1 16 true 65535 18446744073709551615 7 = (32768,7) := by decide
example : word 5 2 16 true 65535 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 16 false 65535 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 16 false 65535 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 16 false 65535 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 16 true 65535 18446744073709551615 7 = (65535,7) := by decide
example : word 6 1 16 true 65535 18446744073709551615 7 = (65535,7) := by decide
example : word 6 2 16 true 65535 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 16 false 131071 15 7 = (32768,7) := by decide
example : word 5 1 16 false 131071 15 7 = (32768,7) := by decide
example : word 5 2 16 false 131071 15 7 = (32768,7) := by decide
example : word 5 0 16 true 131071 15 7 = (32768,7) := by decide
example : word 5 1 16 true 131071 15 7 = (32768,7) := by decide
example : word 5 2 16 true 131071 15 7 = (32768,7) := by decide
example : word 6 0 16 false 131071 15 7 = (1,7) := by decide
example : word 6 1 16 false 131071 15 7 = (1,7) := by decide
example : word 6 2 16 false 131071 15 7 = (1,7) := by decide
example : word 6 0 16 true 131071 15 7 = (65535,7) := by decide
example : word 6 1 16 true 131071 15 7 = (65535,7) := by decide
example : word 6 2 16 true 131071 15 7 = (65535,7) := by decide
example : word 5 0 16 false 32767 1 7 = (65534,7) := by decide
example : word 5 1 16 false 32767 1 7 = (65534,7) := by decide
example : word 5 2 16 false 32767 1 7 = (65534,7) := by decide
example : word 5 0 16 true 32767 1 7 = (65534,7) := by decide
example : word 5 1 16 true 32767 1 7 = (65534,7) := by decide
example : word 5 2 16 true 32767 1 7 = (65534,7) := by decide
example : word 6 0 16 false 32767 1 7 = (16383,7) := by decide
example : word 6 1 16 false 32767 1 7 = (16383,7) := by decide
example : word 6 2 16 false 32767 1 7 = (16383,7) := by decide
example : word 6 0 16 true 32767 1 7 = (16383,7) := by decide
example : word 6 1 16 true 32767 1 7 = (16383,7) := by decide
example : word 6 2 16 true 32767 1 7 = (16383,7) := by decide
example : word 5 0 16 false 3 31 7 = (32768,7) := by decide
example : word 5 1 16 false 3 31 7 = (32768,7) := by decide
example : word 5 2 16 false 3 31 7 = (0,2) := by decide
example : word 5 0 16 true 3 31 7 = (32768,7) := by decide
example : word 5 1 16 true 3 31 7 = (32768,7) := by decide
example : word 5 2 16 true 3 31 7 = (0,2) := by decide
example : word 6 0 16 false 3 31 7 = (0,7) := by decide
example : word 6 1 16 false 3 31 7 = (0,7) := by decide
example : word 6 2 16 false 3 31 7 = (0,2) := by decide
example : word 6 0 16 true 3 31 7 = (0,7) := by decide
example : word 6 1 16 true 3 31 7 = (0,7) := by decide
example : word 6 2 16 true 3 31 7 = (0,2) := by decide
example : word 5 0 32 false 2147483648 0 7 = (2147483648,7) := by decide
example : word 5 1 32 false 2147483648 0 7 = (2147483648,7) := by decide
example : word 5 2 32 false 2147483648 0 7 = (2147483648,7) := by decide
example : word 5 0 32 true 2147483648 0 7 = (2147483648,7) := by decide
example : word 5 1 32 true 2147483648 0 7 = (2147483648,7) := by decide
example : word 5 2 32 true 2147483648 0 7 = (2147483648,7) := by decide
example : word 6 0 32 false 2147483648 0 7 = (2147483648,7) := by decide
example : word 6 1 32 false 2147483648 0 7 = (2147483648,7) := by decide
example : word 6 2 32 false 2147483648 0 7 = (2147483648,7) := by decide
example : word 6 0 32 true 2147483648 0 7 = (2147483648,7) := by decide
example : word 6 1 32 true 2147483648 0 7 = (2147483648,7) := by decide
example : word 6 2 32 true 2147483648 0 7 = (2147483648,7) := by decide
example : word 5 0 32 false 2147483648 1 7 = (0,7) := by decide
example : word 5 1 32 false 2147483648 1 7 = (0,7) := by decide
example : word 5 2 32 false 2147483648 1 7 = (0,7) := by decide
example : word 5 0 32 true 2147483648 1 7 = (0,7) := by decide
example : word 5 1 32 true 2147483648 1 7 = (0,7) := by decide
example : word 5 2 32 true 2147483648 1 7 = (0,7) := by decide
example : word 6 0 32 false 2147483648 1 7 = (1073741824,7) := by decide
example : word 6 1 32 false 2147483648 1 7 = (1073741824,7) := by decide
example : word 6 2 32 false 2147483648 1 7 = (1073741824,7) := by decide
example : word 6 0 32 true 2147483648 1 7 = (3221225472,7) := by decide
example : word 6 1 32 true 2147483648 1 7 = (3221225472,7) := by decide
example : word 6 2 32 true 2147483648 1 7 = (3221225472,7) := by decide
example : word 5 0 32 false 4294967295 31 7 = (2147483648,7) := by decide
example : word 5 1 32 false 4294967295 31 7 = (2147483648,7) := by decide
example : word 5 2 32 false 4294967295 31 7 = (2147483648,7) := by decide
example : word 5 0 32 true 4294967295 31 7 = (2147483648,7) := by decide
example : word 5 1 32 true 4294967295 31 7 = (2147483648,7) := by decide
example : word 5 2 32 true 4294967295 31 7 = (2147483648,7) := by decide
example : word 6 0 32 false 4294967295 31 7 = (1,7) := by decide
example : word 6 1 32 false 4294967295 31 7 = (1,7) := by decide
example : word 6 2 32 false 4294967295 31 7 = (1,7) := by decide
example : word 6 0 32 true 4294967295 31 7 = (4294967295,7) := by decide
example : word 6 1 32 true 4294967295 31 7 = (4294967295,7) := by decide
example : word 6 2 32 true 4294967295 31 7 = (4294967295,7) := by decide
example : word 5 0 32 false 1 31 7 = (2147483648,7) := by decide
example : word 5 1 32 false 1 31 7 = (2147483648,7) := by decide
example : word 5 2 32 false 1 31 7 = (2147483648,7) := by decide
example : word 5 0 32 true 1 31 7 = (2147483648,7) := by decide
example : word 5 1 32 true 1 31 7 = (2147483648,7) := by decide
example : word 5 2 32 true 1 31 7 = (2147483648,7) := by decide
example : word 6 0 32 false 1 31 7 = (0,7) := by decide
example : word 6 1 32 false 1 31 7 = (0,7) := by decide
example : word 6 2 32 false 1 31 7 = (0,7) := by decide
example : word 6 0 32 true 1 31 7 = (0,7) := by decide
example : word 6 1 32 true 1 31 7 = (0,7) := by decide
example : word 6 2 32 true 1 31 7 = (0,7) := by decide
example : word 5 0 32 false 2147483648 32 7 = (2147483648,7) := by decide
example : word 5 1 32 false 2147483648 32 7 = (2147483648,7) := by decide
example : word 5 2 32 false 2147483648 32 7 = (0,2) := by decide
example : word 5 0 32 true 2147483648 32 7 = (2147483648,7) := by decide
example : word 5 1 32 true 2147483648 32 7 = (2147483648,7) := by decide
example : word 5 2 32 true 2147483648 32 7 = (0,2) := by decide
example : word 6 0 32 false 2147483648 32 7 = (2147483648,7) := by decide
example : word 6 1 32 false 2147483648 32 7 = (2147483648,7) := by decide
example : word 6 2 32 false 2147483648 32 7 = (0,2) := by decide
example : word 6 0 32 true 2147483648 32 7 = (2147483648,7) := by decide
example : word 6 1 32 true 2147483648 32 7 = (2147483648,7) := by decide
example : word 6 2 32 true 2147483648 32 7 = (0,2) := by decide
example : word 5 0 32 false 2147483648 33 7 = (0,7) := by decide
example : word 5 1 32 false 2147483648 33 7 = (0,7) := by decide
example : word 5 2 32 false 2147483648 33 7 = (0,2) := by decide
example : word 5 0 32 true 2147483648 33 7 = (0,7) := by decide
example : word 5 1 32 true 2147483648 33 7 = (0,7) := by decide
example : word 5 2 32 true 2147483648 33 7 = (0,2) := by decide
example : word 6 0 32 false 2147483648 33 7 = (1073741824,7) := by decide
example : word 6 1 32 false 2147483648 33 7 = (1073741824,7) := by decide
example : word 6 2 32 false 2147483648 33 7 = (0,2) := by decide
example : word 6 0 32 true 2147483648 33 7 = (3221225472,7) := by decide
example : word 6 1 32 true 2147483648 33 7 = (3221225472,7) := by decide
example : word 6 2 32 true 2147483648 33 7 = (0,2) := by decide
example : word 5 0 32 false 4294967295 18446744073709551615 7 = (2147483648,7) := by decide
example : word 5 1 32 false 4294967295 18446744073709551615 7 = (2147483648,7) := by decide
example : word 5 2 32 false 4294967295 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 32 true 4294967295 18446744073709551615 7 = (2147483648,7) := by decide
example : word 5 1 32 true 4294967295 18446744073709551615 7 = (2147483648,7) := by decide
example : word 5 2 32 true 4294967295 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 32 false 4294967295 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 32 false 4294967295 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 32 false 4294967295 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 32 true 4294967295 18446744073709551615 7 = (4294967295,7) := by decide
example : word 6 1 32 true 4294967295 18446744073709551615 7 = (4294967295,7) := by decide
example : word 6 2 32 true 4294967295 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 32 false 8589934591 31 7 = (2147483648,7) := by decide
example : word 5 1 32 false 8589934591 31 7 = (2147483648,7) := by decide
example : word 5 2 32 false 8589934591 31 7 = (2147483648,7) := by decide
example : word 5 0 32 true 8589934591 31 7 = (2147483648,7) := by decide
example : word 5 1 32 true 8589934591 31 7 = (2147483648,7) := by decide
example : word 5 2 32 true 8589934591 31 7 = (2147483648,7) := by decide
example : word 6 0 32 false 8589934591 31 7 = (1,7) := by decide
example : word 6 1 32 false 8589934591 31 7 = (1,7) := by decide
example : word 6 2 32 false 8589934591 31 7 = (1,7) := by decide
example : word 6 0 32 true 8589934591 31 7 = (4294967295,7) := by decide
example : word 6 1 32 true 8589934591 31 7 = (4294967295,7) := by decide
example : word 6 2 32 true 8589934591 31 7 = (4294967295,7) := by decide
example : word 5 0 32 false 2147483647 1 7 = (4294967294,7) := by decide
example : word 5 1 32 false 2147483647 1 7 = (4294967294,7) := by decide
example : word 5 2 32 false 2147483647 1 7 = (4294967294,7) := by decide
example : word 5 0 32 true 2147483647 1 7 = (4294967294,7) := by decide
example : word 5 1 32 true 2147483647 1 7 = (4294967294,7) := by decide
example : word 5 2 32 true 2147483647 1 7 = (4294967294,7) := by decide
example : word 6 0 32 false 2147483647 1 7 = (1073741823,7) := by decide
example : word 6 1 32 false 2147483647 1 7 = (1073741823,7) := by decide
example : word 6 2 32 false 2147483647 1 7 = (1073741823,7) := by decide
example : word 6 0 32 true 2147483647 1 7 = (1073741823,7) := by decide
example : word 6 1 32 true 2147483647 1 7 = (1073741823,7) := by decide
example : word 6 2 32 true 2147483647 1 7 = (1073741823,7) := by decide
example : word 5 0 32 false 3 63 7 = (2147483648,7) := by decide
example : word 5 1 32 false 3 63 7 = (2147483648,7) := by decide
example : word 5 2 32 false 3 63 7 = (0,2) := by decide
example : word 5 0 32 true 3 63 7 = (2147483648,7) := by decide
example : word 5 1 32 true 3 63 7 = (2147483648,7) := by decide
example : word 5 2 32 true 3 63 7 = (0,2) := by decide
example : word 6 0 32 false 3 63 7 = (0,7) := by decide
example : word 6 1 32 false 3 63 7 = (0,7) := by decide
example : word 6 2 32 false 3 63 7 = (0,2) := by decide
example : word 6 0 32 true 3 63 7 = (0,7) := by decide
example : word 6 1 32 true 3 63 7 = (0,7) := by decide
example : word 6 2 32 true 3 63 7 = (0,2) := by decide
example : word 5 0 64 false 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 false 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 false 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 5 0 64 true 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 true 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 true 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 6 0 64 false 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 6 1 64 false 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 6 2 64 false 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 6 0 64 true 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 6 1 64 true 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 6 2 64 true 9223372036854775808 0 7 = (9223372036854775808,7) := by decide
example : word 5 0 64 false 9223372036854775808 1 7 = (0,7) := by decide
example : word 5 1 64 false 9223372036854775808 1 7 = (0,7) := by decide
example : word 5 2 64 false 9223372036854775808 1 7 = (0,7) := by decide
example : word 5 0 64 true 9223372036854775808 1 7 = (0,7) := by decide
example : word 5 1 64 true 9223372036854775808 1 7 = (0,7) := by decide
example : word 5 2 64 true 9223372036854775808 1 7 = (0,7) := by decide
example : word 6 0 64 false 9223372036854775808 1 7 = (4611686018427387904,7) := by decide
example : word 6 1 64 false 9223372036854775808 1 7 = (4611686018427387904,7) := by decide
example : word 6 2 64 false 9223372036854775808 1 7 = (4611686018427387904,7) := by decide
example : word 6 0 64 true 9223372036854775808 1 7 = (13835058055282163712,7) := by decide
example : word 6 1 64 true 9223372036854775808 1 7 = (13835058055282163712,7) := by decide
example : word 6 2 64 true 9223372036854775808 1 7 = (13835058055282163712,7) := by decide
example : word 5 0 64 false 18446744073709551615 63 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 false 18446744073709551615 63 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 false 18446744073709551615 63 7 = (9223372036854775808,7) := by decide
example : word 5 0 64 true 18446744073709551615 63 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 true 18446744073709551615 63 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 true 18446744073709551615 63 7 = (9223372036854775808,7) := by decide
example : word 6 0 64 false 18446744073709551615 63 7 = (1,7) := by decide
example : word 6 1 64 false 18446744073709551615 63 7 = (1,7) := by decide
example : word 6 2 64 false 18446744073709551615 63 7 = (1,7) := by decide
example : word 6 0 64 true 18446744073709551615 63 7 = (18446744073709551615,7) := by decide
example : word 6 1 64 true 18446744073709551615 63 7 = (18446744073709551615,7) := by decide
example : word 6 2 64 true 18446744073709551615 63 7 = (18446744073709551615,7) := by decide
example : word 5 0 64 false 1 63 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 false 1 63 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 false 1 63 7 = (9223372036854775808,7) := by decide
example : word 5 0 64 true 1 63 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 true 1 63 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 true 1 63 7 = (9223372036854775808,7) := by decide
example : word 6 0 64 false 1 63 7 = (0,7) := by decide
example : word 6 1 64 false 1 63 7 = (0,7) := by decide
example : word 6 2 64 false 1 63 7 = (0,7) := by decide
example : word 6 0 64 true 1 63 7 = (0,7) := by decide
example : word 6 1 64 true 1 63 7 = (0,7) := by decide
example : word 6 2 64 true 1 63 7 = (0,7) := by decide
example : word 5 0 64 false 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 false 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 false 9223372036854775808 64 7 = (0,2) := by decide
example : word 5 0 64 true 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 true 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 true 9223372036854775808 64 7 = (0,2) := by decide
example : word 6 0 64 false 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 6 1 64 false 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 6 2 64 false 9223372036854775808 64 7 = (0,2) := by decide
example : word 6 0 64 true 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 6 1 64 true 9223372036854775808 64 7 = (9223372036854775808,7) := by decide
example : word 6 2 64 true 9223372036854775808 64 7 = (0,2) := by decide
example : word 5 0 64 false 9223372036854775808 65 7 = (0,7) := by decide
example : word 5 1 64 false 9223372036854775808 65 7 = (0,7) := by decide
example : word 5 2 64 false 9223372036854775808 65 7 = (0,2) := by decide
example : word 5 0 64 true 9223372036854775808 65 7 = (0,7) := by decide
example : word 5 1 64 true 9223372036854775808 65 7 = (0,7) := by decide
example : word 5 2 64 true 9223372036854775808 65 7 = (0,2) := by decide
example : word 6 0 64 false 9223372036854775808 65 7 = (4611686018427387904,7) := by decide
example : word 6 1 64 false 9223372036854775808 65 7 = (4611686018427387904,7) := by decide
example : word 6 2 64 false 9223372036854775808 65 7 = (0,2) := by decide
example : word 6 0 64 true 9223372036854775808 65 7 = (13835058055282163712,7) := by decide
example : word 6 1 64 true 9223372036854775808 65 7 = (13835058055282163712,7) := by decide
example : word 6 2 64 true 9223372036854775808 65 7 = (0,2) := by decide
example : word 5 0 64 false 18446744073709551615 18446744073709551615 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 false 18446744073709551615 18446744073709551615 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 false 18446744073709551615 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 64 true 18446744073709551615 18446744073709551615 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 true 18446744073709551615 18446744073709551615 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 true 18446744073709551615 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 64 false 18446744073709551615 18446744073709551615 7 = (1,7) := by decide
example : word 6 1 64 false 18446744073709551615 18446744073709551615 7 = (1,7) := by decide
example : word 6 2 64 false 18446744073709551615 18446744073709551615 7 = (0,2) := by decide
example : word 6 0 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 6 1 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 6 2 64 true 18446744073709551615 18446744073709551615 7 = (0,2) := by decide
example : word 5 0 64 false 9223372036854775807 1 7 = (18446744073709551614,7) := by decide
example : word 5 1 64 false 9223372036854775807 1 7 = (18446744073709551614,7) := by decide
example : word 5 2 64 false 9223372036854775807 1 7 = (18446744073709551614,7) := by decide
example : word 5 0 64 true 9223372036854775807 1 7 = (18446744073709551614,7) := by decide
example : word 5 1 64 true 9223372036854775807 1 7 = (18446744073709551614,7) := by decide
example : word 5 2 64 true 9223372036854775807 1 7 = (18446744073709551614,7) := by decide
example : word 6 0 64 false 9223372036854775807 1 7 = (4611686018427387903,7) := by decide
example : word 6 1 64 false 9223372036854775807 1 7 = (4611686018427387903,7) := by decide
example : word 6 2 64 false 9223372036854775807 1 7 = (4611686018427387903,7) := by decide
example : word 6 0 64 true 9223372036854775807 1 7 = (4611686018427387903,7) := by decide
example : word 6 1 64 true 9223372036854775807 1 7 = (4611686018427387903,7) := by decide
example : word 6 2 64 true 9223372036854775807 1 7 = (4611686018427387903,7) := by decide
example : word 5 0 64 false 3 127 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 false 3 127 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 false 3 127 7 = (0,2) := by decide
example : word 5 0 64 true 3 127 7 = (9223372036854775808,7) := by decide
example : word 5 1 64 true 3 127 7 = (9223372036854775808,7) := by decide
example : word 5 2 64 true 3 127 7 = (0,2) := by decide
example : word 6 0 64 false 3 127 7 = (0,7) := by decide
example : word 6 1 64 false 3 127 7 = (0,7) := by decide
example : word 6 2 64 false 3 127 7 = (0,2) := by decide
example : word 6 0 64 true 3 127 7 = (0,7) := by decide
example : word 6 1 64 true 3 127 7 = (0,7) := by decide
example : word 6 2 64 true 3 127 7 = (0,2) := by decide
example : word 5 0 8 false 3 1 7 = (6,7) := by decide
example : word 5 2 8 false 1 256 7 = (0,2) := by decide
example : word 6 4294967295 8 true 255 18446744073709551615 4294967295 = (255,4294967295) := by decide
example : word 5 2 0 false 7 1 7 = (0,3) := by decide
example : word 6 1 3 true 7 1 7 = (0,3) := by decide
example : word 5 2 65 false 7 1 7 = (0,3) := by decide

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
#print axioms decode_exact
#print axioms decode_mod
#print axioms count_mask_rank
#print axioms count_rank
#print axioms count_bound
#print axioms checked_count
#print axioms left_rank
#print axioms left_bound
#print axioms pow_mask_div
#print axioms pow_mask_mod
#print axioms xor_fill_nat
#print axioms fill_rank
#print axioms or_low
#print axioms quotient_bound
#print axioms fill_aligned
#print axioms right_rank
#print axioms right_bound
#print axioms left_decoded
#print axioms right_decoded
#print axioms left_route
#print axioms right_route
#print axioms left_checked_fault
#print axioms right_checked_fault
#print axioms left_arithmetic
#print axioms right_arithmetic
end Vesper.DdcScalarWordShiftProof
