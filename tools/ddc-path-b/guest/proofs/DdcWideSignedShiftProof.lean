import WideSignedShiftExtract

namespace Vesper.DdcWideSignedShiftProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456
abbrev H : Nat := 170141183460469231731687303715884105728
abbrev wordMask : UInt64 := 18446744073709551615

def rank (v : Pair) : Nat := v.lo.toNat + M*v.hi.toNat

theorem rank_mod (v : Pair) : rank v % M = v.lo.toNat := by
  have h := v.lo.toNat_lt
  simp [rank,M] at *

theorem rank_div (v : Pair) : rank v / M = v.hi.toNat := by
  have h := v.lo.toNat_lt
  simp [rank,M] at *
  omega

theorem rank_bound (v : Pair) : rank v < W := by
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp [rank,M,W] at *
  omega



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


theorem shl_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shl_u64 x n).toNat = (x.toNat * 2^n.toNat) % M := by
  have hp : 2^n.toNat < 2^64 := Nat.pow_lt_pow_right (by decide) hn
  have hr : 1 < 2^(64-n.toNat) := Nat.one_lt_two_pow (by omega)
  simp [wrapping_shl_u64, Id.run, pure, UInt64.toNat_mul, UInt64.toNat_ofBitVec,
    BitVec.toNat_rotateLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hr, M]



theorem or_low (a b n : Nat) (ha : a % 2^n = 0) (hb : b < 2^n) :
    a ||| b = a+b := by
  have e := Nat.mod_add_div a (2^n)
  rw [ha, Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n) + b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]


theorem rank_bit (v : Pair) (i : Nat) :
    (rank v).testBit i =
      if i < 64 then v.lo.toNat.testBit i else v.hi.toNat.testBit (i-64) := by
  by_cases h : i < 64
  · have low := rank_mod v
    change rank v % 2^64 = v.lo.toNat at low
    have t := congrArg (fun n : Nat => n.testBit i) low
    change (rank v % 2^64).testBit i = v.lo.toNat.testBit i at t
    rw [Nat.testBit_mod_two_pow] at t
    simpa [h] using t
  · have high := rank_div v
    change rank v / 2^64 = v.hi.toNat at high
    have t := congrArg (fun n : Nat => n.testBit (i-64)) high
    rw [Nat.testBit_div_two_pow, show i-64+64=i by omega] at t
    simp [h]
    exact t


theorem shift_zero (a : Pair) (left sign : Bool) :
    shift a 0 left sign = a := by
  simp [shift, Id.run, pure]



abbrev countCast (n : UInt64) : UInt32 := UInt32.ofInt (Int.ofNat n.toNat)

theorem count_cast (n : UInt64) (h:n.toNat<2^32) :
    (countCast n).toNat=n.toNat := cast32_nat n h

theorem count_sub (a b : UInt64) (h:b.toNat≤a.toNat) :
    (a-b).toNat=a.toNat-b.toNat := by
  simp [UInt64.toNat_sub]
  have ha:=a.toNat_lt
  have hb:=b.toNat_lt
  omega

theorem cast_diff (a b : UInt64) (h:b.toNat≤a.toNat) (h':a.toNat<2^32) :
    (countCast (a-b)).toNat=a.toNat-b.toNat := by
  rw [count_cast _ (by rw [count_sub _ _ h]; omega),count_sub _ _ h]

theorem limb_above (x : UInt64) (i : Nat) (h:64≤i) : x.toNat.testBit i=false := by
  apply Nat.testBit_lt_two_pow
  have he : (2:Nat)^64≤2^i := Nat.pow_le_pow_right (by decide) h
  have hx:=x.toNat_lt
  omega

theorem rank_above (x : Pair) (i : Nat) (h:128≤i) : (rank x).testBit i=false := by
  apply Nat.testBit_lt_two_pow
  have he : (2:Nat)^128≤2^i := Nat.pow_le_pow_right (by decide) h
  have hx:=rank_bound x
  change rank x < 2^128 at hx
  change rank x < 2^i
  omega

theorem shl_bit (x : UInt64) (n : UInt32) (i : Nat) (h:n.toNat<64) :
    (wrapping_shl_u64 x n).toNat.testBit i =
      (decide (i<64) && (decide (n.toNat≤i) && x.toNat.testBit (i-n.toNat))) := by
  rw [shl_nat _ _ h]
  change ((x.toNat*2^n.toNat)%2^64).testBit i=_
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mul_two_pow]

theorem shr_bit (x : UInt64) (n : UInt32) (i : Nat) (h:n.toNat<64) :
    (wrapping_shr_u64 x n).toNat.testBit i=x.toNat.testBit (i+n.toNat) := by
  rw [shift_nat _ _ h,Nat.testBit_div_two_pow]

theorem rank_pair_bit (a b : UInt64) (i : Nat) :
    (rank (pair a b)).testBit i =
      if i<64 then a.toNat.testBit i else b.toNat.testBit (i-64) := by
  rw [rank_bit]
  rfl


theorem sign_high (hi : UInt64) :
    ((hi &&& 9223372036854775808) != 0) = decide (9223372036854775808 ≤ hi) := by
  have bound := hi.toNat_lt
  have low : (hi.toNat &&& (2^63 : Nat)) % 2^63 = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have high : (hi.toNat &&& (2^63 : Nat)) / 2^63 = hi.toNat / 2^63 &&& 1 := by
    rw [Nat.and_div_two_pow, Nat.div_self (by decide)]
  have splitMask := Nat.mod_add_div (hi.toNat &&& (2^63 : Nat)) (2^63)
  simp only [show (2^63 : Nat) = 9223372036854775808 by decide] at *
  by_cases h : hi.toNat < 9223372036854775808
  · have z : hi.toNat / 9223372036854775808 = 0 := Nat.div_eq_of_lt h
    simp [z] at high
    have hz : hi.toNat &&& 9223372036854775808 = 0 := by omega
    have hz' : hi &&& (9223372036854775808 : UInt64) = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_and]
      exact hz
    have h' : ¬ (9223372036854775808 : UInt64) ≤ hi := by
      rw [UInt64.le_iff_toNat_le]
      change ¬ 9223372036854775808 ≤ hi.toNat
      omega
    simp [hz', h']
  · have o : hi.toNat / 9223372036854775808 = 1 := by omega
    simp [o] at high
    have hn : hi.toNat &&& 9223372036854775808 ≠ 0 := by omega
    have hn' : hi &&& (9223372036854775808 : UInt64) ≠ 0 := by
      intro hc
      apply hn
      have he := congrArg UInt64.toNat hc
      simpa [UInt64.toNat_and] using he
    have h' : (9223372036854775808 : UInt64) ≤ hi := by
      rw [UInt64.le_iff_toNat_le]
      change 9223372036854775808 ≤ hi.toNat
      omega
    simp [hn', h']



def negative (a : Pair) : Bool := (a.hi &&& 9223372036854775808) != 0

def fillWord (a : Pair) : UInt64 := if negative a then wordMask else 0

theorem negative_rank (a : Pair) : negative a=decide (H≤rank a) := by
  unfold negative
  rw [sign_high]
  have hlo:=a.lo.toNat_lt
  have hhi:=a.hi.toNat_lt
  have he : ((9223372036854775808:UInt64)≤a.hi) ↔ H≤rank a := by
    rw [UInt64.le_iff_toNat_le]
    change 9223372036854775808≤a.hi.toNat ↔ H≤rank a
    simp [rank,M,H] <;> omega
  simp [he]

theorem fill_bit (a : Pair) (i : Nat) :
    (fillWord a).toNat.testBit i=(if i<64 then negative a else false) := by
  cases hn:negative a
  · simp [fillWord,hn]
  · simp only [fillWord,hn,ite_true]
    change ((2^64-1 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi:i<64 <;> simp [hi]

theorem signed_small_route (a : Pair) (n : UInt64)
    (hn:0<n.toNat ∧ n.toNat<64) :
    shift a n false true =
      pair (wrapping_shr_u64 a.lo (countCast n) |||
        wrapping_shl_u64 a.hi (countCast (64-n)))
        (wrapping_shr_u64 a.hi (countCast n) |||
          wrapping_shl_u64 (fillWord a) (countCast (64-n))) := by
  have h0:n≠0 := by intro e; subst n; simp at hn
  have hg:¬(64:UInt64)≤n := by
    rw [UInt64.le_iff_toNat_le]
    change ¬64≤n.toNat
    omega
  by_cases hz:a.hi &&& 9223372036854775808=0 <;>
    simp [shift,Id.run,pure,pair,countCast,h0,hg,fillWord,negative,wordMask,hz]

theorem signed_word_route (a : Pair) :
    shift a 64 false true=pair a.hi (fillWord a) := by
  by_cases hz:a.hi &&& 9223372036854775808=0 <;>
    simp [shift,Id.run,pure,pair,fillWord,negative,wordMask,hz]

theorem signed_large_route (a : Pair) (n : UInt64)
    (hn:64<n.toNat) :
    shift a n false true=
      pair (wrapping_shr_u64 a.hi (countCast (n-64)) |||
        wrapping_shl_u64 (fillWord a) (countCast (128-n))) (fillWord a) := by
  have h0:n≠0 := by intro e; subst n; simp at hn
  have hg:(64:UInt64)≤n := by
    rw [UInt64.le_iff_toNat_le]
    change 64≤n.toNat
    omega
  have hne:n≠64 := by intro e; subst n; simp at hn
  by_cases hz:a.hi &&& 9223372036854775808=0 <;>
    simp [shift,Id.run,pure,pair,countCast,h0,hg,hne,fillWord,negative,wordMask,hz]

theorem signed_small_bit (a : Pair) (n : UInt64) (i : Nat)
    (hn:0<n.toNat ∧ n.toNat<64) (hi:i<128) :
    (rank (shift a n false true)).testBit i =
      if i+n.toNat<128 then (rank a).testBit (i+n.toNat) else negative a := by
  have hc:=count_cast n (by omega)
  have hd:=cast_diff 64 n (by change n.toNat≤64; omega) (by decide)
  change (countCast (64-n)).toNat=64-n.toNat at hd
  have hc64:(countCast n).toNat<64 := by omega
  have hd64:(countCast (64-n)).toNat<64 := by omega
  rw [signed_small_route a n hn,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp only [ite_eq_left hl]
    rw [UInt64.toNat_or,Nat.testBit_or,shr_bit _ _ _ hc64,shl_bit _ _ _ hd64,hc,hd]
    by_cases cross:i+n.toNat<64
    · simp [hl,cross,show i+n.toNat<128 by omega,show ¬64-n.toNat≤i by omega]
    · have hz:=limb_above a.lo (i+n.toNat) (by omega)
      simp [hl,cross,hz,show i+n.toNat<128 by omega,show 64-n.toNat≤i by omega,
        show i-(64-n.toNat)=i+n.toNat-64 by omega]
  · simp only [ite_eq_right hl]
    rw [UInt64.toNat_or,Nat.testBit_or,shr_bit _ _ _ hc64,shl_bit _ _ _ hd64,hc,hd]
    have hb:i-64<64 := by omega
    by_cases cross:i+n.toNat<128
    · simp [hb,cross,show ¬i+n.toNat<64 by omega,show ¬64-n.toNat≤i-64 by omega,
        show i-64+n.toNat=i+n.toNat-64 by omega]
    · have hz:=limb_above a.hi (i-64+n.toNat) (by omega)
      simp [hb,cross,hz,show 64-n.toNat≤i-64 by omega,fill_bit,
        show i-64-(64-n.toNat)<64 by omega]

theorem signed_large_bit (a : Pair) (n : UInt64) (i : Nat)
    (hn:64<n.toNat ∧ n.toNat<128) (hi:i<128) :
    (rank (shift a n false true)).testBit i =
      if i+n.toNat<128 then (rank a).testBit (i+n.toNat) else negative a := by
  have hc:=cast_diff n 64 (by change 64≤n.toNat; omega) (by omega)
  change (countCast (n-64)).toNat=n.toNat-64 at hc
  have hd:=cast_diff 128 n (by change n.toNat≤128; omega) (by decide)
  change (countCast (128-n)).toNat=128-n.toNat at hd
  have hc64:(countCast (n-64)).toNat<64 := by omega
  have hd64:(countCast (128-n)).toNat<64 := by omega
  rw [signed_large_route a n hn.1,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp only [ite_eq_left hl]
    rw [UInt64.toNat_or,Nat.testBit_or,shr_bit _ _ _ hc64,shl_bit _ _ _ hd64,hc,hd]
    by_cases cross:i+n.toNat<128
    · simp [hl,cross,show ¬i+n.toNat<64 by omega,show ¬128-n.toNat≤i by omega,
        show i+(n.toNat-64)=i+n.toNat-64 by omega]
    · have hz:=limb_above a.hi (i+(n.toNat-64)) (by omega)
      simp [hl,cross,hz,show 128-n.toNat≤i by omega,fill_bit,
        show i-(128-n.toNat)<64 by omega]
  · simp [hl,show ¬i+n.toNat<128 by omega,fill_bit,show i-64<64 by omega]

theorem signed_word_bit (a : Pair) (i : Nat) (hi:i<128) :
    (rank (shift a 64 false true)).testBit i =
      if i+64<128 then (rank a).testBit (i+64) else negative a := by
  rw [signed_word_route,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp [hl,show i+64<128 by omega,show ¬i+64<64 by omega]
  · simp [hl,show ¬i+64<128 by omega,fill_bit,show i-64<64 by omega]

theorem signed_all_bit (a : Pair) (n : UInt64) (i : Nat) (hn:n.toNat<128) :
    (rank (shift a n false true)).testBit i =
      if i<128 then
        if i+n.toNat<128 then (rank a).testBit (i+n.toNat) else negative a
      else false := by
  by_cases hi:i<128
  · by_cases hn0:n=0
    · subst n
      simp [shift_zero,hi]
    · have hpos:0<n.toNat := by
        by_cases h:n.toNat=0
        · exfalso
          apply hn0
          rw [←UInt64.toNat_inj]
          exact h
        · omega
      by_cases hs:n.toNat<64
      · simpa [hi] using signed_small_bit a n i ⟨hpos,hs⟩ hi
      · by_cases he:n=64
        · subst n
          simpa [hi] using signed_word_bit a i hi
        · have hn64:n.toNat≠64 := by
            intro h
            apply he
            rw [←UInt64.toNat_inj]
            exact h
          simpa [hi] using signed_large_bit a n i ⟨by omega,hn⟩ hi
  · simp [hi,rank_above _ i (by omega)]

def highFill (n : Nat) : Nat := W-2^(128-n)

theorem high_fill_factor (n : Nat) (hn:n≤128) :
    highFill n=(2^n-1)*2^(128-n) := by
  unfold highFill
  rw [Nat.sub_mul,Nat.one_mul,←Nat.pow_add,show n+(128-n)=128 by omega]
  try rfl

theorem high_fill_bit (n i : Nat) (hn:n≤128) :
    (highFill n).testBit i=decide (i<128 ∧ 128≤i+n) := by
  rw [high_fill_factor n hn,Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h:i<128
  · by_cases h':128≤i+n
    · simp [h,h',show 128-n≤i by omega,show i-(128-n)<n by omega]
    · simp [h,h',show ¬128-n≤i by omega]
  · by_cases h':128-n≤i
    · simp [h,h',show ¬i-(128-n)<n by omega]
    · simp [h,h']

theorem high_fill_aligned (n : Nat) (hn:n≤128) :
    highFill n%2^(128-n)=0 := by
  rw [high_fill_factor n hn,Nat.mul_mod_left]

theorem logical_quotient_bound (a : Pair) (n : Nat) (hn:n≤128) :
    rank a/2^n<2^(128-n) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [←Nat.pow_add,show 128-n+n=128 by omega]
  exact rank_bound a

theorem signed_rank_or (a : Pair) (n : UInt64) (hn:n.toNat<128) :
    rank (shift a n false true)=
      (rank a/2^n.toNat) ||| (if negative a then highFill n.toNat else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [signed_all_bit a n i hn,Nat.testBit_or,Nat.testBit_div_two_pow]
  cases hs:negative a
  · try simp only [hs,ite_false,Nat.zero_testBit,Bool.or_false]
    by_cases hi:i<128
    · by_cases hc:i+n.toNat<128
      · simp [hi,hc]
      · have hz:=rank_above a (i+n.toNat) (by omega)
        simp [hi,hc,hz]
    · have hz:=rank_above a (i+n.toNat) (by omega)
      simp [hi,hz]
  · simp only [hs,ite_true,high_fill_bit _ _ (by omega : n.toNat≤128)]
    by_cases hi:i<128
    · by_cases hc:i+n.toNat<128
      · simp [hi,hc,show ¬128≤i+n.toNat by omega]
      · simp [hi,hc,show 128≤i+n.toNat by omega]
    · have hz:=rank_above a (i+n.toNat) (by omega)
      simp [hi,hz]

theorem signed_rank (a : Pair) (n : UInt64) (hn:n.toNat<128) :
    rank (shift a n false true)=rank a/2^n.toNat+
      (if negative a then highFill n.toNat else 0) := by
  rw [signed_rank_or a n hn]
  cases hs:negative a
  · simp [hs]
  · simp only [hs,ite_true]
    rw [Nat.or_comm,or_low _ _ _ (high_fill_aligned _ (by omega))
      (logical_quotient_bound a _ (by omega)),Nat.add_comm]

def decode (a : Pair) : Int := if negative a then (rank a:Int)-W else rank a

theorem sign_preserved (a : Pair) (n : UInt64) (hn:n.toNat<128) :
    negative (shift a n false true)=negative a := by
  have hr:=signed_rank a n hn
  by_cases hs:H≤rank a
  · have he:negative a=true := by simp [negative_rank,hs]
    simp [he] at hr
    rw [negative_rank,he]
    have hp:H≤rank (shift a n false true) := by
      by_cases hz:n.toNat=0
      · simp [hz,highFill,W] at hr
        omega
      · have hq:(2:Nat)^(128-n.toNat)≤2^127 := Nat.pow_le_pow_right (by decide) (by omega)
        have hh:H≤highFill n.toNat := by
          unfold highFill
          change 2^127≤2^128-2^(128-n.toNat)
          omega
        rw [hr]
        exact Nat.le_trans hh (Nat.le_add_left _ _)
    simp [hp]
  · have he:negative a=false := by simp [negative_rank,hs]
    simp [he] at hr
    rw [negative_rank,he]
    have hl:rank (shift a n false true)<H := by
      have hq:=Nat.div_le_self (rank a) (2^n.toNat)
      omega
    simp [show ¬H≤rank (shift a n false true) by omega]

theorem signed_floor (a : Pair) (n : UInt64) (hn:n.toNat<128) :
    decode (shift a n false true)=decode a/(2^n.toNat : Nat) := by
  let P:Nat:=2^n.toNat
  let Q:Nat:=2^(128-n.toNat)
  have hpos:0<P:=Nat.two_pow_pos _
  have hwp:W=Q*P := by
    unfold W Q P
    rw [←Nat.pow_add,show 128-n.toNat+n.toNat=128 by omega]
  have hr:=signed_rank a n hn
  unfold decode
  rw [sign_preserved a n hn]
  cases hs:negative a
  · simp [hs] at hr
    simp [hs,hr,Int.ofNat_ediv_ofNat]
  · simp [hs] at hr
    simp [hs]
    change (rank (shift a n false true):Int)-W=((rank a:Int)-W)/(P:Int)
    have hcast : (W:Int)=(Q:Int)*(P:Int) := by rw [←Int.natCast_mul,←hwp]
    have hq:Q≤W := by
      change (2:Nat)^(128-n.toNat)≤2^128
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hP : (P:Int)≠0 := by omega
    have hdiv : ((rank a:Int)-(W:Int))/(P:Int) =
        (rank a/P : Nat)-(Q:Int) := by
      rw [hcast,Int.sub_mul_ediv_right (rank a:Int) (Q:Int) hP,Int.ofNat_ediv_ofNat]
    rw [hdiv]
    change rank (shift a n false true)=rank a/P+(W-Q) at hr
    omega

-- Actual emitted signed shift controls.
deriving instance DecidableEq for Pair
example : shift (pair 0 0) 0 false true = pair 0 0 := by decide
example : shift (pair 0 0) 1 false true = pair 0 0 := by decide
example : shift (pair 0 0) 2 false true = pair 0 0 := by decide
example : shift (pair 0 0) 31 false true = pair 0 0 := by decide
example : shift (pair 0 0) 32 false true = pair 0 0 := by decide
example : shift (pair 0 0) 33 false true = pair 0 0 := by decide
example : shift (pair 0 0) 63 false true = pair 0 0 := by decide
example : shift (pair 0 0) 64 false true = pair 0 0 := by decide
example : shift (pair 0 0) 65 false true = pair 0 0 := by decide
example : shift (pair 0 0) 95 false true = pair 0 0 := by decide
example : shift (pair 0 0) 96 false true = pair 0 0 := by decide
example : shift (pair 0 0) 127 false true = pair 0 0 := by decide
example : shift (pair 1 0) 0 false true = pair 1 0 := by decide
example : shift (pair 1 0) 1 false true = pair 0 0 := by decide
example : shift (pair 1 0) 2 false true = pair 0 0 := by decide
example : shift (pair 1 0) 31 false true = pair 0 0 := by decide
example : shift (pair 1 0) 32 false true = pair 0 0 := by decide
example : shift (pair 1 0) 33 false true = pair 0 0 := by decide
example : shift (pair 1 0) 63 false true = pair 0 0 := by decide
example : shift (pair 1 0) 64 false true = pair 0 0 := by decide
example : shift (pair 1 0) 65 false true = pair 0 0 := by decide
example : shift (pair 1 0) 95 false true = pair 0 0 := by decide
example : shift (pair 1 0) 96 false true = pair 0 0 := by decide
example : shift (pair 1 0) 127 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 0 false true = pair 18446744073709551615 0 := by decide
example : shift (pair 18446744073709551615 0) 1 false true = pair 9223372036854775807 0 := by decide
example : shift (pair 18446744073709551615 0) 2 false true = pair 4611686018427387903 0 := by decide
example : shift (pair 18446744073709551615 0) 31 false true = pair 8589934591 0 := by decide
example : shift (pair 18446744073709551615 0) 32 false true = pair 4294967295 0 := by decide
example : shift (pair 18446744073709551615 0) 33 false true = pair 2147483647 0 := by decide
example : shift (pair 18446744073709551615 0) 63 false true = pair 1 0 := by decide
example : shift (pair 18446744073709551615 0) 64 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 65 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 95 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 96 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 127 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 0 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 1 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 2 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 31 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 32 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 33 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 63 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 64 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 65 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 95 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 96 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 127 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775808) 0 false true = pair 0 9223372036854775808 := by decide
example : shift (pair 0 9223372036854775808) 1 false true = pair 0 13835058055282163712 := by decide
example : shift (pair 0 9223372036854775808) 2 false true = pair 0 16140901064495857664 := by decide
example : shift (pair 0 9223372036854775808) 31 false true = pair 0 18446744069414584320 := by decide
example : shift (pair 0 9223372036854775808) 32 false true = pair 0 18446744071562067968 := by decide
example : shift (pair 0 9223372036854775808) 33 false true = pair 0 18446744072635809792 := by decide
example : shift (pair 0 9223372036854775808) 63 false true = pair 0 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775808) 64 false true = pair 9223372036854775808 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775808) 65 false true = pair 13835058055282163712 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775808) 95 false true = pair 18446744069414584320 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775808) 96 false true = pair 18446744071562067968 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775808) 127 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 1 9223372036854775808) 0 false true = pair 1 9223372036854775808 := by decide
example : shift (pair 1 9223372036854775808) 1 false true = pair 0 13835058055282163712 := by decide
example : shift (pair 1 9223372036854775808) 2 false true = pair 0 16140901064495857664 := by decide
example : shift (pair 1 9223372036854775808) 31 false true = pair 0 18446744069414584320 := by decide
example : shift (pair 1 9223372036854775808) 32 false true = pair 0 18446744071562067968 := by decide
example : shift (pair 1 9223372036854775808) 33 false true = pair 0 18446744072635809792 := by decide
example : shift (pair 1 9223372036854775808) 63 false true = pair 0 18446744073709551615 := by decide
example : shift (pair 1 9223372036854775808) 64 false true = pair 9223372036854775808 18446744073709551615 := by decide
example : shift (pair 1 9223372036854775808) 65 false true = pair 13835058055282163712 18446744073709551615 := by decide
example : shift (pair 1 9223372036854775808) 95 false true = pair 18446744069414584320 18446744073709551615 := by decide
example : shift (pair 1 9223372036854775808) 96 false true = pair 18446744071562067968 18446744073709551615 := by decide
example : shift (pair 1 9223372036854775808) 127 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 0 9223372036854775807) 0 false true = pair 0 9223372036854775807 := by decide
example : shift (pair 0 9223372036854775807) 1 false true = pair 9223372036854775808 4611686018427387903 := by decide
example : shift (pair 0 9223372036854775807) 2 false true = pair 13835058055282163712 2305843009213693951 := by decide
example : shift (pair 0 9223372036854775807) 31 false true = pair 18446744065119617024 4294967295 := by decide
example : shift (pair 0 9223372036854775807) 32 false true = pair 18446744069414584320 2147483647 := by decide
example : shift (pair 0 9223372036854775807) 33 false true = pair 18446744071562067968 1073741823 := by decide
example : shift (pair 0 9223372036854775807) 63 false true = pair 18446744073709551614 0 := by decide
example : shift (pair 0 9223372036854775807) 64 false true = pair 9223372036854775807 0 := by decide
example : shift (pair 0 9223372036854775807) 65 false true = pair 4611686018427387903 0 := by decide
example : shift (pair 0 9223372036854775807) 95 false true = pair 4294967295 0 := by decide
example : shift (pair 0 9223372036854775807) 96 false true = pair 2147483647 0 := by decide
example : shift (pair 0 9223372036854775807) 127 false true = pair 0 0 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 0 false true = pair 18446744073709551615 9223372036854775807 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 1 false true = pair 18446744073709551615 4611686018427387903 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 2 false true = pair 18446744073709551615 2305843009213693951 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 31 false true = pair 18446744073709551615 4294967295 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 32 false true = pair 18446744073709551615 2147483647 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 33 false true = pair 18446744073709551615 1073741823 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 63 false true = pair 18446744073709551615 0 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 64 false true = pair 9223372036854775807 0 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 65 false true = pair 4611686018427387903 0 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 95 false true = pair 4294967295 0 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 96 false true = pair 2147483647 0 := by decide
example : shift (pair 18446744073709551615 9223372036854775807) 127 false true = pair 0 0 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 0 false true = pair 81985529216486895 18364758544493064720 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 1 false true = pair 40992764608243447 18405751309101308168 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 2 false true = pair 20496382304121723 18426247691405429892 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 31 false true = pair 17052990077678291663 18446744073671374128 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 32 false true = pair 8526495038839145831 18446744073690462872 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 33 false true = pair 4263247519419572915 18446744073700007244 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 63 false true = pair 18282773015276577824 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 64 false true = pair 18364758544493064720 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 65 false true = pair 18405751309101308168 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 95 false true = pair 18446744073671374128 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 96 false true = pair 18446744073690462872 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 127 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 0 false true = pair 12297829382473034410 6148914691236517205 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 1 false true = pair 15372286728091293013 3074457345618258602 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 2 false true = pair 7686143364045646506 1537228672809129301 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 31 false true = pair 12297829385336345941 2863311530 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 32 false true = pair 6148914692668172970 1431655765 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 33 false true = pair 12297829383188862293 715827882 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 63 false true = pair 12297829382473034411 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 64 false true = pair 6148914691236517205 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 65 false true = pair 3074457345618258602 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 95 false true = pair 2863311530 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 96 false true = pair 1431655765 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 127 false true = pair 0 0 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 3 false true = pair 10248191152060861 18436495882557490754 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 3 false true = pair 13066443718877599061 768614336404564650 := by decide
example : shift (pair 0 9223372036854775808) 3 false true = pair 0 17293822569102704640 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 4 false true = pair 5124095576030430 18441619978133521185 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 4 false true = pair 6533221859438799530 384307168202282325 := by decide
example : shift (pair 0 9223372036854775808) 4 false true = pair 0 17870283321406128128 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 5 false true = pair 9225934084642791023 18444182025921536400 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 5 false true = pair 12489982966574175573 192153584101141162 := by decide
example : shift (pair 0 9223372036854775808) 5 false true = pair 0 18158513697557839872 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 6 false true = pair 4612967042321395511 18445463049815544008 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 6 false true = pair 6244991483287087786 96076792050570581 := by decide
example : shift (pair 0 9223372036854775808) 6 false true = pair 0 18302628885633695744 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 7 false true = pair 2306483521160697755 18446103561762547812 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 7 false true = pair 12345867778498319701 48038396025285290 := by decide
example : shift (pair 0 9223372036854775808) 7 false true = pair 0 18374686479671623680 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 8 false true = pair 1153241760580348877 18446423817736049714 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 8 false true = pair 6172933889249159850 24019198012642645 := by decide
example : shift (pair 0 9223372036854775808) 8 false true = pair 0 18410715276690587648 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 9 false true = pair 576620880290174438 18446583945722800665 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 9 false true = pair 12309838981479355733 12009599006321322 := by decide
example : shift (pair 0 9223372036854775808) 9 false true = pair 0 18428729675200069632 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 10 false true = pair 9511682476999863027 18446664009716176140 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 10 false true = pair 6154919490739677866 6004799503160661 := by decide
example : shift (pair 0 9223372036854775808) 10 false true = pair 0 18437736874454810624 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 11 false true = pair 4755841238499931513 18446704041712863878 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 11 false true = pair 12300831782224614741 3002399751580330 := by decide
example : shift (pair 0 9223372036854775808) 11 false true = pair 0 18442240474082181120 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 12 false true = pair 2377920619249965756 18446724057711207747 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 12 false true = pair 6150415891112307370 1501199875790165 := by decide
example : shift (pair 0 9223372036854775808) 12 false true = pair 0 18444492273895866368 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 13 false true = pair 10412332346479758686 18446734065710379681 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 13 false true = pair 12298579982410929493 750599937895082 := by decide
example : shift (pair 0 9223372036854775808) 13 false true = pair 0 18445618173802708992 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 14 false true = pair 14429538210094655151 18446739069709965648 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 14 false true = pair 6149289991205464746 375299968947541 := by decide
example : shift (pair 0 9223372036854775808) 14 false true = pair 0 18446181123756130304 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 15 false true = pair 7214769105047327575 18446741571709758632 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 15 false true = pair 12298017032457508181 187649984473770 := by decide
example : shift (pair 0 9223372036854775808) 15 false true = pair 0 18446462598732840960 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 16 false true = pair 3607384552523663787 18446742822709655124 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 16 false true = pair 6149008516228754090 93824992236885 := by decide
example : shift (pair 0 9223372036854775808) 16 false true = pair 0 18446603336221196288 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 17 false true = pair 1803692276261831893 18446743448209603370 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 17 false true = pair 12297876294969152853 46912496118442 := by decide
example : shift (pair 0 9223372036854775808) 17 false true = pair 0 18446673704965373952 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 18 false true = pair 901846138130915946 18446743760959577493 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 18 false true = pair 6148938147484576426 23456248059221 := by decide
example : shift (pair 0 9223372036854775808) 18 false true = pair 0 18446708889337462784 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 19 false true = pair 9674295105920233781 18446743917334564554 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 19 false true = pair 12297841110597064021 11728124029610 := by decide
example : shift (pair 0 9223372036854775808) 19 false true = pair 0 18446726481523507200 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 20 false true = pair 4837147552960116890 18446743995522058085 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 20 false true = pair 6148920555298532010 5864062014805 := by decide
example : shift (pair 0 9223372036854775808) 20 false true = pair 0 18446735277616529408 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 21 false true = pair 11641945813334834253 18446744034615804850 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 21 false true = pair 12297832314504041813 2932031007402 := by decide
example : shift (pair 0 9223372036854775808) 21 false true = pair 0 18446739675663040512 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 22 false true = pair 5820972906667417126 18446744054162678233 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 22 false true = pair 6148916157252020906 1466015503701 := by decide
example : shift (pair 0 9223372036854775808) 22 false true = pair 0 18446741874686296064 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 23 false true = pair 12133858490188484371 18446744063936114924 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 23 false true = pair 12297830115480786261 733007751850 := by decide
example : shift (pair 0 9223372036854775808) 23 false true = pair 0 18446742974197923840 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 24 false true = pair 6066929245094242185 18446744068822833270 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 24 false true = pair 6148915057740393130 366503875925 := by decide
example : shift (pair 0 9223372036854775808) 24 false true = pair 0 18446743523953737728 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 25 false true = pair 3033464622547121092 18446744071266192443 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 25 false true = pair 12297829565724972373 183251937962 := by decide
example : shift (pair 0 9223372036854775808) 25 false true = pair 0 18446743798831644672 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 26 false true = pair 10740104348128336354 18446744072487872029 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 26 false true = pair 6148914782862486186 91625968981 := by decide
example : shift (pair 0 9223372036854775808) 26 false true = pair 0 18446743936270598144 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 27 false true = pair 14593424210918943985 18446744073098711822 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 27 false true = pair 12297829428286018901 45812984490 := by decide
example : shift (pair 0 9223372036854775808) 27 false true = pair 0 18446744004990074880 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 28 false true = pair 7296712105459471992 18446744073404131719 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 28 false true = pair 6148914714143009450 22906492245 := by decide
example : shift (pair 0 9223372036854775808) 28 false true = pair 0 18446744039349813248 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 29 false true = pair 12871728089584511804 18446744073556841667 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 29 false true = pair 12297829393926280533 11453246122 := by decide
example : shift (pair 0 9223372036854775808) 29 false true = pair 0 18446744056529682432 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 30 false true = pair 15659236081647031710 18446744073633196641 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 30 false true = pair 6148914696963140266 5726623061 := by decide
example : shift (pair 0 9223372036854775808) 30 false true = pair 0 18446744065119617024 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 34 false true = pair 2131623759709786457 18446744073704779430 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 34 false true = pair 6148914691594431146 357913941 := by decide
example : shift (pair 0 9223372036854775808) 34 false true = pair 0 18446744073172680704 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 35 false true = pair 1065811879854893228 18446744073707165523 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 35 false true = pair 12297829382651991381 178956970 := by decide
example : shift (pair 0 9223372036854775808) 35 false true = pair 0 18446744073441116160 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 36 false true = pair 9756277976782222422 18446744073708358569 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 36 false true = pair 6148914691325995690 89478485 := by decide
example : shift (pair 0 9223372036854775808) 36 false true = pair 0 18446744073575333888 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 37 false true = pair 14101511025245887019 18446744073708955092 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 37 false true = pair 12297829382517773653 44739242 := by decide
example : shift (pair 0 9223372036854775808) 37 false true = pair 0 18446744073642442752 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 38 false true = pair 7050755512622943509 18446744073709253354 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 38 false true = pair 6148914691258886826 22369621 := by decide
example : shift (pair 0 9223372036854775808) 38 false true = pair 0 18446744073675997184 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 39 false true = pair 3525377756311471754 18446744073709402485 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 39 false true = pair 12297829382484219221 11184810 := by decide
example : shift (pair 0 9223372036854775808) 39 false true = pair 0 18446744073692774400 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 40 false true = pair 10986060915010511685 18446744073709477050 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 40 false true = pair 6148914691242109610 5592405 := by decide
example : shift (pair 0 9223372036854775808) 40 false true = pair 0 18446744073701163008 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 41 false true = pair 5493030457505255842 18446744073709514333 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 41 false true = pair 12297829382475830613 2796202 := by decide
example : shift (pair 0 9223372036854775808) 41 false true = pair 0 18446744073705357312 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 42 false true = pair 11969887265607403729 18446744073709532974 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 42 false true = pair 6148914691237915306 1398101 := by decide
example : shift (pair 0 9223372036854775808) 42 false true = pair 0 18446744073707454464 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 43 false true = pair 5984943632803701864 18446744073709542295 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 43 false true = pair 12297829382473733461 699050 := by decide
example : shift (pair 0 9223372036854775808) 43 false true = pair 0 18446744073708503040 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 44 false true = pair 12215843853256626740 18446744073709546955 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 44 false true = pair 6148914691236866730 349525 := by decide
example : shift (pair 0 9223372036854775808) 44 false true = pair 0 18446744073709027328 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 45 false true = pair 15331293963483089178 18446744073709549285 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 45 false true = pair 12297829382473209173 174762 := by decide
example : shift (pair 0 9223372036854775808) 45 false true = pair 0 18446744073709289472 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 46 false true = pair 16889019018596320397 18446744073709550450 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 46 false true = pair 6148914691236604586 87381 := by decide
example : shift (pair 0 9223372036854775808) 46 false true = pair 0 18446744073709420544 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 47 false true = pair 8444509509298160198 18446744073709551033 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 47 false true = pair 12297829382473078101 43690 := by decide
example : shift (pair 0 9223372036854775808) 47 false true = pair 0 18446744073709486080 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 48 false true = pair 13445626791503855907 18446744073709551324 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 48 false true = pair 6148914691236539050 21845 := by decide
example : shift (pair 0 9223372036854775808) 48 false true = pair 0 18446744073709518848 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 49 false true = pair 6722813395751927953 18446744073709551470 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 49 false true = pair 12297829382473045333 10922 := by decide
example : shift (pair 0 9223372036854775808) 49 false true = pair 0 18446744073709535232 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 50 false true = pair 3361406697875963976 18446744073709551543 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 50 false true = pair 6148914691236522666 5461 := by decide
example : shift (pair 0 9223372036854775808) 50 false true = pair 0 18446744073709543424 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 51 false true = pair 10904075385792757796 18446744073709551579 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 51 false true = pair 12297829382473037141 2730 := by decide
example : shift (pair 0 9223372036854775808) 51 false true = pair 0 18446744073709547520 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 52 false true = pair 14675409729751154706 18446744073709551597 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 52 false true = pair 6148914691236518570 1365 := by decide
example : shift (pair 0 9223372036854775808) 52 false true = pair 0 18446744073709549568 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 53 false true = pair 16561076901730353161 18446744073709551606 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 53 false true = pair 12297829382473035093 682 := by decide
example : shift (pair 0 9223372036854775808) 53 false true = pair 0 18446744073709550592 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 54 false true = pair 8280538450865176580 18446744073709551611 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 54 false true = pair 6148914691236517546 341 := by decide
example : shift (pair 0 9223372036854775808) 54 false true = pair 0 18446744073709551104 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 55 false true = pair 13363641262287364098 18446744073709551613 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 55 false true = pair 12297829382473034581 170 := by decide
example : shift (pair 0 9223372036854775808) 55 false true = pair 0 18446744073709551360 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 56 false true = pair 15905192667998457857 18446744073709551614 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 56 false true = pair 6148914691236517290 85 := by decide
example : shift (pair 0 9223372036854775808) 56 false true = pair 0 18446744073709551488 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 57 false true = pair 7952596333999228928 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 57 false true = pair 12297829382473034453 42 := by decide
example : shift (pair 0 9223372036854775808) 57 false true = pair 0 18446744073709551552 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 58 false true = pair 13199670203854390272 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 58 false true = pair 6148914691236517226 21 := by decide
example : shift (pair 0 9223372036854775808) 58 false true = pair 0 18446744073709551584 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 59 false true = pair 15823207138781970944 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 59 false true = pair 12297829382473034421 10 := by decide
example : shift (pair 0 9223372036854775808) 59 false true = pair 0 18446744073709551600 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 60 false true = pair 17134975606245761280 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 60 false true = pair 6148914691236517210 5 := by decide
example : shift (pair 0 9223372036854775808) 60 false true = pair 0 18446744073709551608 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 61 false true = pair 17790859839977656448 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 61 false true = pair 12297829382473034413 2 := by decide
example : shift (pair 0 9223372036854775808) 61 false true = pair 0 18446744073709551612 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 62 false true = pair 18118801956843604032 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 62 false true = pair 6148914691236517206 1 := by decide
example : shift (pair 0 9223372036854775808) 62 false true = pair 0 18446744073709551614 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 66 false true = pair 18426247691405429892 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 66 false true = pair 1537228672809129301 0 := by decide
example : shift (pair 0 9223372036854775808) 66 false true = pair 16140901064495857664 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 67 false true = pair 18436495882557490754 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 67 false true = pair 768614336404564650 0 := by decide
example : shift (pair 0 9223372036854775808) 67 false true = pair 17293822569102704640 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 68 false true = pair 18441619978133521185 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 68 false true = pair 384307168202282325 0 := by decide
example : shift (pair 0 9223372036854775808) 68 false true = pair 17870283321406128128 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 69 false true = pair 18444182025921536400 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 69 false true = pair 192153584101141162 0 := by decide
example : shift (pair 0 9223372036854775808) 69 false true = pair 18158513697557839872 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 70 false true = pair 18445463049815544008 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 70 false true = pair 96076792050570581 0 := by decide
example : shift (pair 0 9223372036854775808) 70 false true = pair 18302628885633695744 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 71 false true = pair 18446103561762547812 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 71 false true = pair 48038396025285290 0 := by decide
example : shift (pair 0 9223372036854775808) 71 false true = pair 18374686479671623680 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 72 false true = pair 18446423817736049714 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 72 false true = pair 24019198012642645 0 := by decide
example : shift (pair 0 9223372036854775808) 72 false true = pair 18410715276690587648 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 73 false true = pair 18446583945722800665 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 73 false true = pair 12009599006321322 0 := by decide
example : shift (pair 0 9223372036854775808) 73 false true = pair 18428729675200069632 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 74 false true = pair 18446664009716176140 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 74 false true = pair 6004799503160661 0 := by decide
example : shift (pair 0 9223372036854775808) 74 false true = pair 18437736874454810624 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 75 false true = pair 18446704041712863878 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 75 false true = pair 3002399751580330 0 := by decide
example : shift (pair 0 9223372036854775808) 75 false true = pair 18442240474082181120 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 76 false true = pair 18446724057711207747 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 76 false true = pair 1501199875790165 0 := by decide
example : shift (pair 0 9223372036854775808) 76 false true = pair 18444492273895866368 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 77 false true = pair 18446734065710379681 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 77 false true = pair 750599937895082 0 := by decide
example : shift (pair 0 9223372036854775808) 77 false true = pair 18445618173802708992 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 78 false true = pair 18446739069709965648 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 78 false true = pair 375299968947541 0 := by decide
example : shift (pair 0 9223372036854775808) 78 false true = pair 18446181123756130304 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 79 false true = pair 18446741571709758632 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 79 false true = pair 187649984473770 0 := by decide
example : shift (pair 0 9223372036854775808) 79 false true = pair 18446462598732840960 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 80 false true = pair 18446742822709655124 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 80 false true = pair 93824992236885 0 := by decide
example : shift (pair 0 9223372036854775808) 80 false true = pair 18446603336221196288 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 81 false true = pair 18446743448209603370 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 81 false true = pair 46912496118442 0 := by decide
example : shift (pair 0 9223372036854775808) 81 false true = pair 18446673704965373952 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 82 false true = pair 18446743760959577493 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 82 false true = pair 23456248059221 0 := by decide
example : shift (pair 0 9223372036854775808) 82 false true = pair 18446708889337462784 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 83 false true = pair 18446743917334564554 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 83 false true = pair 11728124029610 0 := by decide
example : shift (pair 0 9223372036854775808) 83 false true = pair 18446726481523507200 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 84 false true = pair 18446743995522058085 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 84 false true = pair 5864062014805 0 := by decide
example : shift (pair 0 9223372036854775808) 84 false true = pair 18446735277616529408 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 85 false true = pair 18446744034615804850 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 85 false true = pair 2932031007402 0 := by decide
example : shift (pair 0 9223372036854775808) 85 false true = pair 18446739675663040512 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 86 false true = pair 18446744054162678233 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 86 false true = pair 1466015503701 0 := by decide
example : shift (pair 0 9223372036854775808) 86 false true = pair 18446741874686296064 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 87 false true = pair 18446744063936114924 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 87 false true = pair 733007751850 0 := by decide
example : shift (pair 0 9223372036854775808) 87 false true = pair 18446742974197923840 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 88 false true = pair 18446744068822833270 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 88 false true = pair 366503875925 0 := by decide
example : shift (pair 0 9223372036854775808) 88 false true = pair 18446743523953737728 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 89 false true = pair 18446744071266192443 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 89 false true = pair 183251937962 0 := by decide
example : shift (pair 0 9223372036854775808) 89 false true = pair 18446743798831644672 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 90 false true = pair 18446744072487872029 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 90 false true = pair 91625968981 0 := by decide
example : shift (pair 0 9223372036854775808) 90 false true = pair 18446743936270598144 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 91 false true = pair 18446744073098711822 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 91 false true = pair 45812984490 0 := by decide
example : shift (pair 0 9223372036854775808) 91 false true = pair 18446744004990074880 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 92 false true = pair 18446744073404131719 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 92 false true = pair 22906492245 0 := by decide
example : shift (pair 0 9223372036854775808) 92 false true = pair 18446744039349813248 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 93 false true = pair 18446744073556841667 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 93 false true = pair 11453246122 0 := by decide
example : shift (pair 0 9223372036854775808) 93 false true = pair 18446744056529682432 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 94 false true = pair 18446744073633196641 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 94 false true = pair 5726623061 0 := by decide
example : shift (pair 0 9223372036854775808) 94 false true = pair 18446744065119617024 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 97 false true = pair 18446744073700007244 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 97 false true = pair 715827882 0 := by decide
example : shift (pair 0 9223372036854775808) 97 false true = pair 18446744072635809792 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 98 false true = pair 18446744073704779430 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 98 false true = pair 357913941 0 := by decide
example : shift (pair 0 9223372036854775808) 98 false true = pair 18446744073172680704 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 99 false true = pair 18446744073707165523 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 99 false true = pair 178956970 0 := by decide
example : shift (pair 0 9223372036854775808) 99 false true = pair 18446744073441116160 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 100 false true = pair 18446744073708358569 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 100 false true = pair 89478485 0 := by decide
example : shift (pair 0 9223372036854775808) 100 false true = pair 18446744073575333888 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 101 false true = pair 18446744073708955092 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 101 false true = pair 44739242 0 := by decide
example : shift (pair 0 9223372036854775808) 101 false true = pair 18446744073642442752 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 102 false true = pair 18446744073709253354 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 102 false true = pair 22369621 0 := by decide
example : shift (pair 0 9223372036854775808) 102 false true = pair 18446744073675997184 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 103 false true = pair 18446744073709402485 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 103 false true = pair 11184810 0 := by decide
example : shift (pair 0 9223372036854775808) 103 false true = pair 18446744073692774400 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 104 false true = pair 18446744073709477050 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 104 false true = pair 5592405 0 := by decide
example : shift (pair 0 9223372036854775808) 104 false true = pair 18446744073701163008 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 105 false true = pair 18446744073709514333 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 105 false true = pair 2796202 0 := by decide
example : shift (pair 0 9223372036854775808) 105 false true = pair 18446744073705357312 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 106 false true = pair 18446744073709532974 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 106 false true = pair 1398101 0 := by decide
example : shift (pair 0 9223372036854775808) 106 false true = pair 18446744073707454464 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 107 false true = pair 18446744073709542295 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 107 false true = pair 699050 0 := by decide
example : shift (pair 0 9223372036854775808) 107 false true = pair 18446744073708503040 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 108 false true = pair 18446744073709546955 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 108 false true = pair 349525 0 := by decide
example : shift (pair 0 9223372036854775808) 108 false true = pair 18446744073709027328 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 109 false true = pair 18446744073709549285 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 109 false true = pair 174762 0 := by decide
example : shift (pair 0 9223372036854775808) 109 false true = pair 18446744073709289472 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 110 false true = pair 18446744073709550450 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 110 false true = pair 87381 0 := by decide
example : shift (pair 0 9223372036854775808) 110 false true = pair 18446744073709420544 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 111 false true = pair 18446744073709551033 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 111 false true = pair 43690 0 := by decide
example : shift (pair 0 9223372036854775808) 111 false true = pair 18446744073709486080 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 112 false true = pair 18446744073709551324 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 112 false true = pair 21845 0 := by decide
example : shift (pair 0 9223372036854775808) 112 false true = pair 18446744073709518848 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 113 false true = pair 18446744073709551470 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 113 false true = pair 10922 0 := by decide
example : shift (pair 0 9223372036854775808) 113 false true = pair 18446744073709535232 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 114 false true = pair 18446744073709551543 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 114 false true = pair 5461 0 := by decide
example : shift (pair 0 9223372036854775808) 114 false true = pair 18446744073709543424 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 115 false true = pair 18446744073709551579 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 115 false true = pair 2730 0 := by decide
example : shift (pair 0 9223372036854775808) 115 false true = pair 18446744073709547520 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 116 false true = pair 18446744073709551597 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 116 false true = pair 1365 0 := by decide
example : shift (pair 0 9223372036854775808) 116 false true = pair 18446744073709549568 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 117 false true = pair 18446744073709551606 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 117 false true = pair 682 0 := by decide
example : shift (pair 0 9223372036854775808) 117 false true = pair 18446744073709550592 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 118 false true = pair 18446744073709551611 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 118 false true = pair 341 0 := by decide
example : shift (pair 0 9223372036854775808) 118 false true = pair 18446744073709551104 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 119 false true = pair 18446744073709551613 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 119 false true = pair 170 0 := by decide
example : shift (pair 0 9223372036854775808) 119 false true = pair 18446744073709551360 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 120 false true = pair 18446744073709551614 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 120 false true = pair 85 0 := by decide
example : shift (pair 0 9223372036854775808) 120 false true = pair 18446744073709551488 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 121 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 121 false true = pair 42 0 := by decide
example : shift (pair 0 9223372036854775808) 121 false true = pair 18446744073709551552 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 122 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 122 false true = pair 21 0 := by decide
example : shift (pair 0 9223372036854775808) 122 false true = pair 18446744073709551584 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 123 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 123 false true = pair 10 0 := by decide
example : shift (pair 0 9223372036854775808) 123 false true = pair 18446744073709551600 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 124 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 124 false true = pair 5 0 := by decide
example : shift (pair 0 9223372036854775808) 124 false true = pair 18446744073709551608 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 125 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 125 false true = pair 2 0 := by decide
example : shift (pair 0 9223372036854775808) 125 false true = pair 18446744073709551612 18446744073709551615 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 126 false true = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 126 false true = pair 1 0 := by decide
example : shift (pair 0 9223372036854775808) 126 false true = pair 18446744073709551614 18446744073709551615 := by decide
#print axioms rank_mod
#print axioms rank_div
#print axioms rank_bound
#print axioms shift_nat
#print axioms cast32_nat
#print axioms shl_nat
#print axioms or_low
#print axioms rank_bit
#print axioms shift_zero
#print axioms count_cast
#print axioms count_sub
#print axioms cast_diff
#print axioms limb_above
#print axioms rank_above
#print axioms shl_bit
#print axioms shr_bit
#print axioms rank_pair_bit
#print axioms sign_high
#print axioms negative_rank
#print axioms fill_bit
#print axioms signed_small_route
#print axioms signed_word_route
#print axioms signed_large_route
#print axioms signed_small_bit
#print axioms signed_large_bit
#print axioms signed_word_bit
#print axioms signed_all_bit
#print axioms high_fill_factor
#print axioms high_fill_bit
#print axioms high_fill_aligned
#print axioms logical_quotient_bound
#print axioms signed_rank_or
#print axioms signed_rank
#print axioms sign_preserved
#print axioms signed_floor
end Vesper.DdcWideSignedShiftProof
