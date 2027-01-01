import WideRotateFullExtract

namespace Vesper.DdcWideRotateFullProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456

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


theorem or_rank (a b : Pair) :
    rank (pair (a.lo ||| b.lo) (a.hi ||| b.hi)) = rank a ||| rank b := by
  have low : (rank a ||| rank b) % M = a.lo.toNat ||| b.lo.toNat := by
    change (rank a ||| rank b) % 2^64 = _
    rw [Nat.or_mod_two_pow]
    change rank a % M ||| rank b % M = _
    rw [rank_mod, rank_mod]
  have high : (rank a ||| rank b) / M = a.hi.toNat ||| b.hi.toNat := by
    change (rank a ||| rank b) / 2^64 = _
    rw [Nat.or_div_two_pow]
    change rank a / M ||| rank b / M = _
    rw [rank_div, rank_div]
  have combine := Nat.mod_add_div (rank a ||| rank b) M
  change (a.lo ||| b.lo).toNat + M*(a.hi ||| b.hi).toNat = rank a ||| rank b
  rw [UInt64.toNat_or, UInt64.toNat_or, ← low, ← high]
  exact combine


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

theorem left_small_route (a : Pair) (n : UInt64) (sign : Bool)
    (hn:0<n.toNat ∧ n.toNat<64) :
    shift a n true sign =
      pair (wrapping_shl_u64 a.lo (countCast n))
        (wrapping_shl_u64 a.hi (countCast n) |||
          wrapping_shr_u64 a.lo (countCast (64-n))) := by
  have h0:n≠0 := by intro e; subst n; simp at hn
  have hg:¬(64:UInt64)≤n := by
    rw [UInt64.le_iff_toNat_le]
    change ¬64≤n.toNat
    omega
  cases sign <;> simp [shift,Id.run,pure,pair,countCast,h0,hg] <;>
    (repeat' split) <;> simp_all

theorem left_large_route (a : Pair) (n : UInt64) (sign : Bool)
    (hn:64≤n.toNat) :
    shift a n true sign=pair 0 (wrapping_shl_u64 a.lo (countCast (n-64))) := by
  have h0:n≠0 := by intro e; subst n; simp at hn
  have hg:(64:UInt64)≤n := by
    rw [UInt64.le_iff_toNat_le]
    exact hn
  cases sign <;> simp [shift,Id.run,pure,pair,countCast,h0,hg] <;>
    (repeat' split) <;> simp_all

theorem right_small_route (a : Pair) (n : UInt64)
    (hn:0<n.toNat ∧ n.toNat<64) :
    shift a n false false =
      pair (wrapping_shr_u64 a.lo (countCast n) |||
        wrapping_shl_u64 a.hi (countCast (64-n)))
        (wrapping_shr_u64 a.hi (countCast n)) := by
  have h0:n≠0 := by intro e; subst n; simp at hn
  have hg:¬(64:UInt64)≤n := by
    rw [UInt64.le_iff_toNat_le]
    change ¬64≤n.toNat
    omega
  simp [shift,Id.run,pure,pair,countCast,h0,hg,wrapping_shl_u64]

theorem right_word_route (a : Pair) : shift a 64 false false=pair a.hi 0 := by
  simp [shift,Id.run,pure,pair]

theorem right_large_route (a : Pair) (n : UInt64)
    (hn:64<n.toNat) :
    shift a n false false=pair (wrapping_shr_u64 a.hi (countCast (n-64))) 0 := by
  have h0:n≠0 := by intro e; subst n; simp at hn
  have hg:(64:UInt64)≤n := by
    rw [UInt64.le_iff_toNat_le]
    change 64≤n.toNat
    omega
  have hne:n≠64 := by intro e; subst n; simp at hn
  simp [shift,Id.run,pure,pair,countCast,h0,hg,hne,wrapping_shl_u64]

theorem left_small_bit (a : Pair) (n : UInt64) (sign : Bool) (i : Nat)
    (hn:0<n.toNat ∧ n.toNat<64) (hi:i<128) :
    (rank (shift a n true sign)).testBit i =
      if n.toNat≤i then (rank a).testBit (i-n.toNat) else false := by
  have hc:=count_cast n (by omega)
  have hd:=cast_diff 64 n (by change n.toNat≤64; omega) (by decide)
  change (countCast (64-n)).toNat=64-n.toNat at hd
  have hc64:(countCast n).toNat<64 := by omega
  have hd64:(countCast (64-n)).toNat<64 := by omega
  rw [left_small_route a n sign hn,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp only [ite_eq_left hl]
    rw [shl_bit _ _ _ hc64,hc]
    by_cases hh:n.toNat≤i
    · simp [hl,hh,show i-n.toNat<64 by omega]
    · simp [hh]
  · simp only [ite_eq_right hl]
    rw [UInt64.toNat_or,Nat.testBit_or,shl_bit _ _ _ hc64,shr_bit _ _ _ hd64,hc,hd]
    have hnle:n.toNat≤i := by omega
    have hb:i-64<64 := by omega
    by_cases cross:n.toNat≤i-64
    · have hz:=limb_above a.lo (i-64+(64-n.toNat)) (by omega)
      simp [hb,cross,hnle,hz,show ¬i-n.toNat<64 by omega,
        show i-64-n.toNat=i-n.toNat-64 by omega]
    · simp [hb,cross,hnle,show i-n.toNat<64 by omega,
        show i-64+(64-n.toNat)=i-n.toNat by omega]

theorem left_large_bit (a : Pair) (n : UInt64) (sign : Bool) (i : Nat)
    (hn:64≤n.toNat ∧ n.toNat<128) (hi:i<128) :
    (rank (shift a n true sign)).testBit i =
      if n.toNat≤i then (rank a).testBit (i-n.toNat) else false := by
  have hc:=cast_diff n 64 (by change 64≤n.toNat; omega) (by omega)
  change (countCast (n-64)).toNat=n.toNat-64 at hc
  have hc64:(countCast (n-64)).toNat<64 := by omega
  rw [left_large_route a n sign hn.1,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp [hl,show ¬n.toNat≤i by omega]
  · simp only [ite_eq_right hl]
    rw [shl_bit _ _ _ hc64,hc]
    have hb:i-64<64 := by omega
    by_cases hh:n.toNat≤i
    · simp [hb,hh,show n.toNat-64≤i-64 by omega,
        show i-n.toNat<64 by omega,show i-64-(n.toNat-64)=i-n.toNat by omega]
    · simp [hh,show ¬n.toNat-64≤i-64 by omega]

theorem left_all_bit (a : Pair) (n : UInt64) (sign : Bool) (i : Nat) (hn:n.toNat<128) :
    (rank (shift a n true sign)).testBit i =
      if i<128 ∧ n.toNat≤i then (rank a).testBit (i-n.toNat) else false := by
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
      · simpa [hi] using left_small_bit a n sign i ⟨hpos,hs⟩ hi
      · simpa [hi] using left_large_bit a n sign i ⟨by omega,hn⟩ hi
  · simp [hi,rank_above _ i (by omega)]

theorem right_small_bit (a : Pair) (n : UInt64) (i : Nat)
    (hn:0<n.toNat ∧ n.toNat<64) (hi:i<128) :
    (rank (shift a n false false)).testBit i=(rank a).testBit (i+n.toNat) := by
  have hc:=count_cast n (by omega)
  have hd:=cast_diff 64 n (by change n.toNat≤64; omega) (by decide)
  change (countCast (64-n)).toNat=64-n.toNat at hd
  have hc64:(countCast n).toNat<64 := by omega
  have hd64:(countCast (64-n)).toNat<64 := by omega
  rw [right_small_route a n hn,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp only [ite_eq_left hl]
    rw [UInt64.toNat_or,Nat.testBit_or,shr_bit _ _ _ hc64,shl_bit _ _ _ hd64,hc,hd]
    by_cases cross:i+n.toNat<64
    · simp [hl,cross,show ¬64-n.toNat≤i by omega]
    · have hz:=limb_above a.lo (i+n.toNat) (by omega)
      simp [hl,cross,hz,show 64-n.toNat≤i by omega,
        show i-(64-n.toNat)=i+n.toNat-64 by omega]
  · simp only [ite_eq_right hl]
    rw [shr_bit _ _ _ hc64,hc]
    simp [show ¬i+n.toNat<64 by omega,show i-64+n.toNat=i+n.toNat-64 by omega]

theorem right_large_bit (a : Pair) (n : UInt64) (i : Nat)
    (hn:64<n.toNat ∧ n.toNat<128) (hi:i<128) :
    (rank (shift a n false false)).testBit i=(rank a).testBit (i+n.toNat) := by
  have hc:=cast_diff n 64 (by change 64≤n.toNat; omega) (by omega)
  change (countCast (n-64)).toNat=n.toNat-64 at hc
  have hc64:(countCast (n-64)).toNat<64 := by omega
  rw [right_large_route a n hn.1,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp only [ite_eq_left hl]
    rw [shr_bit _ _ _ hc64,hc]
    simp [show ¬i+n.toNat<64 by omega,show i+(n.toNat-64)=i+n.toNat-64 by omega]
  · have hz:=limb_above a.hi (i+n.toNat-64) (by omega)
    simp [hl,show ¬i+n.toNat<64 by omega,hz]

theorem right_word_bit (a : Pair) (i : Nat) :
    (rank (shift a 64 false false)).testBit i=(rank a).testBit (i+64) := by
  rw [right_word_route,rank_pair_bit,rank_bit]
  by_cases hl:i<64
  · simp [hl,show ¬i+64<64 by omega]
  · simp [hl,show ¬i+64<64 by omega,limb_above a.hi i (by omega)]

theorem right_all_bit (a : Pair) (n : UInt64) (i : Nat) (hn:n.toNat<128) :
    (rank (shift a n false false)).testBit i=(rank a).testBit (i+n.toNat) := by
  by_cases hi:i<128
  · by_cases hn0:n=0
    · subst n
      simp [shift_zero]
    · have hpos:0<n.toNat := by
        by_cases h:n.toNat=0
        · exfalso
          apply hn0
          rw [←UInt64.toNat_inj]
          exact h
        · omega
      by_cases hs:n.toNat<64
      · exact right_small_bit a n i ⟨hpos,hs⟩ hi
      · by_cases he:n=64
        · subst n
          exact right_word_bit a i
        · have hn64:n.toNat≠64 := by
            intro h
            apply he
            rw [←UInt64.toNat_inj]
            exact h
          exact right_large_bit a n i ⟨by omega,hn⟩ hi
  · rw [rank_above _ i (by omega),rank_above _ (i+n.toNat) (by omega)]

theorem unsigned_left_rank (a : Pair) (n : UInt64) (sign : Bool) (hn:n.toNat<128) :
    rank (shift a n true sign)=(rank a*2^n.toNat)%W := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (rank (shift a n true sign)).testBit i=((rank a*2^n.toNat)%2^128).testBit i
  rw [left_all_bit a n sign i hn,Nat.testBit_mod_two_pow,Nat.testBit_mul_two_pow]
  by_cases hi:i<128 <;> by_cases he:n.toNat≤i <;> simp [hi,he]

theorem unsigned_right_rank (a : Pair) (n : UInt64) (hn:n.toNat<128) :
    rank (shift a n false false)=rank a/2^n.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [right_all_bit a n i hn,Nat.testBit_div_two_pow]

abbrev rotateCount (amount : UInt64) : UInt64 := amount &&& 127

theorem rotate_count (amount : UInt64) : (rotateCount amount).toNat=amount.toNat%128 := by
  rw [UInt64.toNat_and]
  change amount.toNat &&& (2^7-1)=amount.toNat%2^7
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem rotate_route (lo hi amount : UInt64) (left : Bool) :
    rotate lo hi amount left =
      if rotateCount amount=0 then pair lo hi
      else
        let x:=shift (pair lo hi) (rotateCount amount) left false
        let y:=shift (pair lo hi) (128-rotateCount amount) (!left) false
        pair (x.lo ||| y.lo) (x.hi ||| y.hi) := by
  cases left <;> simp [rotate,rotateCount,Id.run,pure,pair] <;>
    (repeat' split) <;> simp_all

theorem rotate_count_bound (amount : UInt64) :
    (rotateCount amount).toNat<128 := by
  rw [rotate_count]
  exact Nat.mod_lt _ (by decide)

theorem rotate_rank_nonzero (lo hi amount : UInt64) (left : Bool)
    (hn : amount.toNat%128≠0) :
    let a:=rank (pair lo hi)
    let m:=amount.toNat%128
    let n:=if left then m else 128-m
    rank (rotate lo hi amount left)=(a*2^n)%W+a/2^(128-n) := by
  dsimp only
  have hm:=rotate_count amount
  have hb:=rotate_count_bound amount
  have hp:0<(rotateCount amount).toNat := by omega
  have h0:rotateCount amount≠0 := by intro h; rw [h] at hp; simp at hp
  have hd:=count_sub 128 (rotateCount amount) (by change (rotateCount amount).toNat≤128; omega)
  change (128-rotateCount amount).toNat=128-(rotateCount amount).toNat at hd
  have hdb:(128-rotateCount amount).toNat<128 := by omega
  let a:=rank (pair lo hi)
  have ha:a<W := rank_bound _
  have hl (n:Nat) (h:n<128) : ((a*2^n)%W)%2^n=0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega) : 2^n ∣ (2:Nat)^128),
      Nat.mul_mod_left]
  have hq (n:Nat) (h:n<128) : a/2^(128-n)<2^n := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←Nat.pow_add,show n+(128-n)=128 by omega]
    exact ha
  rw [rotate_route,ite_eq_right h0,or_rank]
  cases left
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    rw [unsigned_right_rank _ _ hb,unsigned_left_rank _ _ _ hdb,Nat.or_comm,hd]
    change (a*2^(128-(rotateCount amount).toNat))%W ||| a/2^(rotateCount amount).toNat = _
    have he : 128-(128-(rotateCount amount).toNat)=(rotateCount amount).toNat := by omega
    have hlow:a/2^(rotateCount amount).toNat<2^(128-(rotateCount amount).toNat) := by
      have h' := hq (128-(rotateCount amount).toNat) (by omega)
      rw [he] at h'
      exact h'
    rw [or_low _ _ _ (hl _ (by omega)) hlow,hm]
    try rw [show 128-(128-amount.toNat%128)=amount.toNat%128 by omega]
  · simp only [Bool.not_true,ite_true]
    rw [unsigned_left_rank _ _ _ hb,unsigned_right_rank _ _ hdb,hd]
    change (a*2^(rotateCount amount).toNat)%W ||| a/2^(128-(rotateCount amount).toNat)=_
    rw [or_low _ _ _ (hl _ hb) (hq _ hb),hm]

theorem rotate_rank_zero (lo hi amount : UInt64) (left : Bool)
    (h:amount.toNat%128=0) :
    rotate lo hi amount left=pair lo hi := by
  have he:rotateCount amount=0 := by
    rw [←UInt64.toNat_inj,rotate_count]
    exact h
  simp [rotate_route,he]

theorem rotate_periodic (lo hi a b : UInt64) (left : Bool)
    (h:a.toNat%128=b.toNat%128) :
    rotate lo hi a left=rotate lo hi b left := by
  have he:rotateCount a=rotateCount b := by
    rw [←UInt64.toNat_inj,rotate_count,rotate_count,h]
  rw [rotate_route,rotate_route,he]

-- Actual emitted wide shift and rotation controls.
deriving instance DecidableEq for Pair

example : shift (pair 0 0) 0 true false = pair 0 0 := by decide
example : shift (pair 0 0) 0 false false = pair 0 0 := by decide
example : shift (pair 0 0) 64 true false = pair 0 0 := by decide
example : shift (pair 0 0) 64 false false = pair 0 0 := by decide
example : shift (pair 0 0) 127 true false = pair 0 0 := by decide
example : shift (pair 0 0) 127 false false = pair 0 0 := by decide
example : rotate 0 0 0 true = pair 0 0 := by decide
example : rotate 0 0 0 false = pair 0 0 := by decide
example : rotate 0 0 64 true = pair 0 0 := by decide
example : rotate 0 0 64 false = pair 0 0 := by decide
example : rotate 0 0 127 true = pair 0 0 := by decide
example : rotate 0 0 127 false = pair 0 0 := by decide
example : shift (pair 1 0) 0 true false = pair 1 0 := by decide
example : shift (pair 1 0) 0 false false = pair 1 0 := by decide
example : shift (pair 1 0) 1 true false = pair 2 0 := by decide
example : shift (pair 1 0) 1 false false = pair 0 0 := by decide
example : shift (pair 1 0) 2 true false = pair 4 0 := by decide
example : shift (pair 1 0) 2 false false = pair 0 0 := by decide
example : shift (pair 1 0) 31 true false = pair 2147483648 0 := by decide
example : shift (pair 1 0) 31 false false = pair 0 0 := by decide
example : shift (pair 1 0) 32 true false = pair 4294967296 0 := by decide
example : shift (pair 1 0) 32 false false = pair 0 0 := by decide
example : shift (pair 1 0) 33 true false = pair 8589934592 0 := by decide
example : shift (pair 1 0) 33 false false = pair 0 0 := by decide
example : shift (pair 1 0) 63 true false = pair 9223372036854775808 0 := by decide
example : shift (pair 1 0) 63 false false = pair 0 0 := by decide
example : shift (pair 1 0) 64 true false = pair 0 1 := by decide
example : shift (pair 1 0) 64 false false = pair 0 0 := by decide
example : shift (pair 1 0) 65 true false = pair 0 2 := by decide
example : shift (pair 1 0) 65 false false = pair 0 0 := by decide
example : shift (pair 1 0) 95 true false = pair 0 2147483648 := by decide
example : shift (pair 1 0) 95 false false = pair 0 0 := by decide
example : shift (pair 1 0) 96 true false = pair 0 4294967296 := by decide
example : shift (pair 1 0) 96 false false = pair 0 0 := by decide
example : shift (pair 1 0) 127 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 1 0) 127 false false = pair 0 0 := by decide
example : rotate 1 0 0 true = pair 1 0 := by decide
example : rotate 1 0 0 false = pair 1 0 := by decide
example : rotate 1 0 1 true = pair 2 0 := by decide
example : rotate 1 0 1 false = pair 0 9223372036854775808 := by decide
example : rotate 1 0 2 true = pair 4 0 := by decide
example : rotate 1 0 2 false = pair 0 4611686018427387904 := by decide
example : rotate 1 0 31 true = pair 2147483648 0 := by decide
example : rotate 1 0 31 false = pair 0 8589934592 := by decide
example : rotate 1 0 32 true = pair 4294967296 0 := by decide
example : rotate 1 0 32 false = pair 0 4294967296 := by decide
example : rotate 1 0 33 true = pair 8589934592 0 := by decide
example : rotate 1 0 33 false = pair 0 2147483648 := by decide
example : rotate 1 0 63 true = pair 9223372036854775808 0 := by decide
example : rotate 1 0 63 false = pair 0 2 := by decide
example : rotate 1 0 64 true = pair 0 1 := by decide
example : rotate 1 0 64 false = pair 0 1 := by decide
example : rotate 1 0 65 true = pair 0 2 := by decide
example : rotate 1 0 65 false = pair 9223372036854775808 0 := by decide
example : rotate 1 0 95 true = pair 0 2147483648 := by decide
example : rotate 1 0 95 false = pair 8589934592 0 := by decide
example : rotate 1 0 96 true = pair 0 4294967296 := by decide
example : rotate 1 0 96 false = pair 4294967296 0 := by decide
example : rotate 1 0 127 true = pair 0 9223372036854775808 := by decide
example : rotate 1 0 127 false = pair 2 0 := by decide
example : rotate 1 0 128 true = pair 1 0 := by decide
example : rotate 1 0 128 false = pair 1 0 := by decide
example : rotate 1 0 129 true = pair 2 0 := by decide
example : rotate 1 0 129 false = pair 0 9223372036854775808 := by decide
example : rotate 1 0 255 true = pair 0 9223372036854775808 := by decide
example : rotate 1 0 255 false = pair 2 0 := by decide
example : rotate 1 0 256 true = pair 1 0 := by decide
example : rotate 1 0 256 false = pair 1 0 := by decide
example : rotate 1 0 18446744073709551615 true = pair 0 9223372036854775808 := by decide
example : rotate 1 0 18446744073709551615 false = pair 2 0 := by decide
example : shift (pair 0 1) 0 true false = pair 0 1 := by decide
example : shift (pair 0 1) 0 false false = pair 0 1 := by decide
example : shift (pair 0 1) 1 true false = pair 0 2 := by decide
example : shift (pair 0 1) 1 false false = pair 9223372036854775808 0 := by decide
example : shift (pair 0 1) 2 true false = pair 0 4 := by decide
example : shift (pair 0 1) 2 false false = pair 4611686018427387904 0 := by decide
example : shift (pair 0 1) 31 true false = pair 0 2147483648 := by decide
example : shift (pair 0 1) 31 false false = pair 8589934592 0 := by decide
example : shift (pair 0 1) 32 true false = pair 0 4294967296 := by decide
example : shift (pair 0 1) 32 false false = pair 4294967296 0 := by decide
example : shift (pair 0 1) 33 true false = pair 0 8589934592 := by decide
example : shift (pair 0 1) 33 false false = pair 2147483648 0 := by decide
example : shift (pair 0 1) 63 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 0 1) 63 false false = pair 2 0 := by decide
example : shift (pair 0 1) 64 true false = pair 0 0 := by decide
example : shift (pair 0 1) 64 false false = pair 1 0 := by decide
example : shift (pair 0 1) 65 true false = pair 0 0 := by decide
example : shift (pair 0 1) 65 false false = pair 0 0 := by decide
example : shift (pair 0 1) 95 true false = pair 0 0 := by decide
example : shift (pair 0 1) 95 false false = pair 0 0 := by decide
example : shift (pair 0 1) 96 true false = pair 0 0 := by decide
example : shift (pair 0 1) 96 false false = pair 0 0 := by decide
example : shift (pair 0 1) 127 true false = pair 0 0 := by decide
example : shift (pair 0 1) 127 false false = pair 0 0 := by decide
example : rotate 0 1 0 true = pair 0 1 := by decide
example : rotate 0 1 0 false = pair 0 1 := by decide
example : rotate 0 1 1 true = pair 0 2 := by decide
example : rotate 0 1 1 false = pair 9223372036854775808 0 := by decide
example : rotate 0 1 2 true = pair 0 4 := by decide
example : rotate 0 1 2 false = pair 4611686018427387904 0 := by decide
example : rotate 0 1 31 true = pair 0 2147483648 := by decide
example : rotate 0 1 31 false = pair 8589934592 0 := by decide
example : rotate 0 1 32 true = pair 0 4294967296 := by decide
example : rotate 0 1 32 false = pair 4294967296 0 := by decide
example : rotate 0 1 33 true = pair 0 8589934592 := by decide
example : rotate 0 1 33 false = pair 2147483648 0 := by decide
example : rotate 0 1 63 true = pair 0 9223372036854775808 := by decide
example : rotate 0 1 63 false = pair 2 0 := by decide
example : rotate 0 1 64 true = pair 1 0 := by decide
example : rotate 0 1 64 false = pair 1 0 := by decide
example : rotate 0 1 65 true = pair 2 0 := by decide
example : rotate 0 1 65 false = pair 0 9223372036854775808 := by decide
example : rotate 0 1 95 true = pair 2147483648 0 := by decide
example : rotate 0 1 95 false = pair 0 8589934592 := by decide
example : rotate 0 1 96 true = pair 4294967296 0 := by decide
example : rotate 0 1 96 false = pair 0 4294967296 := by decide
example : rotate 0 1 127 true = pair 9223372036854775808 0 := by decide
example : rotate 0 1 127 false = pair 0 2 := by decide
example : rotate 0 1 128 true = pair 0 1 := by decide
example : rotate 0 1 128 false = pair 0 1 := by decide
example : rotate 0 1 129 true = pair 0 2 := by decide
example : rotate 0 1 129 false = pair 9223372036854775808 0 := by decide
example : rotate 0 1 255 true = pair 9223372036854775808 0 := by decide
example : rotate 0 1 255 false = pair 0 2 := by decide
example : rotate 0 1 256 true = pair 0 1 := by decide
example : rotate 0 1 256 false = pair 0 1 := by decide
example : rotate 0 1 18446744073709551615 true = pair 9223372036854775808 0 := by decide
example : rotate 0 1 18446744073709551615 false = pair 0 2 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 0 true false = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 0 false false = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 1 true false = pair 18446744073709551614 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 1 false false = pair 18446744073709551615 9223372036854775807 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 2 true false = pair 18446744073709551612 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 2 false false = pair 18446744073709551615 4611686018427387903 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 31 true false = pair 18446744071562067968 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 31 false false = pair 18446744073709551615 8589934591 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 32 true false = pair 18446744069414584320 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 32 false false = pair 18446744073709551615 4294967295 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 33 true false = pair 18446744065119617024 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 33 false false = pair 18446744073709551615 2147483647 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 63 true false = pair 9223372036854775808 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 63 false false = pair 18446744073709551615 1 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 64 true false = pair 0 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 64 false false = pair 18446744073709551615 0 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 65 true false = pair 0 18446744073709551614 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 65 false false = pair 9223372036854775807 0 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 95 true false = pair 0 18446744071562067968 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 95 false false = pair 8589934591 0 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 96 true false = pair 0 18446744069414584320 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 96 false false = pair 4294967295 0 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 127 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 18446744073709551615 18446744073709551615) 127 false false = pair 1 0 := by decide
example : rotate 18446744073709551615 18446744073709551615 0 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 0 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 1 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 1 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 2 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 2 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 31 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 31 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 32 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 32 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 33 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 33 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 63 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 63 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 64 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 64 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 65 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 65 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 95 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 95 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 96 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 96 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 127 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 127 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 128 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 128 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 129 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 129 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 255 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 255 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 256 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 256 false = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 18446744073709551615 true = pair 18446744073709551615 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 18446744073709551615 false = pair 18446744073709551615 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 0) 0 true false = pair 18446744073709551615 0 := by decide
example : shift (pair 18446744073709551615 0) 0 false false = pair 18446744073709551615 0 := by decide
example : shift (pair 18446744073709551615 0) 1 true false = pair 18446744073709551614 1 := by decide
example : shift (pair 18446744073709551615 0) 1 false false = pair 9223372036854775807 0 := by decide
example : shift (pair 18446744073709551615 0) 2 true false = pair 18446744073709551612 3 := by decide
example : shift (pair 18446744073709551615 0) 2 false false = pair 4611686018427387903 0 := by decide
example : shift (pair 18446744073709551615 0) 31 true false = pair 18446744071562067968 2147483647 := by decide
example : shift (pair 18446744073709551615 0) 31 false false = pair 8589934591 0 := by decide
example : shift (pair 18446744073709551615 0) 32 true false = pair 18446744069414584320 4294967295 := by decide
example : shift (pair 18446744073709551615 0) 32 false false = pair 4294967295 0 := by decide
example : shift (pair 18446744073709551615 0) 33 true false = pair 18446744065119617024 8589934591 := by decide
example : shift (pair 18446744073709551615 0) 33 false false = pair 2147483647 0 := by decide
example : shift (pair 18446744073709551615 0) 63 true false = pair 9223372036854775808 9223372036854775807 := by decide
example : shift (pair 18446744073709551615 0) 63 false false = pair 1 0 := by decide
example : shift (pair 18446744073709551615 0) 64 true false = pair 0 18446744073709551615 := by decide
example : shift (pair 18446744073709551615 0) 64 false false = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 65 true false = pair 0 18446744073709551614 := by decide
example : shift (pair 18446744073709551615 0) 65 false false = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 95 true false = pair 0 18446744071562067968 := by decide
example : shift (pair 18446744073709551615 0) 95 false false = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 96 true false = pair 0 18446744069414584320 := by decide
example : shift (pair 18446744073709551615 0) 96 false false = pair 0 0 := by decide
example : shift (pair 18446744073709551615 0) 127 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 18446744073709551615 0) 127 false false = pair 0 0 := by decide
example : rotate 18446744073709551615 0 0 true = pair 18446744073709551615 0 := by decide
example : rotate 18446744073709551615 0 0 false = pair 18446744073709551615 0 := by decide
example : rotate 18446744073709551615 0 1 true = pair 18446744073709551614 1 := by decide
example : rotate 18446744073709551615 0 1 false = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 18446744073709551615 0 2 true = pair 18446744073709551612 3 := by decide
example : rotate 18446744073709551615 0 2 false = pair 4611686018427387903 13835058055282163712 := by decide
example : rotate 18446744073709551615 0 31 true = pair 18446744071562067968 2147483647 := by decide
example : rotate 18446744073709551615 0 31 false = pair 8589934591 18446744065119617024 := by decide
example : rotate 18446744073709551615 0 32 true = pair 18446744069414584320 4294967295 := by decide
example : rotate 18446744073709551615 0 32 false = pair 4294967295 18446744069414584320 := by decide
example : rotate 18446744073709551615 0 33 true = pair 18446744065119617024 8589934591 := by decide
example : rotate 18446744073709551615 0 33 false = pair 2147483647 18446744071562067968 := by decide
example : rotate 18446744073709551615 0 63 true = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 18446744073709551615 0 63 false = pair 1 18446744073709551614 := by decide
example : rotate 18446744073709551615 0 64 true = pair 0 18446744073709551615 := by decide
example : rotate 18446744073709551615 0 64 false = pair 0 18446744073709551615 := by decide
example : rotate 18446744073709551615 0 65 true = pair 1 18446744073709551614 := by decide
example : rotate 18446744073709551615 0 65 false = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 18446744073709551615 0 95 true = pair 2147483647 18446744071562067968 := by decide
example : rotate 18446744073709551615 0 95 false = pair 18446744065119617024 8589934591 := by decide
example : rotate 18446744073709551615 0 96 true = pair 4294967295 18446744069414584320 := by decide
example : rotate 18446744073709551615 0 96 false = pair 18446744069414584320 4294967295 := by decide
example : rotate 18446744073709551615 0 127 true = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 18446744073709551615 0 127 false = pair 18446744073709551614 1 := by decide
example : rotate 18446744073709551615 0 128 true = pair 18446744073709551615 0 := by decide
example : rotate 18446744073709551615 0 128 false = pair 18446744073709551615 0 := by decide
example : rotate 18446744073709551615 0 129 true = pair 18446744073709551614 1 := by decide
example : rotate 18446744073709551615 0 129 false = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 18446744073709551615 0 255 true = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 18446744073709551615 0 255 false = pair 18446744073709551614 1 := by decide
example : rotate 18446744073709551615 0 256 true = pair 18446744073709551615 0 := by decide
example : rotate 18446744073709551615 0 256 false = pair 18446744073709551615 0 := by decide
example : rotate 18446744073709551615 0 18446744073709551615 true = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 18446744073709551615 0 18446744073709551615 false = pair 18446744073709551614 1 := by decide
example : shift (pair 0 18446744073709551615) 0 true false = pair 0 18446744073709551615 := by decide
example : shift (pair 0 18446744073709551615) 0 false false = pair 0 18446744073709551615 := by decide
example : shift (pair 0 18446744073709551615) 1 true false = pair 0 18446744073709551614 := by decide
example : shift (pair 0 18446744073709551615) 1 false false = pair 9223372036854775808 9223372036854775807 := by decide
example : shift (pair 0 18446744073709551615) 2 true false = pair 0 18446744073709551612 := by decide
example : shift (pair 0 18446744073709551615) 2 false false = pair 13835058055282163712 4611686018427387903 := by decide
example : shift (pair 0 18446744073709551615) 31 true false = pair 0 18446744071562067968 := by decide
example : shift (pair 0 18446744073709551615) 31 false false = pair 18446744065119617024 8589934591 := by decide
example : shift (pair 0 18446744073709551615) 32 true false = pair 0 18446744069414584320 := by decide
example : shift (pair 0 18446744073709551615) 32 false false = pair 18446744069414584320 4294967295 := by decide
example : shift (pair 0 18446744073709551615) 33 true false = pair 0 18446744065119617024 := by decide
example : shift (pair 0 18446744073709551615) 33 false false = pair 18446744071562067968 2147483647 := by decide
example : shift (pair 0 18446744073709551615) 63 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 0 18446744073709551615) 63 false false = pair 18446744073709551614 1 := by decide
example : shift (pair 0 18446744073709551615) 64 true false = pair 0 0 := by decide
example : shift (pair 0 18446744073709551615) 64 false false = pair 18446744073709551615 0 := by decide
example : shift (pair 0 18446744073709551615) 65 true false = pair 0 0 := by decide
example : shift (pair 0 18446744073709551615) 65 false false = pair 9223372036854775807 0 := by decide
example : shift (pair 0 18446744073709551615) 95 true false = pair 0 0 := by decide
example : shift (pair 0 18446744073709551615) 95 false false = pair 8589934591 0 := by decide
example : shift (pair 0 18446744073709551615) 96 true false = pair 0 0 := by decide
example : shift (pair 0 18446744073709551615) 96 false false = pair 4294967295 0 := by decide
example : shift (pair 0 18446744073709551615) 127 true false = pair 0 0 := by decide
example : shift (pair 0 18446744073709551615) 127 false false = pair 1 0 := by decide
example : rotate 0 18446744073709551615 0 true = pair 0 18446744073709551615 := by decide
example : rotate 0 18446744073709551615 0 false = pair 0 18446744073709551615 := by decide
example : rotate 0 18446744073709551615 1 true = pair 1 18446744073709551614 := by decide
example : rotate 0 18446744073709551615 1 false = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 0 18446744073709551615 2 true = pair 3 18446744073709551612 := by decide
example : rotate 0 18446744073709551615 2 false = pair 13835058055282163712 4611686018427387903 := by decide
example : rotate 0 18446744073709551615 31 true = pair 2147483647 18446744071562067968 := by decide
example : rotate 0 18446744073709551615 31 false = pair 18446744065119617024 8589934591 := by decide
example : rotate 0 18446744073709551615 32 true = pair 4294967295 18446744069414584320 := by decide
example : rotate 0 18446744073709551615 32 false = pair 18446744069414584320 4294967295 := by decide
example : rotate 0 18446744073709551615 33 true = pair 8589934591 18446744065119617024 := by decide
example : rotate 0 18446744073709551615 33 false = pair 18446744071562067968 2147483647 := by decide
example : rotate 0 18446744073709551615 63 true = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 0 18446744073709551615 63 false = pair 18446744073709551614 1 := by decide
example : rotate 0 18446744073709551615 64 true = pair 18446744073709551615 0 := by decide
example : rotate 0 18446744073709551615 64 false = pair 18446744073709551615 0 := by decide
example : rotate 0 18446744073709551615 65 true = pair 18446744073709551614 1 := by decide
example : rotate 0 18446744073709551615 65 false = pair 9223372036854775807 9223372036854775808 := by decide
example : rotate 0 18446744073709551615 95 true = pair 18446744071562067968 2147483647 := by decide
example : rotate 0 18446744073709551615 95 false = pair 8589934591 18446744065119617024 := by decide
example : rotate 0 18446744073709551615 96 true = pair 18446744069414584320 4294967295 := by decide
example : rotate 0 18446744073709551615 96 false = pair 4294967295 18446744069414584320 := by decide
example : rotate 0 18446744073709551615 127 true = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 0 18446744073709551615 127 false = pair 1 18446744073709551614 := by decide
example : rotate 0 18446744073709551615 128 true = pair 0 18446744073709551615 := by decide
example : rotate 0 18446744073709551615 128 false = pair 0 18446744073709551615 := by decide
example : rotate 0 18446744073709551615 129 true = pair 1 18446744073709551614 := by decide
example : rotate 0 18446744073709551615 129 false = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 0 18446744073709551615 255 true = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 0 18446744073709551615 255 false = pair 1 18446744073709551614 := by decide
example : rotate 0 18446744073709551615 256 true = pair 0 18446744073709551615 := by decide
example : rotate 0 18446744073709551615 256 false = pair 0 18446744073709551615 := by decide
example : rotate 0 18446744073709551615 18446744073709551615 true = pair 9223372036854775808 9223372036854775807 := by decide
example : rotate 0 18446744073709551615 18446744073709551615 false = pair 1 18446744073709551614 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 0 true false = pair 81985529216486895 18364758544493064720 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 0 true true = pair 81985529216486895 18364758544493064720 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 0 false false = pair 81985529216486895 18364758544493064720 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 1 true false = pair 163971058432973790 18282773015276577824 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 1 true true = pair 163971058432973790 18282773015276577824 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 1 false false = pair 40992764608243447 9182379272246532360 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 2 true false = pair 327942116865947580 18118801956843604032 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 2 true true = pair 327942116865947580 18118801956843604032 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 2 false false = pair 20496382304121723 4591189636123266180 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 31 true false = pair 14183496552152039424 4263247519419572915 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 31 true true = pair 14183496552152039424 4263247519419572915 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 31 false false = pair 17052990077678291663 8551757104 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 32 true false = pair 9920249030594527232 8526495038839145831 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 32 true true = pair 9920249030594527232 8526495038839145831 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 32 false false = pair 8526495038839145831 4275878552 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 33 true false = pair 1393753987479502848 17052990077678291663 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 33 true true = pair 1393753987479502848 17052990077678291663 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 33 false false = pair 4263247519419572915 2137939276 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 63 true false = pair 9223372036854775808 40992764608243447 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 63 true true = pair 9223372036854775808 40992764608243447 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 63 false false = pair 18282773015276577824 1 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 64 true false = pair 0 81985529216486895 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 64 true true = pair 0 81985529216486895 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 64 false false = pair 18364758544493064720 0 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 65 true false = pair 0 163971058432973790 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 65 true true = pair 0 163971058432973790 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 65 false false = pair 9182379272246532360 0 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 95 true false = pair 0 14183496552152039424 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 95 true true = pair 0 14183496552152039424 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 95 false false = pair 8551757104 0 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 96 true false = pair 0 9920249030594527232 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 96 true true = pair 0 9920249030594527232 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 96 false false = pair 4275878552 0 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 127 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 127 true true = pair 0 9223372036854775808 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 127 false false = pair 1 0 := by decide
example : rotate 81985529216486895 18364758544493064720 0 true = pair 81985529216486895 18364758544493064720 := by decide
example : rotate 81985529216486895 18364758544493064720 0 false = pair 81985529216486895 18364758544493064720 := by decide
example : rotate 81985529216486895 18364758544493064720 1 true = pair 163971058432973791 18282773015276577824 := by decide
example : rotate 81985529216486895 18364758544493064720 1 false = pair 40992764608243447 18405751309101308168 := by decide
example : rotate 81985529216486895 18364758544493064720 2 true = pair 327942116865947583 18118801956843604032 := by decide
example : rotate 81985529216486895 18364758544493064720 2 false = pair 20496382304121723 18426247691405429892 := by decide
example : rotate 81985529216486895 18364758544493064720 31 true = pair 14183496554289978700 4263247519419572915 := by decide
example : rotate 81985529216486895 18364758544493064720 31 false = pair 17052990077678291663 1393753996031259952 := by decide
example : rotate 81985529216486895 18364758544493064720 32 true = pair 9920249034870405784 8526495038839145831 := by decide
example : rotate 81985529216486895 18364758544493064720 32 false = pair 8526495038839145831 9920249034870405784 := by decide
example : rotate 81985529216486895 18364758544493064720 33 true = pair 1393753996031259952 17052990077678291663 := by decide
example : rotate 81985529216486895 18364758544493064720 33 false = pair 4263247519419572915 14183496554289978700 := by decide
example : rotate 81985529216486895 18364758544493064720 63 true = pair 18405751309101308168 40992764608243447 := by decide
example : rotate 81985529216486895 18364758544493064720 63 false = pair 18282773015276577824 163971058432973791 := by decide
example : rotate 81985529216486895 18364758544493064720 64 true = pair 18364758544493064720 81985529216486895 := by decide
example : rotate 81985529216486895 18364758544493064720 64 false = pair 18364758544493064720 81985529216486895 := by decide
example : rotate 81985529216486895 18364758544493064720 65 true = pair 18282773015276577824 163971058432973791 := by decide
example : rotate 81985529216486895 18364758544493064720 65 false = pair 18405751309101308168 40992764608243447 := by decide
example : rotate 81985529216486895 18364758544493064720 95 true = pair 4263247519419572915 14183496554289978700 := by decide
example : rotate 81985529216486895 18364758544493064720 95 false = pair 1393753996031259952 17052990077678291663 := by decide
example : rotate 81985529216486895 18364758544493064720 96 true = pair 8526495038839145831 9920249034870405784 := by decide
example : rotate 81985529216486895 18364758544493064720 96 false = pair 9920249034870405784 8526495038839145831 := by decide
example : rotate 81985529216486895 18364758544493064720 127 true = pair 40992764608243447 18405751309101308168 := by decide
example : rotate 81985529216486895 18364758544493064720 127 false = pair 163971058432973791 18282773015276577824 := by decide
example : rotate 81985529216486895 18364758544493064720 128 true = pair 81985529216486895 18364758544493064720 := by decide
example : rotate 81985529216486895 18364758544493064720 128 false = pair 81985529216486895 18364758544493064720 := by decide
example : rotate 81985529216486895 18364758544493064720 129 true = pair 163971058432973791 18282773015276577824 := by decide
example : rotate 81985529216486895 18364758544493064720 129 false = pair 40992764608243447 18405751309101308168 := by decide
example : rotate 81985529216486895 18364758544493064720 255 true = pair 40992764608243447 18405751309101308168 := by decide
example : rotate 81985529216486895 18364758544493064720 255 false = pair 163971058432973791 18282773015276577824 := by decide
example : rotate 81985529216486895 18364758544493064720 256 true = pair 81985529216486895 18364758544493064720 := by decide
example : rotate 81985529216486895 18364758544493064720 256 false = pair 81985529216486895 18364758544493064720 := by decide
example : rotate 81985529216486895 18364758544493064720 18446744073709551615 true = pair 40992764608243447 18405751309101308168 := by decide
example : rotate 81985529216486895 18364758544493064720 18446744073709551615 false = pair 163971058432973791 18282773015276577824 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 0 true false = pair 9223372036854775808 9223372036854775808 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 0 false false = pair 9223372036854775808 9223372036854775808 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 1 true false = pair 0 1 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 1 false false = pair 4611686018427387904 4611686018427387904 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 2 true false = pair 0 2 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 2 false false = pair 2305843009213693952 2305843009213693952 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 31 true false = pair 0 1073741824 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 31 false false = pair 4294967296 4294967296 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 32 true false = pair 0 2147483648 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 32 false false = pair 2147483648 2147483648 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 33 true false = pair 0 4294967296 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 33 false false = pair 1073741824 1073741824 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 63 true false = pair 0 4611686018427387904 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 63 false false = pair 1 1 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 64 true false = pair 0 9223372036854775808 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 64 false false = pair 9223372036854775808 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 65 true false = pair 0 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 65 false false = pair 4611686018427387904 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 95 true false = pair 0 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 95 false false = pair 4294967296 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 96 true false = pair 0 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 96 false false = pair 2147483648 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 127 true false = pair 0 0 := by decide
example : shift (pair 9223372036854775808 9223372036854775808) 127 false false = pair 1 0 := by decide
example : rotate 9223372036854775808 9223372036854775808 0 true = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 0 false = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 1 true = pair 1 1 := by decide
example : rotate 9223372036854775808 9223372036854775808 1 false = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 2 true = pair 2 2 := by decide
example : rotate 9223372036854775808 9223372036854775808 2 false = pair 2305843009213693952 2305843009213693952 := by decide
example : rotate 9223372036854775808 9223372036854775808 31 true = pair 1073741824 1073741824 := by decide
example : rotate 9223372036854775808 9223372036854775808 31 false = pair 4294967296 4294967296 := by decide
example : rotate 9223372036854775808 9223372036854775808 32 true = pair 2147483648 2147483648 := by decide
example : rotate 9223372036854775808 9223372036854775808 32 false = pair 2147483648 2147483648 := by decide
example : rotate 9223372036854775808 9223372036854775808 33 true = pair 4294967296 4294967296 := by decide
example : rotate 9223372036854775808 9223372036854775808 33 false = pair 1073741824 1073741824 := by decide
example : rotate 9223372036854775808 9223372036854775808 63 true = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 63 false = pair 1 1 := by decide
example : rotate 9223372036854775808 9223372036854775808 64 true = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 64 false = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 65 true = pair 1 1 := by decide
example : rotate 9223372036854775808 9223372036854775808 65 false = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 95 true = pair 1073741824 1073741824 := by decide
example : rotate 9223372036854775808 9223372036854775808 95 false = pair 4294967296 4294967296 := by decide
example : rotate 9223372036854775808 9223372036854775808 96 true = pair 2147483648 2147483648 := by decide
example : rotate 9223372036854775808 9223372036854775808 96 false = pair 2147483648 2147483648 := by decide
example : rotate 9223372036854775808 9223372036854775808 127 true = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 127 false = pair 1 1 := by decide
example : rotate 9223372036854775808 9223372036854775808 128 true = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 128 false = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 129 true = pair 1 1 := by decide
example : rotate 9223372036854775808 9223372036854775808 129 false = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 255 true = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 255 false = pair 1 1 := by decide
example : rotate 9223372036854775808 9223372036854775808 256 true = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 256 false = pair 9223372036854775808 9223372036854775808 := by decide
example : rotate 9223372036854775808 9223372036854775808 18446744073709551615 true = pair 4611686018427387904 4611686018427387904 := by decide
example : rotate 9223372036854775808 9223372036854775808 18446744073709551615 false = pair 1 1 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 0 true false = pair 12297829382473034410 6148914691236517205 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 0 false false = pair 12297829382473034410 6148914691236517205 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 1 true false = pair 6148914691236517204 12297829382473034411 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 1 false false = pair 15372286728091293013 3074457345618258602 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 2 true false = pair 12297829382473034408 6148914691236517206 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 2 false false = pair 7686143364045646506 1537228672809129301 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 31 true false = pair 6148914689804861440 12297829383188862293 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 31 false false = pair 12297829385336345941 2863311530 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 32 true false = pair 12297829379609722880 6148914692668172970 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 32 false false = pair 6148914692668172970 1431655765 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 33 true false = pair 6148914685509894144 12297829385336345941 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 33 false false = pair 12297829383188862293 715827882 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 63 true false = pair 0 15372286728091293013 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 63 false false = pair 12297829382473034411 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 64 true false = pair 0 12297829382473034410 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 64 false false = pair 6148914691236517205 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 65 true false = pair 0 6148914691236517204 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 65 false false = pair 3074457345618258602 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 95 true false = pair 0 6148914689804861440 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 95 false false = pair 2863311530 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 96 true false = pair 0 12297829379609722880 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 96 false false = pair 1431655765 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 127 true false = pair 0 0 := by decide
example : shift (pair 12297829382473034410 6148914691236517205) 127 false false = pair 0 0 := by decide
example : rotate 12297829382473034410 6148914691236517205 0 true = pair 12297829382473034410 6148914691236517205 := by decide
example : rotate 12297829382473034410 6148914691236517205 0 false = pair 12297829382473034410 6148914691236517205 := by decide
example : rotate 12297829382473034410 6148914691236517205 1 true = pair 6148914691236517204 12297829382473034411 := by decide
example : rotate 12297829382473034410 6148914691236517205 1 false = pair 15372286728091293013 3074457345618258602 := by decide
example : rotate 12297829382473034410 6148914691236517205 2 true = pair 12297829382473034409 6148914691236517206 := by decide
example : rotate 12297829382473034410 6148914691236517205 2 false = pair 7686143364045646506 10760600709663905109 := by decide
example : rotate 12297829382473034410 6148914691236517205 31 true = pair 6148914690520689322 12297829383188862293 := by decide
example : rotate 12297829382473034410 6148914691236517205 31 false = pair 12297829385336345941 6148914688373205674 := by decide
example : rotate 12297829382473034410 6148914691236517205 32 true = pair 12297829381041378645 6148914692668172970 := by decide
example : rotate 12297829382473034410 6148914691236517205 32 false = pair 6148914692668172970 12297829381041378645 := by decide
example : rotate 12297829382473034410 6148914691236517205 33 true = pair 6148914688373205674 12297829385336345941 := by decide
example : rotate 12297829382473034410 6148914691236517205 33 false = pair 12297829383188862293 6148914690520689322 := by decide
example : rotate 12297829382473034410 6148914691236517205 63 true = pair 3074457345618258602 15372286728091293013 := by decide
example : rotate 12297829382473034410 6148914691236517205 63 false = pair 12297829382473034411 6148914691236517204 := by decide
example : rotate 12297829382473034410 6148914691236517205 64 true = pair 6148914691236517205 12297829382473034410 := by decide
example : rotate 12297829382473034410 6148914691236517205 64 false = pair 6148914691236517205 12297829382473034410 := by decide
example : rotate 12297829382473034410 6148914691236517205 65 true = pair 12297829382473034411 6148914691236517204 := by decide
example : rotate 12297829382473034410 6148914691236517205 65 false = pair 3074457345618258602 15372286728091293013 := by decide
example : rotate 12297829382473034410 6148914691236517205 95 true = pair 12297829383188862293 6148914690520689322 := by decide
example : rotate 12297829382473034410 6148914691236517205 95 false = pair 6148914688373205674 12297829385336345941 := by decide
example : rotate 12297829382473034410 6148914691236517205 96 true = pair 6148914692668172970 12297829381041378645 := by decide
example : rotate 12297829382473034410 6148914691236517205 96 false = pair 12297829381041378645 6148914692668172970 := by decide
example : rotate 12297829382473034410 6148914691236517205 127 true = pair 15372286728091293013 3074457345618258602 := by decide
example : rotate 12297829382473034410 6148914691236517205 127 false = pair 6148914691236517204 12297829382473034411 := by decide
example : rotate 12297829382473034410 6148914691236517205 128 true = pair 12297829382473034410 6148914691236517205 := by decide
example : rotate 12297829382473034410 6148914691236517205 128 false = pair 12297829382473034410 6148914691236517205 := by decide
example : rotate 12297829382473034410 6148914691236517205 129 true = pair 6148914691236517204 12297829382473034411 := by decide
example : rotate 12297829382473034410 6148914691236517205 129 false = pair 15372286728091293013 3074457345618258602 := by decide
example : rotate 12297829382473034410 6148914691236517205 255 true = pair 15372286728091293013 3074457345618258602 := by decide
example : rotate 12297829382473034410 6148914691236517205 255 false = pair 6148914691236517204 12297829382473034411 := by decide
example : rotate 12297829382473034410 6148914691236517205 256 true = pair 12297829382473034410 6148914691236517205 := by decide
example : rotate 12297829382473034410 6148914691236517205 256 false = pair 12297829382473034410 6148914691236517205 := by decide
example : rotate 12297829382473034410 6148914691236517205 18446744073709551615 true = pair 15372286728091293013 3074457345618258602 := by decide
example : rotate 12297829382473034410 6148914691236517205 18446744073709551615 false = pair 6148914691236517204 12297829382473034411 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 3 true false = pair 655884233731895160 17790859839977656448 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 3 false false = pair 10248191152060861 2295594818061633090 := by decide
example : rotate 81985529216486895 18364758544493064720 3 true = pair 655884233731895167 17790859839977656448 := by decide
example : rotate 81985529216486895 18364758544493064720 3 false = pair 10248191152060861 18436495882557490754 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 4 true false = pair 1311768467463790320 17134975606245761280 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 4 false false = pair 5124095576030430 1147797409030816545 := by decide
example : rotate 81985529216486895 18364758544493064720 4 true = pair 1311768467463790335 17134975606245761280 := by decide
example : rotate 81985529216486895 18364758544493064720 4 false = pair 5124095576030430 18441619978133521185 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 5 true false = pair 2623536934927580640 15823207138781970944 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 5 false false = pair 9225934084642791023 573898704515408272 := by decide
example : rotate 81985529216486895 18364758544493064720 5 true = pair 2623536934927580671 15823207138781970944 := by decide
example : rotate 81985529216486895 18364758544493064720 5 false = pair 9225934084642791023 9220809989066760592 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 6 true false = pair 5247073869855161280 13199670203854390272 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 6 false false = pair 4612967042321395511 286949352257704136 := by decide
example : rotate 81985529216486895 18364758544493064720 6 true = pair 5247073869855161343 13199670203854390272 := by decide
example : rotate 81985529216486895 18364758544493064720 6 false = pair 4612967042321395511 13833777031388156104 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 7 true false = pair 10494147739710322560 7952596333999228928 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 7 false false = pair 2306483521160697755 143474676128852068 := by decide
example : rotate 81985529216486895 18364758544493064720 7 true = pair 10494147739710322687 7952596333999228928 := by decide
example : rotate 81985529216486895 18364758544493064720 7 false = pair 2306483521160697755 16140260552548853860 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 8 true false = pair 2541551405711093504 15905192667998457857 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 8 false false = pair 1153241760580348877 71737338064426034 := by decide
example : rotate 81985529216486895 18364758544493064720 8 true = pair 2541551405711093758 15905192667998457857 := by decide
example : rotate 81985529216486895 18364758544493064720 8 false = pair 1153241760580348877 17293502313129202738 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 9 true false = pair 5083102811422187008 13363641262287364098 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 9 false false = pair 576620880290174438 35868669032213017 := by decide
example : rotate 81985529216486895 18364758544493064720 9 true = pair 5083102811422187517 13363641262287364098 := by decide
example : rotate 81985529216486895 18364758544493064720 9 false = pair 576620880290174438 17870123193419377177 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 10 true false = pair 10166205622844374016 8280538450865176580 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 10 false false = pair 9511682476999863027 17934334516106508 := by decide
example : rotate 81985529216486895 18364758544493064720 10 true = pair 10166205622844375035 8280538450865176580 := by decide
example : rotate 81985529216486895 18364758544493064720 10 false = pair 9511682476999863027 8935061596709688588 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 11 true false = pair 1885667171979196416 16561076901730353161 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 11 false false = pair 4755841238499931513 8967167258053254 := by decide
example : rotate 81985529216486895 18364758544493064720 11 true = pair 1885667171979198454 16561076901730353161 := by decide
example : rotate 81985529216486895 18364758544493064720 11 false = pair 4755841238499931513 13690902835209620102 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 12 true false = pair 3771334343958392832 14675409729751154706 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 12 false false = pair 2377920619249965756 4483583629026627 := by decide
example : rotate 81985529216486895 18364758544493064720 12 true = pair 3771334343958396909 14675409729751154706 := by decide
example : rotate 81985529216486895 18364758544493064720 12 false = pair 2377920619249965756 16068823454459585859 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 13 true false = pair 7542668687916785664 10904075385792757796 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 13 false false = pair 10412332346479758686 2241791814513313 := by decide
example : rotate 81985529216486895 18364758544493064720 13 true = pair 7542668687916793819 10904075385792757796 := by decide
example : rotate 81985529216486895 18364758544493064720 13 false = pair 10412332346479758686 8034411727229792929 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 14 true false = pair 15085337375833571328 3361406697875963976 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 14 false false = pair 14429538210094655151 1120895907256656 := by decide
example : rotate 81985529216486895 18364758544493064720 14 true = pair 15085337375833587639 3361406697875963976 := by decide
example : rotate 81985529216486895 18364758544493064720 14 false = pair 14429538210094655151 4017205863614896464 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 15 true false = pair 11723930677957591040 6722813395751927953 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 15 false false = pair 7214769105047327575 560447953628328 := by decide
example : rotate 81985529216486895 18364758544493064720 15 true = pair 11723930677957623662 6722813395751927953 := by decide
example : rotate 81985529216486895 18364758544493064720 15 false = pair 7214769105047327575 11231974968662224040 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 16 true false = pair 5001117282205630464 13445626791503855907 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 16 false false = pair 3607384552523663787 280223976814164 := by decide
example : rotate 81985529216486895 18364758544493064720 16 true = pair 5001117282205695708 13445626791503855907 := by decide
example : rotate 81985529216486895 18364758544493064720 16 false = pair 3607384552523663787 14839359521185887828 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 17 true false = pair 10002234564411260928 8444509509298160198 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 17 false false = pair 1803692276261831893 140111988407082 := by decide
example : rotate 81985529216486895 18364758544493064720 17 true = pair 10002234564411391417 8444509509298160198 := by decide
example : rotate 81985529216486895 18364758544493064720 17 false = pair 1803692276261831893 16643051797447719722 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 18 true false = pair 1557725055112970240 16889019018596320397 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 18 false false = pair 901846138130915946 70055994203541 := by decide
example : rotate 81985529216486895 18364758544493064720 18 true = pair 1557725055113231218 16889019018596320397 := by decide
example : rotate 81985529216486895 18364758544493064720 18 false = pair 901846138130915946 17544897935578635669 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 19 true false = pair 3115450110225940480 15331293963483089178 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 19 false false = pair 9674295105920233781 35027997101770 := by decide
example : rotate 81985529216486895 18364758544493064720 19 true = pair 3115450110226462437 15331293963483089178 := by decide
example : rotate 81985529216486895 18364758544493064720 19 false = pair 9674295105920233781 8772448967789317834 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 20 true false = pair 6230900220451880960 12215843853256626740 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 20 false false = pair 4837147552960116890 17513998550885 := by decide
example : rotate 81985529216486895 18364758544493064720 20 true = pair 6230900220452924875 12215843853256626740 := by decide
example : rotate 81985529216486895 18364758544493064720 20 false = pair 4837147552960116890 13609596520749434725 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 21 true false = pair 12461800440903761920 5984943632803701864 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 21 false false = pair 11641945813334834253 8756999275442 := by decide
example : rotate 81985529216486895 18364758544493064720 21 true = pair 12461800440905849751 5984943632803701864 := by decide
example : rotate 81985529216486895 18364758544493064720 21 false = pair 11641945813334834253 6804798260374717362 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 22 true false = pair 6476856808097972224 11969887265607403729 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 22 false false = pair 5820972906667417126 4378499637721 := by decide
example : rotate 81985529216486895 18364758544493064720 22 true = pair 6476856808102147886 11969887265607403729 := by decide
example : rotate 81985529216486895 18364758544493064720 22 false = pair 5820972906667417126 12625771167042134489 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 23 true false = pair 12953713616195944448 5493030457505255842 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 23 false false = pair 12133858490188484371 2189249818860 := by decide
example : rotate 81985529216486895 18364758544493064720 23 true = pair 12953713616204295773 5493030457505255842 := by decide
example : rotate 81985529216486895 18364758544493064720 23 false = pair 12133858490188484371 6312885583521067244 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 24 true false = pair 7460683158682337280 10986060915010511685 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 24 false false = pair 6066929245094242185 1094624909430 := by decide
example : rotate 81985529216486895 18364758544493064720 24 true = pair 7460683158699039930 10986060915010511685 := by decide
example : rotate 81985529216486895 18364758544493064720 24 false = pair 6066929245094242185 12379814828615309430 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 25 true false = pair 14921366317364674560 3525377756311471754 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 25 false false = pair 3033464622547121092 547312454715 := by decide
example : rotate 81985529216486895 18364758544493064720 25 true = pair 14921366317398079861 3525377756311471754 := by decide
example : rotate 81985529216486895 18364758544493064720 25 false = pair 3033464622547121092 15413279451162430523 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 26 true false = pair 11395988561019797504 7050755512622943509 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 26 false false = pair 10740104348128336354 273656227357 := by decide
example : rotate 81985529216486895 18364758544493064720 26 true = pair 11395988561086608106 7050755512622943509 := by decide
example : rotate 81985529216486895 18364758544493064720 26 false = pair 10740104348128336354 7706639725581215261 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 27 true false = pair 4345233048330043392 14101511025245887019 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 27 false false = pair 14593424210918943985 136828113678 := by decide
example : rotate 81985529216486895 18364758544493064720 27 true = pair 4345233048463664596 14101511025245887019 := by decide
example : rotate 81985529216486895 18364758544493064720 27 false = pair 14593424210918943985 3853319862790607630 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 28 true false = pair 8690466096660086784 9756277976782222422 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 28 false false = pair 7296712105459471992 68414056839 := by decide
example : rotate 81985529216486895 18364758544493064720 28 true = pair 8690466096927329193 9756277976782222422 := by decide
example : rotate 81985529216486895 18364758544493064720 28 false = pair 7296712105459471992 11150031968250079623 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 29 true false = pair 17380932193320173568 1065811879854893228 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 29 false false = pair 12871728089584511804 34207028419 := by decide
example : rotate 81985529216486895 18364758544493064720 29 true = pair 17380932193854658387 1065811879854893228 := by decide
example : rotate 81985529216486895 18364758544493064720 29 false = pair 12871728089584511804 5575015984125039811 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 30 true false = pair 16315120312930795520 2131623759709786457 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 30 false false = pair 15659236081647031710 17103514209 := by decide
example : rotate 81985529216486895 18364758544493064720 30 true = pair 16315120313999765158 2131623759709786457 := by decide
example : rotate 81985529216486895 18364758544493064720 30 false = pair 15659236081647031710 2787507992062519905 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 34 true false = pair 2787507974959005696 15659236081647031710 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 34 false false = pair 2131623759709786457 1068969638 := by decide
example : rotate 81985529216486895 18364758544493064720 34 true = pair 2787507992062519905 15659236081647031710 := by decide
example : rotate 81985529216486895 18364758544493064720 34 false = pair 2131623759709786457 16315120313999765158 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 35 true false = pair 5575015949918011392 12871728089584511804 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 35 false false = pair 1065811879854893228 534484819 := by decide
example : rotate 81985529216486895 18364758544493064720 35 true = pair 5575015984125039811 12871728089584511804 := by decide
example : rotate 81985529216486895 18364758544493064720 35 false = pair 1065811879854893228 17380932193854658387 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 36 true false = pair 11150031899836022784 7296712105459471992 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 36 false false = pair 9756277976782222422 267242409 := by decide
example : rotate 81985529216486895 18364758544493064720 36 true = pair 11150031968250079623 7296712105459471992 := by decide
example : rotate 81985529216486895 18364758544493064720 36 false = pair 9756277976782222422 8690466096927329193 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 37 true false = pair 3853319725962493952 14593424210918943985 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 37 false false = pair 14101511025245887019 133621204 := by decide
example : rotate 81985529216486895 18364758544493064720 37 true = pair 3853319862790607630 14593424210918943985 := by decide
example : rotate 81985529216486895 18364758544493064720 37 false = pair 14101511025245887019 4345233048463664596 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 38 true false = pair 7706639451924987904 10740104348128336354 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 38 false false = pair 7050755512622943509 66810602 := by decide
example : rotate 81985529216486895 18364758544493064720 38 true = pair 7706639725581215261 10740104348128336354 := by decide
example : rotate 81985529216486895 18364758544493064720 38 false = pair 7050755512622943509 11395988561086608106 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 39 true false = pair 15413278903849975808 3033464622547121092 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 39 false false = pair 3525377756311471754 33405301 := by decide
example : rotate 81985529216486895 18364758544493064720 39 true = pair 15413279451162430523 3033464622547121092 := by decide
example : rotate 81985529216486895 18364758544493064720 39 false = pair 3525377756311471754 14921366317398079861 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 40 true false = pair 12379813733990400000 6066929245094242185 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 40 false false = pair 10986060915010511685 16702650 := by decide
example : rotate 81985529216486895 18364758544493064720 40 true = pair 12379814828615309430 6066929245094242185 := by decide
example : rotate 81985529216486895 18364758544493064720 40 false = pair 10986060915010511685 7460683158699039930 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 41 true false = pair 6312883394271248384 12133858490188484371 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 41 false false = pair 5493030457505255842 8351325 := by decide
example : rotate 81985529216486895 18364758544493064720 41 true = pair 6312885583521067244 12133858490188484371 := by decide
example : rotate 81985529216486895 18364758544493064720 41 false = pair 5493030457505255842 12953713616204295773 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 42 true false = pair 12625766788542496768 5820972906667417126 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 42 false false = pair 11969887265607403729 4175662 := by decide
example : rotate 81985529216486895 18364758544493064720 42 true = pair 12625771167042134489 5820972906667417126 := by decide
example : rotate 81985529216486895 18364758544493064720 42 false = pair 11969887265607403729 6476856808102147886 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 43 true false = pair 6804789503375441920 11641945813334834253 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 43 false false = pair 5984943632803701864 2087831 := by decide
example : rotate 81985529216486895 18364758544493064720 43 true = pair 6804798260374717362 11641945813334834253 := by decide
example : rotate 81985529216486895 18364758544493064720 43 false = pair 5984943632803701864 12461800440905849751 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 44 true false = pair 13609579006750883840 4837147552960116890 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 44 false false = pair 12215843853256626740 1043915 := by decide
example : rotate 81985529216486895 18364758544493064720 44 true = pair 13609596520749434725 4837147552960116890 := by decide
example : rotate 81985529216486895 18364758544493064720 44 false = pair 12215843853256626740 6230900220452924875 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 45 true false = pair 8772413939792216064 9674295105920233781 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 45 false false = pair 15331293963483089178 521957 := by decide
example : rotate 81985529216486895 18364758544493064720 45 true = pair 8772448967789317834 9674295105920233781 := by decide
example : rotate 81985529216486895 18364758544493064720 45 false = pair 15331293963483089178 3115450110226462437 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 46 true false = pair 17544827879584432128 901846138130915946 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 46 false false = pair 16889019018596320397 260978 := by decide
example : rotate 81985529216486895 18364758544493064720 46 true = pair 17544897935578635669 901846138130915946 := by decide
example : rotate 81985529216486895 18364758544493064720 46 false = pair 16889019018596320397 1557725055113231218 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 47 true false = pair 16642911685459312640 1803692276261831893 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 47 false false = pair 8444509509298160198 130489 := by decide
example : rotate 81985529216486895 18364758544493064720 47 true = pair 16643051797447719722 1803692276261831893 := by decide
example : rotate 81985529216486895 18364758544493064720 47 false = pair 8444509509298160198 10002234564411391417 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 48 true false = pair 14839079297209073664 3607384552523663787 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 48 false false = pair 13445626791503855907 65244 := by decide
example : rotate 81985529216486895 18364758544493064720 48 true = pair 14839359521185887828 3607384552523663787 := by decide
example : rotate 81985529216486895 18364758544493064720 48 false = pair 13445626791503855907 5001117282205695708 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 49 true false = pair 11231414520708595712 7214769105047327575 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 49 false false = pair 6722813395751927953 32622 := by decide
example : rotate 81985529216486895 18364758544493064720 49 true = pair 11231974968662224040 7214769105047327575 := by decide
example : rotate 81985529216486895 18364758544493064720 49 false = pair 6722813395751927953 11723930677957623662 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 50 true false = pair 4016084967707639808 14429538210094655151 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 50 false false = pair 3361406697875963976 16311 := by decide
example : rotate 81985529216486895 18364758544493064720 50 true = pair 4017205863614896464 14429538210094655151 := by decide
example : rotate 81985529216486895 18364758544493064720 50 false = pair 3361406697875963976 15085337375833587639 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 51 true false = pair 8032169935415279616 10412332346479758686 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 51 false false = pair 10904075385792757796 8155 := by decide
example : rotate 81985529216486895 18364758544493064720 51 true = pair 8034411727229792929 10412332346479758686 := by decide
example : rotate 81985529216486895 18364758544493064720 51 false = pair 10904075385792757796 7542668687916793819 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 52 true false = pair 16064339870830559232 2377920619249965756 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 52 false false = pair 14675409729751154706 4077 := by decide
example : rotate 81985529216486895 18364758544493064720 52 true = pair 16068823454459585859 2377920619249965756 := by decide
example : rotate 81985529216486895 18364758544493064720 52 false = pair 14675409729751154706 3771334343958396909 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 53 true false = pair 13681935667951566848 4755841238499931513 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 53 false false = pair 16561076901730353161 2038 := by decide
example : rotate 81985529216486895 18364758544493064720 53 true = pair 13690902835209620102 4755841238499931513 := by decide
example : rotate 81985529216486895 18364758544493064720 53 false = pair 16561076901730353161 1885667171979198454 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 54 true false = pair 8917127262193582080 9511682476999863027 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 54 false false = pair 8280538450865176580 1019 := by decide
example : rotate 81985529216486895 18364758544493064720 54 true = pair 8935061596709688588 9511682476999863027 := by decide
example : rotate 81985529216486895 18364758544493064720 54 false = pair 8280538450865176580 10166205622844375035 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 55 true false = pair 17834254524387164160 576620880290174438 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 55 false false = pair 13363641262287364098 509 := by decide
example : rotate 81985529216486895 18364758544493064720 55 true = pair 17870123193419377177 576620880290174438 := by decide
example : rotate 81985529216486895 18364758544493064720 55 false = pair 13363641262287364098 5083102811422187517 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 56 true false = pair 17221764975064776704 1153241760580348877 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 56 false false = pair 15905192667998457857 254 := by decide
example : rotate 81985529216486895 18364758544493064720 56 true = pair 17293502313129202738 1153241760580348877 := by decide
example : rotate 81985529216486895 18364758544493064720 56 false = pair 15905192667998457857 2541551405711093758 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 57 true false = pair 15996785876420001792 2306483521160697755 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 57 false false = pair 7952596333999228928 127 := by decide
example : rotate 81985529216486895 18364758544493064720 57 true = pair 16140260552548853860 2306483521160697755 := by decide
example : rotate 81985529216486895 18364758544493064720 57 false = pair 7952596333999228928 10494147739710322687 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 58 true false = pair 13546827679130451968 4612967042321395511 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 58 false false = pair 13199670203854390272 63 := by decide
example : rotate 81985529216486895 18364758544493064720 58 true = pair 13833777031388156104 4612967042321395511 := by decide
example : rotate 81985529216486895 18364758544493064720 58 false = pair 13199670203854390272 5247073869855161343 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 59 true false = pair 8646911284551352320 9225934084642791023 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 59 false false = pair 15823207138781970944 31 := by decide
example : rotate 81985529216486895 18364758544493064720 59 true = pair 9220809989066760592 9225934084642791023 := by decide
example : rotate 81985529216486895 18364758544493064720 59 false = pair 15823207138781970944 2623536934927580671 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 60 true false = pair 17293822569102704640 5124095576030430 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 60 false false = pair 17134975606245761280 15 := by decide
example : rotate 81985529216486895 18364758544493064720 60 true = pair 18441619978133521185 5124095576030430 := by decide
example : rotate 81985529216486895 18364758544493064720 60 false = pair 17134975606245761280 1311768467463790335 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 61 true false = pair 16140901064495857664 10248191152060861 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 61 false false = pair 17790859839977656448 7 := by decide
example : rotate 81985529216486895 18364758544493064720 61 true = pair 18436495882557490754 10248191152060861 := by decide
example : rotate 81985529216486895 18364758544493064720 61 false = pair 17790859839977656448 655884233731895167 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 62 true false = pair 13835058055282163712 20496382304121723 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 62 false false = pair 18118801956843604032 3 := by decide
example : rotate 81985529216486895 18364758544493064720 62 true = pair 18426247691405429892 20496382304121723 := by decide
example : rotate 81985529216486895 18364758544493064720 62 false = pair 18118801956843604032 327942116865947583 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 66 true false = pair 0 327942116865947580 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 66 false false = pair 4591189636123266180 0 := by decide
example : rotate 81985529216486895 18364758544493064720 66 true = pair 18118801956843604032 327942116865947583 := by decide
example : rotate 81985529216486895 18364758544493064720 66 false = pair 18426247691405429892 20496382304121723 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 67 true false = pair 0 655884233731895160 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 67 false false = pair 2295594818061633090 0 := by decide
example : rotate 81985529216486895 18364758544493064720 67 true = pair 17790859839977656448 655884233731895167 := by decide
example : rotate 81985529216486895 18364758544493064720 67 false = pair 18436495882557490754 10248191152060861 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 68 true false = pair 0 1311768467463790320 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 68 false false = pair 1147797409030816545 0 := by decide
example : rotate 81985529216486895 18364758544493064720 68 true = pair 17134975606245761280 1311768467463790335 := by decide
example : rotate 81985529216486895 18364758544493064720 68 false = pair 18441619978133521185 5124095576030430 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 69 true false = pair 0 2623536934927580640 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 69 false false = pair 573898704515408272 0 := by decide
example : rotate 81985529216486895 18364758544493064720 69 true = pair 15823207138781970944 2623536934927580671 := by decide
example : rotate 81985529216486895 18364758544493064720 69 false = pair 9220809989066760592 9225934084642791023 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 70 true false = pair 0 5247073869855161280 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 70 false false = pair 286949352257704136 0 := by decide
example : rotate 81985529216486895 18364758544493064720 70 true = pair 13199670203854390272 5247073869855161343 := by decide
example : rotate 81985529216486895 18364758544493064720 70 false = pair 13833777031388156104 4612967042321395511 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 71 true false = pair 0 10494147739710322560 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 71 false false = pair 143474676128852068 0 := by decide
example : rotate 81985529216486895 18364758544493064720 71 true = pair 7952596333999228928 10494147739710322687 := by decide
example : rotate 81985529216486895 18364758544493064720 71 false = pair 16140260552548853860 2306483521160697755 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 72 true false = pair 0 2541551405711093504 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 72 false false = pair 71737338064426034 0 := by decide
example : rotate 81985529216486895 18364758544493064720 72 true = pair 15905192667998457857 2541551405711093758 := by decide
example : rotate 81985529216486895 18364758544493064720 72 false = pair 17293502313129202738 1153241760580348877 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 73 true false = pair 0 5083102811422187008 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 73 false false = pair 35868669032213017 0 := by decide
example : rotate 81985529216486895 18364758544493064720 73 true = pair 13363641262287364098 5083102811422187517 := by decide
example : rotate 81985529216486895 18364758544493064720 73 false = pair 17870123193419377177 576620880290174438 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 74 true false = pair 0 10166205622844374016 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 74 false false = pair 17934334516106508 0 := by decide
example : rotate 81985529216486895 18364758544493064720 74 true = pair 8280538450865176580 10166205622844375035 := by decide
example : rotate 81985529216486895 18364758544493064720 74 false = pair 8935061596709688588 9511682476999863027 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 75 true false = pair 0 1885667171979196416 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 75 false false = pair 8967167258053254 0 := by decide
example : rotate 81985529216486895 18364758544493064720 75 true = pair 16561076901730353161 1885667171979198454 := by decide
example : rotate 81985529216486895 18364758544493064720 75 false = pair 13690902835209620102 4755841238499931513 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 76 true false = pair 0 3771334343958392832 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 76 false false = pair 4483583629026627 0 := by decide
example : rotate 81985529216486895 18364758544493064720 76 true = pair 14675409729751154706 3771334343958396909 := by decide
example : rotate 81985529216486895 18364758544493064720 76 false = pair 16068823454459585859 2377920619249965756 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 77 true false = pair 0 7542668687916785664 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 77 false false = pair 2241791814513313 0 := by decide
example : rotate 81985529216486895 18364758544493064720 77 true = pair 10904075385792757796 7542668687916793819 := by decide
example : rotate 81985529216486895 18364758544493064720 77 false = pair 8034411727229792929 10412332346479758686 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 78 true false = pair 0 15085337375833571328 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 78 false false = pair 1120895907256656 0 := by decide
example : rotate 81985529216486895 18364758544493064720 78 true = pair 3361406697875963976 15085337375833587639 := by decide
example : rotate 81985529216486895 18364758544493064720 78 false = pair 4017205863614896464 14429538210094655151 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 79 true false = pair 0 11723930677957591040 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 79 false false = pair 560447953628328 0 := by decide
example : rotate 81985529216486895 18364758544493064720 79 true = pair 6722813395751927953 11723930677957623662 := by decide
example : rotate 81985529216486895 18364758544493064720 79 false = pair 11231974968662224040 7214769105047327575 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 80 true false = pair 0 5001117282205630464 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 80 false false = pair 280223976814164 0 := by decide
example : rotate 81985529216486895 18364758544493064720 80 true = pair 13445626791503855907 5001117282205695708 := by decide
example : rotate 81985529216486895 18364758544493064720 80 false = pair 14839359521185887828 3607384552523663787 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 81 true false = pair 0 10002234564411260928 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 81 false false = pair 140111988407082 0 := by decide
example : rotate 81985529216486895 18364758544493064720 81 true = pair 8444509509298160198 10002234564411391417 := by decide
example : rotate 81985529216486895 18364758544493064720 81 false = pair 16643051797447719722 1803692276261831893 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 82 true false = pair 0 1557725055112970240 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 82 false false = pair 70055994203541 0 := by decide
example : rotate 81985529216486895 18364758544493064720 82 true = pair 16889019018596320397 1557725055113231218 := by decide
example : rotate 81985529216486895 18364758544493064720 82 false = pair 17544897935578635669 901846138130915946 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 83 true false = pair 0 3115450110225940480 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 83 false false = pair 35027997101770 0 := by decide
example : rotate 81985529216486895 18364758544493064720 83 true = pair 15331293963483089178 3115450110226462437 := by decide
example : rotate 81985529216486895 18364758544493064720 83 false = pair 8772448967789317834 9674295105920233781 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 84 true false = pair 0 6230900220451880960 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 84 false false = pair 17513998550885 0 := by decide
example : rotate 81985529216486895 18364758544493064720 84 true = pair 12215843853256626740 6230900220452924875 := by decide
example : rotate 81985529216486895 18364758544493064720 84 false = pair 13609596520749434725 4837147552960116890 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 85 true false = pair 0 12461800440903761920 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 85 false false = pair 8756999275442 0 := by decide
example : rotate 81985529216486895 18364758544493064720 85 true = pair 5984943632803701864 12461800440905849751 := by decide
example : rotate 81985529216486895 18364758544493064720 85 false = pair 6804798260374717362 11641945813334834253 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 86 true false = pair 0 6476856808097972224 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 86 false false = pair 4378499637721 0 := by decide
example : rotate 81985529216486895 18364758544493064720 86 true = pair 11969887265607403729 6476856808102147886 := by decide
example : rotate 81985529216486895 18364758544493064720 86 false = pair 12625771167042134489 5820972906667417126 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 87 true false = pair 0 12953713616195944448 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 87 false false = pair 2189249818860 0 := by decide
example : rotate 81985529216486895 18364758544493064720 87 true = pair 5493030457505255842 12953713616204295773 := by decide
example : rotate 81985529216486895 18364758544493064720 87 false = pair 6312885583521067244 12133858490188484371 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 88 true false = pair 0 7460683158682337280 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 88 false false = pair 1094624909430 0 := by decide
example : rotate 81985529216486895 18364758544493064720 88 true = pair 10986060915010511685 7460683158699039930 := by decide
example : rotate 81985529216486895 18364758544493064720 88 false = pair 12379814828615309430 6066929245094242185 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 89 true false = pair 0 14921366317364674560 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 89 false false = pair 547312454715 0 := by decide
example : rotate 81985529216486895 18364758544493064720 89 true = pair 3525377756311471754 14921366317398079861 := by decide
example : rotate 81985529216486895 18364758544493064720 89 false = pair 15413279451162430523 3033464622547121092 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 90 true false = pair 0 11395988561019797504 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 90 false false = pair 273656227357 0 := by decide
example : rotate 81985529216486895 18364758544493064720 90 true = pair 7050755512622943509 11395988561086608106 := by decide
example : rotate 81985529216486895 18364758544493064720 90 false = pair 7706639725581215261 10740104348128336354 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 91 true false = pair 0 4345233048330043392 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 91 false false = pair 136828113678 0 := by decide
example : rotate 81985529216486895 18364758544493064720 91 true = pair 14101511025245887019 4345233048463664596 := by decide
example : rotate 81985529216486895 18364758544493064720 91 false = pair 3853319862790607630 14593424210918943985 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 92 true false = pair 0 8690466096660086784 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 92 false false = pair 68414056839 0 := by decide
example : rotate 81985529216486895 18364758544493064720 92 true = pair 9756277976782222422 8690466096927329193 := by decide
example : rotate 81985529216486895 18364758544493064720 92 false = pair 11150031968250079623 7296712105459471992 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 93 true false = pair 0 17380932193320173568 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 93 false false = pair 34207028419 0 := by decide
example : rotate 81985529216486895 18364758544493064720 93 true = pair 1065811879854893228 17380932193854658387 := by decide
example : rotate 81985529216486895 18364758544493064720 93 false = pair 5575015984125039811 12871728089584511804 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 94 true false = pair 0 16315120312930795520 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 94 false false = pair 17103514209 0 := by decide
example : rotate 81985529216486895 18364758544493064720 94 true = pair 2131623759709786457 16315120313999765158 := by decide
example : rotate 81985529216486895 18364758544493064720 94 false = pair 2787507992062519905 15659236081647031710 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 97 true false = pair 0 1393753987479502848 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 97 false false = pair 2137939276 0 := by decide
example : rotate 81985529216486895 18364758544493064720 97 true = pair 17052990077678291663 1393753996031259952 := by decide
example : rotate 81985529216486895 18364758544493064720 97 false = pair 14183496554289978700 4263247519419572915 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 98 true false = pair 0 2787507974959005696 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 98 false false = pair 1068969638 0 := by decide
example : rotate 81985529216486895 18364758544493064720 98 true = pair 15659236081647031710 2787507992062519905 := by decide
example : rotate 81985529216486895 18364758544493064720 98 false = pair 16315120313999765158 2131623759709786457 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 99 true false = pair 0 5575015949918011392 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 99 false false = pair 534484819 0 := by decide
example : rotate 81985529216486895 18364758544493064720 99 true = pair 12871728089584511804 5575015984125039811 := by decide
example : rotate 81985529216486895 18364758544493064720 99 false = pair 17380932193854658387 1065811879854893228 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 100 true false = pair 0 11150031899836022784 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 100 false false = pair 267242409 0 := by decide
example : rotate 81985529216486895 18364758544493064720 100 true = pair 7296712105459471992 11150031968250079623 := by decide
example : rotate 81985529216486895 18364758544493064720 100 false = pair 8690466096927329193 9756277976782222422 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 101 true false = pair 0 3853319725962493952 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 101 false false = pair 133621204 0 := by decide
example : rotate 81985529216486895 18364758544493064720 101 true = pair 14593424210918943985 3853319862790607630 := by decide
example : rotate 81985529216486895 18364758544493064720 101 false = pair 4345233048463664596 14101511025245887019 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 102 true false = pair 0 7706639451924987904 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 102 false false = pair 66810602 0 := by decide
example : rotate 81985529216486895 18364758544493064720 102 true = pair 10740104348128336354 7706639725581215261 := by decide
example : rotate 81985529216486895 18364758544493064720 102 false = pair 11395988561086608106 7050755512622943509 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 103 true false = pair 0 15413278903849975808 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 103 false false = pair 33405301 0 := by decide
example : rotate 81985529216486895 18364758544493064720 103 true = pair 3033464622547121092 15413279451162430523 := by decide
example : rotate 81985529216486895 18364758544493064720 103 false = pair 14921366317398079861 3525377756311471754 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 104 true false = pair 0 12379813733990400000 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 104 false false = pair 16702650 0 := by decide
example : rotate 81985529216486895 18364758544493064720 104 true = pair 6066929245094242185 12379814828615309430 := by decide
example : rotate 81985529216486895 18364758544493064720 104 false = pair 7460683158699039930 10986060915010511685 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 105 true false = pair 0 6312883394271248384 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 105 false false = pair 8351325 0 := by decide
example : rotate 81985529216486895 18364758544493064720 105 true = pair 12133858490188484371 6312885583521067244 := by decide
example : rotate 81985529216486895 18364758544493064720 105 false = pair 12953713616204295773 5493030457505255842 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 106 true false = pair 0 12625766788542496768 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 106 false false = pair 4175662 0 := by decide
example : rotate 81985529216486895 18364758544493064720 106 true = pair 5820972906667417126 12625771167042134489 := by decide
example : rotate 81985529216486895 18364758544493064720 106 false = pair 6476856808102147886 11969887265607403729 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 107 true false = pair 0 6804789503375441920 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 107 false false = pair 2087831 0 := by decide
example : rotate 81985529216486895 18364758544493064720 107 true = pair 11641945813334834253 6804798260374717362 := by decide
example : rotate 81985529216486895 18364758544493064720 107 false = pair 12461800440905849751 5984943632803701864 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 108 true false = pair 0 13609579006750883840 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 108 false false = pair 1043915 0 := by decide
example : rotate 81985529216486895 18364758544493064720 108 true = pair 4837147552960116890 13609596520749434725 := by decide
example : rotate 81985529216486895 18364758544493064720 108 false = pair 6230900220452924875 12215843853256626740 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 109 true false = pair 0 8772413939792216064 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 109 false false = pair 521957 0 := by decide
example : rotate 81985529216486895 18364758544493064720 109 true = pair 9674295105920233781 8772448967789317834 := by decide
example : rotate 81985529216486895 18364758544493064720 109 false = pair 3115450110226462437 15331293963483089178 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 110 true false = pair 0 17544827879584432128 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 110 false false = pair 260978 0 := by decide
example : rotate 81985529216486895 18364758544493064720 110 true = pair 901846138130915946 17544897935578635669 := by decide
example : rotate 81985529216486895 18364758544493064720 110 false = pair 1557725055113231218 16889019018596320397 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 111 true false = pair 0 16642911685459312640 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 111 false false = pair 130489 0 := by decide
example : rotate 81985529216486895 18364758544493064720 111 true = pair 1803692276261831893 16643051797447719722 := by decide
example : rotate 81985529216486895 18364758544493064720 111 false = pair 10002234564411391417 8444509509298160198 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 112 true false = pair 0 14839079297209073664 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 112 false false = pair 65244 0 := by decide
example : rotate 81985529216486895 18364758544493064720 112 true = pair 3607384552523663787 14839359521185887828 := by decide
example : rotate 81985529216486895 18364758544493064720 112 false = pair 5001117282205695708 13445626791503855907 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 113 true false = pair 0 11231414520708595712 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 113 false false = pair 32622 0 := by decide
example : rotate 81985529216486895 18364758544493064720 113 true = pair 7214769105047327575 11231974968662224040 := by decide
example : rotate 81985529216486895 18364758544493064720 113 false = pair 11723930677957623662 6722813395751927953 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 114 true false = pair 0 4016084967707639808 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 114 false false = pair 16311 0 := by decide
example : rotate 81985529216486895 18364758544493064720 114 true = pair 14429538210094655151 4017205863614896464 := by decide
example : rotate 81985529216486895 18364758544493064720 114 false = pair 15085337375833587639 3361406697875963976 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 115 true false = pair 0 8032169935415279616 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 115 false false = pair 8155 0 := by decide
example : rotate 81985529216486895 18364758544493064720 115 true = pair 10412332346479758686 8034411727229792929 := by decide
example : rotate 81985529216486895 18364758544493064720 115 false = pair 7542668687916793819 10904075385792757796 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 116 true false = pair 0 16064339870830559232 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 116 false false = pair 4077 0 := by decide
example : rotate 81985529216486895 18364758544493064720 116 true = pair 2377920619249965756 16068823454459585859 := by decide
example : rotate 81985529216486895 18364758544493064720 116 false = pair 3771334343958396909 14675409729751154706 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 117 true false = pair 0 13681935667951566848 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 117 false false = pair 2038 0 := by decide
example : rotate 81985529216486895 18364758544493064720 117 true = pair 4755841238499931513 13690902835209620102 := by decide
example : rotate 81985529216486895 18364758544493064720 117 false = pair 1885667171979198454 16561076901730353161 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 118 true false = pair 0 8917127262193582080 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 118 false false = pair 1019 0 := by decide
example : rotate 81985529216486895 18364758544493064720 118 true = pair 9511682476999863027 8935061596709688588 := by decide
example : rotate 81985529216486895 18364758544493064720 118 false = pair 10166205622844375035 8280538450865176580 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 119 true false = pair 0 17834254524387164160 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 119 false false = pair 509 0 := by decide
example : rotate 81985529216486895 18364758544493064720 119 true = pair 576620880290174438 17870123193419377177 := by decide
example : rotate 81985529216486895 18364758544493064720 119 false = pair 5083102811422187517 13363641262287364098 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 120 true false = pair 0 17221764975064776704 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 120 false false = pair 254 0 := by decide
example : rotate 81985529216486895 18364758544493064720 120 true = pair 1153241760580348877 17293502313129202738 := by decide
example : rotate 81985529216486895 18364758544493064720 120 false = pair 2541551405711093758 15905192667998457857 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 121 true false = pair 0 15996785876420001792 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 121 false false = pair 127 0 := by decide
example : rotate 81985529216486895 18364758544493064720 121 true = pair 2306483521160697755 16140260552548853860 := by decide
example : rotate 81985529216486895 18364758544493064720 121 false = pair 10494147739710322687 7952596333999228928 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 122 true false = pair 0 13546827679130451968 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 122 false false = pair 63 0 := by decide
example : rotate 81985529216486895 18364758544493064720 122 true = pair 4612967042321395511 13833777031388156104 := by decide
example : rotate 81985529216486895 18364758544493064720 122 false = pair 5247073869855161343 13199670203854390272 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 123 true false = pair 0 8646911284551352320 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 123 false false = pair 31 0 := by decide
example : rotate 81985529216486895 18364758544493064720 123 true = pair 9225934084642791023 9220809989066760592 := by decide
example : rotate 81985529216486895 18364758544493064720 123 false = pair 2623536934927580671 15823207138781970944 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 124 true false = pair 0 17293822569102704640 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 124 false false = pair 15 0 := by decide
example : rotate 81985529216486895 18364758544493064720 124 true = pair 5124095576030430 18441619978133521185 := by decide
example : rotate 81985529216486895 18364758544493064720 124 false = pair 1311768467463790335 17134975606245761280 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 125 true false = pair 0 16140901064495857664 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 125 false false = pair 7 0 := by decide
example : rotate 81985529216486895 18364758544493064720 125 true = pair 10248191152060861 18436495882557490754 := by decide
example : rotate 81985529216486895 18364758544493064720 125 false = pair 655884233731895167 17790859839977656448 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 126 true false = pair 0 13835058055282163712 := by decide
example : shift (pair 81985529216486895 18364758544493064720) 126 false false = pair 3 0 := by decide
example : rotate 81985529216486895 18364758544493064720 126 true = pair 20496382304121723 18426247691405429892 := by decide
example : rotate 81985529216486895 18364758544493064720 126 false = pair 327942116865947583 18118801956843604032 := by decide
example : shift (pair 9223372036854775808 0) 1 true false = pair 0 1 := by decide
example : shift (pair 0 2) 65 false false = pair 1 0 := by decide
example : rotate 0 9223372036854775808 1 true = pair 1 0 := by decide
#print axioms rank_mod
#print axioms rank_div
#print axioms rank_bound
#print axioms or_rank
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
#print axioms left_small_route
#print axioms left_large_route
#print axioms right_small_route
#print axioms right_word_route
#print axioms right_large_route
#print axioms left_small_bit
#print axioms left_large_bit
#print axioms left_all_bit
#print axioms right_small_bit
#print axioms right_large_bit
#print axioms right_word_bit
#print axioms right_all_bit
#print axioms unsigned_left_rank
#print axioms unsigned_right_rank
#print axioms rotate_count
#print axioms rotate_route
#print axioms rotate_count_bound
#print axioms rotate_rank_nonzero
#print axioms rotate_rank_zero
#print axioms rotate_periodic
end Vesper.DdcWideRotateFullProof
