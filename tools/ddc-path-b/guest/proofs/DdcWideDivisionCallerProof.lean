import WideDivisionCallerExtract

namespace Vesper.DdcWideDivisionCallerProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev wideBits : Nat := 128
abbrev wordBits : UInt64 := 64
abbrev lastBit : UInt64 := 127
abbrev wordBitMask : UInt64 := 63
abbrev entryCost : Nat := 2
abbrev terminalCost : Nat := 4
abbrev noSubtractCost : Nat := 7
abbrev subtractCost : Nat := 9

def loop (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) : Option Pair :=
  «$block_divide_1$fuel» (m := Option) fuel step bound q r quotient x y

def bitPosition (step : UInt64) : UInt64 := lastBit - step

def wordAt (x : Pair) (i : UInt64) : UInt64 :=
  if wordBits ≤ i then x.hi else x.lo

def bitIndex (i : UInt64) : UInt32 :=
  UInt32.ofInt (Int.ofNat (i &&& wordBitMask).toNat)

def brought (r : Pair) (word : UInt64) (i : UInt64) : Pair :=
  let shifted := shift r 1 true false
  { shifted with lo := shifted.lo ||| (wrapping_shr_u64 word (bitIndex i) &&& 1) }

def setQuotientBit (q : Pair) (i : UInt64) (b : UInt32) : Pair :=
  let flag := wrapping_shl_u64 1 b
  if wordBits ≤ i then { q with hi := q.hi ||| flag }
  else { q with lo := q.lo ||| flag }

-- The entry and terminal branches contain two and four fuel-consuming
-- calls, respectively; the loop state is the actual emitted argument list.
theorem entry_exact (fuel : Nat) (x y : Pair) (quotient : Bool) :
    «divide$fuel» (m := Option) (fuel + entryCost) x y quotient =
      loop fuel 0 128 (pair 0 0) (pair 0 0) quotient x y := by
  rfl

theorem terminal_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (h : ¬ step < bound) :
    loop (fuel + terminalCost) step bound q r quotient x y =
      some (if quotient then q else r) := by
  cases quotient <;>
    simp [loop, terminalCost, «$block_divide_1$fuel», «$block_divide_3$fuel»,
      «$block_divide_14$fuel», «$block_divide_15$fuel», «$block_divide_16$fuel», h]

theorem enter_step (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (h : step < bound) :
    loop (fuel+1) step bound q r quotient x y =
      «$block_divide_2$fuel» (m := Option) fuel step bound q r quotient x y := by
  simp [loop, «$block_divide_1$fuel», h]

-- Two calls select the source bit position and word.
theorem select_word_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) :
    «$block_divide_2$fuel» (m := Option) (fuel+2) step bound q r quotient x y =
      «$block_divide_6$fuel» (m := Option) fuel step bound (bitPosition step)
        q r quotient x y (wordAt x (bitPosition step)) := by
  by_cases h : (64 : UInt64) ≤ 127 - step <;>
    simp [«$block_divide_2$fuel», «$block_divide_4$fuel», «$block_divide_5$fuel»,
      bitPosition, lastBit, wordAt, wordBits, h]

-- One call brings down the actual source bit and branches on the
-- resulting remainder against the actual divisor.
theorem bring_exact (fuel : Nat) (step bound i : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (word : UInt64) :
    «$block_divide_6$fuel» (m := Option) (fuel+1) step bound i q r quotient x y word =
      if less (brought r word i) y then
        «$block_divide_8$fuel» (m := Option) fuel step bound q (brought r word i) quotient x y
      else
        «$block_divide_7$fuel» (m := Option) fuel step bound i q (bitIndex i)
          (brought r word i) quotient x y := by
  by_cases h : less (brought r word i) y = true <;>
    simp [«$block_divide_6$fuel», brought, bitIndex, wordBitMask] at * <;> simp_all

-- Three calls return to the loop without changing q or the brought remainder.
theorem no_subtract_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) :
    «$block_divide_8$fuel» (m := Option) (fuel+3) step bound q r quotient x y =
      loop fuel (step+1) bound q r quotient x y := by
  rfl

-- Five calls subtract y, OR the correct quotient-word bit, and advance.
theorem subtract_exact (fuel : Nat) (step bound i : UInt64) (q r : Pair) (b : UInt32)
    (quotient : Bool) (x y : Pair) :
    «$block_divide_7$fuel» (m := Option) (fuel+5) step bound i q b r quotient x y =
      loop fuel (step+1) bound (setQuotientBit q i b) (add r (neg y)) quotient x y := by
  by_cases h : (64 : UInt64) ≤ i <;>
    simp [«$block_divide_7$fuel», «$block_divide_10$fuel», «$block_divide_11$fuel»,
      «$block_divide_12$fuel», «$block_divide_9$fuel», «$block_divide_13$fuel»,
      loop, setQuotientBit, wordBits, h]

theorem step_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (h : step < bound) :
    loop (fuel + subtractCost) step bound q r quotient x y =
      let i := bitPosition step
      let next := brought r (wordAt x i) i
      if less next y then loop (fuel+2) (step+1) bound q next quotient x y
      else loop fuel (step+1) bound (setQuotientBit q i (bitIndex i))
        (add next (neg y)) quotient x y := by
  change loop (fuel+9) step bound q r quotient x y = _
  rw [enter_step (fuel+8) step bound q r quotient x y h,
    select_word_exact (fuel+6) step bound q r quotient x y,
    bring_exact (fuel+5) step bound (bitPosition step) q r quotient x y
      (wordAt x (bitPosition step))]
  dsimp only
  split
  · exact no_subtract_exact (fuel+2) step bound q _ quotient x y
  · exact subtract_exact fuel step bound (bitPosition step) q _ _ quotient x y


abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456
abbrev H : Nat := 170141183460469231731687303715884105728
abbrev Half : Nat := 9223372036854775808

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


-- Exact original rotate/multiply lowering of the wrapping left shift.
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

theorem bitIndex_nat (i : UInt64) : (bitIndex i).toNat = i.toNat % 64 := by
  have mask : (i &&& wordBitMask).toNat = i.toNat % 64 := by
    rw [UInt64.toNat_and]
    change i.toNat &&& (2^6-1) = i.toNat % 2^6
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have bound : (i &&& wordBitMask).toNat < 2^32 := by
    rw [mask]
    have h := Nat.mod_lt i.toNat (by decide : 0 < 64)
    omega
  unfold bitIndex
  rw [cast32_nat _ bound, mask]

def inputBit (x : Pair) (i : UInt64) : Nat :=
  (wrapping_shr_u64 (wordAt x i) (bitIndex i) &&& 1).toNat

theorem input_bit_exact (x : Pair) (i : UInt64) (hi : i.toNat < 128) :
    inputBit x i = rank x / 2^i.toNat % 2 := by
  have hb : (bitIndex i).toNat < 64 := by
    rw [bitIndex_nat]
    exact Nat.mod_lt _ (by decide)
  unfold inputBit
  rw [UInt64.toNat_and]
  change (wrapping_shr_u64 (wordAt x i) (bitIndex i)).toNat &&& 1 =
    rank x / 2^i.toNat % 2
  rw [Nat.and_one_is_mod, shift_nat _ _ hb, bitIndex_nat,
    ← Nat.toNat_testBit, ← Nat.toNat_testBit]
  apply congrArg Bool.toNat
  rw [rank_bit]
  by_cases h : i.toNat < 64
  · have hw : ¬ wordBits ≤ i := by
      simp [wordBits,UInt64.le_iff_toNat_le]
      omega
    simp [wordAt,hw,h,Nat.mod_eq_of_lt h]
  · have hw : wordBits ≤ i := by
      simp [wordBits,UInt64.le_iff_toNat_le]
      omega
    have rem : i.toNat % 64 = i.toNat-64 := by omega
    simp [wordAt,hw,h,rem]

theorem flag_nat (i : UInt64) :
    (wrapping_shl_u64 1 (bitIndex i)).toNat = 2^(i.toNat%64) := by
  have h := Nat.mod_lt i.toNat (by decide : 0 < 64)
  have hb : (bitIndex i).toNat < 64 := by rwa [bitIndex_nat]
  rw [shl_nat _ _ hb, bitIndex_nat]
  change (1*2^(i.toNat%64))%M = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt]
  change 2^(i.toNat%64) < 2^64
  exact Nat.pow_lt_pow_right (by decide) h

def quotientMark (i : UInt64) : Pair :=
  let flag := wrapping_shl_u64 1 (bitIndex i)
  if wordBits ≤ i then pair 0 flag else pair flag 0

theorem mark_rank (i : UInt64) (hi : i.toNat < 128) :
    rank (quotientMark i) = 2^i.toNat := by
  by_cases hw : wordBits ≤ i
  · have hge : 64 ≤ i.toNat := by simpa [wordBits, UInt64.le_iff_toNat_le] using hw
    have rem : i.toNat%64 = i.toNat-64 := by omega
    simp [quotientMark,rank,pair,Id.run,pure,hw,flag_nat,rem]
    change 2^64 * 2^(i.toNat-64) = 2^i.toNat
    rw [← Nat.pow_add,show 64+(i.toNat-64)=i.toNat by omega]
  · have hlt : i.toNat < 64 := by simp [wordBits,UInt64.le_iff_toNat_le] at hw; omega
    simp [quotientMark,rank,pair,Id.run,pure,hw,flag_nat,Nat.mod_eq_of_lt hlt]

theorem set_bit_pair (q : Pair) (i : UInt64) :
    setQuotientBit q i (bitIndex i) =
      pair (q.lo ||| (quotientMark i).lo) (q.hi ||| (quotientMark i).hi) := by
  by_cases h : wordBits ≤ i <;> simp [setQuotientBit,quotientMark,pair,Id.run,pure,h]

theorem set_bit_rank (q : Pair) (i : UInt64) (hi : i.toNat < 128) :
    rank (setQuotientBit q i (bitIndex i)) = rank q ||| 2^i.toNat := by
  rw [set_bit_pair, or_rank, mark_rank i hi]

theorem set_bit_increment (q : Pair) (i : UInt64) (hi : i.toNat < 128)
    (h : rank q % 2^(i.toNat+1) = 0) :
    rank (setQuotientBit q i (bitIndex i)) = rank q + 2^i.toNat := by
  rw [set_bit_rank q i hi]
  apply or_low _ _ (i.toNat+1) h
  rw [Nat.pow_succ]
  have hp := Nat.two_pow_pos i.toNat
  omega

theorem shl_one_nat (x : UInt64) :
    (wrapping_shl_u64 x 1).toNat = (2*x.toNat)%M := by
  rw [shl_nat x 1 (by decide)]
  change (x.toNat*2)%M = _
  rw [Nat.mul_comm]

theorem shr63_nat (x : UInt64) :
    (wrapping_shr_u64 x 63).toNat = x.toNat/Half := by
  exact shift_nat x 63 (by decide)

theorem shift_one_pair (r : Pair) :
    shift r 1 true false =
      pair (wrapping_shl_u64 r.lo 1)
        (wrapping_shl_u64 r.hi 1 ||| wrapping_shr_u64 r.lo 63) := by
  simp [shift,Id.run,pure,pair]
  congr 2

theorem shift_one_rank (r : Pair) :
    rank (shift r 1 true false) = (2*rank r)%W := by
  have lo := r.lo.toNat_lt
  have hi := r.hi.toNat_lt
  have he : ((2*r.hi.toNat)%M)%2 = 0 := by simp [M] <;> omega
  have hb : r.lo.toNat/Half < 2 := by simp [Half] at *; omega
  have ho := or_low ((2*r.hi.toNat)%M) (r.lo.toNat/Half) 1 he hb
  rw [shift_one_pair]
  simp only [rank,pair,«$block_pair_0»,Id.run,Pure.pure,UInt64.toNat_or,shl_one_nat,shr63_nat,ho]
  simp only [M,W,Half] at *
  omega

theorem shift_lo_even (r : Pair) :
    (shift r 1 true false).lo.toNat % 2 = 0 := by
  rw [shift_one_pair]
  simp [pair,Id.run,pure,shl_one_nat,M] <;> omega

theorem brought_rank (r x : Pair) (i : UInt64) (hi : i.toNat < 128) :
    rank (brought r (wordAt x i) i) = (2*rank r)%W + inputBit x i := by
  have hbit : inputBit x i < 2 := by
    rw [input_bit_exact x i hi]
    exact Nat.mod_lt _ (by decide)
  have he := shift_lo_even r
  have ho := or_low (shift r 1 true false).lo.toNat (inputBit x i) 1 he hbit
  have hs := shift_one_rank r
  simp only [brought,rank,UInt64.toNat_or]
  change ((shift r 1 true false).lo.toNat ||| inputBit x i) +
    M*(shift r 1 true false).hi.toNat = (2*rank r)%W + inputBit x i
  rw [ho]
  change (shift r 1 true false).lo.toNat + M*(shift r 1 true false).hi.toNat = (2*rank r)%W at hs
  omega


def tValue (r x : Pair) (i : UInt64) : Nat := 2*rank r + inputBit x i

def nextR (r x y : Pair) (i : UInt64) : Pair :=
  let t := brought r (wordAt x i) i
  if less t y then t else add t (neg y)

def nextQ (q r x y : Pair) (i : UInt64) : Pair :=
  let t := brought r (wordAt x i) i
  if less t y then q else setQuotientBit q i (bitIndex i)

theorem brought_exact (r x : Pair) (i : UInt64) (hi : i.toNat < 128)
    (hr : rank r < H) :
    rank (brought r (wordAt x i) i) = tValue r x i := by
  rw [brought_rank r x i hi, Nat.mod_eq_of_lt]
  · rfl
  · simp only [H,W] at *
    omega

theorem remainder_transition (r x y : Pair) (i : UInt64) (hi : i.toNat < 128)
    (hr : rank r < rank y) (half : rank r < H) :
    rank (nextR r x y i) =
      (if rank y ≤ tValue r x i then tValue r x i-rank y else tValue r x i) ∧
    rank (nextR r x y i) < rank y := by
  have bt := brought_exact r x i hi half
  have hb : inputBit x i < 2 := by
    rw [input_bit_exact x i hi]
    exact Nat.mod_lt _ (by decide)
  have tw : tValue r x i < W := by
    unfold tValue
    simp only [H,W] at *
    omega
  by_cases h : less (brought r (wordAt x i) i) y = true
  · have hl := (less_exact _ _).mp h
    rw [bt] at hl
    simp [nextR,h,bt,Nat.not_le.mpr hl,hl]
  · have hn : rank y ≤ tValue r x i := by
      have hn' : ¬ rank (brought r (wordAt x i) i) < rank y :=
        fun hh => h ((less_exact _ _).mpr hh)
      rw [bt] at hn'
      omega
    have sub : rank (add (brought r (wordAt x i) i) (neg y)) = tValue r x i-rank y := by
      rw [sub_exact,bt]
      simp only [W] at *
      omega
    simp [nextR,h,hn,sub]
    unfold tValue at *
    omega

theorem quotient_transition (q r x y : Pair) (i : UInt64) (hi : i.toNat < 128)
    (half : rank r < H) (align : rank q % 2^(i.toNat+1)=0) :
    rank (nextQ q r x y i) =
      rank q + (if rank y ≤ tValue r x i then 2^i.toNat else 0) := by
  have bt := brought_exact r x i hi half
  by_cases h : less (brought r (wordAt x i) i) y = true
  · have hl := (less_exact _ _).mp h
    rw [bt] at hl
    simp [nextQ,h,Nat.not_le.mpr hl]
  · have hn : rank y ≤ tValue r x i := by
      have hn' : ¬ rank (brought r (wordAt x i) i) < rank y :=
        fun hh => h ((less_exact _ _).mpr hh)
      rw [bt] at hn'
      omega
    simp [nextQ,h,hn,set_bit_increment q i hi align]

def PrefixInvariant (x y q r : Pair) (remaining : Nat) : Prop :=
  rank q % 2^remaining = 0 ∧
  rank x / 2^remaining = (rank q / 2^remaining)*rank y + rank r ∧
  rank r < rank y

-- The processed prefix has at least one bit left. Hence the remainder
-- is below 2^127 before bringing down that bit, without assuming
-- that a 129-bit shift would fit.
theorem prefix_remainder_bound (x y q r : Pair) (i : Nat)
    (h : PrefixInvariant x y q r (i+1)) : rank r < H := by
  obtain ⟨_,balance,_⟩ := h
  have bx := rank_bound x
  have hp : 2 ≤ 2^(i+1) := Nat.one_lt_two_pow (by omega)
  have hp2 := Nat.mul_le_mul_left H hp
  have bound : rank x / 2^(i+1) < H := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    simp only [H,W] at *
    omega
  have hrem : rank r ≤ rank x / 2^(i+1) := by
    rw [balance]
    omega
  omega

theorem prefix_next (x i : Nat) :
    x/2^i = 2*(x/2^(i+1)) + (x/2^i)%2 := by
  have h := Nat.mod_add_div (x/2^i) 2
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h
  change (x / 2^i)%2 + 2*(x / 2^(i+1)) = x / 2^i at h
  omega

theorem aligned_increment (q i c : Nat) (h : q % 2^(i+1) = 0) :
    (q+2^i*c)%2^i = 0 ∧
    (q+2^i*c)/2^i = 2*(q/2^(i+1))+c := by
  have hq := Nat.mod_add_div q (2^(i+1))
  rw [h,Nat.zero_add] at hq
  have factor : q + 2^i*c = 2^i*(2*(q/2^(i+1))+c) := by
    calc q + 2^i*c = 2^(i+1)*(q/2^(i+1)) + 2^i*c := by rw [hq]
      _ = _ := by rw [Nat.pow_succ,Nat.mul_add,Nat.mul_assoc]
  rw [factor]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem step_invariant (x y q r : Pair) (i : UInt64) (hi : i.toNat < 128)
    (h : PrefixInvariant x y q r (i.toNat+1)) :
    PrefixInvariant x y (nextQ q r x y i) (nextR r x y i) i.toNat := by
  have half := prefix_remainder_bound x y q r i.toNat h
  obtain ⟨align,balance,hr⟩ := h
  have rt := remainder_transition r x y i hi hr half
  have qt := quotient_transition q r x y i hi half align
  have pref := prefix_next (rank x) i.toNat
  rw [balance, ← input_bit_exact x i hi] at pref
  by_cases take : rank y ≤ tValue r x i
  · have qeq : rank (nextQ q r x y i) = rank q+2^i.toNat*1 := by
      simpa [take] using qt
    have qscale := aligned_increment (rank q) i.toNat 1 align
    have req : rank (nextR r x y i) = tValue r x i-rank y := by
      simpa [take] using rt.1
    refine ⟨?_,?_,rt.2⟩
    · rw [qeq]; exact qscale.1
    · rw [qeq,qscale.2,req]
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_add] at *
      unfold tValue at *
      omega
  · have qeq : rank (nextQ q r x y i) = rank q+2^i.toNat*0 := by
      simpa [take] using qt
    have qscale := aligned_increment (rank q) i.toNat 0 align
    have req : rank (nextR r x y i) = tValue r x i := by
      simpa [take] using rt.1
    refine ⟨?_,?_,rt.2⟩
    · rw [qeq]; exact qscale.1
    · rw [qeq,qscale.2,req]
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.zero_mul,Nat.add_zero,Nat.mul_add] at *
      unfold tValue at *
      omega

theorem emitted_step_preserves (fuel : Nat) (step bound : UInt64)
    (q r : Pair) (quotient : Bool) (x y : Pair) (hs : step < bound)
    (hi : (bitPosition step).toNat < 128)
    (h : PrefixInvariant x y q r ((bitPosition step).toNat+1)) :
    let i := bitPosition step
    let qn := nextQ q r x y i
    let rn := nextR r x y i
    PrefixInvariant x y qn rn i.toNat ∧
    loop (fuel+subtractCost) step bound q r quotient x y =
      if less (brought r (wordAt x i) i) y then
        loop (fuel+2) (step+1) bound qn rn quotient x y
      else loop fuel (step+1) bound qn rn quotient x y := by
  dsimp only
  refine ⟨step_invariant x y q r (bitPosition step) hi h, ?_⟩
  rw [step_exact fuel step bound q r quotient x y hs]
  dsimp only
  split <;> simp_all [nextQ,nextR]


-- The initial empty accumulators represent the empty processed prefix.
theorem initial_prefix (x y : Pair) (hy : 0 < rank y) :
    PrefixInvariant x y (pair 0 0) (pair 0 0) 128 := by
  have hx := rank_bound x
  have hz : rank (pair 0 0) = 0 := by decide
  unfold PrefixInvariant
  rw [hz]
  have hd : rank x / 2^128 = 0 := Nat.div_eq_of_lt hx
  simp [hd,hy]

-- At zero remaining bits the invariant is the usual Euclidean division
-- specification. Nonzero divisor follows from its strict remainder bound.
theorem terminal_rank (x y q r : Pair)
    (h : PrefixInvariant x y q r 0) :
    rank q = rank x / rank y ∧ rank r = rank x % rank y := by
  obtain ⟨_,balance,hr⟩ := h
  simp only [Nat.pow_zero,Nat.div_one] at balance
  have hy : 0 < rank y := by omega
  have hsum : rank x = rank r + rank q * rank y := by omega
  constructor
  · calc
      rank q = rank r / rank y + rank q := by rw [Nat.div_eq_of_lt hr,Nat.zero_add]
      _ = (rank r + rank q * rank y) / rank y := (Nat.add_mul_div_right _ _ hy).symm
      _ = rank x / rank y := by rw [← hsum]
  · calc
      rank r = rank r % rank y := (Nat.mod_eq_of_lt hr).symm
      _ = (rank r + rank q * rank y) % rank y := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = rank x % rank y := by rw [← hsum]

theorem rank_injective (a b : Pair) (h : rank a = rank b) : a = b := by
  have hlo : a.lo.toNat = b.lo.toNat := by rw [← rank_mod a, ← rank_mod b,h]
  have hhi : a.hi.toNat = b.hi.toNat := by rw [← rank_div a, ← rank_div b,h]
  have el : a.lo = b.lo := UInt64.toNat_inj.mp hlo
  have eh : a.hi = b.hi := UInt64.toNat_inj.mp hhi
  cases a; cases b; simp_all

-- The active source cursor is bounded by 127 and its bit position is
-- the preceding remaining-count minus one; no unsigned cursor wrap occurs.
theorem cursor_exact (step : UInt64) (n : Nat)
    (hs : step.toNat + (n+1) = 128) :
    step < 128 ∧ (step+1).toNat+n = 128 ∧ (bitPosition step).toNat = n := by
  have hstep : step.toNat < 128 := by omega
  have hnext : (step+1).toNat = step.toNat+1 := by
    rw [UInt64.toNat_add]
    change (step.toNat+1) % 2^64 = step.toNat+1
    apply Nat.mod_eq_of_lt
    omega
  refine ⟨?_,by omega,?_⟩
  · rw [UInt64.lt_iff_toNat_lt]
    exact hstep
  · unfold bitPosition lastBit
    have hb : step ≤ (127 : UInt64) := by
      rw [UInt64.le_iff_toNat_le]
      change step.toNat ≤ 127
      omega
    rw [UInt64.toNat_sub_of_le _ _ hb]
    change 127 - step.toNat = n
    omega

-- Induct directly on the exact total emitted Option loop, not a model.
-- The larger branch fuel budget dominates both transitions.
theorem loop_rank_correct (n : Nat) :
    ∀ (step : UInt64) (q r : Pair) (quotient : Bool) (x y : Pair) (fuel : Nat),
      step.toNat+n=128 →
      PrefixInvariant x y q r n →
      subtractCost*n + terminalCost ≤ fuel →
      ∃ result : Pair, loop fuel step 128 q r quotient x y = some result ∧
        rank result = if quotient then rank x / rank y else rank x % rank y := by
  induction n with
  | zero =>
    intro step q r quotient x y fuel hs hp hf
    have hstop : ¬ step < (128 : UInt64) := by
      rw [UInt64.lt_iff_toNat_lt]
      change ¬ step.toNat < 128
      omega
    have eq : fuel = (fuel-terminalCost)+terminalCost := by
      simp [terminalCost] at *
      omega
    rw [eq,terminal_exact _ _ _ _ _ _ _ _ hstop]
    obtain ⟨hq,hr⟩ := terminal_rank x y q r hp
    refine ⟨if quotient then q else r,rfl,?_⟩
    cases quotient
    · exact hr
    · exact hq
  | succ n ih =>
    intro step q r quotient x y fuel hs hp hf
    obtain ⟨hnext,remaining,hbit⟩ := cursor_exact step n hs
    have hi : (bitPosition step).toNat < 128 := by omega
    have hprefix : PrefixInvariant x y q r ((bitPosition step).toNat+1) := by
      simpa [hbit] using hp
    obtain ⟨hpreserved,he⟩ :=
      emitted_step_preserves (fuel-subtractCost) step 128 q r quotient x y hnext hi hprefix
    have hpn : PrefixInvariant x y
      (nextQ q r x y (bitPosition step)) (nextR r x y (bitPosition step)) n := by
      simpa [hbit] using hpreserved
    have eq : fuel = (fuel-subtractCost)+subtractCost := by
      simp [subtractCost,terminalCost] at *
      omega
    rw [eq,he]
    split
    · apply ih (step+1) _ _ quotient x y (fuel-subtractCost+2) remaining hpn
      simp only [subtractCost,terminalCost] at *
      omega
    · apply ih (step+1) _ _ quotient x y (fuel-subtractCost) remaining hpn
      simp only [subtractCost,terminalCost] at *
      omega

-- The actual entry initializes q=r=0, uses bound 128 and costs 2.
theorem divide_rank_correct (fuel : Nat) (x y : Pair) (quotient : Bool)
    (hy : 0 < rank y)
    (hf : subtractCost*wideBits + terminalCost + entryCost ≤ fuel) :
    ∃ result : Pair, «divide$fuel» (m := Option) fuel x y quotient = some result ∧
      rank result = if quotient then rank x / rank y else rank x % rank y := by
  have eq : fuel = (fuel-entryCost)+entryCost := by
    simp [subtractCost,wideBits,terminalCost,entryCost] at *
    omega
  rw [eq,entry_exact]
  apply loop_rank_correct wideBits 0 (pair 0 0) (pair 0 0) quotient x y (fuel-entryCost)
  · decide
  · exact initial_prefix x y hy
  · simp [subtractCost,wideBits,terminalCost,entryCost] at *
    omega

-- Any sufficiently fueled runs have the same exact selected pair.
theorem divide_fuel_independent (f g : Nat) (x y : Pair) (quotient : Bool)
    (hy : 0 < rank y) (hf : 1158 ≤ f) (hg : 1158 ≤ g) :
    «divide$fuel» (m := Option) f x y quotient =
    «divide$fuel» (m := Option) g x y quotient := by
  obtain ⟨a,ea,ha⟩ := divide_rank_correct f x y quotient hy hf
  obtain ⟨b,eb,hb⟩ := divide_rank_correct g x y quotient hy hg
  rw [ea,eb,rank_injective a b (ha.trans hb.symm)]

-- Both actual selection modes reconstruct the input and enforce the
-- strict remainder bound for independently sufficient fuel.
theorem divide_pair_correct (f g : Nat) (x y : Pair)
    (hy : 0 < rank y) (hf : 1158 ≤ f) (hg : 1158 ≤ g) :
    ∃ q r : Pair,
      «divide$fuel» (m := Option) f x y true = some q ∧
      «divide$fuel» (m := Option) g x y false = some r ∧
      rank q = rank x / rank y ∧ rank r = rank x % rank y ∧
      rank x = rank q * rank y + rank r ∧ rank r < rank y := by
  obtain ⟨q,eq,hq⟩ := divide_rank_correct f x y true hy hf
  obtain ⟨r,er,hr⟩ := divide_rank_correct g x y false hy hg
  have hqr : rank q = rank x / rank y := by simpa using hq
  have hrr : rank r = rank x % rank y := by simpa using hr
  refine ⟨q,r,eq,er,hqr,hrr,?_,?_⟩
  · rw [hqr,hrr,Nat.mul_comm]
    exact (Nat.div_add_mod (rank x) (rank y)).symm
  · rw [hrr]
    exact Nat.mod_lt _ hy



abbrev divOp : UInt32 := 3
abbrev remOp : UInt32 := 4
abbrev overflowFault : UInt32 := 2
abbrev runtimeFault : UInt32 := 3
abbrev bitSign : UInt64 := 9223372036854775808
abbrev wordMask : UInt64 := 18446744073709551615


def negative (v : Pair) : Bool := (v.hi &&& 9223372036854775808) != 0

def signedRank (v : Pair) : Int :=
  if negative v then (rank v : Int) - (W : Int) else rank v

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

theorem sign_rank (v : Pair) : negative v = decide (H ≤ rank v) := by
  unfold negative
  rw [sign_high]
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp only [UInt64.le_iff_toNat_le]
  change decide (9223372036854775808 ≤ v.hi.toNat) = decide (H ≤ rank v)
  by_cases h : 9223372036854775808 ≤ v.hi.toNat
  · have h' : H ≤ rank v := by
      simp [rank, H, M]
      omega
    simp [h,h']
  · have h' : ¬ H ≤ rank v := by
      simp [rank, H, M]
      omega
    simp [h,h']

theorem signed_bound (v : Pair) : -(H : Int) ≤ signedRank v ∧ signedRank v < H := by
  have hv := rank_bound v
  simp [signedRank, sign_rank, H, W] at *
  split <;> omega


theorem signed_negative (v : Pair) : negative v = true ↔ signedRank v < 0 := by
  have hv := rank_bound v
  unfold signedRank
  cases h : negative v <;> simp [h,W] at * <;> omega




def hasSign (sign : Bool) (v : Pair) : Bool := sign && negative v

def magnitude (sign : Bool) (v : Pair) : Pair :=
  if hasSign sign v then neg v else v

theorem magnitude_zero (sign : Bool) (v : Pair) :
    rank (magnitude sign v) = 0 ↔ rank v = 0 := by
  have h := rank_bound v
  unfold magnitude
  split
  · rw [neg_exact]
    simp only [W] at *
    omega
  · rfl

theorem magnitude_rank (sign : Bool) (v : Pair) :
    rank (magnitude sign v) = if sign then (signedRank v).natAbs else rank v := by
  cases sign
  · simp [magnitude,hasSign]
  · cases h : negative v
    · simp [magnitude,hasSign,h,signedRank]
    · have hn := (signed_negative v).mp h
      have ha := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn)
      have hb := rank_bound v
      have hs := sign_rank v
      simp [h] at hs
      simp [magnitude,hasSign,h,signedRank,neg_exact,H,W] at *
      omega

theorem zero_rank (v : Pair) : zero v = true ↔ rank v = 0 := by
  have hz : zero v = (v.lo == 0 && v.hi == 0) := by
    simp [zero,Id.run,pure]
    (repeat' split) <;> simp_all
  rw [hz]
  simp [rank,M,← UInt64.toNat_inj]
  omega

theorem zero_magnitude (sign : Bool) (v : Pair) :
    zero (magnitude sign v) = true ↔ rank v = 0 := by
  rw [zero_rank,magnitude_zero]

theorem minimum_condition (lo hi : UInt64) :
    lo = 0 ∧ hi = bitSign ↔ signedRank (pair lo hi) = -(H : Int) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    decide
  · intro e
    have l := lo.toNat_lt
    have h := hi.toNat_lt
    unfold signedRank at e
    rw [sign_rank] at e
    simp [rank,pair,M,H,W,Id.run,pure] at e
    simp only [← UInt64.toNat_inj]
    change lo.toNat = 0 ∧ hi.toNat = 9223372036854775808
    split at e <;> omega

theorem minus_one_condition (lo hi : UInt64) :
    lo = wordMask ∧ hi = wordMask ↔ signedRank (pair lo hi) = -1 := by
  constructor
  · rintro ⟨rfl,rfl⟩
    decide
  · intro e
    have l := lo.toNat_lt
    have h := hi.toNat_lt
    unfold signedRank at e
    rw [sign_rank] at e
    simp [rank,pair,M,H,W,Id.run,pure] at e
    simp only [← UInt64.toNat_inj]
    change lo.toNat = 18446744073709551615 ∧ hi.toNat = 18446744073709551615
    split at e <;> omega

theorem quotient_overflow_guard (sign : Bool) (lo hi other_lo other_hi : UInt64) :
    (sign = true ∧ lo = 0 ∧ hi = bitSign ∧ other_lo = wordMask ∧ other_hi = wordMask) ↔
      (sign = true ∧ signedRank (pair lo hi) = -(H : Int) ∧ signedRank (pair other_lo other_hi) = -1) := by
  rw [← minimum_condition, ← minus_one_condition]
  simp only [and_assoc]

def quotientNeg (sign : Bool) (a b : Pair) : Bool := hasSign sign a != hasSign sign b

theorem sign_math (sign : Bool) (v : Pair) :
    hasSign sign v = true ↔ sign = true ∧ signedRank v < 0 := by
  simp [hasSign,signed_negative]

theorem quotient_sign_math (sign : Bool) (a b : Pair) :
    quotientNeg sign a b = true ↔ sign = true ∧
      ((signedRank a < 0 ∧ 0 ≤ signedRank b) ∨ (0 ≤ signedRank a ∧ signedRank b < 0)) := by
  have sa := signed_negative a
  have sb := signed_negative b
  cases sign <;> cases ha : negative a <;> cases hb : negative b <;>
    simp [quotientNeg,hasSign,ha,hb] at * <;> omega



abbrev callerCost : Nat := 44
abbrev tailCost : Nat := 16
abbrev callerFuel : Nat := 1202

def restored (b : Bool) (v : Pair) : Pair := if b then neg v else v

def overflowCase (sign : Bool) (a b : Pair) : Prop :=
  sign = true ∧ signedRank a = -(H : Int) ∧ signedRank b = -1

-- Actual generated dispatch: 44 calls including the wide entry and
-- the divide-calling block leave the nested helper its own fuel.
-- The selected continuation needs only 16 calls after that call.
theorem quotient_route (f : Nat) (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    «wide$fuel» (m := Option) (f+tailCost+callerCost) divOp mode sign lo hi other_lo other_hi fault =
      if zero (magnitude sign (pair other_lo other_hi)) then some (pair 0 0, runtimeFault)
      else if sign = true ∧ lo = 0 ∧ hi = bitSign ∧ other_lo = wordMask ∧ other_hi = wordMask then
        some (pair 0 0, overflowFault)
      else (do
        let d ← «divide$fuel» (m := Option) (f+tailCost)
          (magnitude sign (pair lo hi)) (magnitude sign (pair other_lo other_hi)) true
        pure (restored (quotientNeg sign (pair lo hi) (pair other_lo other_hi)) d, fault)) := by
  cases sg : sign <;> by_cases ha : hi &&& 9223372036854775808 = 0 <;>
    by_cases hb : other_hi &&& 9223372036854775808 = 0 <;>
    simp [«wide$fuel», «$block_wide_0$fuel»,
    «$block_wide_1$fuel»,
    «$block_wide_2$fuel»,
    «$block_wide_3$fuel»,
    «$block_wide_4$fuel»,
    «$block_wide_5$fuel»,
    «$block_wide_6$fuel»,
    «$block_wide_7$fuel»,
    «$block_wide_8$fuel»,
    «$block_wide_9$fuel»,
    «$block_wide_10$fuel»,
    «$block_wide_11$fuel»,
    «$block_wide_12$fuel»,
    «$block_wide_14$fuel»,
    «$block_wide_15$fuel»,
    «$block_wide_18$fuel»,
    «$block_wide_19$fuel»,
    «$block_wide_22$fuel»,
    «$block_wide_23$fuel»,
    «$block_wide_25$fuel»,
    «$block_wide_26$fuel»,
    «$block_wide_27$fuel»,
    «$block_wide_29$fuel»,
    «$block_wide_30$fuel»,
    «$block_wide_43$fuel»,
    «$block_wide_52$fuel»,
    «$block_wide_63$fuel»,
    «$block_wide_64$fuel»,
    «$block_wide_65$fuel»,
    «$block_wide_66$fuel»,
    «$block_wide_67$fuel»,
    «$block_wide_68$fuel»,
    «$block_wide_70$fuel»,
    «$block_wide_84$fuel»,
    «$block_wide_85$fuel»,
    «$block_wide_86$fuel»,
    «$block_wide_87$fuel»,
    «$block_wide_90$fuel»,
    «$block_wide_91$fuel»,
    «$block_wide_92$fuel»,
    «$block_wide_94$fuel»,
    «$block_wide_95$fuel»,
    «$block_wide_96$fuel»,
    «$block_wide_97$fuel»,
    «$block_wide_98$fuel»,
    «$block_wide_99$fuel»,
    «$block_wide_100$fuel»,
    «$block_wide_101$fuel»,
    «$block_wide_102$fuel»,
    «$block_wide_103$fuel»,
    «$block_wide_104$fuel»,
    «$block_wide_105$fuel»,
    «$block_wide_106$fuel»,
    «$block_wide_107$fuel»,
    «$block_wide_108$fuel»,
    «$block_wide_109$fuel»,
    «$block_wide_110$fuel»,
    «$block_wide_111$fuel»,
    «$block_wide_113$fuel»,
    «$block_wide_114$fuel»,
    «$block_wide_115$fuel»,
    «$block_wide_116$fuel»,
    «$block_wide_117$fuel»,
    «$block_wide_118$fuel»,
    «$block_wide_89$fuel»,
    «$block_wide_71$fuel»,
    «$block_wide_53$fuel»,
    «$block_wide_44$fuel»,
    «$block_wide_121$fuel»,
    «$block_wide_122$fuel»,
    «$block_wide_124$fuel»,
    «$block_wide_125$fuel»,
    «$block_wide_127$fuel»,
    «$block_wide_128$fuel»,
    «$block_wide_130$fuel»,
    «$block_wide_131$fuel»,
      callerCost,tailCost,divOp,runtimeFault,overflowFault,bitSign,wordMask,
      magnitude,hasSign,negative,quotientNeg,restored,pair,Id.run,pure,sg,ha,hb] <;>
    (repeat' split) <;> simp_all

theorem remainder_route (f : Nat) (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    «wide$fuel» (m := Option) (f+tailCost+callerCost) remOp mode sign lo hi other_lo other_hi fault =
      if zero (magnitude sign (pair other_lo other_hi)) then some (pair 0 0, runtimeFault)
      else (do
        let d ← «divide$fuel» (m := Option) (f+tailCost)
          (magnitude sign (pair lo hi)) (magnitude sign (pair other_lo other_hi)) false
        pure (restored (hasSign sign (pair lo hi)) d, fault)) := by
  cases sg : sign <;> by_cases ha : hi &&& 9223372036854775808 = 0 <;>
    by_cases hb : other_hi &&& 9223372036854775808 = 0 <;>
    simp [«wide$fuel», «$block_wide_0$fuel»,
    «$block_wide_1$fuel»,
    «$block_wide_2$fuel»,
    «$block_wide_3$fuel»,
    «$block_wide_4$fuel»,
    «$block_wide_5$fuel»,
    «$block_wide_6$fuel»,
    «$block_wide_7$fuel»,
    «$block_wide_8$fuel»,
    «$block_wide_9$fuel»,
    «$block_wide_10$fuel»,
    «$block_wide_11$fuel»,
    «$block_wide_12$fuel»,
    «$block_wide_14$fuel»,
    «$block_wide_15$fuel»,
    «$block_wide_18$fuel»,
    «$block_wide_19$fuel»,
    «$block_wide_22$fuel»,
    «$block_wide_23$fuel»,
    «$block_wide_25$fuel»,
    «$block_wide_26$fuel»,
    «$block_wide_27$fuel»,
    «$block_wide_29$fuel»,
    «$block_wide_30$fuel»,
    «$block_wide_43$fuel»,
    «$block_wide_52$fuel»,
    «$block_wide_63$fuel»,
    «$block_wide_64$fuel»,
    «$block_wide_65$fuel»,
    «$block_wide_66$fuel»,
    «$block_wide_67$fuel»,
    «$block_wide_68$fuel»,
    «$block_wide_70$fuel»,
    «$block_wide_84$fuel»,
    «$block_wide_85$fuel»,
    «$block_wide_86$fuel»,
    «$block_wide_87$fuel»,
    «$block_wide_90$fuel»,
    «$block_wide_91$fuel»,
    «$block_wide_92$fuel»,
    «$block_wide_94$fuel»,
    «$block_wide_95$fuel»,
    «$block_wide_96$fuel»,
    «$block_wide_97$fuel»,
    «$block_wide_98$fuel»,
    «$block_wide_99$fuel»,
    «$block_wide_100$fuel»,
    «$block_wide_101$fuel»,
    «$block_wide_102$fuel»,
    «$block_wide_103$fuel»,
    «$block_wide_104$fuel»,
    «$block_wide_105$fuel»,
    «$block_wide_106$fuel»,
    «$block_wide_107$fuel»,
    «$block_wide_108$fuel»,
    «$block_wide_109$fuel»,
    «$block_wide_110$fuel»,
    «$block_wide_111$fuel»,
    «$block_wide_113$fuel»,
    «$block_wide_114$fuel»,
    «$block_wide_115$fuel»,
    «$block_wide_116$fuel»,
    «$block_wide_117$fuel»,
    «$block_wide_118$fuel»,
    «$block_wide_89$fuel»,
    «$block_wide_71$fuel»,
    «$block_wide_53$fuel»,
    «$block_wide_44$fuel»,
    «$block_wide_121$fuel»,
    «$block_wide_122$fuel»,
    «$block_wide_124$fuel»,
    «$block_wide_125$fuel»,
    «$block_wide_127$fuel»,
    «$block_wide_128$fuel»,
    «$block_wide_130$fuel»,
    «$block_wide_131$fuel»,
      callerCost,tailCost,remOp,runtimeFault,bitSign,wordMask,
      magnitude,hasSign,negative,restored,pair,Id.run,pure,sg,ha,hb] <;>
    (repeat' split) <;> simp_all

-- Signed decoding and sign restoration of a magnitude. The exact
-- endpoint -2^127 is admitted, but positive +2^127 is not.
theorem signed_magnitude_cast (v : Pair) :
    (rank (magnitude true v) : Int) =
      if negative v then -signedRank v else signedRank v := by
  rw [magnitude_rank]
  cases h : negative v
  · have hz : 0 ≤ signedRank v := by
      have hn := signed_negative v
      simp [h] at hn
      omega
    simp only [ite_true, h, ite_false]
    exact Int.ofNat_natAbs_of_nonneg hz
  · have hz : signedRank v < 0 := (signed_negative v).mp h
    simp only [ite_true,h]
    exact Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hz)

theorem signed_magnitude_bound (v : Pair) : rank (magnitude true v) ≤ H := by
  have hs := signed_bound v
  have hm := signed_magnitude_cast v
  cases h : negative v <;> simp [h] at hm <;> omega

theorem restored_signed (b : Bool) (d : Pair)
    (h : rank d ≤ H) (hp : b = false → rank d < H) :
    signedRank (restored b d) =
      if b then -(rank d : Int) else (rank d : Int) := by
  cases b
  · have hlt := hp rfl
    simp [restored,signedRank,sign_rank,show ¬ H ≤ rank d by omega]
  · by_cases hz : rank d = 0
    · have hn : rank (neg d) = 0 := by rw [neg_exact,hz]; decide
      simp [restored,signedRank,sign_rank,hn,hz]
    · have hn : rank (neg d) = W-rank d := by
        rw [neg_exact]
        apply Nat.mod_eq_of_lt
        simp [W] at *
        omega
      have hs : H ≤ rank (neg d) := by
        rw [hn]
        simp [H,W] at *
        omega
      simp [restored,signedRank,sign_rank,hs,hn,W] at *
      omega

theorem signed_quotient_fit (a b : Pair) (hy : 0 < rank (magnitude true b))
    (ho : ¬ overflowCase true a b) :
    rank (magnitude true a)/rank (magnitude true b) ≤ H ∧
      (quotientNeg true a b = false →
        rank (magnitude true a)/rank (magnitude true b) < H) := by
  let x := rank (magnitude true a)
  let y := rank (magnitude true b)
  have ax := signed_magnitude_bound a
  have bx := signed_magnitude_bound b
  have dq := Nat.div_le_self x y
  change x ≤ H at ax
  change y ≤ H at bx
  change 0 < y at hy
  change x/y ≤ H ∧ (quotientNeg true a b = false → x/y < H)
  refine ⟨by omega,?_⟩
  intro same
  by_cases hlt : x/y < H
  · exact hlt
  · exfalso
    have hx : x = H := by omega
    have hy1 : y = 1 := by
      by_cases hh : y = 1
      · exact hh
      · have hdiv := Nat.div_lt_self (n := x) (k := y) (by omega) (by omega)
        omega
    have ca := signed_magnitude_cast a
    have cb := signed_magnitude_cast b
    have sa := signed_bound a
    have sb := signed_bound b
    change x=H at hx
    change y=1 at hy1
    change (x:Int) = _ at ca
    change (y:Int) = _ at cb
    cases ha : negative a <;> cases hb : negative b <;>
      simp [quotientNeg,hasSign,ha,hb] at same <;>
      simp [ha,hb] at ca cb <;>
      unfold overflowCase at ho <;>
      simp only [true_and] at ho <;>
      omega

def truncQuot (a b : Int) : Int :=
  if (a < 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b < 0) then -(Int.ofNat (a.natAbs/b.natAbs))
  else Int.ofNat (a.natAbs/b.natAbs)

def truncRem (a b : Int) : Int :=
  if a < 0 then -(Int.ofNat (a.natAbs%b.natAbs)) else Int.ofNat (a.natAbs%b.natAbs)

theorem restored_quotient_math (a b q : Pair)
    (hy : 0 < rank (magnitude true b)) (ho : ¬ overflowCase true a b)
    (hq : rank q = rank (magnitude true a)/rank (magnitude true b)) :
    signedRank (restored (quotientNeg true a b) q) = truncQuot (signedRank a) (signedRank b) := by
  obtain ⟨hf,hp⟩ := signed_quotient_fit a b hy ho
  rw [restored_signed _ _ (by rw [hq]; exact hf) (by rw [hq]; exact hp)]
  rw [hq,magnitude_rank,magnitude_rank]
  simp only [ite_true]
  unfold truncQuot
  by_cases hn : quotientNeg true a b = true
  · have hs := (quotient_sign_math true a b).mp hn
    simp [hn,hs.2]
  · have hs : ¬ ((signedRank a < 0 ∧ 0 ≤ signedRank b) ∨
      (0 ≤ signedRank a ∧ signedRank b < 0)) := by
      intro h
      exact hn ((quotient_sign_math true a b).mpr ⟨rfl,h⟩)
    simp [hn,hs]

theorem restored_remainder_math (a b r : Pair)
    (hy : 0 < rank (magnitude true b))
    (hr : rank r = rank (magnitude true a)%rank (magnitude true b)) :
    signedRank (restored (hasSign true a) r) = truncRem (signedRank a) (signedRank b) := by
  have hm := Nat.mod_lt (rank (magnitude true a)) hy
  have hb := signed_magnitude_bound b
  have fit : rank r < H := by omega
  rw [restored_signed _ _ (by omega) (fun _ => fit)]
  rw [hr,magnitude_rank,magnitude_rank]
  simp only [ite_true]
  unfold truncRem
  by_cases hn : hasSign true a = true
  · have hs := (sign_math true a).mp hn
    simp [hn,hs.2]
  · have hs : ¬ signedRank a < 0 := by
      intro h
      exact hn ((sign_math true a).mpr ⟨rfl,h⟩)
    simp [hn,hs]

-- Translate a caller budget to the exact symbolic entry decomposition;
-- the nested helper receives fuel - 44, at least 1158.
theorem caller_budget (fuel : Nat) (hf : callerFuel ≤ fuel) :
    fuel = (fuel-(callerCost+tailCost))+tailCost+callerCost ∧
      1158 ≤ fuel-(callerCost+tailCost)+tailCost := by
  simp [callerFuel,callerCost,tailCost] at *
  omega

theorem quotient_fault_policy (fuel : Nat) (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32)
    (hf : callerFuel ≤ fuel) :
    (rank (pair other_lo other_hi) = 0 →
      «wide$fuel» (m := Option) fuel divOp mode sign lo hi other_lo other_hi fault =
        some (pair 0 0,runtimeFault)) ∧
    (rank (pair other_lo other_hi) ≠ 0 →
      overflowCase sign (pair lo hi) (pair other_lo other_hi) →
      «wide$fuel» (m := Option) fuel divOp mode sign lo hi other_lo other_hi fault =
        some (pair 0 0,overflowFault)) := by
  obtain ⟨eq,_⟩ := caller_budget fuel hf
  rw [eq,quotient_route]
  unfold overflowCase
  constructor
  · intro hz
    simp only [zero_magnitude,hz,ite_true]
  · intro hn ho
    have hraw := (quotient_overflow_guard sign lo hi other_lo other_hi).mpr ho
    simp only [zero_magnitude]
    rw [if_neg hn,if_pos hraw]

theorem remainder_fault_policy (fuel : Nat) (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32)
    (hf : callerFuel ≤ fuel) (hz : rank (pair other_lo other_hi) = 0) :
    «wide$fuel» (m := Option) fuel remOp mode sign lo hi other_lo other_hi fault =
      some (pair 0 0,runtimeFault) := by
  obtain ⟨eq,_⟩ := caller_budget fuel hf
  rw [eq,remainder_route]
  simp only [zero_magnitude,hz,ite_true]

theorem quotient_arithmetic (fuel : Nat) (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32)
    (hf : callerFuel ≤ fuel)
    (hy : rank (pair other_lo other_hi) ≠ 0)
    (ho : ¬ overflowCase sign (pair lo hi) (pair other_lo other_hi)) :
    ∃ result : Pair,
      «wide$fuel» (m := Option) fuel divOp mode sign lo hi other_lo other_hi fault =
        some (result,fault) ∧
      (if sign then signedRank result = truncQuot (signedRank (pair lo hi)) (signedRank (pair other_lo other_hi))
       else rank result = rank (pair lo hi)/rank (pair other_lo other_hi)) := by
  obtain ⟨eq,budget⟩ := caller_budget fuel hf
  let a := pair lo hi
  let b := pair other_lo other_hi
  have hm : 0 < rank (magnitude sign b) := by
    have h := magnitude_zero sign b
    change rank b ≠ 0 at hy
    omega
  obtain ⟨q,hq,hqr⟩ := divide_rank_correct (fuel-(callerCost+tailCost)+tailCost)
    (magnitude sign a) (magnitude sign b) true hm budget
  have hr : rank q = rank (magnitude sign a)/rank (magnitude sign b) := by simpa using hqr
  refine ⟨restored (quotientNeg sign a b) q,?_,?_⟩
  · rw [eq,quotient_route]
    unfold overflowCase at ho
    have hraw : ¬ (sign = true ∧ lo = 0 ∧ hi = bitSign ∧ other_lo = wordMask ∧ other_hi = wordMask) :=
      fun h => ho ((quotient_overflow_guard sign lo hi other_lo other_hi).mp h)
    simp only [zero_magnitude,hy,ite_false,hraw]
    change (do
      let d ← «divide$fuel» (m := Option) (fuel-(callerCost+tailCost)+tailCost)
        (magnitude sign a) (magnitude sign b) true
      pure (restored (quotientNeg sign a b) d,fault)) = _
    rw [hq]
    rfl
  · cases sign
    · simpa [a,b,magnitude,hasSign,restored,quotientNeg] using hr
    · exact restored_quotient_math a b q hm ho hr

theorem remainder_arithmetic (fuel : Nat) (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32)
    (hf : callerFuel ≤ fuel)
    (hy : rank (pair other_lo other_hi) ≠ 0) :
    ∃ result : Pair,
      «wide$fuel» (m := Option) fuel remOp mode sign lo hi other_lo other_hi fault =
        some (result,fault) ∧
      (if sign then signedRank result = truncRem (signedRank (pair lo hi)) (signedRank (pair other_lo other_hi))
       else rank result = rank (pair lo hi)%rank (pair other_lo other_hi)) := by
  obtain ⟨eq,budget⟩ := caller_budget fuel hf
  let a := pair lo hi
  let b := pair other_lo other_hi
  have hm : 0 < rank (magnitude sign b) := by
    have h := magnitude_zero sign b
    change rank b ≠ 0 at hy
    omega
  obtain ⟨r,he,her⟩ := divide_rank_correct (fuel-(callerCost+tailCost)+tailCost)
    (magnitude sign a) (magnitude sign b) false hm budget
  have hr : rank r = rank (magnitude sign a)%rank (magnitude sign b) := by simpa using her
  refine ⟨restored (hasSign sign a) r,?_,?_⟩
  · rw [eq,remainder_route]
    simp only [zero_magnitude,hy,ite_false]
    change (do
      let d ← «divide$fuel» (m := Option) (fuel-(callerCost+tailCost)+tailCost)
        (magnitude sign a) (magnitude sign b) false
      pure (restored (hasSign sign a) d,fault)) = _
    rw [he]
    rfl
  · cases sign
    · simpa [a,b,magnitude,hasSign,restored] using hr
    · exact restored_remainder_math a b r hm hr

-- At sufficient fuel both actual routes ignore arithmetic mode, even
-- on explicit zero-divisor and signed quotient-overflow faults.
theorem quotient_mode_independent_actual (fuel : Nat) (mode1 mode2 : UInt32)
    (sign : Bool) (lo hi other_lo other_hi : UInt64) (fault : UInt32)
    (hf : callerFuel ≤ fuel) :
    «wide$fuel» (m := Option) fuel divOp mode1 sign lo hi other_lo other_hi fault =
    «wide$fuel» (m := Option) fuel divOp mode2 sign lo hi other_lo other_hi fault := by
  obtain ⟨eq,_⟩ := caller_budget fuel hf
  rw [eq,quotient_route,quotient_route]

theorem remainder_mode_independent_actual (fuel : Nat) (mode1 mode2 : UInt32)
    (sign : Bool) (lo hi other_lo other_hi : UInt64) (fault : UInt32)
    (hf : callerFuel ≤ fuel) :
    «wide$fuel» (m := Option) fuel remOp mode1 sign lo hi other_lo other_hi fault =
    «wide$fuel» (m := Option) fuel remOp mode2 sign lo hi other_lo other_hi fault := by
  obtain ⟨eq,_⟩ := caller_budget fuel hf
  rw [eq,remainder_route,remainder_route]

-- Actual caller controls: faults, sign restoration, quotient/remainder and word boundary.
example : (match «wide$fuel» (m := Option) 1202 3 2 false 7 0 0 0 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 3 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 18446744073709551609 18446744073709551615 0 0 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 3 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 2 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 18446744073709551609 18446744073709551615 3 0 7 with | some r => r.1.lo == 18446744073709551614 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 18446744073709551609 18446744073709551615 3 0 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 false 7 0 3 0 7 with | some r => r.1.lo == 2 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 false 7 0 3 0 7 with | some r => r.1.lo == 1 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 7 0 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 18446744073709551614 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 7 0 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 1 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 18446744073709551609 18446744073709551615 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 2 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 18446744073709551609 18446744073709551615 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 false 18446744073709551615 18446744073709551615 0 1 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 false 18446744073709551615 18446744073709551615 0 1 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 1 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 0 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 2 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide

example : (match «wide$fuel» (m := Option) 1202 3 0 false 18446744073709551615 18446744073709551615 1 0 4294967295 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 18446744073709551615 && r.2 == 4294967295 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 1 false 18446744073709551615 18446744073709551615 1 0 0 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 0 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1201 3 0 false 18446744073709551615 18446744073709551615 1 0 7 with | none => true | some _ => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 0 9223372036854775808 1 0 7 with | some r => r.1.lo == 0 && r.1.hi == 9223372036854775808 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 0 9223372036854775808 1 0 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 1 && r.1.hi == 9223372036854775808 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 7 0 0 9223372036854775808 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 7 0 0 9223372036854775808 7 with | some r => r.1.lo == 7 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 3 2 true 0 0 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 1202 4 2 true 0 0 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide

#print axioms entry_exact
#print axioms terminal_exact
#print axioms enter_step
#print axioms select_word_exact
#print axioms bring_exact
#print axioms no_subtract_exact
#print axioms subtract_exact
#print axioms step_exact
#print axioms rank_mod
#print axioms rank_div
#print axioms rank_bound
#print axioms or_rank
#print axioms carry_exact
#print axioms low_carry
#print axioms add_exact
#print axioms neg_exact
#print axioms sub_exact
#print axioms less_exact
#print axioms shift_nat
#print axioms cast32_nat
#print axioms shl_nat
#print axioms or_low
#print axioms rank_bit
#print axioms bitIndex_nat
#print axioms input_bit_exact
#print axioms flag_nat
#print axioms mark_rank
#print axioms set_bit_pair
#print axioms set_bit_rank
#print axioms set_bit_increment
#print axioms shl_one_nat
#print axioms shr63_nat
#print axioms shift_one_pair
#print axioms shift_one_rank
#print axioms shift_lo_even
#print axioms brought_rank
#print axioms brought_exact
#print axioms remainder_transition
#print axioms quotient_transition
#print axioms prefix_remainder_bound
#print axioms prefix_next
#print axioms aligned_increment
#print axioms step_invariant
#print axioms emitted_step_preserves
#print axioms initial_prefix
#print axioms terminal_rank
#print axioms rank_injective
#print axioms cursor_exact
#print axioms loop_rank_correct
#print axioms divide_rank_correct
#print axioms divide_fuel_independent
#print axioms divide_pair_correct
#print axioms sign_high
#print axioms sign_rank
#print axioms signed_bound
#print axioms signed_negative
#print axioms magnitude_zero
#print axioms magnitude_rank
#print axioms zero_rank
#print axioms zero_magnitude
#print axioms minimum_condition
#print axioms minus_one_condition
#print axioms quotient_overflow_guard
#print axioms sign_math
#print axioms quotient_sign_math
#print axioms quotient_route
#print axioms remainder_route
#print axioms signed_magnitude_cast
#print axioms signed_magnitude_bound
#print axioms restored_signed
#print axioms signed_quotient_fit
#print axioms restored_quotient_math
#print axioms restored_remainder_math
#print axioms caller_budget
#print axioms quotient_fault_policy
#print axioms remainder_fault_policy
#print axioms quotient_arithmetic
#print axioms remainder_arithmetic
#print axioms quotient_mode_independent_actual
#print axioms remainder_mode_independent_actual
end Vesper.DdcWideDivisionCallerProof
