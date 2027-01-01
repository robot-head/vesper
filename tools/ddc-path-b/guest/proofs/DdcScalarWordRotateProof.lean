import ScalarWordRotateExtract

namespace Vesper.DdcScalarWordRotateProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616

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


abbrev narrowed (bits raw : UInt64) : UInt64 := raw &&& mask_for bits
theorem narrow_rank (bits raw : UInt64) (h : admitted bits) :
    (narrowed bits raw).toNat = raw.toNat % W bits := by
  obtain ⟨hb,hb'⟩ := width_bounds bits h
  unfold narrowed W
  rw [UInt64.toNat_and,mask_nat bits hb hb',Nat.and_two_pow_sub_one_eq_mod]

theorem narrow_bound (bits raw : UInt64) (h : admitted bits) :
    (narrowed bits raw).toNat < W bits := by
  rw [narrow_rank bits raw h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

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


abbrev leftWord (bits a : UInt64) (n : UInt32) : UInt64 := wrapping_shl_u64 a n &&& mask_for bits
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

theorem or_low (a b n : Nat) (ha : a % 2^n=0) (hb : b<2^n) :
    a ||| b=a+b := by
  have e := Nat.mod_add_div a (2^n)
  rw [ha,Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n)+b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]

theorem quotient_bound (bits a : UInt64) (n : UInt32) (_h : admitted bits)
    (ha : a.toNat<W bits) (hn : n.toNat<bits.toNat) :
    a.toNat/2^n.toNat<2^(bits.toNat-n.toNat) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [←Nat.pow_add,show bits.toNat-n.toNat+n.toNat=bits.toNat by omega]
  exact ha



abbrev turn (bits amount : UInt64) (left : Bool) : UInt64 :=
  if left then countWord bits amount else bits-countWord bits amount

abbrev countCast (x : UInt64) : UInt32 := UInt32.ofInt (Int.ofNat x.toNat)

theorem count_word_bound (bits amount : UInt64) (h : admitted bits) :
    (countWord bits amount).toNat < bits.toNat := by
  rw [count_mask_rank bits amount h]
  exact Nat.mod_lt _ (width_bounds bits h).1

theorem count_word_zero (bits amount : UInt64) (h : admitted bits) :
    countWord bits amount=0 ↔ amount.toNat%bits.toNat=0 := by
  rw [←UInt64.toNat_inj,count_mask_rank bits amount h]
  try rfl

theorem sub_rank (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a-b).toNat=a.toNat-b.toNat := by
  simp [UInt64.toNat_sub]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  omega

theorem turn_rank (bits amount : UInt64) (left : Bool) (h : admitted bits) :
    (turn bits amount left).toNat =
      if left then amount.toNat%bits.toNat else bits.toNat-amount.toNat%bits.toNat := by
  cases left
  · simp only [turn, Bool.false_eq_true, ite_false]
    rw [sub_rank _ _ (by have hh := count_word_bound bits amount h; omega),
      count_mask_rank bits amount h]
  · simp [turn,count_mask_rank bits amount h]

theorem turn_bounds (bits amount : UInt64) (left : Bool) (h : admitted bits)
    (hn : countWord bits amount≠0) :
    0 < (turn bits amount left).toNat ∧ (turn bits amount left).toNat<bits.toNat := by
  have hc := count_word_bound bits amount h
  have hpos : 0 < (countWord bits amount).toNat := by
    have he : (countWord bits amount).toNat ≠ 0 := by
      intro e
      apply hn
      rw [←UInt64.toNat_inj]
      exact e
    omega
  have hr := count_mask_rank bits amount h
  rw [turn_rank bits amount left h]
  cases left <;> simp <;> omega

theorem rotate_route (raw amount bits : UInt64) (left : Bool) :
    rotate raw amount bits left =
      if countWord bits amount=0 then narrowed bits raw
      else (wrapping_shl_u64 (narrowed bits raw) (countCast (turn bits amount left)) |||
        wrapping_shr_u64 (narrowed bits raw) (countCast (bits-turn bits amount left))) &&&
          mask_for bits := by
  cases left <;> simp [rotate,turn,countWord,countCast,narrowed,Id.run,pure] <;>
    (repeat' split) <;> simp_all

theorem rotated_pieces_rank (bits a n : UInt64) (h : admitted bits)
    (ha : a.toNat < W bits) (hn : 0<n.toNat ∧ n.toNat<bits.toNat) :
    ((wrapping_shl_u64 a (countCast n) |||
      wrapping_shr_u64 a (countCast (bits-n))) &&& mask_for bits).toNat =
        (a.toNat*2^n.toNat)%W bits + a.toNat/2^(bits.toNat-n.toNat) := by
  have hb := width_bounds bits h
  have hc : (countCast n).toNat=n.toNat := cast32_nat n (by omega)
  have hs : (bits-n).toNat=bits.toNat-n.toNat := sub_rank _ _ (by omega)
  have hd : (countCast (bits-n)).toNat=bits.toNat-n.toNat := by
    unfold countCast
    rw [cast32_nat _ (by omega),hs]
  have hq : a.toNat/2^(bits.toNat-n.toNat)<2^n.toNat := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←Nat.pow_add,show n.toNat+(bits.toNat-n.toNat)=bits.toNat by omega]
    exact ha
  have hp : 2^n.toNat ≤ W bits := Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv : 2^n.toNat ∣ W bits := Nat.pow_dvd_pow _ (by omega)
  have hal : ((a.toNat*2^n.toNat)%W bits)%2^n.toNat=0 := by
    rw [Nat.mod_mod_of_dvd _ hdiv,Nat.mul_mod_left]
  rw [UInt64.toNat_and,mask_nat bits hb.1 hb.2,Nat.and_two_pow_sub_one_eq_mod,
    UInt64.toNat_or,Nat.or_mod_two_pow,shl_nat _ _ (by omega),shift_nat _ _ (by omega),hc,hd]
  change ((a.toNat*2^n.toNat)%M)%W bits |||
    (a.toNat/2^(bits.toNat-n.toNat))%W bits = _
  rw [Nat.mod_mod_of_dvd _ (width_powers bits h).2.2.2,
    Nat.mod_eq_of_lt (by omega : a.toNat/2^(bits.toNat-n.toNat)<W bits),
    or_low _ _ _ hal hq]

theorem rotate_zero (raw amount bits : UInt64) (left : Bool) (h : admitted bits)
    (hm : amount.toNat%bits.toNat=0) :
    (rotate raw amount bits left).toNat=raw.toNat%W bits := by
  rw [rotate_route,ite_eq_left ((count_word_zero bits amount h).mpr hm),narrow_rank bits raw h]

theorem rotate_nonzero (raw amount bits : UInt64) (left : Bool) (h : admitted bits)
    (hm : amount.toNat%bits.toNat≠0) :
    let k := bits.toNat
    let m := amount.toNat%k
    let n := if left then m else k-m
    let a := raw.toNat%W bits
    (rotate raw amount bits left).toNat=(a*2^n)%W bits + a/2^(k-n) := by
  dsimp only
  have hn : countWord bits amount≠0 := fun e => hm ((count_word_zero bits amount h).mp e)
  rw [rotate_route,ite_eq_right hn,rotated_pieces_rank bits _ _ h
    (narrow_bound bits raw h) (turn_bounds bits amount left h hn),
    narrow_rank bits raw h,turn_rank bits amount left h]

theorem rotate_bound (raw amount bits : UInt64) (left : Bool) (h : admitted bits) :
    (rotate raw amount bits left).toNat<W bits := by
  rw [rotate_route]
  split
  · exact narrow_bound bits raw h
  · rw [UInt64.toNat_and,mask_nat bits (width_bounds bits h).1 (width_bounds bits h).2,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rotate_amount_periodic (raw a b bits : UInt64) (left : Bool) (h : admitted bits)
    (hm : a.toNat%bits.toNat=b.toNat%bits.toNat) :
    rotate raw a bits left=rotate raw b bits left := by
  have he : countWord bits a=countWord bits b := by
    rw [←UInt64.toNat_inj,count_mask_rank bits a h,count_mask_rank bits b h,hm]
  rw [rotate_route,rotate_route]
  simp [turn,he]

theorem rotate_narrow_input (raw amount bits : UInt64) (left : Bool) (h : admitted bits) :
    rotate (narrowed bits raw) amount bits left=rotate raw amount bits left := by
  have he : narrowed bits (narrowed bits raw)=narrowed bits raw := by
    rw [←UInt64.toNat_inj,narrow_rank bits _ h,Nat.mod_eq_of_lt (narrow_bound bits raw h)]
  rw [rotate_route,rotate_route,he]

-- Actual emitted rotate controls.
example : rotate 0 0 1 false = 0 := by decide
example : rotate 0 0 1 true = 0 := by decide
example : rotate 0 1 1 false = 0 := by decide
example : rotate 0 1 1 true = 0 := by decide
example : rotate 0 2 1 false = 0 := by decide
example : rotate 0 2 1 true = 0 := by decide
example : rotate 0 4294967297 1 false = 0 := by decide
example : rotate 0 4294967297 1 true = 0 := by decide
example : rotate 0 18446744073709551615 1 false = 0 := by decide
example : rotate 0 18446744073709551615 1 true = 0 := by decide
example : rotate 1 0 1 false = 1 := by decide
example : rotate 1 0 1 true = 1 := by decide
example : rotate 1 1 1 false = 1 := by decide
example : rotate 1 1 1 true = 1 := by decide
example : rotate 1 2 1 false = 1 := by decide
example : rotate 1 2 1 true = 1 := by decide
example : rotate 1 4294967297 1 false = 1 := by decide
example : rotate 1 4294967297 1 true = 1 := by decide
example : rotate 1 18446744073709551615 1 false = 1 := by decide
example : rotate 1 18446744073709551615 1 true = 1 := by decide
example : rotate 2 0 1 false = 0 := by decide
example : rotate 2 0 1 true = 0 := by decide
example : rotate 2 1 1 false = 0 := by decide
example : rotate 2 1 1 true = 0 := by decide
example : rotate 2 2 1 false = 0 := by decide
example : rotate 2 2 1 true = 0 := by decide
example : rotate 2 4294967297 1 false = 0 := by decide
example : rotate 2 4294967297 1 true = 0 := by decide
example : rotate 2 18446744073709551615 1 false = 0 := by decide
example : rotate 2 18446744073709551615 1 true = 0 := by decide
example : rotate 18446744073709551615 0 1 false = 1 := by decide
example : rotate 18446744073709551615 0 1 true = 1 := by decide
example : rotate 18446744073709551615 1 1 false = 1 := by decide
example : rotate 18446744073709551615 1 1 true = 1 := by decide
example : rotate 18446744073709551615 2 1 false = 1 := by decide
example : rotate 18446744073709551615 2 1 true = 1 := by decide
example : rotate 18446744073709551615 4294967297 1 false = 1 := by decide
example : rotate 18446744073709551615 4294967297 1 true = 1 := by decide
example : rotate 18446744073709551615 18446744073709551615 1 false = 1 := by decide
example : rotate 18446744073709551615 18446744073709551615 1 true = 1 := by decide
example : rotate 12297829382473034410 0 1 false = 0 := by decide
example : rotate 12297829382473034410 0 1 true = 0 := by decide
example : rotate 12297829382473034410 1 1 false = 0 := by decide
example : rotate 12297829382473034410 1 1 true = 0 := by decide
example : rotate 12297829382473034410 2 1 false = 0 := by decide
example : rotate 12297829382473034410 2 1 true = 0 := by decide
example : rotate 12297829382473034410 4294967297 1 false = 0 := by decide
example : rotate 12297829382473034410 4294967297 1 true = 0 := by decide
example : rotate 12297829382473034410 18446744073709551615 1 false = 0 := by decide
example : rotate 12297829382473034410 18446744073709551615 1 true = 0 := by decide
example : rotate 0 0 2 false = 0 := by decide
example : rotate 0 0 2 true = 0 := by decide
example : rotate 0 1 2 false = 0 := by decide
example : rotate 0 1 2 true = 0 := by decide
example : rotate 0 2 2 false = 0 := by decide
example : rotate 0 2 2 true = 0 := by decide
example : rotate 0 3 2 false = 0 := by decide
example : rotate 0 3 2 true = 0 := by decide
example : rotate 0 4 2 false = 0 := by decide
example : rotate 0 4 2 true = 0 := by decide
example : rotate 0 4294967297 2 false = 0 := by decide
example : rotate 0 4294967297 2 true = 0 := by decide
example : rotate 0 18446744073709551615 2 false = 0 := by decide
example : rotate 0 18446744073709551615 2 true = 0 := by decide
example : rotate 1 0 2 false = 1 := by decide
example : rotate 1 0 2 true = 1 := by decide
example : rotate 1 1 2 false = 2 := by decide
example : rotate 1 1 2 true = 2 := by decide
example : rotate 1 2 2 false = 1 := by decide
example : rotate 1 2 2 true = 1 := by decide
example : rotate 1 3 2 false = 2 := by decide
example : rotate 1 3 2 true = 2 := by decide
example : rotate 1 4 2 false = 1 := by decide
example : rotate 1 4 2 true = 1 := by decide
example : rotate 1 4294967297 2 false = 2 := by decide
example : rotate 1 4294967297 2 true = 2 := by decide
example : rotate 1 18446744073709551615 2 false = 2 := by decide
example : rotate 1 18446744073709551615 2 true = 2 := by decide
example : rotate 2 0 2 false = 2 := by decide
example : rotate 2 0 2 true = 2 := by decide
example : rotate 2 1 2 false = 1 := by decide
example : rotate 2 1 2 true = 1 := by decide
example : rotate 2 2 2 false = 2 := by decide
example : rotate 2 2 2 true = 2 := by decide
example : rotate 2 3 2 false = 1 := by decide
example : rotate 2 3 2 true = 1 := by decide
example : rotate 2 4 2 false = 2 := by decide
example : rotate 2 4 2 true = 2 := by decide
example : rotate 2 4294967297 2 false = 1 := by decide
example : rotate 2 4294967297 2 true = 1 := by decide
example : rotate 2 18446744073709551615 2 false = 1 := by decide
example : rotate 2 18446744073709551615 2 true = 1 := by decide
example : rotate 3 0 2 false = 3 := by decide
example : rotate 3 0 2 true = 3 := by decide
example : rotate 3 1 2 false = 3 := by decide
example : rotate 3 1 2 true = 3 := by decide
example : rotate 3 2 2 false = 3 := by decide
example : rotate 3 2 2 true = 3 := by decide
example : rotate 3 3 2 false = 3 := by decide
example : rotate 3 3 2 true = 3 := by decide
example : rotate 3 4 2 false = 3 := by decide
example : rotate 3 4 2 true = 3 := by decide
example : rotate 3 4294967297 2 false = 3 := by decide
example : rotate 3 4294967297 2 true = 3 := by decide
example : rotate 3 18446744073709551615 2 false = 3 := by decide
example : rotate 3 18446744073709551615 2 true = 3 := by decide
example : rotate 18446744073709551615 0 2 false = 3 := by decide
example : rotate 18446744073709551615 0 2 true = 3 := by decide
example : rotate 18446744073709551615 1 2 false = 3 := by decide
example : rotate 18446744073709551615 1 2 true = 3 := by decide
example : rotate 18446744073709551615 2 2 false = 3 := by decide
example : rotate 18446744073709551615 2 2 true = 3 := by decide
example : rotate 18446744073709551615 3 2 false = 3 := by decide
example : rotate 18446744073709551615 3 2 true = 3 := by decide
example : rotate 18446744073709551615 4 2 false = 3 := by decide
example : rotate 18446744073709551615 4 2 true = 3 := by decide
example : rotate 18446744073709551615 4294967297 2 false = 3 := by decide
example : rotate 18446744073709551615 4294967297 2 true = 3 := by decide
example : rotate 18446744073709551615 18446744073709551615 2 false = 3 := by decide
example : rotate 18446744073709551615 18446744073709551615 2 true = 3 := by decide
example : rotate 12297829382473034410 0 2 false = 2 := by decide
example : rotate 12297829382473034410 0 2 true = 2 := by decide
example : rotate 12297829382473034410 1 2 false = 1 := by decide
example : rotate 12297829382473034410 1 2 true = 1 := by decide
example : rotate 12297829382473034410 2 2 false = 2 := by decide
example : rotate 12297829382473034410 2 2 true = 2 := by decide
example : rotate 12297829382473034410 3 2 false = 1 := by decide
example : rotate 12297829382473034410 3 2 true = 1 := by decide
example : rotate 12297829382473034410 4 2 false = 2 := by decide
example : rotate 12297829382473034410 4 2 true = 2 := by decide
example : rotate 12297829382473034410 4294967297 2 false = 1 := by decide
example : rotate 12297829382473034410 4294967297 2 true = 1 := by decide
example : rotate 12297829382473034410 18446744073709551615 2 false = 1 := by decide
example : rotate 12297829382473034410 18446744073709551615 2 true = 1 := by decide
example : rotate 0 0 4 false = 0 := by decide
example : rotate 0 0 4 true = 0 := by decide
example : rotate 0 1 4 false = 0 := by decide
example : rotate 0 1 4 true = 0 := by decide
example : rotate 0 3 4 false = 0 := by decide
example : rotate 0 3 4 true = 0 := by decide
example : rotate 0 4 4 false = 0 := by decide
example : rotate 0 4 4 true = 0 := by decide
example : rotate 0 5 4 false = 0 := by decide
example : rotate 0 5 4 true = 0 := by decide
example : rotate 0 7 4 false = 0 := by decide
example : rotate 0 7 4 true = 0 := by decide
example : rotate 0 8 4 false = 0 := by decide
example : rotate 0 8 4 true = 0 := by decide
example : rotate 0 4294967297 4 false = 0 := by decide
example : rotate 0 4294967297 4 true = 0 := by decide
example : rotate 0 18446744073709551615 4 false = 0 := by decide
example : rotate 0 18446744073709551615 4 true = 0 := by decide
example : rotate 1 0 4 false = 1 := by decide
example : rotate 1 0 4 true = 1 := by decide
example : rotate 1 1 4 false = 8 := by decide
example : rotate 1 1 4 true = 2 := by decide
example : rotate 1 3 4 false = 2 := by decide
example : rotate 1 3 4 true = 8 := by decide
example : rotate 1 4 4 false = 1 := by decide
example : rotate 1 4 4 true = 1 := by decide
example : rotate 1 5 4 false = 8 := by decide
example : rotate 1 5 4 true = 2 := by decide
example : rotate 1 7 4 false = 2 := by decide
example : rotate 1 7 4 true = 8 := by decide
example : rotate 1 8 4 false = 1 := by decide
example : rotate 1 8 4 true = 1 := by decide
example : rotate 1 4294967297 4 false = 8 := by decide
example : rotate 1 4294967297 4 true = 2 := by decide
example : rotate 1 18446744073709551615 4 false = 2 := by decide
example : rotate 1 18446744073709551615 4 true = 8 := by decide
example : rotate 2 0 4 false = 2 := by decide
example : rotate 2 0 4 true = 2 := by decide
example : rotate 2 1 4 false = 1 := by decide
example : rotate 2 1 4 true = 4 := by decide
example : rotate 2 3 4 false = 4 := by decide
example : rotate 2 3 4 true = 1 := by decide
example : rotate 2 4 4 false = 2 := by decide
example : rotate 2 4 4 true = 2 := by decide
example : rotate 2 5 4 false = 1 := by decide
example : rotate 2 5 4 true = 4 := by decide
example : rotate 2 7 4 false = 4 := by decide
example : rotate 2 7 4 true = 1 := by decide
example : rotate 2 8 4 false = 2 := by decide
example : rotate 2 8 4 true = 2 := by decide
example : rotate 2 4294967297 4 false = 1 := by decide
example : rotate 2 4294967297 4 true = 4 := by decide
example : rotate 2 18446744073709551615 4 false = 4 := by decide
example : rotate 2 18446744073709551615 4 true = 1 := by decide
example : rotate 8 0 4 false = 8 := by decide
example : rotate 8 0 4 true = 8 := by decide
example : rotate 8 1 4 false = 4 := by decide
example : rotate 8 1 4 true = 1 := by decide
example : rotate 8 3 4 false = 1 := by decide
example : rotate 8 3 4 true = 4 := by decide
example : rotate 8 4 4 false = 8 := by decide
example : rotate 8 4 4 true = 8 := by decide
example : rotate 8 5 4 false = 4 := by decide
example : rotate 8 5 4 true = 1 := by decide
example : rotate 8 7 4 false = 1 := by decide
example : rotate 8 7 4 true = 4 := by decide
example : rotate 8 8 4 false = 8 := by decide
example : rotate 8 8 4 true = 8 := by decide
example : rotate 8 4294967297 4 false = 4 := by decide
example : rotate 8 4294967297 4 true = 1 := by decide
example : rotate 8 18446744073709551615 4 false = 1 := by decide
example : rotate 8 18446744073709551615 4 true = 4 := by decide
example : rotate 9 0 4 false = 9 := by decide
example : rotate 9 0 4 true = 9 := by decide
example : rotate 9 1 4 false = 12 := by decide
example : rotate 9 1 4 true = 3 := by decide
example : rotate 9 3 4 false = 3 := by decide
example : rotate 9 3 4 true = 12 := by decide
example : rotate 9 4 4 false = 9 := by decide
example : rotate 9 4 4 true = 9 := by decide
example : rotate 9 5 4 false = 12 := by decide
example : rotate 9 5 4 true = 3 := by decide
example : rotate 9 7 4 false = 3 := by decide
example : rotate 9 7 4 true = 12 := by decide
example : rotate 9 8 4 false = 9 := by decide
example : rotate 9 8 4 true = 9 := by decide
example : rotate 9 4294967297 4 false = 12 := by decide
example : rotate 9 4294967297 4 true = 3 := by decide
example : rotate 9 18446744073709551615 4 false = 3 := by decide
example : rotate 9 18446744073709551615 4 true = 12 := by decide
example : rotate 15 0 4 false = 15 := by decide
example : rotate 15 0 4 true = 15 := by decide
example : rotate 15 1 4 false = 15 := by decide
example : rotate 15 1 4 true = 15 := by decide
example : rotate 15 3 4 false = 15 := by decide
example : rotate 15 3 4 true = 15 := by decide
example : rotate 15 4 4 false = 15 := by decide
example : rotate 15 4 4 true = 15 := by decide
example : rotate 15 5 4 false = 15 := by decide
example : rotate 15 5 4 true = 15 := by decide
example : rotate 15 7 4 false = 15 := by decide
example : rotate 15 7 4 true = 15 := by decide
example : rotate 15 8 4 false = 15 := by decide
example : rotate 15 8 4 true = 15 := by decide
example : rotate 15 4294967297 4 false = 15 := by decide
example : rotate 15 4294967297 4 true = 15 := by decide
example : rotate 15 18446744073709551615 4 false = 15 := by decide
example : rotate 15 18446744073709551615 4 true = 15 := by decide
example : rotate 18446744073709551615 0 4 false = 15 := by decide
example : rotate 18446744073709551615 0 4 true = 15 := by decide
example : rotate 18446744073709551615 1 4 false = 15 := by decide
example : rotate 18446744073709551615 1 4 true = 15 := by decide
example : rotate 18446744073709551615 3 4 false = 15 := by decide
example : rotate 18446744073709551615 3 4 true = 15 := by decide
example : rotate 18446744073709551615 4 4 false = 15 := by decide
example : rotate 18446744073709551615 4 4 true = 15 := by decide
example : rotate 18446744073709551615 5 4 false = 15 := by decide
example : rotate 18446744073709551615 5 4 true = 15 := by decide
example : rotate 18446744073709551615 7 4 false = 15 := by decide
example : rotate 18446744073709551615 7 4 true = 15 := by decide
example : rotate 18446744073709551615 8 4 false = 15 := by decide
example : rotate 18446744073709551615 8 4 true = 15 := by decide
example : rotate 18446744073709551615 4294967297 4 false = 15 := by decide
example : rotate 18446744073709551615 4294967297 4 true = 15 := by decide
example : rotate 18446744073709551615 18446744073709551615 4 false = 15 := by decide
example : rotate 18446744073709551615 18446744073709551615 4 true = 15 := by decide
example : rotate 12297829382473034410 0 4 false = 10 := by decide
example : rotate 12297829382473034410 0 4 true = 10 := by decide
example : rotate 12297829382473034410 1 4 false = 5 := by decide
example : rotate 12297829382473034410 1 4 true = 5 := by decide
example : rotate 12297829382473034410 3 4 false = 5 := by decide
example : rotate 12297829382473034410 3 4 true = 5 := by decide
example : rotate 12297829382473034410 4 4 false = 10 := by decide
example : rotate 12297829382473034410 4 4 true = 10 := by decide
example : rotate 12297829382473034410 5 4 false = 5 := by decide
example : rotate 12297829382473034410 5 4 true = 5 := by decide
example : rotate 12297829382473034410 7 4 false = 5 := by decide
example : rotate 12297829382473034410 7 4 true = 5 := by decide
example : rotate 12297829382473034410 8 4 false = 10 := by decide
example : rotate 12297829382473034410 8 4 true = 10 := by decide
example : rotate 12297829382473034410 4294967297 4 false = 5 := by decide
example : rotate 12297829382473034410 4294967297 4 true = 5 := by decide
example : rotate 12297829382473034410 18446744073709551615 4 false = 5 := by decide
example : rotate 12297829382473034410 18446744073709551615 4 true = 5 := by decide
example : rotate 0 0 8 false = 0 := by decide
example : rotate 0 0 8 true = 0 := by decide
example : rotate 0 1 8 false = 0 := by decide
example : rotate 0 1 8 true = 0 := by decide
example : rotate 0 7 8 false = 0 := by decide
example : rotate 0 7 8 true = 0 := by decide
example : rotate 0 8 8 false = 0 := by decide
example : rotate 0 8 8 true = 0 := by decide
example : rotate 0 9 8 false = 0 := by decide
example : rotate 0 9 8 true = 0 := by decide
example : rotate 0 15 8 false = 0 := by decide
example : rotate 0 15 8 true = 0 := by decide
example : rotate 0 16 8 false = 0 := by decide
example : rotate 0 16 8 true = 0 := by decide
example : rotate 0 4294967297 8 false = 0 := by decide
example : rotate 0 4294967297 8 true = 0 := by decide
example : rotate 0 18446744073709551615 8 false = 0 := by decide
example : rotate 0 18446744073709551615 8 true = 0 := by decide
example : rotate 1 0 8 false = 1 := by decide
example : rotate 1 0 8 true = 1 := by decide
example : rotate 1 1 8 false = 128 := by decide
example : rotate 1 1 8 true = 2 := by decide
example : rotate 1 7 8 false = 2 := by decide
example : rotate 1 7 8 true = 128 := by decide
example : rotate 1 8 8 false = 1 := by decide
example : rotate 1 8 8 true = 1 := by decide
example : rotate 1 9 8 false = 128 := by decide
example : rotate 1 9 8 true = 2 := by decide
example : rotate 1 15 8 false = 2 := by decide
example : rotate 1 15 8 true = 128 := by decide
example : rotate 1 16 8 false = 1 := by decide
example : rotate 1 16 8 true = 1 := by decide
example : rotate 1 4294967297 8 false = 128 := by decide
example : rotate 1 4294967297 8 true = 2 := by decide
example : rotate 1 18446744073709551615 8 false = 2 := by decide
example : rotate 1 18446744073709551615 8 true = 128 := by decide
example : rotate 2 0 8 false = 2 := by decide
example : rotate 2 0 8 true = 2 := by decide
example : rotate 2 1 8 false = 1 := by decide
example : rotate 2 1 8 true = 4 := by decide
example : rotate 2 7 8 false = 4 := by decide
example : rotate 2 7 8 true = 1 := by decide
example : rotate 2 8 8 false = 2 := by decide
example : rotate 2 8 8 true = 2 := by decide
example : rotate 2 9 8 false = 1 := by decide
example : rotate 2 9 8 true = 4 := by decide
example : rotate 2 15 8 false = 4 := by decide
example : rotate 2 15 8 true = 1 := by decide
example : rotate 2 16 8 false = 2 := by decide
example : rotate 2 16 8 true = 2 := by decide
example : rotate 2 4294967297 8 false = 1 := by decide
example : rotate 2 4294967297 8 true = 4 := by decide
example : rotate 2 18446744073709551615 8 false = 4 := by decide
example : rotate 2 18446744073709551615 8 true = 1 := by decide
example : rotate 128 0 8 false = 128 := by decide
example : rotate 128 0 8 true = 128 := by decide
example : rotate 128 1 8 false = 64 := by decide
example : rotate 128 1 8 true = 1 := by decide
example : rotate 128 7 8 false = 1 := by decide
example : rotate 128 7 8 true = 64 := by decide
example : rotate 128 8 8 false = 128 := by decide
example : rotate 128 8 8 true = 128 := by decide
example : rotate 128 9 8 false = 64 := by decide
example : rotate 128 9 8 true = 1 := by decide
example : rotate 128 15 8 false = 1 := by decide
example : rotate 128 15 8 true = 64 := by decide
example : rotate 128 16 8 false = 128 := by decide
example : rotate 128 16 8 true = 128 := by decide
example : rotate 128 4294967297 8 false = 64 := by decide
example : rotate 128 4294967297 8 true = 1 := by decide
example : rotate 128 18446744073709551615 8 false = 1 := by decide
example : rotate 128 18446744073709551615 8 true = 64 := by decide
example : rotate 129 0 8 false = 129 := by decide
example : rotate 129 0 8 true = 129 := by decide
example : rotate 129 1 8 false = 192 := by decide
example : rotate 129 1 8 true = 3 := by decide
example : rotate 129 7 8 false = 3 := by decide
example : rotate 129 7 8 true = 192 := by decide
example : rotate 129 8 8 false = 129 := by decide
example : rotate 129 8 8 true = 129 := by decide
example : rotate 129 9 8 false = 192 := by decide
example : rotate 129 9 8 true = 3 := by decide
example : rotate 129 15 8 false = 3 := by decide
example : rotate 129 15 8 true = 192 := by decide
example : rotate 129 16 8 false = 129 := by decide
example : rotate 129 16 8 true = 129 := by decide
example : rotate 129 4294967297 8 false = 192 := by decide
example : rotate 129 4294967297 8 true = 3 := by decide
example : rotate 129 18446744073709551615 8 false = 3 := by decide
example : rotate 129 18446744073709551615 8 true = 192 := by decide
example : rotate 255 0 8 false = 255 := by decide
example : rotate 255 0 8 true = 255 := by decide
example : rotate 255 1 8 false = 255 := by decide
example : rotate 255 1 8 true = 255 := by decide
example : rotate 255 7 8 false = 255 := by decide
example : rotate 255 7 8 true = 255 := by decide
example : rotate 255 8 8 false = 255 := by decide
example : rotate 255 8 8 true = 255 := by decide
example : rotate 255 9 8 false = 255 := by decide
example : rotate 255 9 8 true = 255 := by decide
example : rotate 255 15 8 false = 255 := by decide
example : rotate 255 15 8 true = 255 := by decide
example : rotate 255 16 8 false = 255 := by decide
example : rotate 255 16 8 true = 255 := by decide
example : rotate 255 4294967297 8 false = 255 := by decide
example : rotate 255 4294967297 8 true = 255 := by decide
example : rotate 255 18446744073709551615 8 false = 255 := by decide
example : rotate 255 18446744073709551615 8 true = 255 := by decide
example : rotate 18446744073709551615 0 8 false = 255 := by decide
example : rotate 18446744073709551615 0 8 true = 255 := by decide
example : rotate 18446744073709551615 1 8 false = 255 := by decide
example : rotate 18446744073709551615 1 8 true = 255 := by decide
example : rotate 18446744073709551615 7 8 false = 255 := by decide
example : rotate 18446744073709551615 7 8 true = 255 := by decide
example : rotate 18446744073709551615 8 8 false = 255 := by decide
example : rotate 18446744073709551615 8 8 true = 255 := by decide
example : rotate 18446744073709551615 9 8 false = 255 := by decide
example : rotate 18446744073709551615 9 8 true = 255 := by decide
example : rotate 18446744073709551615 15 8 false = 255 := by decide
example : rotate 18446744073709551615 15 8 true = 255 := by decide
example : rotate 18446744073709551615 16 8 false = 255 := by decide
example : rotate 18446744073709551615 16 8 true = 255 := by decide
example : rotate 18446744073709551615 4294967297 8 false = 255 := by decide
example : rotate 18446744073709551615 4294967297 8 true = 255 := by decide
example : rotate 18446744073709551615 18446744073709551615 8 false = 255 := by decide
example : rotate 18446744073709551615 18446744073709551615 8 true = 255 := by decide
example : rotate 12297829382473034410 0 8 false = 170 := by decide
example : rotate 12297829382473034410 0 8 true = 170 := by decide
example : rotate 12297829382473034410 1 8 false = 85 := by decide
example : rotate 12297829382473034410 1 8 true = 85 := by decide
example : rotate 12297829382473034410 7 8 false = 85 := by decide
example : rotate 12297829382473034410 7 8 true = 85 := by decide
example : rotate 12297829382473034410 8 8 false = 170 := by decide
example : rotate 12297829382473034410 8 8 true = 170 := by decide
example : rotate 12297829382473034410 9 8 false = 85 := by decide
example : rotate 12297829382473034410 9 8 true = 85 := by decide
example : rotate 12297829382473034410 15 8 false = 85 := by decide
example : rotate 12297829382473034410 15 8 true = 85 := by decide
example : rotate 12297829382473034410 16 8 false = 170 := by decide
example : rotate 12297829382473034410 16 8 true = 170 := by decide
example : rotate 12297829382473034410 4294967297 8 false = 85 := by decide
example : rotate 12297829382473034410 4294967297 8 true = 85 := by decide
example : rotate 12297829382473034410 18446744073709551615 8 false = 85 := by decide
example : rotate 12297829382473034410 18446744073709551615 8 true = 85 := by decide
example : rotate 0 0 16 false = 0 := by decide
example : rotate 0 0 16 true = 0 := by decide
example : rotate 0 1 16 false = 0 := by decide
example : rotate 0 1 16 true = 0 := by decide
example : rotate 0 15 16 false = 0 := by decide
example : rotate 0 15 16 true = 0 := by decide
example : rotate 0 16 16 false = 0 := by decide
example : rotate 0 16 16 true = 0 := by decide
example : rotate 0 17 16 false = 0 := by decide
example : rotate 0 17 16 true = 0 := by decide
example : rotate 0 31 16 false = 0 := by decide
example : rotate 0 31 16 true = 0 := by decide
example : rotate 0 32 16 false = 0 := by decide
example : rotate 0 32 16 true = 0 := by decide
example : rotate 0 4294967297 16 false = 0 := by decide
example : rotate 0 4294967297 16 true = 0 := by decide
example : rotate 0 18446744073709551615 16 false = 0 := by decide
example : rotate 0 18446744073709551615 16 true = 0 := by decide
example : rotate 1 0 16 false = 1 := by decide
example : rotate 1 0 16 true = 1 := by decide
example : rotate 1 1 16 false = 32768 := by decide
example : rotate 1 1 16 true = 2 := by decide
example : rotate 1 15 16 false = 2 := by decide
example : rotate 1 15 16 true = 32768 := by decide
example : rotate 1 16 16 false = 1 := by decide
example : rotate 1 16 16 true = 1 := by decide
example : rotate 1 17 16 false = 32768 := by decide
example : rotate 1 17 16 true = 2 := by decide
example : rotate 1 31 16 false = 2 := by decide
example : rotate 1 31 16 true = 32768 := by decide
example : rotate 1 32 16 false = 1 := by decide
example : rotate 1 32 16 true = 1 := by decide
example : rotate 1 4294967297 16 false = 32768 := by decide
example : rotate 1 4294967297 16 true = 2 := by decide
example : rotate 1 18446744073709551615 16 false = 2 := by decide
example : rotate 1 18446744073709551615 16 true = 32768 := by decide
example : rotate 2 0 16 false = 2 := by decide
example : rotate 2 0 16 true = 2 := by decide
example : rotate 2 1 16 false = 1 := by decide
example : rotate 2 1 16 true = 4 := by decide
example : rotate 2 15 16 false = 4 := by decide
example : rotate 2 15 16 true = 1 := by decide
example : rotate 2 16 16 false = 2 := by decide
example : rotate 2 16 16 true = 2 := by decide
example : rotate 2 17 16 false = 1 := by decide
example : rotate 2 17 16 true = 4 := by decide
example : rotate 2 31 16 false = 4 := by decide
example : rotate 2 31 16 true = 1 := by decide
example : rotate 2 32 16 false = 2 := by decide
example : rotate 2 32 16 true = 2 := by decide
example : rotate 2 4294967297 16 false = 1 := by decide
example : rotate 2 4294967297 16 true = 4 := by decide
example : rotate 2 18446744073709551615 16 false = 4 := by decide
example : rotate 2 18446744073709551615 16 true = 1 := by decide
example : rotate 32768 0 16 false = 32768 := by decide
example : rotate 32768 0 16 true = 32768 := by decide
example : rotate 32768 1 16 false = 16384 := by decide
example : rotate 32768 1 16 true = 1 := by decide
example : rotate 32768 15 16 false = 1 := by decide
example : rotate 32768 15 16 true = 16384 := by decide
example : rotate 32768 16 16 false = 32768 := by decide
example : rotate 32768 16 16 true = 32768 := by decide
example : rotate 32768 17 16 false = 16384 := by decide
example : rotate 32768 17 16 true = 1 := by decide
example : rotate 32768 31 16 false = 1 := by decide
example : rotate 32768 31 16 true = 16384 := by decide
example : rotate 32768 32 16 false = 32768 := by decide
example : rotate 32768 32 16 true = 32768 := by decide
example : rotate 32768 4294967297 16 false = 16384 := by decide
example : rotate 32768 4294967297 16 true = 1 := by decide
example : rotate 32768 18446744073709551615 16 false = 1 := by decide
example : rotate 32768 18446744073709551615 16 true = 16384 := by decide
example : rotate 32769 0 16 false = 32769 := by decide
example : rotate 32769 0 16 true = 32769 := by decide
example : rotate 32769 1 16 false = 49152 := by decide
example : rotate 32769 1 16 true = 3 := by decide
example : rotate 32769 15 16 false = 3 := by decide
example : rotate 32769 15 16 true = 49152 := by decide
example : rotate 32769 16 16 false = 32769 := by decide
example : rotate 32769 16 16 true = 32769 := by decide
example : rotate 32769 17 16 false = 49152 := by decide
example : rotate 32769 17 16 true = 3 := by decide
example : rotate 32769 31 16 false = 3 := by decide
example : rotate 32769 31 16 true = 49152 := by decide
example : rotate 32769 32 16 false = 32769 := by decide
example : rotate 32769 32 16 true = 32769 := by decide
example : rotate 32769 4294967297 16 false = 49152 := by decide
example : rotate 32769 4294967297 16 true = 3 := by decide
example : rotate 32769 18446744073709551615 16 false = 3 := by decide
example : rotate 32769 18446744073709551615 16 true = 49152 := by decide
example : rotate 65535 0 16 false = 65535 := by decide
example : rotate 65535 0 16 true = 65535 := by decide
example : rotate 65535 1 16 false = 65535 := by decide
example : rotate 65535 1 16 true = 65535 := by decide
example : rotate 65535 15 16 false = 65535 := by decide
example : rotate 65535 15 16 true = 65535 := by decide
example : rotate 65535 16 16 false = 65535 := by decide
example : rotate 65535 16 16 true = 65535 := by decide
example : rotate 65535 17 16 false = 65535 := by decide
example : rotate 65535 17 16 true = 65535 := by decide
example : rotate 65535 31 16 false = 65535 := by decide
example : rotate 65535 31 16 true = 65535 := by decide
example : rotate 65535 32 16 false = 65535 := by decide
example : rotate 65535 32 16 true = 65535 := by decide
example : rotate 65535 4294967297 16 false = 65535 := by decide
example : rotate 65535 4294967297 16 true = 65535 := by decide
example : rotate 65535 18446744073709551615 16 false = 65535 := by decide
example : rotate 65535 18446744073709551615 16 true = 65535 := by decide
example : rotate 18446744073709551615 0 16 false = 65535 := by decide
example : rotate 18446744073709551615 0 16 true = 65535 := by decide
example : rotate 18446744073709551615 1 16 false = 65535 := by decide
example : rotate 18446744073709551615 1 16 true = 65535 := by decide
example : rotate 18446744073709551615 15 16 false = 65535 := by decide
example : rotate 18446744073709551615 15 16 true = 65535 := by decide
example : rotate 18446744073709551615 16 16 false = 65535 := by decide
example : rotate 18446744073709551615 16 16 true = 65535 := by decide
example : rotate 18446744073709551615 17 16 false = 65535 := by decide
example : rotate 18446744073709551615 17 16 true = 65535 := by decide
example : rotate 18446744073709551615 31 16 false = 65535 := by decide
example : rotate 18446744073709551615 31 16 true = 65535 := by decide
example : rotate 18446744073709551615 32 16 false = 65535 := by decide
example : rotate 18446744073709551615 32 16 true = 65535 := by decide
example : rotate 18446744073709551615 4294967297 16 false = 65535 := by decide
example : rotate 18446744073709551615 4294967297 16 true = 65535 := by decide
example : rotate 18446744073709551615 18446744073709551615 16 false = 65535 := by decide
example : rotate 18446744073709551615 18446744073709551615 16 true = 65535 := by decide
example : rotate 12297829382473034410 0 16 false = 43690 := by decide
example : rotate 12297829382473034410 0 16 true = 43690 := by decide
example : rotate 12297829382473034410 1 16 false = 21845 := by decide
example : rotate 12297829382473034410 1 16 true = 21845 := by decide
example : rotate 12297829382473034410 15 16 false = 21845 := by decide
example : rotate 12297829382473034410 15 16 true = 21845 := by decide
example : rotate 12297829382473034410 16 16 false = 43690 := by decide
example : rotate 12297829382473034410 16 16 true = 43690 := by decide
example : rotate 12297829382473034410 17 16 false = 21845 := by decide
example : rotate 12297829382473034410 17 16 true = 21845 := by decide
example : rotate 12297829382473034410 31 16 false = 21845 := by decide
example : rotate 12297829382473034410 31 16 true = 21845 := by decide
example : rotate 12297829382473034410 32 16 false = 43690 := by decide
example : rotate 12297829382473034410 32 16 true = 43690 := by decide
example : rotate 12297829382473034410 4294967297 16 false = 21845 := by decide
example : rotate 12297829382473034410 4294967297 16 true = 21845 := by decide
example : rotate 12297829382473034410 18446744073709551615 16 false = 21845 := by decide
example : rotate 12297829382473034410 18446744073709551615 16 true = 21845 := by decide
example : rotate 0 0 32 false = 0 := by decide
example : rotate 0 0 32 true = 0 := by decide
example : rotate 0 1 32 false = 0 := by decide
example : rotate 0 1 32 true = 0 := by decide
example : rotate 0 31 32 false = 0 := by decide
example : rotate 0 31 32 true = 0 := by decide
example : rotate 0 32 32 false = 0 := by decide
example : rotate 0 32 32 true = 0 := by decide
example : rotate 0 33 32 false = 0 := by decide
example : rotate 0 33 32 true = 0 := by decide
example : rotate 0 63 32 false = 0 := by decide
example : rotate 0 63 32 true = 0 := by decide
example : rotate 0 64 32 false = 0 := by decide
example : rotate 0 64 32 true = 0 := by decide
example : rotate 0 4294967297 32 false = 0 := by decide
example : rotate 0 4294967297 32 true = 0 := by decide
example : rotate 0 18446744073709551615 32 false = 0 := by decide
example : rotate 0 18446744073709551615 32 true = 0 := by decide
example : rotate 1 0 32 false = 1 := by decide
example : rotate 1 0 32 true = 1 := by decide
example : rotate 1 1 32 false = 2147483648 := by decide
example : rotate 1 1 32 true = 2 := by decide
example : rotate 1 31 32 false = 2 := by decide
example : rotate 1 31 32 true = 2147483648 := by decide
example : rotate 1 32 32 false = 1 := by decide
example : rotate 1 32 32 true = 1 := by decide
example : rotate 1 33 32 false = 2147483648 := by decide
example : rotate 1 33 32 true = 2 := by decide
example : rotate 1 63 32 false = 2 := by decide
example : rotate 1 63 32 true = 2147483648 := by decide
example : rotate 1 64 32 false = 1 := by decide
example : rotate 1 64 32 true = 1 := by decide
example : rotate 1 4294967297 32 false = 2147483648 := by decide
example : rotate 1 4294967297 32 true = 2 := by decide
example : rotate 1 18446744073709551615 32 false = 2 := by decide
example : rotate 1 18446744073709551615 32 true = 2147483648 := by decide
example : rotate 2 0 32 false = 2 := by decide
example : rotate 2 0 32 true = 2 := by decide
example : rotate 2 1 32 false = 1 := by decide
example : rotate 2 1 32 true = 4 := by decide
example : rotate 2 31 32 false = 4 := by decide
example : rotate 2 31 32 true = 1 := by decide
example : rotate 2 32 32 false = 2 := by decide
example : rotate 2 32 32 true = 2 := by decide
example : rotate 2 33 32 false = 1 := by decide
example : rotate 2 33 32 true = 4 := by decide
example : rotate 2 63 32 false = 4 := by decide
example : rotate 2 63 32 true = 1 := by decide
example : rotate 2 64 32 false = 2 := by decide
example : rotate 2 64 32 true = 2 := by decide
example : rotate 2 4294967297 32 false = 1 := by decide
example : rotate 2 4294967297 32 true = 4 := by decide
example : rotate 2 18446744073709551615 32 false = 4 := by decide
example : rotate 2 18446744073709551615 32 true = 1 := by decide
example : rotate 2147483648 0 32 false = 2147483648 := by decide
example : rotate 2147483648 0 32 true = 2147483648 := by decide
example : rotate 2147483648 1 32 false = 1073741824 := by decide
example : rotate 2147483648 1 32 true = 1 := by decide
example : rotate 2147483648 31 32 false = 1 := by decide
example : rotate 2147483648 31 32 true = 1073741824 := by decide
example : rotate 2147483648 32 32 false = 2147483648 := by decide
example : rotate 2147483648 32 32 true = 2147483648 := by decide
example : rotate 2147483648 33 32 false = 1073741824 := by decide
example : rotate 2147483648 33 32 true = 1 := by decide
example : rotate 2147483648 63 32 false = 1 := by decide
example : rotate 2147483648 63 32 true = 1073741824 := by decide
example : rotate 2147483648 64 32 false = 2147483648 := by decide
example : rotate 2147483648 64 32 true = 2147483648 := by decide
example : rotate 2147483648 4294967297 32 false = 1073741824 := by decide
example : rotate 2147483648 4294967297 32 true = 1 := by decide
example : rotate 2147483648 18446744073709551615 32 false = 1 := by decide
example : rotate 2147483648 18446744073709551615 32 true = 1073741824 := by decide
example : rotate 2147483649 0 32 false = 2147483649 := by decide
example : rotate 2147483649 0 32 true = 2147483649 := by decide
example : rotate 2147483649 1 32 false = 3221225472 := by decide
example : rotate 2147483649 1 32 true = 3 := by decide
example : rotate 2147483649 31 32 false = 3 := by decide
example : rotate 2147483649 31 32 true = 3221225472 := by decide
example : rotate 2147483649 32 32 false = 2147483649 := by decide
example : rotate 2147483649 32 32 true = 2147483649 := by decide
example : rotate 2147483649 33 32 false = 3221225472 := by decide
example : rotate 2147483649 33 32 true = 3 := by decide
example : rotate 2147483649 63 32 false = 3 := by decide
example : rotate 2147483649 63 32 true = 3221225472 := by decide
example : rotate 2147483649 64 32 false = 2147483649 := by decide
example : rotate 2147483649 64 32 true = 2147483649 := by decide
example : rotate 2147483649 4294967297 32 false = 3221225472 := by decide
example : rotate 2147483649 4294967297 32 true = 3 := by decide
example : rotate 2147483649 18446744073709551615 32 false = 3 := by decide
example : rotate 2147483649 18446744073709551615 32 true = 3221225472 := by decide
example : rotate 4294967295 0 32 false = 4294967295 := by decide
example : rotate 4294967295 0 32 true = 4294967295 := by decide
example : rotate 4294967295 1 32 false = 4294967295 := by decide
example : rotate 4294967295 1 32 true = 4294967295 := by decide
example : rotate 4294967295 31 32 false = 4294967295 := by decide
example : rotate 4294967295 31 32 true = 4294967295 := by decide
example : rotate 4294967295 32 32 false = 4294967295 := by decide
example : rotate 4294967295 32 32 true = 4294967295 := by decide
example : rotate 4294967295 33 32 false = 4294967295 := by decide
example : rotate 4294967295 33 32 true = 4294967295 := by decide
example : rotate 4294967295 63 32 false = 4294967295 := by decide
example : rotate 4294967295 63 32 true = 4294967295 := by decide
example : rotate 4294967295 64 32 false = 4294967295 := by decide
example : rotate 4294967295 64 32 true = 4294967295 := by decide
example : rotate 4294967295 4294967297 32 false = 4294967295 := by decide
example : rotate 4294967295 4294967297 32 true = 4294967295 := by decide
example : rotate 4294967295 18446744073709551615 32 false = 4294967295 := by decide
example : rotate 4294967295 18446744073709551615 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 0 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 0 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 1 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 1 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 31 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 31 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 32 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 32 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 33 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 33 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 63 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 63 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 64 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 64 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 4294967297 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 4294967297 32 true = 4294967295 := by decide
example : rotate 18446744073709551615 18446744073709551615 32 false = 4294967295 := by decide
example : rotate 18446744073709551615 18446744073709551615 32 true = 4294967295 := by decide
example : rotate 12297829382473034410 0 32 false = 2863311530 := by decide
example : rotate 12297829382473034410 0 32 true = 2863311530 := by decide
example : rotate 12297829382473034410 1 32 false = 1431655765 := by decide
example : rotate 12297829382473034410 1 32 true = 1431655765 := by decide
example : rotate 12297829382473034410 31 32 false = 1431655765 := by decide
example : rotate 12297829382473034410 31 32 true = 1431655765 := by decide
example : rotate 12297829382473034410 32 32 false = 2863311530 := by decide
example : rotate 12297829382473034410 32 32 true = 2863311530 := by decide
example : rotate 12297829382473034410 33 32 false = 1431655765 := by decide
example : rotate 12297829382473034410 33 32 true = 1431655765 := by decide
example : rotate 12297829382473034410 63 32 false = 1431655765 := by decide
example : rotate 12297829382473034410 63 32 true = 1431655765 := by decide
example : rotate 12297829382473034410 64 32 false = 2863311530 := by decide
example : rotate 12297829382473034410 64 32 true = 2863311530 := by decide
example : rotate 12297829382473034410 4294967297 32 false = 1431655765 := by decide
example : rotate 12297829382473034410 4294967297 32 true = 1431655765 := by decide
example : rotate 12297829382473034410 18446744073709551615 32 false = 1431655765 := by decide
example : rotate 12297829382473034410 18446744073709551615 32 true = 1431655765 := by decide
example : rotate 0 0 64 false = 0 := by decide
example : rotate 0 0 64 true = 0 := by decide
example : rotate 0 1 64 false = 0 := by decide
example : rotate 0 1 64 true = 0 := by decide
example : rotate 0 63 64 false = 0 := by decide
example : rotate 0 63 64 true = 0 := by decide
example : rotate 0 64 64 false = 0 := by decide
example : rotate 0 64 64 true = 0 := by decide
example : rotate 0 65 64 false = 0 := by decide
example : rotate 0 65 64 true = 0 := by decide
example : rotate 0 127 64 false = 0 := by decide
example : rotate 0 127 64 true = 0 := by decide
example : rotate 0 128 64 false = 0 := by decide
example : rotate 0 128 64 true = 0 := by decide
example : rotate 0 4294967297 64 false = 0 := by decide
example : rotate 0 4294967297 64 true = 0 := by decide
example : rotate 0 18446744073709551615 64 false = 0 := by decide
example : rotate 0 18446744073709551615 64 true = 0 := by decide
example : rotate 1 0 64 false = 1 := by decide
example : rotate 1 0 64 true = 1 := by decide
example : rotate 1 1 64 false = 9223372036854775808 := by decide
example : rotate 1 1 64 true = 2 := by decide
example : rotate 1 63 64 false = 2 := by decide
example : rotate 1 63 64 true = 9223372036854775808 := by decide
example : rotate 1 64 64 false = 1 := by decide
example : rotate 1 64 64 true = 1 := by decide
example : rotate 1 65 64 false = 9223372036854775808 := by decide
example : rotate 1 65 64 true = 2 := by decide
example : rotate 1 127 64 false = 2 := by decide
example : rotate 1 127 64 true = 9223372036854775808 := by decide
example : rotate 1 128 64 false = 1 := by decide
example : rotate 1 128 64 true = 1 := by decide
example : rotate 1 4294967297 64 false = 9223372036854775808 := by decide
example : rotate 1 4294967297 64 true = 2 := by decide
example : rotate 1 18446744073709551615 64 false = 2 := by decide
example : rotate 1 18446744073709551615 64 true = 9223372036854775808 := by decide
example : rotate 2 0 64 false = 2 := by decide
example : rotate 2 0 64 true = 2 := by decide
example : rotate 2 1 64 false = 1 := by decide
example : rotate 2 1 64 true = 4 := by decide
example : rotate 2 63 64 false = 4 := by decide
example : rotate 2 63 64 true = 1 := by decide
example : rotate 2 64 64 false = 2 := by decide
example : rotate 2 64 64 true = 2 := by decide
example : rotate 2 65 64 false = 1 := by decide
example : rotate 2 65 64 true = 4 := by decide
example : rotate 2 127 64 false = 4 := by decide
example : rotate 2 127 64 true = 1 := by decide
example : rotate 2 128 64 false = 2 := by decide
example : rotate 2 128 64 true = 2 := by decide
example : rotate 2 4294967297 64 false = 1 := by decide
example : rotate 2 4294967297 64 true = 4 := by decide
example : rotate 2 18446744073709551615 64 false = 4 := by decide
example : rotate 2 18446744073709551615 64 true = 1 := by decide
example : rotate 9223372036854775808 0 64 false = 9223372036854775808 := by decide
example : rotate 9223372036854775808 0 64 true = 9223372036854775808 := by decide
example : rotate 9223372036854775808 1 64 false = 4611686018427387904 := by decide
example : rotate 9223372036854775808 1 64 true = 1 := by decide
example : rotate 9223372036854775808 63 64 false = 1 := by decide
example : rotate 9223372036854775808 63 64 true = 4611686018427387904 := by decide
example : rotate 9223372036854775808 64 64 false = 9223372036854775808 := by decide
example : rotate 9223372036854775808 64 64 true = 9223372036854775808 := by decide
example : rotate 9223372036854775808 65 64 false = 4611686018427387904 := by decide
example : rotate 9223372036854775808 65 64 true = 1 := by decide
example : rotate 9223372036854775808 127 64 false = 1 := by decide
example : rotate 9223372036854775808 127 64 true = 4611686018427387904 := by decide
example : rotate 9223372036854775808 128 64 false = 9223372036854775808 := by decide
example : rotate 9223372036854775808 128 64 true = 9223372036854775808 := by decide
example : rotate 9223372036854775808 4294967297 64 false = 4611686018427387904 := by decide
example : rotate 9223372036854775808 4294967297 64 true = 1 := by decide
example : rotate 9223372036854775808 18446744073709551615 64 false = 1 := by decide
example : rotate 9223372036854775808 18446744073709551615 64 true = 4611686018427387904 := by decide
example : rotate 9223372036854775809 0 64 false = 9223372036854775809 := by decide
example : rotate 9223372036854775809 0 64 true = 9223372036854775809 := by decide
example : rotate 9223372036854775809 1 64 false = 13835058055282163712 := by decide
example : rotate 9223372036854775809 1 64 true = 3 := by decide
example : rotate 9223372036854775809 63 64 false = 3 := by decide
example : rotate 9223372036854775809 63 64 true = 13835058055282163712 := by decide
example : rotate 9223372036854775809 64 64 false = 9223372036854775809 := by decide
example : rotate 9223372036854775809 64 64 true = 9223372036854775809 := by decide
example : rotate 9223372036854775809 65 64 false = 13835058055282163712 := by decide
example : rotate 9223372036854775809 65 64 true = 3 := by decide
example : rotate 9223372036854775809 127 64 false = 3 := by decide
example : rotate 9223372036854775809 127 64 true = 13835058055282163712 := by decide
example : rotate 9223372036854775809 128 64 false = 9223372036854775809 := by decide
example : rotate 9223372036854775809 128 64 true = 9223372036854775809 := by decide
example : rotate 9223372036854775809 4294967297 64 false = 13835058055282163712 := by decide
example : rotate 9223372036854775809 4294967297 64 true = 3 := by decide
example : rotate 9223372036854775809 18446744073709551615 64 false = 3 := by decide
example : rotate 9223372036854775809 18446744073709551615 64 true = 13835058055282163712 := by decide
example : rotate 18446744073709551615 0 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 0 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 1 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 1 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 63 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 63 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 64 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 64 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 65 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 65 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 127 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 127 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 128 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 128 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 4294967297 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 4294967297 64 true = 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 64 false = 18446744073709551615 := by decide
example : rotate 18446744073709551615 18446744073709551615 64 true = 18446744073709551615 := by decide
example : rotate 12297829382473034410 0 64 false = 12297829382473034410 := by decide
example : rotate 12297829382473034410 0 64 true = 12297829382473034410 := by decide
example : rotate 12297829382473034410 1 64 false = 6148914691236517205 := by decide
example : rotate 12297829382473034410 1 64 true = 6148914691236517205 := by decide
example : rotate 12297829382473034410 63 64 false = 6148914691236517205 := by decide
example : rotate 12297829382473034410 63 64 true = 6148914691236517205 := by decide
example : rotate 12297829382473034410 64 64 false = 12297829382473034410 := by decide
example : rotate 12297829382473034410 64 64 true = 12297829382473034410 := by decide
example : rotate 12297829382473034410 65 64 false = 6148914691236517205 := by decide
example : rotate 12297829382473034410 65 64 true = 6148914691236517205 := by decide
example : rotate 12297829382473034410 127 64 false = 6148914691236517205 := by decide
example : rotate 12297829382473034410 127 64 true = 6148914691236517205 := by decide
example : rotate 12297829382473034410 128 64 false = 12297829382473034410 := by decide
example : rotate 12297829382473034410 128 64 true = 12297829382473034410 := by decide
example : rotate 12297829382473034410 4294967297 64 false = 6148914691236517205 := by decide
example : rotate 12297829382473034410 4294967297 64 true = 6148914691236517205 := by decide
example : rotate 12297829382473034410 18446744073709551615 64 false = 6148914691236517205 := by decide
example : rotate 12297829382473034410 18446744073709551615 64 true = 6148914691236517205 := by decide
example : rotate 256 0 8 true = 0 := by decide
example : rotate 256 8 8 false = 0 := by decide

#print axioms shift_nat
#print axioms cast32_nat
#print axioms mask_nat
#print axioms shl_nat
#print axioms admitted_guard
#print axioms finite_width_guard
#print axioms guard_complete
#print axioms width_bounds
#print axioms width_powers
#print axioms narrow_rank
#print axioms narrow_bound
#print axioms count_mask_rank
#print axioms count_rank
#print axioms count_bound
#print axioms left_rank
#print axioms left_bound
#print axioms or_low
#print axioms quotient_bound
#print axioms count_word_bound
#print axioms count_word_zero
#print axioms sub_rank
#print axioms turn_rank
#print axioms turn_bounds
#print axioms rotate_route
#print axioms rotated_pieces_rank
#print axioms rotate_zero
#print axioms rotate_nonzero
#print axioms rotate_bound
#print axioms rotate_amount_periodic
#print axioms rotate_narrow_input

end Vesper.DdcScalarWordRotateProof
