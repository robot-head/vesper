import ScalarWordCountExtract

namespace Vesper.DdcScalarWordCountProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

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


def leadLoop (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64) : Option UInt32 :=
  «$block_leading_1$fuel» (m := Option) fuel w n x

def trailLoop (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64) : Option UInt32 :=
  «$block_trailing_5$fuel» (m := Option) fuel w n x

theorem lead_entry (fuel : Nat) (x : UInt64) :
    «leading$fuel» (m := Option) (fuel+2) x=leadLoop fuel x 64 x := by
  rfl

theorem lead_stop (fuel : Nat) (n : UInt32) (x : UInt64) :
    leadLoop (fuel+3) 0 n x=some n := by
  rfl

theorem lead_step (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h : w≠0) :
    leadLoop (fuel+3) w n x=leadLoop fuel (wrapping_shr_u64 w 1) (n-1) x := by
  simp [leadLoop,«$block_leading_1$fuel»,«$block_leading_4$fuel»,«$block_leading_5$fuel»,h]

theorem trail_zero (fuel : Nat) :
    «trailing$fuel» (m := Option) (fuel+3) 0=some 64 := by
  rfl

theorem trail_entry (fuel : Nat) (x : UInt64) (h : x≠0) :
    «trailing$fuel» (m := Option) (fuel+4) x=trailLoop fuel x 0 x := by
  simp [«trailing$fuel»,«$block_trailing_0$fuel»,«$block_trailing_2$fuel»,
    «$block_trailing_3$fuel»,trailLoop,h]

theorem trail_stop (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h : w &&& 1 ≠ 0) :
    trailLoop (fuel+3) w n x=some n := by
  simp [trailLoop,«$block_trailing_5$fuel»,h]

theorem trail_step (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h : w &&& 1=0) :
    trailLoop (fuel+3) w n x=trailLoop fuel (wrapping_shr_u64 w 1) (n+1) x := by
  simp [trailLoop,«$block_trailing_5$fuel»,«$block_trailing_8$fuel»,
    «$block_trailing_9$fuel»,h]

theorem odd_bit (w : UInt64) : (w &&& 1).toNat=w.toNat%2 := by
  rw [UInt64.toNat_and]
  change w.toNat &&& (2^1-1)=w.toNat%2^1
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem lead_step_rank (w : UInt64) : (wrapping_shr_u64 w 1).toNat=w.toNat/2 := by
  exact shift_nat w 1 (by decide)

theorem acc32_roundtrip (n : UInt32) : UInt32.ofNat n.toNat=n := by
  rw [←UInt32.toNat_inj,UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt n.toNat_lt

theorem dec_rank (n : UInt32) (h:0<n.toNat) : (n-1).toNat=n.toNat-1 := by
  simp [UInt32.toNat_sub]
  have hn := n.toNat_lt
  omega

theorem inc_rank (n : UInt32) (h:n.toNat+1<2^32) : (n+1).toNat=n.toNat+1 := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt h

def bitLengthSpec (w : Nat) : Nat → Prop
  | 0 => w=0
  | n+1 => 2^n≤w ∧ w<2^(n+1)

theorem bit_length_bound_exists (w k : Nat) (h:w<2^k) :
    ∃ n, n≤k ∧ bitLengthSpec w n := by
  induction k with
  | zero =>
    refine ⟨0,by omega,?_⟩
    simp [bitLengthSpec] at *
    omega
  | succ k ih =>
    by_cases hp:w<2^k
    · obtain ⟨n,hn,hs⟩ := ih hp
      exact ⟨n,by omega,hs⟩
    · refine ⟨k+1,by omega,?_⟩
      exact ⟨by omega,h⟩

theorem bit_length_step (w s : Nat) (h:bitLengthSpec w (s+1)) :
    0<w ∧ bitLengthSpec (w/2) s := by
  change 2^s≤w ∧ w<2^(s+1) at h
  constructor
  · have hp := Nat.two_pow_pos s
    omega
  · cases s with
    | zero =>
      simp [bitLengthSpec] at *
      omega
    | succ s =>
      change 2^s≤w/2 ∧ w/2<2^(s+1)
      have hlo : (2:Nat)^(s+1)≤w := h.1
      have hhi : w<(2:Nat)^(s+1+1) := h.2
      rw [show (2:Nat)^(s+1)=2^s*2 by rw [Nat.pow_succ]] at hlo
      rw [show (2:Nat)^(s+1+1)=2^(s+1)*2 by rw [Nat.pow_succ]] at hhi
      omega

theorem lead_loop_exact (s extra : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h:bitLengthSpec w.toNat s) (hn:s≤n.toNat) :
    leadLoop (extra+3*s+3) w n x=some (UInt32.ofNat (n.toNat-s)) := by
  induction s generalizing w n with
  | zero =>
    have hw : w=0 := by
      rw [←UInt64.toNat_inj]
      exact h
    subst w
    simpa [acc32_roundtrip] using lead_stop extra n x
  | succ s ih =>
    obtain ⟨hp,hs⟩ := bit_length_step w.toNat s h
    have hw : w≠0 := by
      intro e
      subst w
      simp at hp
    have hd := dec_rank n (by omega)
    have hf : extra+3*(s+1)+3=(extra+3*s+3)+3 := by omega
    rw [hf,lead_step (extra+3*s+3) w n x hw,
      ih _ _ (by rw [lead_step_rank]; exact hs) (by omega),hd]
    congr 2 <;> omega

theorem leading_exact (x : UInt64) (s extra : Nat)
    (hs:bitLengthSpec x.toNat s) (hb:s≤64) :
    «leading$fuel» (m := Option) (extra+3*s+5) x=some (UInt32.ofNat (64-s)) := by
  rw [show extra+3*s+5=(extra+3*s+3)+2 by omega, lead_entry,
      lead_loop_exact s extra x 64 x hs (by exact hb)]
  try rfl

theorem leading_total (x : UInt64) (fuel : Nat) (hf:197≤fuel) :
    ∃ s, s≤64 ∧ bitLengthSpec x.toNat s ∧
      «leading$fuel» (m := Option) fuel x=some (UInt32.ofNat (64-s)) := by
  obtain ⟨s,hb,hs⟩ := bit_length_bound_exists x.toNat 64 x.toNat_lt
  refine ⟨s,hb,hs,?_⟩
  have he := leading_exact x s (fuel-(3*s+5)) hs hb
  rw [show fuel-(3*s+5)+3*s+5=fuel by omega] at he
  exact he

def trailingSpec (w : Nat) : Nat → Prop
  | 0 => w%2=1
  | s+1 => 0<w ∧ w%2=0 ∧ trailingSpec (w/2) s

theorem trail_spec_positive (w s : Nat) (h:trailingSpec w s) : 0<w := by
  cases s with
  | zero => change w%2=1 at h; omega
  | succ s => exact h.1

theorem trailing_spec_exists (w k : Nat) (hw:0<w) (hk:w<2^k) :
    ∃ s, s<k ∧ trailingSpec w s := by
  induction k generalizing w with
  | zero => simp at hk; omega
  | succ k ih =>
    by_cases hodd:w%2=1
    · exact ⟨0,by omega,hodd⟩
    · have he:w%2=0 := by omega
      have hq:0<w/2 := by omega
      have hb:w/2<2^k := by
        rw [Nat.pow_succ] at hk
        omega
      obtain ⟨s,hs,ht⟩ := ih (w/2) hq hb
      exact ⟨s+1,by omega,hw,he,ht⟩

theorem trailing_factor (w s : Nat) (h:trailingSpec w s) :
    ∃ odd, odd%2=1 ∧ w=2^s*odd := by
  induction s generalizing w with
  | zero => exact ⟨w,h,by simp⟩
  | succ s ih =>
    obtain ⟨hw,he,ht⟩ := h
    obtain ⟨odd,ho,heq⟩ := ih (w/2) ht
    refine ⟨odd,ho,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm,←heq]
    omega

theorem trail_loop_exact (s extra : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h:trailingSpec w.toNat s) (hn:n.toNat+s<2^32) :
    trailLoop (extra+3*s+3) w n x=some (UInt32.ofNat (n.toNat+s)) := by
  induction s generalizing w n with
  | zero =>
    have hb : w &&& 1≠0 := by
      intro e
      have he := congrArg UInt64.toNat e
      rw [odd_bit] at he
      change w.toNat%2=0 at he
      change w.toNat%2=1 at h
      omega
    simpa [acc32_roundtrip] using trail_stop extra w n x hb
  | succ s ih =>
    obtain ⟨hp,he,ht⟩ := h
    have hb : w &&& 1=0 := by
      rw [←UInt64.toNat_inj,odd_bit]
      exact he
    have hi := inc_rank n (by omega)
    rw [show extra+3*(s+1)+3=(extra+3*s+3)+3 by omega,
      trail_step (extra+3*s+3) w n x hb,
      ih _ _ (by rw [lead_step_rank]; exact ht) (by omega),hi]
    congr 2 <;> omega

theorem trailing_nonzero_exact (x : UInt64) (s extra : Nat)
    (hs:trailingSpec x.toNat s) (hb:s<64) :
    «trailing$fuel» (m := Option) (extra+3*s+7) x=some (UInt32.ofNat s) := by
  have hpos:=trail_spec_positive _ _ hs
  have hx:x≠0 := by
    intro e
    subst x
    simp at hpos
  have hz : (0:UInt32).toNat=0 := by decide
  rw [show extra+3*s+7=(extra+3*s+3)+4 by omega,trail_entry _ x hx,
    trail_loop_exact s extra x 0 x hs (by rw [hz]; omega),hz,Nat.zero_add]

theorem trailing_total (x : UInt64) (fuel : Nat) (hf:196≤fuel) :
    if x=0 then «trailing$fuel» (m := Option) fuel x=some 64
    else ∃ s, s<64 ∧ trailingSpec x.toNat s ∧
      «trailing$fuel» (m := Option) fuel x=some (UInt32.ofNat s) := by
  split
  · rename_i hx
    subst x
    simpa [show fuel-3+3=fuel by omega] using trail_zero (fuel-3)
  · rename_i hx
    have hpos:0<x.toNat := by
      by_cases h : x.toNat=0
      · exfalso
        apply hx
        rw [←UInt64.toNat_inj]
        exact h
      · omega
    obtain ⟨s,hb,hs⟩ := trailing_spec_exists x.toNat 64 hpos x.toNat_lt
    refine ⟨s,hb,hs,?_⟩
    have he := trailing_nonzero_exact x s (fuel-(3*s+7)) hs hb
    rw [show fuel-(3*s+7)+3*s+7=fuel by omega] at he
    exact he

-- Actual emitted fueled controls.
example : «leading$fuel» (m := Option) 197 0 = some 64 := by decide
example : «trailing$fuel» (m := Option) 196 0 = some 64 := by decide
example : «leading$fuel» (m := Option) 197 1 = some 63 := by decide
example : «trailing$fuel» (m := Option) 196 1 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2 = some 62 := by decide
example : «trailing$fuel» (m := Option) 196 2 = some 1 := by decide
example : «leading$fuel» (m := Option) 197 3 = some 62 := by decide
example : «trailing$fuel» (m := Option) 196 3 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4 = some 61 := by decide
example : «trailing$fuel» (m := Option) 196 4 = some 2 := by decide
example : «leading$fuel» (m := Option) 197 5 = some 61 := by decide
example : «trailing$fuel» (m := Option) 196 5 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6 = some 61 := by decide
example : «trailing$fuel» (m := Option) 196 6 = some 1 := by decide
example : «leading$fuel» (m := Option) 197 7 = some 61 := by decide
example : «trailing$fuel» (m := Option) 196 7 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 18446744073709551615 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 18446744073709551615 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 18446744073709551614 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 18446744073709551614 = some 1 := by decide
example : «leading$fuel» (m := Option) 197 18446744073709551613 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 18446744073709551613 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 12297829382473034410 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 12297829382473034410 = some 1 := by decide
example : «leading$fuel» (m := Option) 197 6148914691236517205 = some 1 := by decide
example : «trailing$fuel» (m := Option) 196 6148914691236517205 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 12 = some 60 := by decide
example : «trailing$fuel» (m := Option) 196 12 = some 2 := by decide
example : «leading$fuel» (m := Option) 197 8 = some 60 := by decide
example : «trailing$fuel» (m := Option) 196 8 = some 3 := by decide
example : «leading$fuel» (m := Option) 197 9 = some 60 := by decide
example : «trailing$fuel» (m := Option) 196 9 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 24 = some 59 := by decide
example : «trailing$fuel» (m := Option) 196 24 = some 3 := by decide
example : «leading$fuel» (m := Option) 197 16 = some 59 := by decide
example : «trailing$fuel» (m := Option) 196 16 = some 4 := by decide
example : «leading$fuel» (m := Option) 197 15 = some 60 := by decide
example : «trailing$fuel» (m := Option) 196 15 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 17 = some 59 := by decide
example : «trailing$fuel» (m := Option) 196 17 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 48 = some 58 := by decide
example : «trailing$fuel» (m := Option) 196 48 = some 4 := by decide
example : «leading$fuel» (m := Option) 197 32 = some 58 := by decide
example : «trailing$fuel» (m := Option) 196 32 = some 5 := by decide
example : «leading$fuel» (m := Option) 197 31 = some 59 := by decide
example : «trailing$fuel» (m := Option) 196 31 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 33 = some 58 := by decide
example : «trailing$fuel» (m := Option) 196 33 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 96 = some 57 := by decide
example : «trailing$fuel» (m := Option) 196 96 = some 5 := by decide
example : «leading$fuel» (m := Option) 197 64 = some 57 := by decide
example : «trailing$fuel» (m := Option) 196 64 = some 6 := by decide
example : «leading$fuel» (m := Option) 197 63 = some 58 := by decide
example : «trailing$fuel» (m := Option) 196 63 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 65 = some 57 := by decide
example : «trailing$fuel» (m := Option) 196 65 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 192 = some 56 := by decide
example : «trailing$fuel» (m := Option) 196 192 = some 6 := by decide
example : «leading$fuel» (m := Option) 197 128 = some 56 := by decide
example : «trailing$fuel» (m := Option) 196 128 = some 7 := by decide
example : «leading$fuel» (m := Option) 197 127 = some 57 := by decide
example : «trailing$fuel» (m := Option) 196 127 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 129 = some 56 := by decide
example : «trailing$fuel» (m := Option) 196 129 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 384 = some 55 := by decide
example : «trailing$fuel» (m := Option) 196 384 = some 7 := by decide
example : «leading$fuel» (m := Option) 197 256 = some 55 := by decide
example : «trailing$fuel» (m := Option) 196 256 = some 8 := by decide
example : «leading$fuel» (m := Option) 197 255 = some 56 := by decide
example : «trailing$fuel» (m := Option) 196 255 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 257 = some 55 := by decide
example : «trailing$fuel» (m := Option) 196 257 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 768 = some 54 := by decide
example : «trailing$fuel» (m := Option) 196 768 = some 8 := by decide
example : «leading$fuel» (m := Option) 197 512 = some 54 := by decide
example : «trailing$fuel» (m := Option) 196 512 = some 9 := by decide
example : «leading$fuel» (m := Option) 197 511 = some 55 := by decide
example : «trailing$fuel» (m := Option) 196 511 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 513 = some 54 := by decide
example : «trailing$fuel» (m := Option) 196 513 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1536 = some 53 := by decide
example : «trailing$fuel» (m := Option) 196 1536 = some 9 := by decide
example : «leading$fuel» (m := Option) 197 1024 = some 53 := by decide
example : «trailing$fuel» (m := Option) 196 1024 = some 10 := by decide
example : «leading$fuel» (m := Option) 197 1023 = some 54 := by decide
example : «trailing$fuel» (m := Option) 196 1023 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1025 = some 53 := by decide
example : «trailing$fuel» (m := Option) 196 1025 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 3072 = some 52 := by decide
example : «trailing$fuel» (m := Option) 196 3072 = some 10 := by decide
example : «leading$fuel» (m := Option) 197 2048 = some 52 := by decide
example : «trailing$fuel» (m := Option) 196 2048 = some 11 := by decide
example : «leading$fuel» (m := Option) 197 2047 = some 53 := by decide
example : «trailing$fuel» (m := Option) 196 2047 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2049 = some 52 := by decide
example : «trailing$fuel» (m := Option) 196 2049 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6144 = some 51 := by decide
example : «trailing$fuel» (m := Option) 196 6144 = some 11 := by decide
example : «leading$fuel» (m := Option) 197 4096 = some 51 := by decide
example : «trailing$fuel» (m := Option) 196 4096 = some 12 := by decide
example : «leading$fuel» (m := Option) 197 4095 = some 52 := by decide
example : «trailing$fuel» (m := Option) 196 4095 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4097 = some 51 := by decide
example : «trailing$fuel» (m := Option) 196 4097 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 12288 = some 50 := by decide
example : «trailing$fuel» (m := Option) 196 12288 = some 12 := by decide
example : «leading$fuel» (m := Option) 197 8192 = some 50 := by decide
example : «trailing$fuel» (m := Option) 196 8192 = some 13 := by decide
example : «leading$fuel» (m := Option) 197 8191 = some 51 := by decide
example : «trailing$fuel» (m := Option) 196 8191 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 8193 = some 50 := by decide
example : «trailing$fuel» (m := Option) 196 8193 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 24576 = some 49 := by decide
example : «trailing$fuel» (m := Option) 196 24576 = some 13 := by decide
example : «leading$fuel» (m := Option) 197 16384 = some 49 := by decide
example : «trailing$fuel» (m := Option) 196 16384 = some 14 := by decide
example : «leading$fuel» (m := Option) 197 16383 = some 50 := by decide
example : «trailing$fuel» (m := Option) 196 16383 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 16385 = some 49 := by decide
example : «trailing$fuel» (m := Option) 196 16385 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 49152 = some 48 := by decide
example : «trailing$fuel» (m := Option) 196 49152 = some 14 := by decide
example : «leading$fuel» (m := Option) 197 32768 = some 48 := by decide
example : «trailing$fuel» (m := Option) 196 32768 = some 15 := by decide
example : «leading$fuel» (m := Option) 197 32767 = some 49 := by decide
example : «trailing$fuel» (m := Option) 196 32767 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 32769 = some 48 := by decide
example : «trailing$fuel» (m := Option) 196 32769 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 98304 = some 47 := by decide
example : «trailing$fuel» (m := Option) 196 98304 = some 15 := by decide
example : «leading$fuel» (m := Option) 197 65536 = some 47 := by decide
example : «trailing$fuel» (m := Option) 196 65536 = some 16 := by decide
example : «leading$fuel» (m := Option) 197 65535 = some 48 := by decide
example : «trailing$fuel» (m := Option) 196 65535 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 65537 = some 47 := by decide
example : «trailing$fuel» (m := Option) 196 65537 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 196608 = some 46 := by decide
example : «trailing$fuel» (m := Option) 196 196608 = some 16 := by decide
example : «leading$fuel» (m := Option) 197 131072 = some 46 := by decide
example : «trailing$fuel» (m := Option) 196 131072 = some 17 := by decide
example : «leading$fuel» (m := Option) 197 131071 = some 47 := by decide
example : «trailing$fuel» (m := Option) 196 131071 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 131073 = some 46 := by decide
example : «trailing$fuel» (m := Option) 196 131073 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 393216 = some 45 := by decide
example : «trailing$fuel» (m := Option) 196 393216 = some 17 := by decide
example : «leading$fuel» (m := Option) 197 262144 = some 45 := by decide
example : «trailing$fuel» (m := Option) 196 262144 = some 18 := by decide
example : «leading$fuel» (m := Option) 197 262143 = some 46 := by decide
example : «trailing$fuel» (m := Option) 196 262143 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 262145 = some 45 := by decide
example : «trailing$fuel» (m := Option) 196 262145 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 786432 = some 44 := by decide
example : «trailing$fuel» (m := Option) 196 786432 = some 18 := by decide
example : «leading$fuel» (m := Option) 197 524288 = some 44 := by decide
example : «trailing$fuel» (m := Option) 196 524288 = some 19 := by decide
example : «leading$fuel» (m := Option) 197 524287 = some 45 := by decide
example : «trailing$fuel» (m := Option) 196 524287 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 524289 = some 44 := by decide
example : «trailing$fuel» (m := Option) 196 524289 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1572864 = some 43 := by decide
example : «trailing$fuel» (m := Option) 196 1572864 = some 19 := by decide
example : «leading$fuel» (m := Option) 197 1048576 = some 43 := by decide
example : «trailing$fuel» (m := Option) 196 1048576 = some 20 := by decide
example : «leading$fuel» (m := Option) 197 1048575 = some 44 := by decide
example : «trailing$fuel» (m := Option) 196 1048575 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1048577 = some 43 := by decide
example : «trailing$fuel» (m := Option) 196 1048577 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 3145728 = some 42 := by decide
example : «trailing$fuel» (m := Option) 196 3145728 = some 20 := by decide
example : «leading$fuel» (m := Option) 197 2097152 = some 42 := by decide
example : «trailing$fuel» (m := Option) 196 2097152 = some 21 := by decide
example : «leading$fuel» (m := Option) 197 2097151 = some 43 := by decide
example : «trailing$fuel» (m := Option) 196 2097151 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2097153 = some 42 := by decide
example : «trailing$fuel» (m := Option) 196 2097153 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6291456 = some 41 := by decide
example : «trailing$fuel» (m := Option) 196 6291456 = some 21 := by decide
example : «leading$fuel» (m := Option) 197 4194304 = some 41 := by decide
example : «trailing$fuel» (m := Option) 196 4194304 = some 22 := by decide
example : «leading$fuel» (m := Option) 197 4194303 = some 42 := by decide
example : «trailing$fuel» (m := Option) 196 4194303 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4194305 = some 41 := by decide
example : «trailing$fuel» (m := Option) 196 4194305 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 12582912 = some 40 := by decide
example : «trailing$fuel» (m := Option) 196 12582912 = some 22 := by decide
example : «leading$fuel» (m := Option) 197 8388608 = some 40 := by decide
example : «trailing$fuel» (m := Option) 196 8388608 = some 23 := by decide
example : «leading$fuel» (m := Option) 197 8388607 = some 41 := by decide
example : «trailing$fuel» (m := Option) 196 8388607 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 8388609 = some 40 := by decide
example : «trailing$fuel» (m := Option) 196 8388609 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 25165824 = some 39 := by decide
example : «trailing$fuel» (m := Option) 196 25165824 = some 23 := by decide
example : «leading$fuel» (m := Option) 197 16777216 = some 39 := by decide
example : «trailing$fuel» (m := Option) 196 16777216 = some 24 := by decide
example : «leading$fuel» (m := Option) 197 16777215 = some 40 := by decide
example : «trailing$fuel» (m := Option) 196 16777215 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 16777217 = some 39 := by decide
example : «trailing$fuel» (m := Option) 196 16777217 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 50331648 = some 38 := by decide
example : «trailing$fuel» (m := Option) 196 50331648 = some 24 := by decide
example : «leading$fuel» (m := Option) 197 33554432 = some 38 := by decide
example : «trailing$fuel» (m := Option) 196 33554432 = some 25 := by decide
example : «leading$fuel» (m := Option) 197 33554431 = some 39 := by decide
example : «trailing$fuel» (m := Option) 196 33554431 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 33554433 = some 38 := by decide
example : «trailing$fuel» (m := Option) 196 33554433 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 100663296 = some 37 := by decide
example : «trailing$fuel» (m := Option) 196 100663296 = some 25 := by decide
example : «leading$fuel» (m := Option) 197 67108864 = some 37 := by decide
example : «trailing$fuel» (m := Option) 196 67108864 = some 26 := by decide
example : «leading$fuel» (m := Option) 197 67108863 = some 38 := by decide
example : «trailing$fuel» (m := Option) 196 67108863 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 67108865 = some 37 := by decide
example : «trailing$fuel» (m := Option) 196 67108865 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 201326592 = some 36 := by decide
example : «trailing$fuel» (m := Option) 196 201326592 = some 26 := by decide
example : «leading$fuel» (m := Option) 197 134217728 = some 36 := by decide
example : «trailing$fuel» (m := Option) 196 134217728 = some 27 := by decide
example : «leading$fuel» (m := Option) 197 134217727 = some 37 := by decide
example : «trailing$fuel» (m := Option) 196 134217727 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 134217729 = some 36 := by decide
example : «trailing$fuel» (m := Option) 196 134217729 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 402653184 = some 35 := by decide
example : «trailing$fuel» (m := Option) 196 402653184 = some 27 := by decide
example : «leading$fuel» (m := Option) 197 268435456 = some 35 := by decide
example : «trailing$fuel» (m := Option) 196 268435456 = some 28 := by decide
example : «leading$fuel» (m := Option) 197 268435455 = some 36 := by decide
example : «trailing$fuel» (m := Option) 196 268435455 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 268435457 = some 35 := by decide
example : «trailing$fuel» (m := Option) 196 268435457 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 805306368 = some 34 := by decide
example : «trailing$fuel» (m := Option) 196 805306368 = some 28 := by decide
example : «leading$fuel» (m := Option) 197 536870912 = some 34 := by decide
example : «trailing$fuel» (m := Option) 196 536870912 = some 29 := by decide
example : «leading$fuel» (m := Option) 197 536870911 = some 35 := by decide
example : «trailing$fuel» (m := Option) 196 536870911 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 536870913 = some 34 := by decide
example : «trailing$fuel» (m := Option) 196 536870913 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1610612736 = some 33 := by decide
example : «trailing$fuel» (m := Option) 196 1610612736 = some 29 := by decide
example : «leading$fuel» (m := Option) 197 1073741824 = some 33 := by decide
example : «trailing$fuel» (m := Option) 196 1073741824 = some 30 := by decide
example : «leading$fuel» (m := Option) 197 1073741823 = some 34 := by decide
example : «trailing$fuel» (m := Option) 196 1073741823 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1073741825 = some 33 := by decide
example : «trailing$fuel» (m := Option) 196 1073741825 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 3221225472 = some 32 := by decide
example : «trailing$fuel» (m := Option) 196 3221225472 = some 30 := by decide
example : «leading$fuel» (m := Option) 197 2147483648 = some 32 := by decide
example : «trailing$fuel» (m := Option) 196 2147483648 = some 31 := by decide
example : «leading$fuel» (m := Option) 197 2147483647 = some 33 := by decide
example : «trailing$fuel» (m := Option) 196 2147483647 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2147483649 = some 32 := by decide
example : «trailing$fuel» (m := Option) 196 2147483649 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6442450944 = some 31 := by decide
example : «trailing$fuel» (m := Option) 196 6442450944 = some 31 := by decide
example : «leading$fuel» (m := Option) 197 4294967296 = some 31 := by decide
example : «trailing$fuel» (m := Option) 196 4294967296 = some 32 := by decide
example : «leading$fuel» (m := Option) 197 4294967295 = some 32 := by decide
example : «trailing$fuel» (m := Option) 196 4294967295 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4294967297 = some 31 := by decide
example : «trailing$fuel» (m := Option) 196 4294967297 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 12884901888 = some 30 := by decide
example : «trailing$fuel» (m := Option) 196 12884901888 = some 32 := by decide
example : «leading$fuel» (m := Option) 197 8589934592 = some 30 := by decide
example : «trailing$fuel» (m := Option) 196 8589934592 = some 33 := by decide
example : «leading$fuel» (m := Option) 197 8589934591 = some 31 := by decide
example : «trailing$fuel» (m := Option) 196 8589934591 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 8589934593 = some 30 := by decide
example : «trailing$fuel» (m := Option) 196 8589934593 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 25769803776 = some 29 := by decide
example : «trailing$fuel» (m := Option) 196 25769803776 = some 33 := by decide
example : «leading$fuel» (m := Option) 197 17179869184 = some 29 := by decide
example : «trailing$fuel» (m := Option) 196 17179869184 = some 34 := by decide
example : «leading$fuel» (m := Option) 197 17179869183 = some 30 := by decide
example : «trailing$fuel» (m := Option) 196 17179869183 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 17179869185 = some 29 := by decide
example : «trailing$fuel» (m := Option) 196 17179869185 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 51539607552 = some 28 := by decide
example : «trailing$fuel» (m := Option) 196 51539607552 = some 34 := by decide
example : «leading$fuel» (m := Option) 197 34359738368 = some 28 := by decide
example : «trailing$fuel» (m := Option) 196 34359738368 = some 35 := by decide
example : «leading$fuel» (m := Option) 197 34359738367 = some 29 := by decide
example : «trailing$fuel» (m := Option) 196 34359738367 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 34359738369 = some 28 := by decide
example : «trailing$fuel» (m := Option) 196 34359738369 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 103079215104 = some 27 := by decide
example : «trailing$fuel» (m := Option) 196 103079215104 = some 35 := by decide
example : «leading$fuel» (m := Option) 197 68719476736 = some 27 := by decide
example : «trailing$fuel» (m := Option) 196 68719476736 = some 36 := by decide
example : «leading$fuel» (m := Option) 197 68719476735 = some 28 := by decide
example : «trailing$fuel» (m := Option) 196 68719476735 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 68719476737 = some 27 := by decide
example : «trailing$fuel» (m := Option) 196 68719476737 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 206158430208 = some 26 := by decide
example : «trailing$fuel» (m := Option) 196 206158430208 = some 36 := by decide
example : «leading$fuel» (m := Option) 197 137438953472 = some 26 := by decide
example : «trailing$fuel» (m := Option) 196 137438953472 = some 37 := by decide
example : «leading$fuel» (m := Option) 197 137438953471 = some 27 := by decide
example : «trailing$fuel» (m := Option) 196 137438953471 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 137438953473 = some 26 := by decide
example : «trailing$fuel» (m := Option) 196 137438953473 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 412316860416 = some 25 := by decide
example : «trailing$fuel» (m := Option) 196 412316860416 = some 37 := by decide
example : «leading$fuel» (m := Option) 197 274877906944 = some 25 := by decide
example : «trailing$fuel» (m := Option) 196 274877906944 = some 38 := by decide
example : «leading$fuel» (m := Option) 197 274877906943 = some 26 := by decide
example : «trailing$fuel» (m := Option) 196 274877906943 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 274877906945 = some 25 := by decide
example : «trailing$fuel» (m := Option) 196 274877906945 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 824633720832 = some 24 := by decide
example : «trailing$fuel» (m := Option) 196 824633720832 = some 38 := by decide
example : «leading$fuel» (m := Option) 197 549755813888 = some 24 := by decide
example : «trailing$fuel» (m := Option) 196 549755813888 = some 39 := by decide
example : «leading$fuel» (m := Option) 197 549755813887 = some 25 := by decide
example : «trailing$fuel» (m := Option) 196 549755813887 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 549755813889 = some 24 := by decide
example : «trailing$fuel» (m := Option) 196 549755813889 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1649267441664 = some 23 := by decide
example : «trailing$fuel» (m := Option) 196 1649267441664 = some 39 := by decide
example : «leading$fuel» (m := Option) 197 1099511627776 = some 23 := by decide
example : «trailing$fuel» (m := Option) 196 1099511627776 = some 40 := by decide
example : «leading$fuel» (m := Option) 197 1099511627775 = some 24 := by decide
example : «trailing$fuel» (m := Option) 196 1099511627775 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1099511627777 = some 23 := by decide
example : «trailing$fuel» (m := Option) 196 1099511627777 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 3298534883328 = some 22 := by decide
example : «trailing$fuel» (m := Option) 196 3298534883328 = some 40 := by decide
example : «leading$fuel» (m := Option) 197 2199023255552 = some 22 := by decide
example : «trailing$fuel» (m := Option) 196 2199023255552 = some 41 := by decide
example : «leading$fuel» (m := Option) 197 2199023255551 = some 23 := by decide
example : «trailing$fuel» (m := Option) 196 2199023255551 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2199023255553 = some 22 := by decide
example : «trailing$fuel» (m := Option) 196 2199023255553 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6597069766656 = some 21 := by decide
example : «trailing$fuel» (m := Option) 196 6597069766656 = some 41 := by decide
example : «leading$fuel» (m := Option) 197 4398046511104 = some 21 := by decide
example : «trailing$fuel» (m := Option) 196 4398046511104 = some 42 := by decide
example : «leading$fuel» (m := Option) 197 4398046511103 = some 22 := by decide
example : «trailing$fuel» (m := Option) 196 4398046511103 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4398046511105 = some 21 := by decide
example : «trailing$fuel» (m := Option) 196 4398046511105 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 13194139533312 = some 20 := by decide
example : «trailing$fuel» (m := Option) 196 13194139533312 = some 42 := by decide
example : «leading$fuel» (m := Option) 197 8796093022208 = some 20 := by decide
example : «trailing$fuel» (m := Option) 196 8796093022208 = some 43 := by decide
example : «leading$fuel» (m := Option) 197 8796093022207 = some 21 := by decide
example : «trailing$fuel» (m := Option) 196 8796093022207 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 8796093022209 = some 20 := by decide
example : «trailing$fuel» (m := Option) 196 8796093022209 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 26388279066624 = some 19 := by decide
example : «trailing$fuel» (m := Option) 196 26388279066624 = some 43 := by decide
example : «leading$fuel» (m := Option) 197 17592186044416 = some 19 := by decide
example : «trailing$fuel» (m := Option) 196 17592186044416 = some 44 := by decide
example : «leading$fuel» (m := Option) 197 17592186044415 = some 20 := by decide
example : «trailing$fuel» (m := Option) 196 17592186044415 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 17592186044417 = some 19 := by decide
example : «trailing$fuel» (m := Option) 196 17592186044417 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 52776558133248 = some 18 := by decide
example : «trailing$fuel» (m := Option) 196 52776558133248 = some 44 := by decide
example : «leading$fuel» (m := Option) 197 35184372088832 = some 18 := by decide
example : «trailing$fuel» (m := Option) 196 35184372088832 = some 45 := by decide
example : «leading$fuel» (m := Option) 197 35184372088831 = some 19 := by decide
example : «trailing$fuel» (m := Option) 196 35184372088831 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 35184372088833 = some 18 := by decide
example : «trailing$fuel» (m := Option) 196 35184372088833 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 105553116266496 = some 17 := by decide
example : «trailing$fuel» (m := Option) 196 105553116266496 = some 45 := by decide
example : «leading$fuel» (m := Option) 197 70368744177664 = some 17 := by decide
example : «trailing$fuel» (m := Option) 196 70368744177664 = some 46 := by decide
example : «leading$fuel» (m := Option) 197 70368744177663 = some 18 := by decide
example : «trailing$fuel» (m := Option) 196 70368744177663 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 70368744177665 = some 17 := by decide
example : «trailing$fuel» (m := Option) 196 70368744177665 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 211106232532992 = some 16 := by decide
example : «trailing$fuel» (m := Option) 196 211106232532992 = some 46 := by decide
example : «leading$fuel» (m := Option) 197 140737488355328 = some 16 := by decide
example : «trailing$fuel» (m := Option) 196 140737488355328 = some 47 := by decide
example : «leading$fuel» (m := Option) 197 140737488355327 = some 17 := by decide
example : «trailing$fuel» (m := Option) 196 140737488355327 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 140737488355329 = some 16 := by decide
example : «trailing$fuel» (m := Option) 196 140737488355329 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 422212465065984 = some 15 := by decide
example : «trailing$fuel» (m := Option) 196 422212465065984 = some 47 := by decide
example : «leading$fuel» (m := Option) 197 281474976710656 = some 15 := by decide
example : «trailing$fuel» (m := Option) 196 281474976710656 = some 48 := by decide
example : «leading$fuel» (m := Option) 197 281474976710655 = some 16 := by decide
example : «trailing$fuel» (m := Option) 196 281474976710655 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 281474976710657 = some 15 := by decide
example : «trailing$fuel» (m := Option) 196 281474976710657 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 844424930131968 = some 14 := by decide
example : «trailing$fuel» (m := Option) 196 844424930131968 = some 48 := by decide
example : «leading$fuel» (m := Option) 197 562949953421312 = some 14 := by decide
example : «trailing$fuel» (m := Option) 196 562949953421312 = some 49 := by decide
example : «leading$fuel» (m := Option) 197 562949953421311 = some 15 := by decide
example : «trailing$fuel» (m := Option) 196 562949953421311 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 562949953421313 = some 14 := by decide
example : «trailing$fuel» (m := Option) 196 562949953421313 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1688849860263936 = some 13 := by decide
example : «trailing$fuel» (m := Option) 196 1688849860263936 = some 49 := by decide
example : «leading$fuel» (m := Option) 197 1125899906842624 = some 13 := by decide
example : «trailing$fuel» (m := Option) 196 1125899906842624 = some 50 := by decide
example : «leading$fuel» (m := Option) 197 1125899906842623 = some 14 := by decide
example : «trailing$fuel» (m := Option) 196 1125899906842623 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1125899906842625 = some 13 := by decide
example : «trailing$fuel» (m := Option) 196 1125899906842625 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 3377699720527872 = some 12 := by decide
example : «trailing$fuel» (m := Option) 196 3377699720527872 = some 50 := by decide
example : «leading$fuel» (m := Option) 197 2251799813685248 = some 12 := by decide
example : «trailing$fuel» (m := Option) 196 2251799813685248 = some 51 := by decide
example : «leading$fuel» (m := Option) 197 2251799813685247 = some 13 := by decide
example : «trailing$fuel» (m := Option) 196 2251799813685247 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2251799813685249 = some 12 := by decide
example : «trailing$fuel» (m := Option) 196 2251799813685249 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6755399441055744 = some 11 := by decide
example : «trailing$fuel» (m := Option) 196 6755399441055744 = some 51 := by decide
example : «leading$fuel» (m := Option) 197 4503599627370496 = some 11 := by decide
example : «trailing$fuel» (m := Option) 196 4503599627370496 = some 52 := by decide
example : «leading$fuel» (m := Option) 197 4503599627370495 = some 12 := by decide
example : «trailing$fuel» (m := Option) 196 4503599627370495 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4503599627370497 = some 11 := by decide
example : «trailing$fuel» (m := Option) 196 4503599627370497 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 13510798882111488 = some 10 := by decide
example : «trailing$fuel» (m := Option) 196 13510798882111488 = some 52 := by decide
example : «leading$fuel» (m := Option) 197 9007199254740992 = some 10 := by decide
example : «trailing$fuel» (m := Option) 196 9007199254740992 = some 53 := by decide
example : «leading$fuel» (m := Option) 197 9007199254740991 = some 11 := by decide
example : «trailing$fuel» (m := Option) 196 9007199254740991 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 9007199254740993 = some 10 := by decide
example : «trailing$fuel» (m := Option) 196 9007199254740993 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 27021597764222976 = some 9 := by decide
example : «trailing$fuel» (m := Option) 196 27021597764222976 = some 53 := by decide
example : «leading$fuel» (m := Option) 197 18014398509481984 = some 9 := by decide
example : «trailing$fuel» (m := Option) 196 18014398509481984 = some 54 := by decide
example : «leading$fuel» (m := Option) 197 18014398509481983 = some 10 := by decide
example : «trailing$fuel» (m := Option) 196 18014398509481983 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 18014398509481985 = some 9 := by decide
example : «trailing$fuel» (m := Option) 196 18014398509481985 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 54043195528445952 = some 8 := by decide
example : «trailing$fuel» (m := Option) 196 54043195528445952 = some 54 := by decide
example : «leading$fuel» (m := Option) 197 36028797018963968 = some 8 := by decide
example : «trailing$fuel» (m := Option) 196 36028797018963968 = some 55 := by decide
example : «leading$fuel» (m := Option) 197 36028797018963967 = some 9 := by decide
example : «trailing$fuel» (m := Option) 196 36028797018963967 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 36028797018963969 = some 8 := by decide
example : «trailing$fuel» (m := Option) 196 36028797018963969 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 108086391056891904 = some 7 := by decide
example : «trailing$fuel» (m := Option) 196 108086391056891904 = some 55 := by decide
example : «leading$fuel» (m := Option) 197 72057594037927936 = some 7 := by decide
example : «trailing$fuel» (m := Option) 196 72057594037927936 = some 56 := by decide
example : «leading$fuel» (m := Option) 197 72057594037927935 = some 8 := by decide
example : «trailing$fuel» (m := Option) 196 72057594037927935 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 72057594037927937 = some 7 := by decide
example : «trailing$fuel» (m := Option) 196 72057594037927937 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 216172782113783808 = some 6 := by decide
example : «trailing$fuel» (m := Option) 196 216172782113783808 = some 56 := by decide
example : «leading$fuel» (m := Option) 197 144115188075855872 = some 6 := by decide
example : «trailing$fuel» (m := Option) 196 144115188075855872 = some 57 := by decide
example : «leading$fuel» (m := Option) 197 144115188075855871 = some 7 := by decide
example : «trailing$fuel» (m := Option) 196 144115188075855871 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 144115188075855873 = some 6 := by decide
example : «trailing$fuel» (m := Option) 196 144115188075855873 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 432345564227567616 = some 5 := by decide
example : «trailing$fuel» (m := Option) 196 432345564227567616 = some 57 := by decide
example : «leading$fuel» (m := Option) 197 288230376151711744 = some 5 := by decide
example : «trailing$fuel» (m := Option) 196 288230376151711744 = some 58 := by decide
example : «leading$fuel» (m := Option) 197 288230376151711743 = some 6 := by decide
example : «trailing$fuel» (m := Option) 196 288230376151711743 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 288230376151711745 = some 5 := by decide
example : «trailing$fuel» (m := Option) 196 288230376151711745 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 864691128455135232 = some 4 := by decide
example : «trailing$fuel» (m := Option) 196 864691128455135232 = some 58 := by decide
example : «leading$fuel» (m := Option) 197 576460752303423488 = some 4 := by decide
example : «trailing$fuel» (m := Option) 196 576460752303423488 = some 59 := by decide
example : «leading$fuel» (m := Option) 197 576460752303423487 = some 5 := by decide
example : «trailing$fuel» (m := Option) 196 576460752303423487 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 576460752303423489 = some 4 := by decide
example : «trailing$fuel» (m := Option) 196 576460752303423489 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1729382256910270464 = some 3 := by decide
example : «trailing$fuel» (m := Option) 196 1729382256910270464 = some 59 := by decide
example : «leading$fuel» (m := Option) 197 1152921504606846976 = some 3 := by decide
example : «trailing$fuel» (m := Option) 196 1152921504606846976 = some 60 := by decide
example : «leading$fuel» (m := Option) 197 1152921504606846975 = some 4 := by decide
example : «trailing$fuel» (m := Option) 196 1152921504606846975 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 1152921504606846977 = some 3 := by decide
example : «trailing$fuel» (m := Option) 196 1152921504606846977 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 3458764513820540928 = some 2 := by decide
example : «trailing$fuel» (m := Option) 196 3458764513820540928 = some 60 := by decide
example : «leading$fuel» (m := Option) 197 2305843009213693952 = some 2 := by decide
example : «trailing$fuel» (m := Option) 196 2305843009213693952 = some 61 := by decide
example : «leading$fuel» (m := Option) 197 2305843009213693951 = some 3 := by decide
example : «trailing$fuel» (m := Option) 196 2305843009213693951 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 2305843009213693953 = some 2 := by decide
example : «trailing$fuel» (m := Option) 196 2305843009213693953 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 6917529027641081856 = some 1 := by decide
example : «trailing$fuel» (m := Option) 196 6917529027641081856 = some 61 := by decide
example : «leading$fuel» (m := Option) 197 4611686018427387904 = some 1 := by decide
example : «trailing$fuel» (m := Option) 196 4611686018427387904 = some 62 := by decide
example : «leading$fuel» (m := Option) 197 4611686018427387903 = some 2 := by decide
example : «trailing$fuel» (m := Option) 196 4611686018427387903 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 4611686018427387905 = some 1 := by decide
example : «trailing$fuel» (m := Option) 196 4611686018427387905 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 13835058055282163712 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 13835058055282163712 = some 62 := by decide
example : «leading$fuel» (m := Option) 197 9223372036854775808 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 9223372036854775808 = some 63 := by decide
example : «leading$fuel» (m := Option) 197 9223372036854775807 = some 1 := by decide
example : «trailing$fuel» (m := Option) 196 9223372036854775807 = some 0 := by decide
example : «leading$fuel» (m := Option) 197 9223372036854775809 = some 0 := by decide
example : «trailing$fuel» (m := Option) 196 9223372036854775809 = some 0 := by decide
example : «leading$fuel» (m := Option) 5 0 = some 64 := by decide
example : «leading$fuel» (m := Option) 4 0 = none := by decide
example : «trailing$fuel» (m := Option) 3 0 = some 64 := by decide
example : «trailing$fuel» (m := Option) 2 0 = none := by decide
example : «leading$fuel» (m := Option) 8 1 = some 63 := by decide
example : «leading$fuel» (m := Option) 7 1 = none := by decide
example : «trailing$fuel» (m := Option) 7 1 = some 0 := by decide
example : «trailing$fuel» (m := Option) 6 1 = none := by decide
example : «leading$fuel» (m := Option) 11 2 = some 62 := by decide
example : «leading$fuel» (m := Option) 10 2 = none := by decide
example : «trailing$fuel» (m := Option) 10 2 = some 1 := by decide
example : «trailing$fuel» (m := Option) 9 2 = none := by decide
example : «leading$fuel» (m := Option) 196 9223372036854775808 = none := by decide
example : «trailing$fuel» (m := Option) 195 9223372036854775808 = none := by decide
example : «leading$fuel» (m := Option) 196 18446744073709551615 = none := by decide
example : «trailing$fuel» (m := Option) 7 18446744073709551615 = some 0 := by decide
example : «trailing$fuel» (m := Option) 6 18446744073709551615 = none := by decide
#print axioms shift_nat
#print axioms lead_entry
#print axioms lead_stop
#print axioms lead_step
#print axioms trail_zero
#print axioms trail_entry
#print axioms trail_stop
#print axioms trail_step
#print axioms odd_bit
#print axioms lead_step_rank
#print axioms acc32_roundtrip
#print axioms dec_rank
#print axioms inc_rank
#print axioms bit_length_bound_exists
#print axioms bit_length_step
#print axioms lead_loop_exact
#print axioms leading_exact
#print axioms leading_total
#print axioms trail_spec_positive
#print axioms trailing_spec_exists
#print axioms trailing_factor
#print axioms trail_loop_exact
#print axioms trailing_nonzero_exact
#print axioms trailing_total
end Vesper.DdcScalarWordCountProof
