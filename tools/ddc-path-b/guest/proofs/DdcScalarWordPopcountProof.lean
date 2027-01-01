import ScalarWordPopcountExtract

namespace Vesper.DdcScalarWordPopcountProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def popLoop (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64) : Option UInt32 :=
  «$block_ones_1$fuel» (m := Option) fuel w n x

theorem entry_exact (fuel : Nat) (x : UInt64) :
    «ones$fuel» (m := Option) (fuel+2) x=popLoop fuel x 0 x := by
  rfl

theorem stop_exact (fuel : Nat) (n : UInt32) (x : UInt64) :
    popLoop (fuel+3) 0 n x=some n := by
  rfl

theorem step_exact (fuel : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h : w≠0) :
    popLoop (fuel+3) w n x=popLoop fuel (w &&& (w-1)) (n+1) x := by
  simp [popLoop,«$block_ones_1$fuel»,«$block_ones_4$fuel»,«$block_ones_5$fuel»,h]

theorem acc32_roundtrip (n : UInt32) : UInt32.ofNat n.toNat=n := by
  rw [←UInt32.toNat_inj,UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt n.toNat_lt

theorem inc_rank (n : UInt32) (h:n.toNat+1<2^32) : (n+1).toNat=n.toNat+1 := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt h



def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w => w%2+countBits k (w/2)

theorem count_bound (k w : Nat) : countBits k w≤k := by
  induction k generalizing w with
  | zero => simp [countBits]
  | succ k ih =>
    simp only [countBits]
    have h:=ih (w/2)
    omega

theorem quotient_width (w k : Nat) (h:w<2^(k+1)) : w/2<2^k := by
  rw [Nat.pow_succ] at h
  omega

theorem count_zero (k : Nat) : countBits k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [countBits,ih]

theorem count_zero_iff (k w : Nat) (h:w<2^k) :
    countBits k w=0 ↔ w=0 := by
  induction k generalizing w with
  | zero =>
    simp [countBits] at *
    omega
  | succ k ih =>
    have hq:=quotient_width w k h
    constructor
    · intro hc
      change w%2+countBits k (w/2)=0 at hc
      have he:countBits k (w/2)=0 := by omega
      have hz: w/2=0 := (ih _ hq).mp he
      omega
    · intro hw
      subst w
      exact count_zero _

def clearLow (w : Nat) : Nat := w &&& (w-1)

theorem and_rank_bound (k a b : Nat) (ha:a<2^k) (hb:b<2^k) :
    a &&& b<2^k := by
  have he : (a &&& b)%2^k=a &&& b := by
    rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  rw [←he]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem clear_rank_bound (k w : Nat) (h:w<2^k) : clearLow w<2^k := by
  exact and_rank_bound k w (w-1) h (by omega)

theorem clear_low_mod (w : Nat) (h:0<w) : clearLow w%2=0 := by
  unfold clearLow
  change (w &&& (w-1))%2^1=0
  rw [Nat.and_mod_two_pow]
  have hm : w%2=0 ∨ w%2=1 := by omega
  cases hm with
  | inl he =>
    change w%2=0 at he
    rw [he,Nat.zero_and]
  | inr ho =>
    have he:(w-1)%2=0 := by omega
    change w%2=1 at ho
    rw [ho,he,Nat.and_zero]

theorem clear_low_div_odd (w : Nat) (h:w%2=1) :
    clearLow w/2=w/2 := by
  unfold clearLow
  change (w &&& (w-1))/2^1=w/2
  rw [Nat.and_div_two_pow]
  have he:(w-1)/2=w/2 := by omega
  rw [he,Nat.and_self]

theorem clear_low_div_even (w : Nat) (h:w%2=0) (hp:0<w) :
    clearLow w/2=clearLow (w/2) := by
  unfold clearLow
  change (w &&& (w-1))/2^1=w/2 &&& (w/2-1)
  rw [Nat.and_div_two_pow]
  have he:(w-1)/2=w/2-1 := by omega
  rw [he]

theorem clear_one_count (k w : Nat) (h:w<2^k) (hp:0<w) :
    countBits k (clearLow w)+1=countBits k w := by
  induction k generalizing w with
  | zero =>
    simp at h
    omega
  | succ k ih =>
    have hq:=quotient_width w k h
    simp only [countBits,clear_low_mod w hp,Nat.zero_add]
    by_cases ho:w%2=1
    · rw [ho,clear_low_div_odd w ho,Nat.add_comm]
    · have he:w%2=0 := by omega
      have hqp:0<w/2 := by omega
      rw [he,Nat.zero_add,clear_low_div_even w he hp]
      exact ih _ hq hqp

theorem clear_source_rank (w : UInt64) (h:w≠0) :
    (w &&& (w-1)).toNat=clearLow w.toNat := by
  have hw:0<w.toNat := by
    by_cases he:w.toNat=0
    · exfalso
      apply h
      rw [←UInt64.toNat_inj]
      exact he
    · omega
  have hs:(w-1).toNat=w.toNat-1 := by
    simp [UInt64.toNat_sub]
    have hb:=w.toNat_lt
    omega
  rw [UInt64.toNat_and,hs]
  rfl

theorem source_count_step (w : UInt64) (h:w≠0) :
    countBits 64 (w &&& (w-1)).toNat+1=countBits 64 w.toNat := by
  rw [clear_source_rank w h]
  have hw:0<w.toNat := by
    by_cases he:w.toNat=0
    · exfalso
      apply h
      rw [←UInt64.toNat_inj]
      exact he
    · omega
  exact clear_one_count 64 w.toNat w.toNat_lt hw

attribute [local irreducible] countBits

theorem pop_loop_exact (s extra : Nat) (w : UInt64) (n : UInt32) (x : UInt64)
    (h:countBits 64 w.toNat=s) (hn:n.toNat+s<2^32) :
    popLoop (extra+3*s+3) w n x=some (UInt32.ofNat (n.toNat+s)) := by
  induction s generalizing w n with
  | zero =>
    have hw : w=0 := by
      rw [←UInt64.toNat_inj]
      exact (count_zero_iff 64 w.toNat w.toNat_lt).mp h
    subst w
    simpa [acc32_roundtrip] using stop_exact extra n x
  | succ s ih =>
    have hw:w≠0 := by
      intro he
      subst w
      have hz:countBits 64 (0:UInt64).toNat=0 := by
        change countBits 64 0=0
        exact count_zero 64
      omega
    have hstep:=source_count_step w hw
    have hc:countBits 64 (w &&& (w-1)).toNat=s := by omega
    have hi:=inc_rank n (by omega)
    rw [show extra+3*(s+1)+3=(extra+3*s+3)+3 by omega,
      step_exact (extra+3*s+3) w n x hw,
      ih _ _ hc (by omega),hi]
    congr 2 <;> omega

theorem ones_exact (x : UInt64) (extra : Nat) :
    «ones$fuel» (m := Option) (extra+3*(countBits 64 x.toNat)+5) x =
      some (UInt32.ofNat (countBits 64 x.toNat)) := by
  let s:=countBits 64 x.toNat
  have hb:s≤64 := count_bound 64 x.toNat
  have hz:(0:UInt32).toNat=0 := by decide
  change «ones$fuel» (m := Option) (extra+3*s+5) x=some (UInt32.ofNat s)
  rw [show extra+3*s+5=(extra+3*s+3)+2 by omega,entry_exact,
    pop_loop_exact s extra x 0 x rfl (by rw [hz]; omega),hz,Nat.zero_add]

theorem ones_total (x : UInt64) (fuel : Nat) (hf:197≤fuel) :
    «ones$fuel» (m := Option) fuel x=some (UInt32.ofNat (countBits 64 x.toNat)) := by
  let s:=countBits 64 x.toNat
  have hb:s≤64 := count_bound 64 x.toNat
  have he:=ones_exact x (fuel-(3*s+5))
  change «ones$fuel» (m := Option) (fuel-(3*s+5)+3*s+5) x=some (UInt32.ofNat s) at he
  rw [show fuel-(3*s+5)+3*s+5=fuel by omega] at he
  exact he

-- Actual emitted fueled population count controls.
example : «ones$fuel» (m := Option) 197 0 = some 0 := by decide
example : «ones$fuel» (m := Option) 5 0 = some 0 := by decide
example : «ones$fuel» (m := Option) 4 0 = none := by decide
example : «ones$fuel» (m := Option) 197 1 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1 = none := by decide
example : «ones$fuel» (m := Option) 197 2 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2 = none := by decide
example : «ones$fuel» (m := Option) 197 3 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3 = none := by decide
example : «ones$fuel» (m := Option) 197 4 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4 = none := by decide
example : «ones$fuel» (m := Option) 197 5 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 5 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 5 = none := by decide
example : «ones$fuel» (m := Option) 197 6 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6 = none := by decide
example : «ones$fuel» (m := Option) 197 7 = some 3 := by decide
example : «ones$fuel» (m := Option) 14 7 = some 3 := by decide
example : «ones$fuel» (m := Option) 13 7 = none := by decide
example : «ones$fuel» (m := Option) 197 18446744073709551615 = some 64 := by decide
example : «ones$fuel» (m := Option) 196 18446744073709551615 = none := by decide
example : «ones$fuel» (m := Option) 197 18446744073709551614 = some 63 := by decide
example : «ones$fuel» (m := Option) 194 18446744073709551614 = some 63 := by decide
example : «ones$fuel» (m := Option) 193 18446744073709551614 = none := by decide
example : «ones$fuel» (m := Option) 197 18446744073709551613 = some 63 := by decide
example : «ones$fuel» (m := Option) 194 18446744073709551613 = some 63 := by decide
example : «ones$fuel» (m := Option) 193 18446744073709551613 = none := by decide
example : «ones$fuel» (m := Option) 197 12297829382473034410 = some 32 := by decide
example : «ones$fuel» (m := Option) 101 12297829382473034410 = some 32 := by decide
example : «ones$fuel» (m := Option) 100 12297829382473034410 = none := by decide
example : «ones$fuel» (m := Option) 197 6148914691236517205 = some 32 := by decide
example : «ones$fuel» (m := Option) 101 6148914691236517205 = some 32 := by decide
example : «ones$fuel» (m := Option) 100 6148914691236517205 = none := by decide
example : «ones$fuel» (m := Option) 197 12 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 12 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 12 = none := by decide
example : «ones$fuel» (m := Option) 197 8 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 8 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 8 = none := by decide
example : «ones$fuel» (m := Option) 197 9 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 9 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 9 = none := by decide
example : «ones$fuel» (m := Option) 197 24 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 24 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 24 = none := by decide
example : «ones$fuel» (m := Option) 197 16 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 16 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 16 = none := by decide
example : «ones$fuel» (m := Option) 197 15 = some 4 := by decide
example : «ones$fuel» (m := Option) 17 15 = some 4 := by decide
example : «ones$fuel» (m := Option) 16 15 = none := by decide
example : «ones$fuel» (m := Option) 197 17 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 17 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 17 = none := by decide
example : «ones$fuel» (m := Option) 197 48 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 48 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 48 = none := by decide
example : «ones$fuel» (m := Option) 197 32 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 32 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 32 = none := by decide
example : «ones$fuel» (m := Option) 197 31 = some 5 := by decide
example : «ones$fuel» (m := Option) 20 31 = some 5 := by decide
example : «ones$fuel» (m := Option) 19 31 = none := by decide
example : «ones$fuel» (m := Option) 197 33 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 33 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 33 = none := by decide
example : «ones$fuel» (m := Option) 197 96 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 96 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 96 = none := by decide
example : «ones$fuel» (m := Option) 197 64 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 64 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 64 = none := by decide
example : «ones$fuel» (m := Option) 197 63 = some 6 := by decide
example : «ones$fuel» (m := Option) 23 63 = some 6 := by decide
example : «ones$fuel» (m := Option) 22 63 = none := by decide
example : «ones$fuel» (m := Option) 197 65 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 65 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 65 = none := by decide
example : «ones$fuel» (m := Option) 197 192 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 192 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 192 = none := by decide
example : «ones$fuel» (m := Option) 197 128 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 128 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 128 = none := by decide
example : «ones$fuel» (m := Option) 197 127 = some 7 := by decide
example : «ones$fuel» (m := Option) 26 127 = some 7 := by decide
example : «ones$fuel» (m := Option) 25 127 = none := by decide
example : «ones$fuel» (m := Option) 197 129 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 129 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 129 = none := by decide
example : «ones$fuel» (m := Option) 197 384 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 384 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 384 = none := by decide
example : «ones$fuel» (m := Option) 197 256 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 256 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 256 = none := by decide
example : «ones$fuel» (m := Option) 197 255 = some 8 := by decide
example : «ones$fuel» (m := Option) 29 255 = some 8 := by decide
example : «ones$fuel» (m := Option) 28 255 = none := by decide
example : «ones$fuel» (m := Option) 197 257 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 257 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 257 = none := by decide
example : «ones$fuel» (m := Option) 197 768 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 768 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 768 = none := by decide
example : «ones$fuel» (m := Option) 197 512 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 512 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 512 = none := by decide
example : «ones$fuel» (m := Option) 197 511 = some 9 := by decide
example : «ones$fuel» (m := Option) 32 511 = some 9 := by decide
example : «ones$fuel» (m := Option) 31 511 = none := by decide
example : «ones$fuel» (m := Option) 197 513 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 513 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 513 = none := by decide
example : «ones$fuel» (m := Option) 197 1536 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1536 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1536 = none := by decide
example : «ones$fuel» (m := Option) 197 1024 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1024 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1024 = none := by decide
example : «ones$fuel» (m := Option) 197 1023 = some 10 := by decide
example : «ones$fuel» (m := Option) 35 1023 = some 10 := by decide
example : «ones$fuel» (m := Option) 34 1023 = none := by decide
example : «ones$fuel» (m := Option) 197 1025 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1025 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1025 = none := by decide
example : «ones$fuel» (m := Option) 197 3072 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3072 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3072 = none := by decide
example : «ones$fuel» (m := Option) 197 2048 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2048 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2048 = none := by decide
example : «ones$fuel» (m := Option) 197 2047 = some 11 := by decide
example : «ones$fuel» (m := Option) 38 2047 = some 11 := by decide
example : «ones$fuel» (m := Option) 37 2047 = none := by decide
example : «ones$fuel» (m := Option) 197 2049 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 2049 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 2049 = none := by decide
example : «ones$fuel» (m := Option) 197 6144 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6144 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6144 = none := by decide
example : «ones$fuel» (m := Option) 197 4096 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4096 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4096 = none := by decide
example : «ones$fuel» (m := Option) 197 4095 = some 12 := by decide
example : «ones$fuel» (m := Option) 41 4095 = some 12 := by decide
example : «ones$fuel» (m := Option) 40 4095 = none := by decide
example : «ones$fuel» (m := Option) 197 4097 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 4097 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 4097 = none := by decide
example : «ones$fuel» (m := Option) 197 12288 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 12288 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 12288 = none := by decide
example : «ones$fuel» (m := Option) 197 8192 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 8192 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 8192 = none := by decide
example : «ones$fuel» (m := Option) 197 8191 = some 13 := by decide
example : «ones$fuel» (m := Option) 44 8191 = some 13 := by decide
example : «ones$fuel» (m := Option) 43 8191 = none := by decide
example : «ones$fuel» (m := Option) 197 8193 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 8193 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 8193 = none := by decide
example : «ones$fuel» (m := Option) 197 24576 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 24576 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 24576 = none := by decide
example : «ones$fuel» (m := Option) 197 16384 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 16384 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 16384 = none := by decide
example : «ones$fuel» (m := Option) 197 16383 = some 14 := by decide
example : «ones$fuel» (m := Option) 47 16383 = some 14 := by decide
example : «ones$fuel» (m := Option) 46 16383 = none := by decide
example : «ones$fuel» (m := Option) 197 16385 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 16385 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 16385 = none := by decide
example : «ones$fuel» (m := Option) 197 49152 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 49152 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 49152 = none := by decide
example : «ones$fuel» (m := Option) 197 32768 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 32768 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 32768 = none := by decide
example : «ones$fuel» (m := Option) 197 32767 = some 15 := by decide
example : «ones$fuel» (m := Option) 50 32767 = some 15 := by decide
example : «ones$fuel» (m := Option) 49 32767 = none := by decide
example : «ones$fuel» (m := Option) 197 32769 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 32769 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 32769 = none := by decide
example : «ones$fuel» (m := Option) 197 98304 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 98304 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 98304 = none := by decide
example : «ones$fuel» (m := Option) 197 65536 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 65536 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 65536 = none := by decide
example : «ones$fuel» (m := Option) 197 65535 = some 16 := by decide
example : «ones$fuel» (m := Option) 53 65535 = some 16 := by decide
example : «ones$fuel» (m := Option) 52 65535 = none := by decide
example : «ones$fuel» (m := Option) 197 65537 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 65537 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 65537 = none := by decide
example : «ones$fuel» (m := Option) 197 196608 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 196608 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 196608 = none := by decide
example : «ones$fuel» (m := Option) 197 131072 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 131072 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 131072 = none := by decide
example : «ones$fuel» (m := Option) 197 131071 = some 17 := by decide
example : «ones$fuel» (m := Option) 56 131071 = some 17 := by decide
example : «ones$fuel» (m := Option) 55 131071 = none := by decide
example : «ones$fuel» (m := Option) 197 131073 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 131073 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 131073 = none := by decide
example : «ones$fuel» (m := Option) 197 393216 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 393216 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 393216 = none := by decide
example : «ones$fuel» (m := Option) 197 262144 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 262144 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 262144 = none := by decide
example : «ones$fuel» (m := Option) 197 262143 = some 18 := by decide
example : «ones$fuel» (m := Option) 59 262143 = some 18 := by decide
example : «ones$fuel» (m := Option) 58 262143 = none := by decide
example : «ones$fuel» (m := Option) 197 262145 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 262145 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 262145 = none := by decide
example : «ones$fuel» (m := Option) 197 786432 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 786432 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 786432 = none := by decide
example : «ones$fuel» (m := Option) 197 524288 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 524288 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 524288 = none := by decide
example : «ones$fuel» (m := Option) 197 524287 = some 19 := by decide
example : «ones$fuel» (m := Option) 62 524287 = some 19 := by decide
example : «ones$fuel» (m := Option) 61 524287 = none := by decide
example : «ones$fuel» (m := Option) 197 524289 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 524289 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 524289 = none := by decide
example : «ones$fuel» (m := Option) 197 1572864 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1572864 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1572864 = none := by decide
example : «ones$fuel» (m := Option) 197 1048576 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1048576 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1048576 = none := by decide
example : «ones$fuel» (m := Option) 197 1048575 = some 20 := by decide
example : «ones$fuel» (m := Option) 65 1048575 = some 20 := by decide
example : «ones$fuel» (m := Option) 64 1048575 = none := by decide
example : «ones$fuel» (m := Option) 197 1048577 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1048577 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1048577 = none := by decide
example : «ones$fuel» (m := Option) 197 3145728 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3145728 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3145728 = none := by decide
example : «ones$fuel» (m := Option) 197 2097152 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2097152 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2097152 = none := by decide
example : «ones$fuel» (m := Option) 197 2097151 = some 21 := by decide
example : «ones$fuel» (m := Option) 68 2097151 = some 21 := by decide
example : «ones$fuel» (m := Option) 67 2097151 = none := by decide
example : «ones$fuel» (m := Option) 197 2097153 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 2097153 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 2097153 = none := by decide
example : «ones$fuel» (m := Option) 197 6291456 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6291456 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6291456 = none := by decide
example : «ones$fuel» (m := Option) 197 4194304 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4194304 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4194304 = none := by decide
example : «ones$fuel» (m := Option) 197 4194303 = some 22 := by decide
example : «ones$fuel» (m := Option) 71 4194303 = some 22 := by decide
example : «ones$fuel» (m := Option) 70 4194303 = none := by decide
example : «ones$fuel» (m := Option) 197 4194305 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 4194305 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 4194305 = none := by decide
example : «ones$fuel» (m := Option) 197 12582912 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 12582912 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 12582912 = none := by decide
example : «ones$fuel» (m := Option) 197 8388608 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 8388608 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 8388608 = none := by decide
example : «ones$fuel» (m := Option) 197 8388607 = some 23 := by decide
example : «ones$fuel» (m := Option) 74 8388607 = some 23 := by decide
example : «ones$fuel» (m := Option) 73 8388607 = none := by decide
example : «ones$fuel» (m := Option) 197 8388609 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 8388609 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 8388609 = none := by decide
example : «ones$fuel» (m := Option) 197 25165824 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 25165824 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 25165824 = none := by decide
example : «ones$fuel» (m := Option) 197 16777216 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 16777216 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 16777216 = none := by decide
example : «ones$fuel» (m := Option) 197 16777215 = some 24 := by decide
example : «ones$fuel» (m := Option) 77 16777215 = some 24 := by decide
example : «ones$fuel» (m := Option) 76 16777215 = none := by decide
example : «ones$fuel» (m := Option) 197 16777217 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 16777217 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 16777217 = none := by decide
example : «ones$fuel» (m := Option) 197 50331648 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 50331648 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 50331648 = none := by decide
example : «ones$fuel» (m := Option) 197 33554432 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 33554432 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 33554432 = none := by decide
example : «ones$fuel» (m := Option) 197 33554431 = some 25 := by decide
example : «ones$fuel» (m := Option) 80 33554431 = some 25 := by decide
example : «ones$fuel» (m := Option) 79 33554431 = none := by decide
example : «ones$fuel» (m := Option) 197 33554433 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 33554433 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 33554433 = none := by decide
example : «ones$fuel» (m := Option) 197 100663296 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 100663296 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 100663296 = none := by decide
example : «ones$fuel» (m := Option) 197 67108864 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 67108864 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 67108864 = none := by decide
example : «ones$fuel» (m := Option) 197 67108863 = some 26 := by decide
example : «ones$fuel» (m := Option) 83 67108863 = some 26 := by decide
example : «ones$fuel» (m := Option) 82 67108863 = none := by decide
example : «ones$fuel» (m := Option) 197 67108865 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 67108865 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 67108865 = none := by decide
example : «ones$fuel» (m := Option) 197 201326592 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 201326592 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 201326592 = none := by decide
example : «ones$fuel» (m := Option) 197 134217728 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 134217728 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 134217728 = none := by decide
example : «ones$fuel» (m := Option) 197 134217727 = some 27 := by decide
example : «ones$fuel» (m := Option) 86 134217727 = some 27 := by decide
example : «ones$fuel» (m := Option) 85 134217727 = none := by decide
example : «ones$fuel» (m := Option) 197 134217729 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 134217729 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 134217729 = none := by decide
example : «ones$fuel» (m := Option) 197 402653184 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 402653184 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 402653184 = none := by decide
example : «ones$fuel» (m := Option) 197 268435456 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 268435456 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 268435456 = none := by decide
example : «ones$fuel» (m := Option) 197 268435455 = some 28 := by decide
example : «ones$fuel» (m := Option) 89 268435455 = some 28 := by decide
example : «ones$fuel» (m := Option) 88 268435455 = none := by decide
example : «ones$fuel» (m := Option) 197 268435457 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 268435457 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 268435457 = none := by decide
example : «ones$fuel» (m := Option) 197 805306368 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 805306368 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 805306368 = none := by decide
example : «ones$fuel» (m := Option) 197 536870912 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 536870912 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 536870912 = none := by decide
example : «ones$fuel» (m := Option) 197 536870911 = some 29 := by decide
example : «ones$fuel» (m := Option) 92 536870911 = some 29 := by decide
example : «ones$fuel» (m := Option) 91 536870911 = none := by decide
example : «ones$fuel» (m := Option) 197 536870913 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 536870913 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 536870913 = none := by decide
example : «ones$fuel» (m := Option) 197 1610612736 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1610612736 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1610612736 = none := by decide
example : «ones$fuel» (m := Option) 197 1073741824 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1073741824 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1073741824 = none := by decide
example : «ones$fuel» (m := Option) 197 1073741823 = some 30 := by decide
example : «ones$fuel» (m := Option) 95 1073741823 = some 30 := by decide
example : «ones$fuel» (m := Option) 94 1073741823 = none := by decide
example : «ones$fuel» (m := Option) 197 1073741825 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1073741825 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1073741825 = none := by decide
example : «ones$fuel» (m := Option) 197 3221225472 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3221225472 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3221225472 = none := by decide
example : «ones$fuel» (m := Option) 197 2147483648 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2147483648 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2147483648 = none := by decide
example : «ones$fuel» (m := Option) 197 2147483647 = some 31 := by decide
example : «ones$fuel» (m := Option) 98 2147483647 = some 31 := by decide
example : «ones$fuel» (m := Option) 97 2147483647 = none := by decide
example : «ones$fuel» (m := Option) 197 2147483649 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 2147483649 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 2147483649 = none := by decide
example : «ones$fuel» (m := Option) 197 6442450944 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6442450944 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6442450944 = none := by decide
example : «ones$fuel» (m := Option) 197 4294967296 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4294967296 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4294967296 = none := by decide
example : «ones$fuel» (m := Option) 197 4294967295 = some 32 := by decide
example : «ones$fuel» (m := Option) 101 4294967295 = some 32 := by decide
example : «ones$fuel» (m := Option) 100 4294967295 = none := by decide
example : «ones$fuel» (m := Option) 197 4294967297 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 4294967297 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 4294967297 = none := by decide
example : «ones$fuel» (m := Option) 197 12884901888 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 12884901888 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 12884901888 = none := by decide
example : «ones$fuel» (m := Option) 197 8589934592 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 8589934592 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 8589934592 = none := by decide
example : «ones$fuel» (m := Option) 197 8589934591 = some 33 := by decide
example : «ones$fuel» (m := Option) 104 8589934591 = some 33 := by decide
example : «ones$fuel» (m := Option) 103 8589934591 = none := by decide
example : «ones$fuel» (m := Option) 197 8589934593 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 8589934593 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 8589934593 = none := by decide
example : «ones$fuel» (m := Option) 197 25769803776 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 25769803776 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 25769803776 = none := by decide
example : «ones$fuel» (m := Option) 197 17179869184 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 17179869184 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 17179869184 = none := by decide
example : «ones$fuel» (m := Option) 197 17179869183 = some 34 := by decide
example : «ones$fuel» (m := Option) 107 17179869183 = some 34 := by decide
example : «ones$fuel» (m := Option) 106 17179869183 = none := by decide
example : «ones$fuel» (m := Option) 197 17179869185 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 17179869185 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 17179869185 = none := by decide
example : «ones$fuel» (m := Option) 197 51539607552 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 51539607552 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 51539607552 = none := by decide
example : «ones$fuel» (m := Option) 197 34359738368 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 34359738368 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 34359738368 = none := by decide
example : «ones$fuel» (m := Option) 197 34359738367 = some 35 := by decide
example : «ones$fuel» (m := Option) 110 34359738367 = some 35 := by decide
example : «ones$fuel» (m := Option) 109 34359738367 = none := by decide
example : «ones$fuel» (m := Option) 197 34359738369 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 34359738369 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 34359738369 = none := by decide
example : «ones$fuel» (m := Option) 197 103079215104 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 103079215104 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 103079215104 = none := by decide
example : «ones$fuel» (m := Option) 197 68719476736 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 68719476736 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 68719476736 = none := by decide
example : «ones$fuel» (m := Option) 197 68719476735 = some 36 := by decide
example : «ones$fuel» (m := Option) 113 68719476735 = some 36 := by decide
example : «ones$fuel» (m := Option) 112 68719476735 = none := by decide
example : «ones$fuel» (m := Option) 197 68719476737 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 68719476737 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 68719476737 = none := by decide
example : «ones$fuel» (m := Option) 197 206158430208 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 206158430208 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 206158430208 = none := by decide
example : «ones$fuel» (m := Option) 197 137438953472 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 137438953472 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 137438953472 = none := by decide
example : «ones$fuel» (m := Option) 197 137438953471 = some 37 := by decide
example : «ones$fuel» (m := Option) 116 137438953471 = some 37 := by decide
example : «ones$fuel» (m := Option) 115 137438953471 = none := by decide
example : «ones$fuel» (m := Option) 197 137438953473 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 137438953473 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 137438953473 = none := by decide
example : «ones$fuel» (m := Option) 197 412316860416 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 412316860416 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 412316860416 = none := by decide
example : «ones$fuel» (m := Option) 197 274877906944 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 274877906944 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 274877906944 = none := by decide
example : «ones$fuel» (m := Option) 197 274877906943 = some 38 := by decide
example : «ones$fuel» (m := Option) 119 274877906943 = some 38 := by decide
example : «ones$fuel» (m := Option) 118 274877906943 = none := by decide
example : «ones$fuel» (m := Option) 197 274877906945 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 274877906945 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 274877906945 = none := by decide
example : «ones$fuel» (m := Option) 197 824633720832 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 824633720832 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 824633720832 = none := by decide
example : «ones$fuel» (m := Option) 197 549755813888 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 549755813888 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 549755813888 = none := by decide
example : «ones$fuel» (m := Option) 197 549755813887 = some 39 := by decide
example : «ones$fuel» (m := Option) 122 549755813887 = some 39 := by decide
example : «ones$fuel» (m := Option) 121 549755813887 = none := by decide
example : «ones$fuel» (m := Option) 197 549755813889 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 549755813889 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 549755813889 = none := by decide
example : «ones$fuel» (m := Option) 197 1649267441664 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1649267441664 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1649267441664 = none := by decide
example : «ones$fuel» (m := Option) 197 1099511627776 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1099511627776 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1099511627776 = none := by decide
example : «ones$fuel» (m := Option) 197 1099511627775 = some 40 := by decide
example : «ones$fuel» (m := Option) 125 1099511627775 = some 40 := by decide
example : «ones$fuel» (m := Option) 124 1099511627775 = none := by decide
example : «ones$fuel» (m := Option) 197 1099511627777 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1099511627777 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1099511627777 = none := by decide
example : «ones$fuel» (m := Option) 197 3298534883328 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3298534883328 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3298534883328 = none := by decide
example : «ones$fuel» (m := Option) 197 2199023255552 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2199023255552 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2199023255552 = none := by decide
example : «ones$fuel» (m := Option) 197 2199023255551 = some 41 := by decide
example : «ones$fuel» (m := Option) 128 2199023255551 = some 41 := by decide
example : «ones$fuel» (m := Option) 127 2199023255551 = none := by decide
example : «ones$fuel» (m := Option) 197 2199023255553 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 2199023255553 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 2199023255553 = none := by decide
example : «ones$fuel» (m := Option) 197 6597069766656 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6597069766656 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6597069766656 = none := by decide
example : «ones$fuel» (m := Option) 197 4398046511104 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4398046511104 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4398046511104 = none := by decide
example : «ones$fuel» (m := Option) 197 4398046511103 = some 42 := by decide
example : «ones$fuel» (m := Option) 131 4398046511103 = some 42 := by decide
example : «ones$fuel» (m := Option) 130 4398046511103 = none := by decide
example : «ones$fuel» (m := Option) 197 4398046511105 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 4398046511105 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 4398046511105 = none := by decide
example : «ones$fuel» (m := Option) 197 13194139533312 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 13194139533312 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 13194139533312 = none := by decide
example : «ones$fuel» (m := Option) 197 8796093022208 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 8796093022208 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 8796093022208 = none := by decide
example : «ones$fuel» (m := Option) 197 8796093022207 = some 43 := by decide
example : «ones$fuel» (m := Option) 134 8796093022207 = some 43 := by decide
example : «ones$fuel» (m := Option) 133 8796093022207 = none := by decide
example : «ones$fuel» (m := Option) 197 8796093022209 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 8796093022209 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 8796093022209 = none := by decide
example : «ones$fuel» (m := Option) 197 26388279066624 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 26388279066624 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 26388279066624 = none := by decide
example : «ones$fuel» (m := Option) 197 17592186044416 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 17592186044416 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 17592186044416 = none := by decide
example : «ones$fuel» (m := Option) 197 17592186044415 = some 44 := by decide
example : «ones$fuel» (m := Option) 137 17592186044415 = some 44 := by decide
example : «ones$fuel» (m := Option) 136 17592186044415 = none := by decide
example : «ones$fuel» (m := Option) 197 17592186044417 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 17592186044417 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 17592186044417 = none := by decide
example : «ones$fuel» (m := Option) 197 52776558133248 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 52776558133248 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 52776558133248 = none := by decide
example : «ones$fuel» (m := Option) 197 35184372088832 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 35184372088832 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 35184372088832 = none := by decide
example : «ones$fuel» (m := Option) 197 35184372088831 = some 45 := by decide
example : «ones$fuel» (m := Option) 140 35184372088831 = some 45 := by decide
example : «ones$fuel» (m := Option) 139 35184372088831 = none := by decide
example : «ones$fuel» (m := Option) 197 35184372088833 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 35184372088833 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 35184372088833 = none := by decide
example : «ones$fuel» (m := Option) 197 105553116266496 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 105553116266496 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 105553116266496 = none := by decide
example : «ones$fuel» (m := Option) 197 70368744177664 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 70368744177664 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 70368744177664 = none := by decide
example : «ones$fuel» (m := Option) 197 70368744177663 = some 46 := by decide
example : «ones$fuel» (m := Option) 143 70368744177663 = some 46 := by decide
example : «ones$fuel» (m := Option) 142 70368744177663 = none := by decide
example : «ones$fuel» (m := Option) 197 70368744177665 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 70368744177665 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 70368744177665 = none := by decide
example : «ones$fuel» (m := Option) 197 211106232532992 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 211106232532992 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 211106232532992 = none := by decide
example : «ones$fuel» (m := Option) 197 140737488355328 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 140737488355328 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 140737488355328 = none := by decide
example : «ones$fuel» (m := Option) 197 140737488355327 = some 47 := by decide
example : «ones$fuel» (m := Option) 146 140737488355327 = some 47 := by decide
example : «ones$fuel» (m := Option) 145 140737488355327 = none := by decide
example : «ones$fuel» (m := Option) 197 140737488355329 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 140737488355329 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 140737488355329 = none := by decide
example : «ones$fuel» (m := Option) 197 422212465065984 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 422212465065984 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 422212465065984 = none := by decide
example : «ones$fuel» (m := Option) 197 281474976710656 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 281474976710656 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 281474976710656 = none := by decide
example : «ones$fuel» (m := Option) 197 281474976710655 = some 48 := by decide
example : «ones$fuel» (m := Option) 149 281474976710655 = some 48 := by decide
example : «ones$fuel» (m := Option) 148 281474976710655 = none := by decide
example : «ones$fuel» (m := Option) 197 281474976710657 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 281474976710657 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 281474976710657 = none := by decide
example : «ones$fuel» (m := Option) 197 844424930131968 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 844424930131968 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 844424930131968 = none := by decide
example : «ones$fuel» (m := Option) 197 562949953421312 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 562949953421312 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 562949953421312 = none := by decide
example : «ones$fuel» (m := Option) 197 562949953421311 = some 49 := by decide
example : «ones$fuel» (m := Option) 152 562949953421311 = some 49 := by decide
example : «ones$fuel» (m := Option) 151 562949953421311 = none := by decide
example : «ones$fuel» (m := Option) 197 562949953421313 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 562949953421313 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 562949953421313 = none := by decide
example : «ones$fuel» (m := Option) 197 1688849860263936 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1688849860263936 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1688849860263936 = none := by decide
example : «ones$fuel» (m := Option) 197 1125899906842624 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1125899906842624 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1125899906842624 = none := by decide
example : «ones$fuel» (m := Option) 197 1125899906842623 = some 50 := by decide
example : «ones$fuel» (m := Option) 155 1125899906842623 = some 50 := by decide
example : «ones$fuel» (m := Option) 154 1125899906842623 = none := by decide
example : «ones$fuel» (m := Option) 197 1125899906842625 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1125899906842625 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1125899906842625 = none := by decide
example : «ones$fuel» (m := Option) 197 3377699720527872 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3377699720527872 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3377699720527872 = none := by decide
example : «ones$fuel» (m := Option) 197 2251799813685248 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2251799813685248 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2251799813685248 = none := by decide
example : «ones$fuel» (m := Option) 197 2251799813685247 = some 51 := by decide
example : «ones$fuel» (m := Option) 158 2251799813685247 = some 51 := by decide
example : «ones$fuel» (m := Option) 157 2251799813685247 = none := by decide
example : «ones$fuel» (m := Option) 197 2251799813685249 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 2251799813685249 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 2251799813685249 = none := by decide
example : «ones$fuel» (m := Option) 197 6755399441055744 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6755399441055744 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6755399441055744 = none := by decide
example : «ones$fuel» (m := Option) 197 4503599627370496 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4503599627370496 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4503599627370496 = none := by decide
example : «ones$fuel» (m := Option) 197 4503599627370495 = some 52 := by decide
example : «ones$fuel» (m := Option) 161 4503599627370495 = some 52 := by decide
example : «ones$fuel» (m := Option) 160 4503599627370495 = none := by decide
example : «ones$fuel» (m := Option) 197 4503599627370497 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 4503599627370497 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 4503599627370497 = none := by decide
example : «ones$fuel» (m := Option) 197 13510798882111488 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 13510798882111488 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 13510798882111488 = none := by decide
example : «ones$fuel» (m := Option) 197 9007199254740992 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 9007199254740992 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 9007199254740992 = none := by decide
example : «ones$fuel» (m := Option) 197 9007199254740991 = some 53 := by decide
example : «ones$fuel» (m := Option) 164 9007199254740991 = some 53 := by decide
example : «ones$fuel» (m := Option) 163 9007199254740991 = none := by decide
example : «ones$fuel» (m := Option) 197 9007199254740993 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 9007199254740993 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 9007199254740993 = none := by decide
example : «ones$fuel» (m := Option) 197 27021597764222976 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 27021597764222976 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 27021597764222976 = none := by decide
example : «ones$fuel» (m := Option) 197 18014398509481984 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 18014398509481984 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 18014398509481984 = none := by decide
example : «ones$fuel» (m := Option) 197 18014398509481983 = some 54 := by decide
example : «ones$fuel» (m := Option) 167 18014398509481983 = some 54 := by decide
example : «ones$fuel» (m := Option) 166 18014398509481983 = none := by decide
example : «ones$fuel» (m := Option) 197 18014398509481985 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 18014398509481985 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 18014398509481985 = none := by decide
example : «ones$fuel» (m := Option) 197 54043195528445952 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 54043195528445952 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 54043195528445952 = none := by decide
example : «ones$fuel» (m := Option) 197 36028797018963968 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 36028797018963968 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 36028797018963968 = none := by decide
example : «ones$fuel» (m := Option) 197 36028797018963967 = some 55 := by decide
example : «ones$fuel» (m := Option) 170 36028797018963967 = some 55 := by decide
example : «ones$fuel» (m := Option) 169 36028797018963967 = none := by decide
example : «ones$fuel» (m := Option) 197 36028797018963969 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 36028797018963969 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 36028797018963969 = none := by decide
example : «ones$fuel» (m := Option) 197 108086391056891904 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 108086391056891904 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 108086391056891904 = none := by decide
example : «ones$fuel» (m := Option) 197 72057594037927936 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 72057594037927936 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 72057594037927936 = none := by decide
example : «ones$fuel» (m := Option) 197 72057594037927935 = some 56 := by decide
example : «ones$fuel» (m := Option) 173 72057594037927935 = some 56 := by decide
example : «ones$fuel» (m := Option) 172 72057594037927935 = none := by decide
example : «ones$fuel» (m := Option) 197 72057594037927937 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 72057594037927937 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 72057594037927937 = none := by decide
example : «ones$fuel» (m := Option) 197 216172782113783808 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 216172782113783808 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 216172782113783808 = none := by decide
example : «ones$fuel» (m := Option) 197 144115188075855872 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 144115188075855872 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 144115188075855872 = none := by decide
example : «ones$fuel» (m := Option) 197 144115188075855871 = some 57 := by decide
example : «ones$fuel» (m := Option) 176 144115188075855871 = some 57 := by decide
example : «ones$fuel» (m := Option) 175 144115188075855871 = none := by decide
example : «ones$fuel» (m := Option) 197 144115188075855873 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 144115188075855873 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 144115188075855873 = none := by decide
example : «ones$fuel» (m := Option) 197 432345564227567616 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 432345564227567616 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 432345564227567616 = none := by decide
example : «ones$fuel» (m := Option) 197 288230376151711744 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 288230376151711744 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 288230376151711744 = none := by decide
example : «ones$fuel» (m := Option) 197 288230376151711743 = some 58 := by decide
example : «ones$fuel» (m := Option) 179 288230376151711743 = some 58 := by decide
example : «ones$fuel» (m := Option) 178 288230376151711743 = none := by decide
example : «ones$fuel» (m := Option) 197 288230376151711745 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 288230376151711745 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 288230376151711745 = none := by decide
example : «ones$fuel» (m := Option) 197 864691128455135232 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 864691128455135232 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 864691128455135232 = none := by decide
example : «ones$fuel» (m := Option) 197 576460752303423488 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 576460752303423488 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 576460752303423488 = none := by decide
example : «ones$fuel» (m := Option) 197 576460752303423487 = some 59 := by decide
example : «ones$fuel» (m := Option) 182 576460752303423487 = some 59 := by decide
example : «ones$fuel» (m := Option) 181 576460752303423487 = none := by decide
example : «ones$fuel» (m := Option) 197 576460752303423489 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 576460752303423489 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 576460752303423489 = none := by decide
example : «ones$fuel» (m := Option) 197 1729382256910270464 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1729382256910270464 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1729382256910270464 = none := by decide
example : «ones$fuel» (m := Option) 197 1152921504606846976 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 1152921504606846976 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 1152921504606846976 = none := by decide
example : «ones$fuel» (m := Option) 197 1152921504606846975 = some 60 := by decide
example : «ones$fuel» (m := Option) 185 1152921504606846975 = some 60 := by decide
example : «ones$fuel» (m := Option) 184 1152921504606846975 = none := by decide
example : «ones$fuel» (m := Option) 197 1152921504606846977 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 1152921504606846977 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 1152921504606846977 = none := by decide
example : «ones$fuel» (m := Option) 197 3458764513820540928 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 3458764513820540928 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 3458764513820540928 = none := by decide
example : «ones$fuel» (m := Option) 197 2305843009213693952 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 2305843009213693952 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 2305843009213693952 = none := by decide
example : «ones$fuel» (m := Option) 197 2305843009213693951 = some 61 := by decide
example : «ones$fuel» (m := Option) 188 2305843009213693951 = some 61 := by decide
example : «ones$fuel» (m := Option) 187 2305843009213693951 = none := by decide
example : «ones$fuel» (m := Option) 197 2305843009213693953 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 2305843009213693953 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 2305843009213693953 = none := by decide
example : «ones$fuel» (m := Option) 197 6917529027641081856 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 6917529027641081856 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 6917529027641081856 = none := by decide
example : «ones$fuel» (m := Option) 197 4611686018427387904 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 4611686018427387904 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 4611686018427387904 = none := by decide
example : «ones$fuel» (m := Option) 197 4611686018427387903 = some 62 := by decide
example : «ones$fuel» (m := Option) 191 4611686018427387903 = some 62 := by decide
example : «ones$fuel» (m := Option) 190 4611686018427387903 = none := by decide
example : «ones$fuel» (m := Option) 197 4611686018427387905 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 4611686018427387905 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 4611686018427387905 = none := by decide
example : «ones$fuel» (m := Option) 197 13835058055282163712 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 13835058055282163712 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 13835058055282163712 = none := by decide
example : «ones$fuel» (m := Option) 197 9223372036854775808 = some 1 := by decide
example : «ones$fuel» (m := Option) 8 9223372036854775808 = some 1 := by decide
example : «ones$fuel» (m := Option) 7 9223372036854775808 = none := by decide
example : «ones$fuel» (m := Option) 197 9223372036854775807 = some 63 := by decide
example : «ones$fuel» (m := Option) 194 9223372036854775807 = some 63 := by decide
example : «ones$fuel» (m := Option) 193 9223372036854775807 = none := by decide
example : «ones$fuel» (m := Option) 197 9223372036854775809 = some 2 := by decide
example : «ones$fuel» (m := Option) 11 9223372036854775809 = some 2 := by decide
example : «ones$fuel» (m := Option) 10 9223372036854775809 = none := by decide
#print axioms entry_exact
#print axioms stop_exact
#print axioms step_exact
#print axioms acc32_roundtrip
#print axioms inc_rank
#print axioms count_bound
#print axioms quotient_width
#print axioms count_zero
#print axioms count_zero_iff
#print axioms and_rank_bound
#print axioms clear_rank_bound
#print axioms clear_low_mod
#print axioms clear_low_div_odd
#print axioms clear_low_div_even
#print axioms clear_one_count
#print axioms clear_source_rank
#print axioms source_count_step
#print axioms pop_loop_exact
#print axioms ones_exact
#print axioms ones_total
end Vesper.DdcScalarWordPopcountProof
