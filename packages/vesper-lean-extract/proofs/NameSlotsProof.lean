import NameSlotsExtract
namespace Vesper.CheckNameSlotsProof
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def runLoop (fuel : Nat) (slots count : UInt64) : Option UInt64 :=
  «$block_name_slots_for_1$fuel» (m := Option) fuel slots count

theorem entry_exact (fuel : Nat) (count : UInt64) :
    «name_slots_for$fuel» (m := Option) (fuel+2) count = runLoop fuel 4096 count := by
  rfl

theorem stop_exact (fuel : Nat) (slots count : UInt64) (h : count*4 ≤ slots) :
    runLoop (fuel+3) slots count = some slots := by
  simp [runLoop,«$block_name_slots_for_1$fuel»,«$block_name_slots_for_3$fuel»,«$block_name_slots_for_2$fuel», h]

theorem step_exact (fuel : Nat) (slots count : UInt64) (h : ¬ count*4 ≤ slots) :
    runLoop (fuel+3) slots count = runLoop fuel (slots*2) count := by
  simp [runLoop,«$block_name_slots_for_1$fuel»,«$block_name_slots_for_4$fuel»,«$block_name_slots_for_5$fuel»,h]

theorem pow_mono (a b : Nat) (h:a≤b) : 2^a≤2^b := by
  exact Nat.pow_le_pow_right (by decide : 0<2) h

theorem pow_next (a : Nat) : 2^(a+1)=2^a*2 := by
  rw [Nat.pow_succ]

theorem rank64 (n : Nat) (h:n<2^64) : (UInt64.ofNat n).toNat=n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem count_rank (count : UInt64) (h:count.toNat≤2^61) :
    (count*4).toNat=4*count.toNat := by
  rw [UInt64.toNat_mul]
  change (count.toNat*4)%18446744073709551616=_
  exact (Nat.mod_eq_of_lt (by change count.toNat≤2305843009213693952 at h; omega)).trans (Nat.mul_comm _ _)

theorem doubled_rank (slots : UInt64) (h:slots.toNat≤2^62) :
    (slots*2).toNat=2*slots.toNat := by
  rw [UInt64.toNat_mul]
  change (slots.toNat*2)%18446744073709551616=_
  exact (Nat.mod_eq_of_lt (by change slots.toNat≤4611686018427387904 at h; omega)).trans (Nat.mul_comm _ _)

theorem power_rank (e : Nat) (h:e≤63) : (UInt64.ofNat (2^e)).toNat=2^e := by
  apply rank64
  have hb:=pow_mono e 63 h
  change 2^e < 18446744073709551616
  change 2^e≤9223372036854775808 at hb
  omega

theorem double_power (e : Nat) (h:e<63) :
    UInt64.ofNat (2^e)*2=UInt64.ofNat (2^(e+1)) := by
  rw [←UInt64.toNat_inj,doubled_rank _ (by
    rw [power_rank e (by omega)]
    exact pow_mono e 62 (by omega)),power_rank e (by omega),power_rank (e+1) (by omega),pow_next]
  omega

theorem threshold_order (e : Nat) (count : UInt64) (he:e≤63) (hc:count.toNat≤2^61) :
    count*4 ≤ UInt64.ofNat (2^e) ↔ 4*count.toNat≤2^e := by
  rw [UInt64.le_iff_toNat_le,count_rank count hc,power_rank e he]

-- The actual fuel recurrence returns a least adequate power among the
-- exponents from e until e+k. No word multiplication wraps on this route.
theorem loop_complete (k e extra : Nat) (count : UInt64)
    (he:e+k≤63) (hc:count.toNat≤2^61) (ht:4*count.toNat≤2^(e+k)) :
    ∃ j, e≤j ∧ j≤e+k ∧ 4*count.toNat≤2^j ∧
      (∀ i, e≤i → i<j → 2^i<4*count.toNat) ∧
      runLoop (extra+3*k+3) (UInt64.ofNat (2^e)) count = some (UInt64.ofNat (2^j)) := by
  induction k generalizing e with
  | zero =>
    have hstop : count*4 ≤ UInt64.ofNat (2^e) := (threshold_order e count (by omega) hc).mpr (by simpa using ht)
    refine ⟨e,(by omega),by omega,by simpa using ht,?_,?_⟩
    · intro i hi hij
      omega
    · simpa using stop_exact extra (UInt64.ofNat (2^e)) count hstop
  | succ k ih =>
    by_cases h : 4*count.toNat≤2^e
    · refine ⟨e,(by omega),by omega,h,?_,?_⟩
      · intro i hi hij
        omega
      · have hstop:count*4≤UInt64.ofNat (2^e):=(threshold_order e count (by omega) hc).mpr h
        rw [show extra+3*(k+1)+3=(extra+3*(k+1))+3 by omega]
        exact stop_exact _ _ _ hstop
    · have hstep : ¬ count*4 ≤ UInt64.ofNat (2^e) := by
        rw [threshold_order e count (by omega) hc]
        exact h
      have ht' : 4*count.toNat≤2^(e+1+k) := by
        rw [show e+1+k=e+(k+1) by omega]
        exact ht
      obtain ⟨j,hj,hjk,hjt,hmin,hr⟩:=ih (e+1) (by omega) ht'
      refine ⟨j,by omega,by omega,hjt,?_,?_⟩
      · intro i hie hij
        by_cases hz:i=e
        · subst i
          omega
        · exact hmin i (by omega) hij
      · rw [show extra+3*(k+1)+3=(extra+3*k+3)+3 by omega,
            step_exact _ _ _ hstep,double_power e (by omega)]
        exact hr

theorem caller_clamp_bound (encoded bytes : UInt64) :
    min encoded.toNat (bytes.toNat/8) ≤ 2^61-1 := by
  have hb:=bytes.toNat_lt
  change bytes.toNat<18446744073709551616 at hb
  change min encoded.toNat (bytes.toNat/8)≤2305843009213693951
  omega

theorem name_slots_complete (count : UInt64) (fuel : Nat)
    (hc:count.toNat≤2^61) (hf:158≤fuel) :
    ∃ j, 12≤j ∧ j≤63 ∧ 4*count.toNat≤2^j ∧
      (∀ i, 12≤i → i<j → 2^i<4*count.toNat) ∧
      «name_slots_for$fuel» (m := Option) fuel count = some (UInt64.ofNat (2^j)) := by
  have ht:4*count.toNat≤2^(12+51) := by change count.toNat≤2305843009213693952 at hc; change 4*count.toNat≤9223372036854775808; omega
  obtain ⟨j,hj,hjk,hjt,hmin,hr⟩:=loop_complete 51 12 (fuel-158) count (by decide) hc ht
  refine ⟨j,hj,by omega,hjt,hmin,?_⟩
  have he : fuel=(fuel-158+3*51+3)+2 := by omega
  rw [he,entry_exact]
  exact hr

theorem minimal_unique (count : Nat) (a b : Nat)
    (ha:12≤a) (hb:12≤b) (hta:4*count≤2^a) (htb:4*count≤2^b)
    (hma:∀ i,12≤i → i<a → 2^i<4*count)
    (hmb:∀ i,12≤i → i<b → 2^i<4*count) : a=b := by
  by_cases h:a<b
  · have hh:=hmb a ha h
    omega
  · by_cases h':b<a
    · have hh:=hma b hb h'
      omega
    · omega

theorem adequate_half (count e : Nat) (he:12<e)
    (hmin:∀ i,12≤i → i<e → 2^i<4*count) : 2^(e-1)<4*count := by
  exact hmin (e-1) (by omega) (by omega)

example : «name_slots_for$fuel» (m := Option) 200 1023=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1024=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1025=some 8192 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2047=some 8192 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2048=some 8192 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2049=some 16384 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4095=some 16384 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4096=some 16384 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4097=some 32768 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8191=some 32768 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8192=some 32768 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8193=some 65536 := by decide
example : «name_slots_for$fuel» (m := Option) 200 16383=some 65536 := by decide
example : «name_slots_for$fuel» (m := Option) 200 16384=some 65536 := by decide
example : «name_slots_for$fuel» (m := Option) 200 16385=some 131072 := by decide
example : «name_slots_for$fuel» (m := Option) 200 32767=some 131072 := by decide
example : «name_slots_for$fuel» (m := Option) 200 32768=some 131072 := by decide
example : «name_slots_for$fuel» (m := Option) 200 32769=some 262144 := by decide
example : «name_slots_for$fuel» (m := Option) 200 65535=some 262144 := by decide
example : «name_slots_for$fuel» (m := Option) 200 65536=some 262144 := by decide
example : «name_slots_for$fuel» (m := Option) 200 65537=some 524288 := by decide
example : «name_slots_for$fuel» (m := Option) 200 131071=some 524288 := by decide
example : «name_slots_for$fuel» (m := Option) 200 131072=some 524288 := by decide
example : «name_slots_for$fuel» (m := Option) 200 131073=some 1048576 := by decide
example : «name_slots_for$fuel» (m := Option) 200 262143=some 1048576 := by decide
example : «name_slots_for$fuel» (m := Option) 200 262144=some 1048576 := by decide
example : «name_slots_for$fuel» (m := Option) 200 262145=some 2097152 := by decide
example : «name_slots_for$fuel» (m := Option) 200 524287=some 2097152 := by decide
example : «name_slots_for$fuel» (m := Option) 200 524288=some 2097152 := by decide
example : «name_slots_for$fuel» (m := Option) 200 524289=some 4194304 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1048575=some 4194304 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1048576=some 4194304 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1048577=some 8388608 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2097151=some 8388608 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2097152=some 8388608 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2097153=some 16777216 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4194303=some 16777216 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4194304=some 16777216 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4194305=some 33554432 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8388607=some 33554432 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8388608=some 33554432 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8388609=some 67108864 := by decide
example : «name_slots_for$fuel» (m := Option) 200 16777215=some 67108864 := by decide
example : «name_slots_for$fuel» (m := Option) 200 16777216=some 67108864 := by decide
example : «name_slots_for$fuel» (m := Option) 200 16777217=some 134217728 := by decide
example : «name_slots_for$fuel» (m := Option) 200 33554431=some 134217728 := by decide
example : «name_slots_for$fuel» (m := Option) 200 33554432=some 134217728 := by decide
example : «name_slots_for$fuel» (m := Option) 200 33554433=some 268435456 := by decide
example : «name_slots_for$fuel» (m := Option) 200 67108863=some 268435456 := by decide
example : «name_slots_for$fuel» (m := Option) 200 67108864=some 268435456 := by decide
example : «name_slots_for$fuel» (m := Option) 200 67108865=some 536870912 := by decide
example : «name_slots_for$fuel» (m := Option) 200 134217727=some 536870912 := by decide
example : «name_slots_for$fuel» (m := Option) 200 134217728=some 536870912 := by decide
example : «name_slots_for$fuel» (m := Option) 200 134217729=some 1073741824 := by decide
example : «name_slots_for$fuel» (m := Option) 200 268435455=some 1073741824 := by decide
example : «name_slots_for$fuel» (m := Option) 200 268435456=some 1073741824 := by decide
example : «name_slots_for$fuel» (m := Option) 200 268435457=some 2147483648 := by decide
example : «name_slots_for$fuel» (m := Option) 200 536870911=some 2147483648 := by decide
example : «name_slots_for$fuel» (m := Option) 200 536870912=some 2147483648 := by decide
example : «name_slots_for$fuel» (m := Option) 200 536870913=some 4294967296 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1073741823=some 4294967296 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1073741824=some 4294967296 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1073741825=some 8589934592 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2147483647=some 8589934592 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2147483648=some 8589934592 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2147483649=some 17179869184 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4294967295=some 17179869184 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4294967296=some 17179869184 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4294967297=some 34359738368 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8589934591=some 34359738368 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8589934592=some 34359738368 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8589934593=some 68719476736 := by decide
example : «name_slots_for$fuel» (m := Option) 200 17179869183=some 68719476736 := by decide
example : «name_slots_for$fuel» (m := Option) 200 17179869184=some 68719476736 := by decide
example : «name_slots_for$fuel» (m := Option) 200 17179869185=some 137438953472 := by decide
example : «name_slots_for$fuel» (m := Option) 200 34359738367=some 137438953472 := by decide
example : «name_slots_for$fuel» (m := Option) 200 34359738368=some 137438953472 := by decide
example : «name_slots_for$fuel» (m := Option) 200 34359738369=some 274877906944 := by decide
example : «name_slots_for$fuel» (m := Option) 200 68719476735=some 274877906944 := by decide
example : «name_slots_for$fuel» (m := Option) 200 68719476736=some 274877906944 := by decide
example : «name_slots_for$fuel» (m := Option) 200 68719476737=some 549755813888 := by decide
example : «name_slots_for$fuel» (m := Option) 200 137438953471=some 549755813888 := by decide
example : «name_slots_for$fuel» (m := Option) 200 137438953472=some 549755813888 := by decide
example : «name_slots_for$fuel» (m := Option) 200 137438953473=some 1099511627776 := by decide
example : «name_slots_for$fuel» (m := Option) 200 274877906943=some 1099511627776 := by decide
example : «name_slots_for$fuel» (m := Option) 200 274877906944=some 1099511627776 := by decide
example : «name_slots_for$fuel» (m := Option) 200 274877906945=some 2199023255552 := by decide
example : «name_slots_for$fuel» (m := Option) 200 549755813887=some 2199023255552 := by decide
example : «name_slots_for$fuel» (m := Option) 200 549755813888=some 2199023255552 := by decide
example : «name_slots_for$fuel» (m := Option) 200 549755813889=some 4398046511104 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1099511627775=some 4398046511104 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1099511627776=some 4398046511104 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1099511627777=some 8796093022208 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2199023255551=some 8796093022208 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2199023255552=some 8796093022208 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2199023255553=some 17592186044416 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4398046511103=some 17592186044416 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4398046511104=some 17592186044416 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4398046511105=some 35184372088832 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8796093022207=some 35184372088832 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8796093022208=some 35184372088832 := by decide
example : «name_slots_for$fuel» (m := Option) 200 8796093022209=some 70368744177664 := by decide
example : «name_slots_for$fuel» (m := Option) 200 17592186044415=some 70368744177664 := by decide
example : «name_slots_for$fuel» (m := Option) 200 17592186044416=some 70368744177664 := by decide
example : «name_slots_for$fuel» (m := Option) 200 17592186044417=some 140737488355328 := by decide
example : «name_slots_for$fuel» (m := Option) 200 35184372088831=some 140737488355328 := by decide
example : «name_slots_for$fuel» (m := Option) 200 35184372088832=some 140737488355328 := by decide
example : «name_slots_for$fuel» (m := Option) 200 35184372088833=some 281474976710656 := by decide
example : «name_slots_for$fuel» (m := Option) 200 70368744177663=some 281474976710656 := by decide
example : «name_slots_for$fuel» (m := Option) 200 70368744177664=some 281474976710656 := by decide
example : «name_slots_for$fuel» (m := Option) 200 70368744177665=some 562949953421312 := by decide
example : «name_slots_for$fuel» (m := Option) 200 140737488355327=some 562949953421312 := by decide
example : «name_slots_for$fuel» (m := Option) 200 140737488355328=some 562949953421312 := by decide
example : «name_slots_for$fuel» (m := Option) 200 140737488355329=some 1125899906842624 := by decide
example : «name_slots_for$fuel» (m := Option) 200 281474976710655=some 1125899906842624 := by decide
example : «name_slots_for$fuel» (m := Option) 200 281474976710656=some 1125899906842624 := by decide
example : «name_slots_for$fuel» (m := Option) 200 281474976710657=some 2251799813685248 := by decide
example : «name_slots_for$fuel» (m := Option) 200 562949953421311=some 2251799813685248 := by decide
example : «name_slots_for$fuel» (m := Option) 200 562949953421312=some 2251799813685248 := by decide
example : «name_slots_for$fuel» (m := Option) 200 562949953421313=some 4503599627370496 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1125899906842623=some 4503599627370496 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1125899906842624=some 4503599627370496 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1125899906842625=some 9007199254740992 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2251799813685247=some 9007199254740992 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2251799813685248=some 9007199254740992 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2251799813685249=some 18014398509481984 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4503599627370495=some 18014398509481984 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4503599627370496=some 18014398509481984 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4503599627370497=some 36028797018963968 := by decide
example : «name_slots_for$fuel» (m := Option) 200 9007199254740991=some 36028797018963968 := by decide
example : «name_slots_for$fuel» (m := Option) 200 9007199254740992=some 36028797018963968 := by decide
example : «name_slots_for$fuel» (m := Option) 200 9007199254740993=some 72057594037927936 := by decide
example : «name_slots_for$fuel» (m := Option) 200 18014398509481983=some 72057594037927936 := by decide
example : «name_slots_for$fuel» (m := Option) 200 18014398509481984=some 72057594037927936 := by decide
example : «name_slots_for$fuel» (m := Option) 200 18014398509481985=some 144115188075855872 := by decide
example : «name_slots_for$fuel» (m := Option) 200 36028797018963967=some 144115188075855872 := by decide
example : «name_slots_for$fuel» (m := Option) 200 36028797018963968=some 144115188075855872 := by decide
example : «name_slots_for$fuel» (m := Option) 200 36028797018963969=some 288230376151711744 := by decide
example : «name_slots_for$fuel» (m := Option) 200 72057594037927935=some 288230376151711744 := by decide
example : «name_slots_for$fuel» (m := Option) 200 72057594037927936=some 288230376151711744 := by decide
example : «name_slots_for$fuel» (m := Option) 200 72057594037927937=some 576460752303423488 := by decide
example : «name_slots_for$fuel» (m := Option) 200 144115188075855871=some 576460752303423488 := by decide
example : «name_slots_for$fuel» (m := Option) 200 144115188075855872=some 576460752303423488 := by decide
example : «name_slots_for$fuel» (m := Option) 200 144115188075855873=some 1152921504606846976 := by decide
example : «name_slots_for$fuel» (m := Option) 200 288230376151711743=some 1152921504606846976 := by decide
example : «name_slots_for$fuel» (m := Option) 200 288230376151711744=some 1152921504606846976 := by decide
example : «name_slots_for$fuel» (m := Option) 200 288230376151711745=some 2305843009213693952 := by decide
example : «name_slots_for$fuel» (m := Option) 200 576460752303423487=some 2305843009213693952 := by decide
example : «name_slots_for$fuel» (m := Option) 200 576460752303423488=some 2305843009213693952 := by decide
example : «name_slots_for$fuel» (m := Option) 200 576460752303423489=some 4611686018427387904 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1152921504606846975=some 4611686018427387904 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1152921504606846976=some 4611686018427387904 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1152921504606846977=some 9223372036854775808 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2305843009213693951=some 9223372036854775808 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2305843009213693952=some 9223372036854775808 := by decide
example : «name_slots_for$fuel» (m := Option) 200 0=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 2=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1022=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1023=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1024=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 1025=some 8192 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4611686018427387904=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 4611686018427388928=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 9223372036854775808=some 4096 := by decide
example : «name_slots_for$fuel» (m := Option) 200 9223372036854776833=some 8192 := by decide

example : «name_slots_for$fuel» (m := Option) 158 2305843009213693952 = some 9223372036854775808 := by decide
example : «name_slots_for$fuel» (m := Option) 157 2305843009213693952 = none := by decide
example : «name_slots_for$fuel» (m := Option) 158 2305843009213693951 = some 9223372036854775808 := by decide
example : «name_slots_for$fuel» (m := Option) 157 2305843009213693951 = none := by decide

#print axioms entry_exact
#print axioms stop_exact
#print axioms step_exact
#print axioms pow_mono
#print axioms pow_next
#print axioms rank64
#print axioms count_rank
#print axioms doubled_rank
#print axioms power_rank
#print axioms double_power
#print axioms threshold_order
#print axioms loop_complete
#print axioms caller_clamp_bound
#print axioms name_slots_complete
#print axioms minimal_unique
#print axioms adequate_half
end Vesper.CheckNameSlotsProof
