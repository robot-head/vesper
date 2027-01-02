import WasmUlebExtract
namespace Vesper.WasmUlebProof
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def low (v : UInt64) : UInt8 := UInt8.ofInt (Int.ofNat (v &&& 127).toNat)
theorem low_nat (v : UInt64) : (low v).toNat = v.toNat % 128 := by
  have h : (v &&& 127).toNat = v.toNat % 128 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 7
  simp [low, UInt8.ofInt, h]
  omega

theorem cont_nat (v : UInt64) : (low v ||| 128).toNat = v.toNat % 128 + 128 := by
  rw [UInt8.toNat_or, low_nat]
  exact Nat.or_two_pow_eq_add_of_lt (n := 7) (Nat.mod_lt _ (by decide))

theorem shr_nat (v : UInt64) : (v >>> (7:UInt64)).toNat = v.toNat / 128 := by
  change (v.toBitVec >>> (7:Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

def digits : Nat → UInt64 → Array UInt8
  | 0, _ => #[]
  | n+1, v => if (v >>> (7:UInt64)) = 0 then #[low v]
    else #[low v ||| 128] ++ digits n ((v >>> (7:UInt64)))


def decode : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat % 128 + 128 * decode bs

theorem digits_value (n : Nat) (v : UInt64) (h : v.toNat < 128^(n+1)) :
    decode (digits (n+1) v).toList = v.toNat := by
  induction n generalizing v with
  | zero =>
    have hz : (v >>> (7:UInt64)) = 0 := by
      apply UInt64.toNat_inj.mp
      rw [shr_nat]
      simp at h
      simp [Nat.div_eq_of_lt h]
    simp [digits, hz, decode, low_nat]
    simp at h
    exact h
  | succ n ih =>
    by_cases hz : (v >>> (7:UInt64)) = 0
    · have hdiv : v.toNat / 128 = 0 := by simpa [hz] using (shr_nat v).symm
      simp [digits, hz, decode, low_nat]
      omega
    · have hnext : ((v >>> (7:UInt64))).toNat < 128^(n+1) := by
        rw [shr_nat, Nat.div_lt_iff_lt_mul (by decide)]
        rw [Nat.pow_succ] at h
        exact h
      have hv := ih ((v >>> (7:UInt64))) hnext
      change decode (digits (n+1+1) v).toList = _
      rw [digits]
      simp only [hz, ite_false, Array.toList_append, List.singleton_append, decode, cont_nat]
      rw [hv, shr_nat]
      omega

theorem digits_length (n : Nat) (v : UInt64) :
    (digits (n+1) v).size ≤ n+1 ∧ 0 < (digits (n+1) v).size := by
  induction n generalizing v with
  | zero => simp [digits]; split <;> simp
  | succ n ih =>
    rw [digits]
    split
    · simp
    · have h := ih ((v >>> (7:UInt64)))
      simp only [Array.size_append, Array.size_singleton]
      omega



theorem shift_zero_iff (v : UInt64) :
    v >>> (7:UInt64)=0 ↔ v.toNat<128 := by
  rw [←UInt64.toNat_inj,shr_nat]
  change v.toNat/128=0 ↔ _
  omega

theorem step_bound (v : UInt64) (k : Nat) (h:v.toNat<128^(k+1)) :
    (v >>> (7:UInt64)).toNat<128^k := by
  rw [shr_nat,Nat.div_lt_iff_lt_mul (by decide)]
  rw [Nat.pow_succ] at h
  exact h

theorem minimal_digits (k : Nat) (v : UInt64) (h:v.toNat<128^(k+1)) :
    let len:=(digits (k+1) v).size
    0<len ∧ len≤k+1 ∧ v.toNat<128^len ∧
      (1<len → 128^(len-1)≤v.toNat) := by
  induction k generalizing v with
  | zero =>
    have hz := (shift_zero_iff v).mpr (by simpa using h)
    simp [digits,hz]
    exact h
  | succ k ih =>
    by_cases hz:v >>> (7:UInt64)=0
    · have hv: v.toNat<128 := (shift_zero_iff v).mp hz
      simp [digits,hz,hv]
    · let next := v >>> (7:UInt64)
      obtain ⟨hp,hb,hu,hl⟩:=ih next (step_bound v (k+1) h)
      let n:=(digits (k+1) next).size
      have hr:next.toNat=v.toNat/128:=shr_nat v
      have hpos:0<next.toNat := by
        have hn:next.toNat≠0 := by
          intro hh
          exact hz (UInt64.toNat_inj.mp hh)
        omega
      change 0<(digits (k+1+1) v).size ∧ _ 
      rw [digits]
      simp only [hz,ite_false,Array.size_append,Array.size_singleton]
      change 0<1+n ∧ 1+n≤k+1+1 ∧ v.toNat<128^(1+n) ∧
        (1<1+n → 128^(1+n-1)≤v.toNat)
      refine ⟨by omega,by omega,?_,?_⟩
      · rw [show 1+n=n+1 by omega,Nat.pow_succ]
        change next.toNat<128^n at hu
        omega
      · intro _
        rw [show 1+n-1=n by omega]
        have hn0:1≤n:=by omega
        have lower:128^(n-1)≤next.toNat := by
          by_cases he:n=1
          · simpa [he] using (show 1≤next.toNat by omega)
          · exact hl (by omega)
        have hpow:128^n=128^(n-1)*128 := by
          rw [←Nat.pow_succ]
          congr 1
          omega
        rw [hpow]
        omega

def groups : Nat → UInt64 → Nat
  | 0, _ => 0
  | k+1, v => if v=0 then 0 else 1+groups k (v >>> (7:UInt64))

theorem groups_bound (k : Nat) (v : UInt64) : groups k v≤k := by
  induction k generalizing v with
  | zero => simp [groups]
  | succ k ih =>
    rw [groups]
    split
    · omega
    · have h:=ih (v >>> (7:UInt64))
      omega

theorem groups_zero (k : Nat) : groups k 0=0 := by
  cases k <;> simp [groups]

theorem digits_groups (k : Nat) (v : UInt64) :
    (digits (k+1) v).size = 1+groups k (v >>> (7:UInt64)) := by
  induction k generalizing v with
  | zero => simp [digits,groups]; split <;> simp
  | succ k ih =>
    by_cases hz:v >>> (7:UInt64)=0
    · simp [digits,hz,groups]
    · rw [digits]
      simp only [hz,ite_false,Array.size_append,Array.size_singleton,ih,groups]
      

theorem groups_step (k : Nat) (v : UInt64) (h:v≠0) :
    groups (k+1) v=1+groups k (v >>> (7:UInt64)) := by simp [groups,h]

theorem one_more_rank (n : UInt64) (h:n.toNat+1<2^64) : (n+1).toNat=n.toNat+1 := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem count_roundtrip (n : UInt64) : UInt64.ofNat n.toNat=n := by
  rw [←UInt64.toNat_inj,UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt n.toNat_lt

theorem shift_constant : UInt64.ofInt ((Int.ofNat (7:UInt32).toNat)%64)=7 := by decide

theorem ofInt7 : UInt64.ofInt 7=7 := by decide

theorem size_stop (fuel : Nat) (size value : UInt64) :
    «$block_uleb_size_5$fuel» (m := Option) (fuel+3) size 0 value=some size := by rfl

theorem size_step (fuel : Nat) (size rest value : UInt64) (h:rest≠0) :
    «$block_uleb_size_5$fuel» (m := Option) (fuel+3) size rest value =
      «$block_uleb_size_5$fuel» (m := Option) fuel (size+1) (rest >>> (7:UInt64)) value := by
  simp [«$block_uleb_size_5$fuel»,«$block_uleb_size_8$fuel»,«$block_uleb_size_9$fuel»,h,ofInt7]

theorem size_loop (k extra : Nat) (rest size value : UInt64)
    (h:rest.toNat<128^k) (hs:size.toNat+k<2^64) :
    «$block_uleb_size_5$fuel» (m := Option) (extra+3*k+3) size rest value =
      some (UInt64.ofNat (size.toNat+groups k rest)) := by
  induction k generalizing rest size with
  | zero =>
    have hz:rest=0 := by
      rw [←UInt64.toNat_inj]
      simp at h
      change rest.toNat=0
      omega
    subst rest
    simpa [groups,count_roundtrip] using size_stop extra size value
  | succ k ih =>
    by_cases hz:rest=0
    · subst rest
      simpa [groups,count_roundtrip] using size_stop (extra+3*(k+1)) size value
    · rw [show extra+3*(k+1)+3=(extra+3*k+3)+3 by omega,size_step _ _ _ _ hz]
      have hinc:=one_more_rank size (by omega)
      rw [ih (rest >>> (7:UInt64)) (size+1) (step_bound rest k h) (by rw [hinc]; omega),hinc,groups_step _ _ hz]
      congr 2
      omega

theorem emit_stop (fuel : Nat) (v : UInt64) (buf : Array UInt8) (h:v >>> (7:UInt64)=0) :
    «$block_uleb_5$fuel» (m := Option) (fuel+3) v buf=some ((),buf.push (low v)) := by
  simp [«$block_uleb_5$fuel»,low,ofInt7,h]

theorem emit_step (fuel : Nat) (v : UInt64) (buf : Array UInt8) (h:v >>> (7:UInt64)≠0) :
    «$block_uleb_5$fuel» (m := Option) (fuel+3) v buf =
      «$block_uleb_5$fuel» (m := Option) fuel (v >>> (7:UInt64)) (buf.push (low v ||| 128)) := by
  simp [«$block_uleb_5$fuel»,«$block_uleb_8$fuel»,«$block_uleb_9$fuel»,low,ofInt7,h]

theorem emit_loop (k extra : Nat) (v : UInt64) (buf : Array UInt8)
    (h:v.toNat<128^(k+1)) :
    «$block_uleb_5$fuel» (m := Option) (extra+3+3*k) v buf =
      some ((),buf ++ digits (k+1) v) := by
  induction k generalizing v buf with
  | zero =>
    have hz := (shift_zero_iff v).mpr (by simpa using h)
    rw [show extra+3+3*0=extra+3 by omega,emit_stop _ _ _ hz]
    simp [digits,hz]
  | succ k ih =>
    rw [show extra+3+3*(k+1)=(extra+3+3*k)+3 by omega]
    by_cases hz:v >>> (7:UInt64)=0
    · rw [emit_stop _ _ _ hz]
      simp [digits,hz]
    · rw [emit_step _ _ _ hz,ih _ _ (step_bound v (k+1) h)]
      rw [show digits (k+1+1) v = #[low v ||| 128] ++ digits (k+1) (v >>> (7:UInt64)) by simp only [digits,hz,ite_false]]
      simp [Array.append_assoc]

theorem fast_low (v : UInt64) (h:v.toNat<128) :
    UInt8.ofInt (Int.ofNat v.toNat)=low v := by
  rw [←UInt8.toNat_inj, low_nat, Nat.mod_eq_of_lt h]
  simp [UInt8.ofInt]
  omega

theorem encode_exact (extra : Nat) (v : UInt64) (buf : Array UInt8) :
    «uleb$fuel» (m := Option) (extra+34) buf v=some ((),buf++digits 10 v) := by
  have hv:=v.toNat_lt
  have h:v.toNat<128^10:=by omega
  rw [show extra+34=(extra+3+3*9)+4 by omega]
  by_cases hs:v.toNat<128
  · have hz: v >>> (7:UInt64)=0:=(shift_zero_iff v).mpr hs
    have hg:v<128:=UInt64.lt_iff_toNat_lt.mpr hs
    simp [«uleb$fuel»,hg,digits,hz]
    exact congrArg buf.push (fast_low v hs)
  · have hg:¬v<128:=fun hh=>hs (UInt64.lt_iff_toNat_lt.mp hh)
    simp [«uleb$fuel»,hg]
    exact emit_loop 9 extra v buf h

theorem declared_exact (extra : Nat) (v : UInt64) :
    «uleb_size$fuel» (m := Option) (extra+34) v=some (UInt64.ofNat (digits 10 v).size) := by
  have hv:=v.toNat_lt
  have h:v.toNat<128^10:=by omega
  rw [show extra+34=(extra+3*9+3)+4 by omega]
  by_cases hs:v.toNat<128
  · have hz: v >>> (7:UInt64)=0:=(shift_zero_iff v).mpr hs
    have hg:v<128:=UInt64.lt_iff_toNat_lt.mpr hs
    simp [«uleb_size$fuel»,hg,digits,hz]
  · have hg:¬v<128:=fun hh=>hs (UInt64.lt_iff_toNat_lt.mp hh)
    simp [«uleb_size$fuel»,hg,ofInt7]
    rw [digits_groups]
    simpa using size_loop 9 extra (v >>> (7:UInt64)) 1 v (step_bound v 9 h) (by decide)

theorem size_encoded_agree (extra : Nat) (v : UInt64) (buf : Array UInt8) :
    ∃ size : UInt64, ∃ result : Array UInt8,
      «uleb$fuel» (m := Option) (extra+34) buf v=some ((),result) ∧
      «uleb_size$fuel» (m := Option) (extra+34) v=some size ∧
      result.size=buf.size+size.toNat := by
  refine ⟨UInt64.ofNat (digits 10 v).size,buf++digits 10 v,encode_exact extra v buf,declared_exact extra v,?_⟩
  have hb:=digits_length 9 v
  change (digits 10 v).size≤10 ∧ 0<(digits 10 v).size at hb
  rw [Array.size_append,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : (digits 10 v).size<2^64)]

theorem reconstruction (v : UInt64) :
    decode (digits 10 v).toList=v.toNat := by
  have h:=v.toNat_lt
  exact digits_value 9 v (by omega)

theorem canonical_size (v : UInt64) :
    let len:=(digits 10 v).size
    1≤len ∧ len≤10 ∧ v.toNat<128^len ∧ (1<len → 128^(len-1)≤v.toNat) := by
  have h:=v.toNat_lt
  exact minimal_digits 9 v (by omega)

example : «uleb_size$fuel» (m := Option) 50 0=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 0=some ((),#[17,42,0]) := by decide
example : «uleb_size$fuel» (m := Option) 50 1=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 1=some ((),#[17,42,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 2=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 2=some ((),#[17,42,2]) := by decide
example : «uleb_size$fuel» (m := Option) 50 63=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 63=some ((),#[17,42,63]) := by decide
example : «uleb_size$fuel» (m := Option) 50 64=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 64=some ((),#[17,42,64]) := by decide
example : «uleb_size$fuel» (m := Option) 50 127=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 127=some ((),#[17,42,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 128=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 128=some ((),#[17,42,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 129=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 129=some ((),#[17,42,129,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 255=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 255=some ((),#[17,42,255,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 256=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 256=some ((),#[17,42,128,2]) := by decide
example : «uleb_size$fuel» (m := Option) 50 18446744073709551615=some 10 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 18446744073709551615=some ((),#[17,42,255,255,255,255,255,255,255,255,255,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 126=some 1 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 126=some ((),#[17,42,126]) := by decide
example : «uleb_size$fuel» (m := Option) 50 130=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 130=some ((),#[17,42,130,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 16382=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 16382=some ((),#[17,42,254,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 16383=some 2 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 16383=some ((),#[17,42,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 16384=some 3 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 16384=some ((),#[17,42,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 16385=some 3 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 16385=some ((),#[17,42,129,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 16386=some 3 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 16386=some ((),#[17,42,130,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 2097150=some 3 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 2097150=some ((),#[17,42,254,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 2097151=some 3 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 2097151=some ((),#[17,42,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 2097152=some 4 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 2097152=some ((),#[17,42,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 2097153=some 4 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 2097153=some ((),#[17,42,129,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 2097154=some 4 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 2097154=some ((),#[17,42,130,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 268435454=some 4 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 268435454=some ((),#[17,42,254,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 268435455=some 4 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 268435455=some ((),#[17,42,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 268435456=some 5 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 268435456=some ((),#[17,42,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 268435457=some 5 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 268435457=some ((),#[17,42,129,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 268435458=some 5 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 268435458=some ((),#[17,42,130,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 34359738366=some 5 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 34359738366=some ((),#[17,42,254,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 34359738367=some 5 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 34359738367=some ((),#[17,42,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 34359738368=some 6 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 34359738368=some ((),#[17,42,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 34359738369=some 6 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 34359738369=some ((),#[17,42,129,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 34359738370=some 6 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 34359738370=some ((),#[17,42,130,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 4398046511102=some 6 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 4398046511102=some ((),#[17,42,254,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 4398046511103=some 6 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 4398046511103=some ((),#[17,42,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 4398046511104=some 7 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 4398046511104=some ((),#[17,42,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 4398046511105=some 7 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 4398046511105=some ((),#[17,42,129,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 4398046511106=some 7 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 4398046511106=some ((),#[17,42,130,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 562949953421310=some 7 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 562949953421310=some ((),#[17,42,254,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 562949953421311=some 7 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 562949953421311=some ((),#[17,42,255,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 562949953421312=some 8 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 562949953421312=some ((),#[17,42,128,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 562949953421313=some 8 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 562949953421313=some ((),#[17,42,129,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 562949953421314=some 8 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 562949953421314=some ((),#[17,42,130,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 72057594037927934=some 8 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 72057594037927934=some ((),#[17,42,254,255,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 72057594037927935=some 8 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 72057594037927935=some ((),#[17,42,255,255,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 72057594037927936=some 9 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 72057594037927936=some ((),#[17,42,128,128,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 72057594037927937=some 9 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 72057594037927937=some ((),#[17,42,129,128,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 72057594037927938=some 9 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 72057594037927938=some ((),#[17,42,130,128,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 9223372036854775806=some 9 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 9223372036854775806=some ((),#[17,42,254,255,255,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 9223372036854775807=some 9 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 9223372036854775807=some ((),#[17,42,255,255,255,255,255,255,255,255,127]) := by decide
example : «uleb_size$fuel» (m := Option) 50 9223372036854775808=some 10 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 9223372036854775808=some ((),#[17,42,128,128,128,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 9223372036854775809=some 10 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 9223372036854775809=some ((),#[17,42,129,128,128,128,128,128,128,128,128,1]) := by decide
example : «uleb_size$fuel» (m := Option) 50 9223372036854775810=some 10 := by decide
example : «uleb$fuel» (m := Option) 50 #[17,42] 9223372036854775810=some ((),#[17,42,130,128,128,128,128,128,128,128,128,1]) := by decide

-- Exact fuel boundary for each genuine worst-case route and fast case.
example : «uleb$fuel» (m := Option) 34 #[17,42] 18446744073709551615=some ((),#[17,42,255,255,255,255,255,255,255,255,255,1]) := by decide
example : «uleb$fuel» (m := Option) 33 #[17,42] 18446744073709551615=none := by decide
example : «uleb_size$fuel» (m := Option) 34 18446744073709551615=some 10 := by decide
example : «uleb_size$fuel» (m := Option) 33 18446744073709551615=none := by decide
example : «uleb$fuel» (m := Option) 3 #[17,42] 127=some ((),#[17,42,127]) := by decide
example : «uleb_size$fuel» (m := Option) 3 127=some 1 := by decide
example : «uleb$fuel» (m := Option) 2 #[17,42] 127=none := by decide
example : «uleb_size$fuel» (m := Option) 2 127=none := by decide

#print axioms low_nat
#print axioms cont_nat
#print axioms shr_nat
#print axioms digits_value
#print axioms digits_length
#print axioms shift_zero_iff
#print axioms step_bound
#print axioms minimal_digits
#print axioms groups_bound
#print axioms groups_zero
#print axioms digits_groups
#print axioms groups_step
#print axioms one_more_rank
#print axioms count_roundtrip
#print axioms shift_constant
#print axioms ofInt7
#print axioms size_stop
#print axioms size_step
#print axioms emit_stop
#print axioms emit_step
#print axioms size_loop
#print axioms fast_low
#print axioms emit_loop
#print axioms encode_exact
#print axioms declared_exact
#print axioms size_encoded_agree
#print axioms reconstruction
#print axioms canonical_size
end Vesper.WasmUlebProof
