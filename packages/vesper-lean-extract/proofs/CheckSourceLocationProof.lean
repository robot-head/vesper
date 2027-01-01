import CheckSourceLocationExtract

namespace Vesper.CheckSourceLocationProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000


theorem power_mask_factor (k : Nat) (h:k≤32) :
    (2^32-1)-(2^k-1)=2^k*(2^(32-k)-1) := by
  have hp : (2:Nat)^k≤2^32 := Nat.pow_le_pow_right (by decide) h
  have hprod : (2:Nat)^k*2^(32-k)=2^32 := by
    rw [←Nat.pow_add,show k+(32-k)=32 by omega]
  rw [Nat.mul_sub,Nat.mul_one,hprod]
  have hpos := Nat.two_pow_pos k
  change 2^32 - 1 - (2^k - 1) = 2^32 - 2^k
  omega

theorem high_mask_rank (x k : Nat) (hk:k≤32) (hx:x<2^32) :
    x &&& ((2^32-1)-(2^k-1))=2^k*(x/2^k) := by
  have hfac:=power_mask_factor k hk
  have hp:=Nat.two_pow_pos k
  have hq:x/2^k<2^(32-k) := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [←Nat.pow_add,show 32-k+k=32 by omega]
    exact hx
  let mask:Nat:=(2^32-1)-(2^k-1)
  have hmod:mask%2^k=0 := by
    change ((2^32-1)-(2^k-1))%2^k=0
    rw [hfac,Nat.mul_mod_right]
  have hdiv:mask/2^k=2^(32-k)-1 := by
    change ((2^32-1)-(2^k-1))/2^k=_
    rw [hfac,Nat.mul_div_cancel_left _ hp]
  have low:(x &&& mask)%2^k=0 := by rw [Nat.and_mod_two_pow,hmod,Nat.and_zero]
  have high:(x &&& mask)/2^k=x/2^k := by
    rw [Nat.and_div_two_pow,hdiv,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hq]
  have hc:=Nat.mod_add_div (x &&& mask) (2^k)
  rw [low,high,Nat.zero_add] at hc
  exact hc.symm


theorem high_rank (x : UInt32) :
    (x &&& (2147483648:UInt32)).toNat = 2147483648 * (x.toNat / 2147483648) := by
  rw [UInt32.toNat_and]
  change x.toNat &&& ((2^32-1)-(2^31-1)) = 2^31*(x.toNat/2^31)
  exact high_mask_rank x.toNat 31 (by decide) x.toNat_lt

theorem low_rank (x : UInt32) :
    (x &&& (2147483647:UInt32)).toNat = x.toNat % 2147483648 := by
  rw [UInt32.toNat_and]
  change x.toNat &&& (2^31-1) = x.toNat % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem high_zero (x : UInt32) :
    (x &&& (2147483648:UInt32)) = 0 ↔ x.toNat < 2147483648 := by
  rw [←UInt32.toNat_inj,high_rank]
  change 2147483648*(x.toNat/2147483648)=0 ↔ x.toNat<2147483648
  omega

theorem none_rank (x : UInt32) :
    x=(4294967295:UInt32) ↔ x.toNat=4294967295 := by
  rw [←UInt32.toNat_inj]
  rfl

theorem flag_exact (x : UInt32) :
    srcloc_is_realtime x = true ↔ 2147483648 ≤ x.toNat ∧ x.toNat < 4294967295 := by
  have hx := x.toNat_lt
  by_cases hn : x=(4294967295:UInt32)
  · have hnr := (none_rank x).mp hn
    simp [srcloc_is_realtime,Id.run,pure,hn,hnr]
  · have hnr : x.toNat≠4294967295 := fun ht => hn ((none_rank x).mpr ht)
    by_cases hb : (x &&& (2147483648:UInt32)) = 0
    · have hbr := (high_zero x).mp hb
      simp [srcloc_is_realtime,Id.run,pure,hn,hb]
      omega
    · have hbr : ¬x.toNat<2147483648 := fun ht => hb ((high_zero x).mpr ht)
      simp [srcloc_is_realtime,Id.run,pure,hn,hb]
      omega

theorem flag_false (x : UInt32) :
    srcloc_is_realtime x=false ↔ x.toNat<2147483648 ∨ x.toNat=4294967295 := by
  have hx := x.toNat_lt
  have he := flag_exact x
  cases h:srcloc_is_realtime x <;> simp_all <;> omega

theorem source_route (x : UInt32) :
    srcloc_source x =
      if srcloc_is_realtime x then
        if (x &&& (2147483647:UInt32))=(2147483646:UInt32)
        then (4294967295:UInt32) else x &&& (2147483647:UInt32)
      else x := by
  cases h:srcloc_is_realtime x <;> simp [srcloc_source,Id.run,pure,h]

theorem source_rank (x : UInt32) :
    (srcloc_source x).toNat =
      if 2147483648≤x.toNat ∧ x.toNat<4294967295 then
        if x.toNat%2147483648=2147483646 then 4294967295 else x.toNat%2147483648
      else x.toNat := by
  rw [source_route]
  by_cases hf:srcloc_is_realtime x=true
  · have h := (flag_exact x).mp hf
    by_cases hm:(x &&& (2147483647:UInt32))=(2147483646:UInt32)
    · have he:=congrArg UInt32.toNat hm
      rw [low_rank] at he
      change x.toNat%2147483648=2147483646 at he
      simp [hf,h,hm,he]
    · have he : x.toNat%2147483648≠2147483646 := by
        intro hex
        apply hm
        apply UInt32.toNat_inj.mp
        rw [low_rank,hex]
        rfl
      simp [hf,h,hm,he]
      exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  · have hfalse:srcloc_is_realtime x=false := by cases h:srcloc_is_realtime x <;> simp_all
    have hn : ¬(2147483648≤x.toNat ∧ x.toNat<4294967295) := fun ht=>hf ((flag_exact x).mpr ht)
    simp [hfalse,hn]

theorem plain_unchanged (x : UInt32) (h:x.toNat<2147483648) :
    srcloc_source x=x := by
  apply UInt32.toNat_inj.mp
  rw [source_rank]
  simp [show ¬(2147483648≤x.toNat) by omega]

theorem tagged_known (x : UInt32) (h:2147483648≤x.toNat) (hn:x.toNat<4294967295)
    (hu:x.toNat≠4294967294) :
    (srcloc_source x).toNat = x.toNat-2147483648 := by
  have hb := Nat.mod_add_div x.toNat 2147483648
  have hm := Nat.mod_lt x.toNat (by decide : 0<2147483648)
  have hd : x.toNat/2147483648=1 := by omega
  rw [hd] at hb
  have he : x.toNat%2147483648=x.toNat-2147483648 := by omega
  have hu' : x.toNat%2147483648≠2147483646 := by omega
  rw [source_rank,ite_eq_left ⟨h,hn⟩,ite_eq_right hu',he]

theorem tagged_unknown (x : UInt32) (h:x.toNat=4294967294) :
    srcloc_is_realtime x=true ∧ (srcloc_source x).toNat=4294967295 := by
  constructor
  · apply (flag_exact x).mpr
    rw [h]
    decide
  · rw [source_rank,h]
    decide

theorem absent_preserved :
    srcloc_is_realtime 4294967295=false ∧ srcloc_source 4294967295=4294967295 := by decide

theorem source_unflagged (x : UInt32) :
    (srcloc_source x).toNat < 2147483648 ∨ (srcloc_source x).toNat=4294967295 := by
  rw [source_rank]
  have hx := x.toNat_lt
  have hm := Nat.mod_lt x.toNat (by decide : 0<2147483648)
  split
  · split <;> omega
  · omega

theorem source_flag_cleared (x : UInt32) :
    srcloc_is_realtime (srcloc_source x)=false :=
  (flag_false _).mpr (source_unflagged x)

theorem source_idempotent (x : UInt32) :
    srcloc_source (srcloc_source x)=srcloc_source x := by
  rw [source_route,source_flag_cleared]
  rfl

theorem absent_iff (x : UInt32) :
    (srcloc_source x).toNat=4294967295 ↔ x.toNat=4294967294 ∨ x.toNat=4294967295 := by
  have hx := x.toNat_lt
  by_cases h0 : x.toNat<2147483648
  · rw [plain_unchanged x h0]
    omega
  · by_cases h1 : x.toNat=4294967294
    · simp [tagged_unknown x h1,h1]
    · by_cases h2 : x.toNat=4294967295
      · have he := (none_rank x).mpr h2
        rw [he]
        decide
      · rw [tagged_known x (by omega) (by omega) h1]
        omega

theorem known_roundtrip (p : UInt32) (h:p.toNat<2147483646) :
    srcloc_is_realtime (p+2147483648)=true ∧ srcloc_source (p+2147483648)=p := by
  have hp : (p+2147483648).toNat=p.toNat+2147483648 := by
    rw [UInt32.toNat_add]
    change (p.toNat+2147483648)%4294967296=p.toNat+2147483648
    apply Nat.mod_eq_of_lt
    omega
  constructor
  · exact (flag_exact _).mpr (by rw [hp]; omega)
  · apply UInt32.toNat_inj.mp
    rw [tagged_known _ (by rw [hp]; omega) (by rw [hp]; omega) (by rw [hp]; omega),hp]
    omega

theorem plain_unknown_not_sentinel :
    srcloc_is_realtime 2147483646=false ∧ srcloc_source 2147483646=2147483646 := by decide

theorem last_plain_not_sentinel :
    srcloc_is_realtime 2147483647=false ∧ srcloc_source 2147483647=2147483647 := by decide

-- Actual emitted source-location controls
example : srcloc_is_realtime 0 = false := by decide
example : srcloc_source 0 = 0 := by decide
example : srcloc_source (srcloc_source 0) = 0 := by decide
example : srcloc_is_realtime 1 = false := by decide
example : srcloc_source 1 = 1 := by decide
example : srcloc_source (srcloc_source 1) = 1 := by decide
example : srcloc_is_realtime 2 = false := by decide
example : srcloc_source 2 = 2 := by decide
example : srcloc_source (srcloc_source 2) = 2 := by decide
example : srcloc_is_realtime 3 = false := by decide
example : srcloc_source 3 = 3 := by decide
example : srcloc_source (srcloc_source 3) = 3 := by decide
example : srcloc_is_realtime 2147483645 = false := by decide
example : srcloc_source 2147483645 = 2147483645 := by decide
example : srcloc_source (srcloc_source 2147483645) = 2147483645 := by decide
example : srcloc_is_realtime 2147483646 = false := by decide
example : srcloc_source 2147483646 = 2147483646 := by decide
example : srcloc_source (srcloc_source 2147483646) = 2147483646 := by decide
example : srcloc_is_realtime 2147483647 = false := by decide
example : srcloc_source 2147483647 = 2147483647 := by decide
example : srcloc_source (srcloc_source 2147483647) = 2147483647 := by decide
example : srcloc_is_realtime 2147483648 = true := by decide
example : srcloc_source 2147483648 = 0 := by decide
example : srcloc_source (srcloc_source 2147483648) = 0 := by decide
example : srcloc_is_realtime 2147483649 = true := by decide
example : srcloc_source 2147483649 = 1 := by decide
example : srcloc_source (srcloc_source 2147483649) = 1 := by decide
example : srcloc_is_realtime 2147483650 = true := by decide
example : srcloc_source 2147483650 = 2 := by decide
example : srcloc_source (srcloc_source 2147483650) = 2 := by decide
example : srcloc_is_realtime 4294967293 = true := by decide
example : srcloc_source 4294967293 = 2147483645 := by decide
example : srcloc_source (srcloc_source 4294967293) = 2147483645 := by decide
example : srcloc_is_realtime 4294967294 = true := by decide
example : srcloc_source 4294967294 = 4294967295 := by decide
example : srcloc_source (srcloc_source 4294967294) = 4294967295 := by decide
example : srcloc_is_realtime 4294967295 = false := by decide
example : srcloc_source 4294967295 = 4294967295 := by decide
example : srcloc_source (srcloc_source 4294967295) = 4294967295 := by decide
example : srcloc_is_realtime 2654435761 = true := by decide
example : srcloc_source 2654435761 = 506952113 := by decide
example : srcloc_source (srcloc_source 2654435761) = 506952113 := by decide
example : srcloc_is_realtime 506952113 = false := by decide
example : srcloc_source 506952113 = 506952113 := by decide
example : srcloc_source (srcloc_source 506952113) = 506952113 := by decide
example : srcloc_is_realtime 1013904226 = false := by decide
example : srcloc_source 1013904226 = 1013904226 := by decide
example : srcloc_source (srcloc_source 1013904226) = 1013904226 := by decide
example : srcloc_is_realtime 3161387874 = true := by decide
example : srcloc_source 3161387874 = 1013904226 := by decide
example : srcloc_source (srcloc_source 3161387874) = 1013904226 := by decide
example : srcloc_is_realtime 3668339987 = true := by decide
example : srcloc_source 3668339987 = 1520856339 := by decide
example : srcloc_source (srcloc_source 3668339987) = 1520856339 := by decide
example : srcloc_is_realtime 1520856339 = false := by decide
example : srcloc_source 1520856339 = 1520856339 := by decide
example : srcloc_source (srcloc_source 1520856339) = 1520856339 := by decide
example : srcloc_is_realtime 2027808452 = false := by decide
example : srcloc_source 2027808452 = 2027808452 := by decide
example : srcloc_source (srcloc_source 2027808452) = 2027808452 := by decide
example : srcloc_is_realtime 4175292100 = true := by decide
example : srcloc_source 4175292100 = 2027808452 := by decide
example : srcloc_source (srcloc_source 4175292100) = 2027808452 := by decide
example : srcloc_is_realtime 387276917 = false := by decide
example : srcloc_source 387276917 = 387276917 := by decide
example : srcloc_source (srcloc_source 387276917) = 387276917 := by decide
example : srcloc_is_realtime 2534760565 = true := by decide
example : srcloc_source 2534760565 = 387276917 := by decide
example : srcloc_source (srcloc_source 2534760565) = 387276917 := by decide
example : srcloc_is_realtime 3041712678 = true := by decide
example : srcloc_source 3041712678 = 894229030 := by decide
example : srcloc_source (srcloc_source 3041712678) = 894229030 := by decide
example : srcloc_is_realtime 894229030 = false := by decide
example : srcloc_source 894229030 = 894229030 := by decide
example : srcloc_source (srcloc_source 894229030) = 894229030 := by decide
example : srcloc_is_realtime 1401181143 = false := by decide
example : srcloc_source 1401181143 = 1401181143 := by decide
example : srcloc_source (srcloc_source 1401181143) = 1401181143 := by decide
example : srcloc_is_realtime 3548664791 = true := by decide
example : srcloc_source 3548664791 = 1401181143 := by decide
example : srcloc_source (srcloc_source 3548664791) = 1401181143 := by decide
example : srcloc_is_realtime 4055616904 = true := by decide
example : srcloc_source 4055616904 = 1908133256 := by decide
example : srcloc_source (srcloc_source 4055616904) = 1908133256 := by decide
example : srcloc_is_realtime 1908133256 = false := by decide
example : srcloc_source 1908133256 = 1908133256 := by decide
example : srcloc_source (srcloc_source 1908133256) = 1908133256 := by decide
example : srcloc_is_realtime 2415085369 = true := by decide
example : srcloc_source 2415085369 = 267601721 := by decide
example : srcloc_source (srcloc_source 2415085369) = 267601721 := by decide
example : srcloc_is_realtime 267601721 = false := by decide
example : srcloc_source 267601721 = 267601721 := by decide
example : srcloc_source (srcloc_source 267601721) = 267601721 := by decide
example : srcloc_is_realtime 774553834 = false := by decide
example : srcloc_source 774553834 = 774553834 := by decide
example : srcloc_source (srcloc_source 774553834) = 774553834 := by decide
example : srcloc_is_realtime 2922037482 = true := by decide
example : srcloc_source 2922037482 = 774553834 := by decide
example : srcloc_source (srcloc_source 2922037482) = 774553834 := by decide
example : srcloc_is_realtime 3428989595 = true := by decide
example : srcloc_source 3428989595 = 1281505947 := by decide
example : srcloc_source (srcloc_source 3428989595) = 1281505947 := by decide
example : srcloc_is_realtime 1281505947 = false := by decide
example : srcloc_source 1281505947 = 1281505947 := by decide
example : srcloc_source (srcloc_source 1281505947) = 1281505947 := by decide
example : srcloc_is_realtime 1788458060 = false := by decide
example : srcloc_source 1788458060 = 1788458060 := by decide
example : srcloc_source (srcloc_source 1788458060) = 1788458060 := by decide
example : srcloc_is_realtime 3935941708 = true := by decide
example : srcloc_source 3935941708 = 1788458060 := by decide
example : srcloc_source (srcloc_source 3935941708) = 1788458060 := by decide
example : srcloc_is_realtime 147926525 = false := by decide
example : srcloc_source 147926525 = 147926525 := by decide
example : srcloc_source (srcloc_source 147926525) = 147926525 := by decide
example : srcloc_is_realtime 2295410173 = true := by decide
example : srcloc_source 2295410173 = 147926525 := by decide
example : srcloc_source (srcloc_source 2295410173) = 147926525 := by decide
example : srcloc_is_realtime 2802362286 = true := by decide
example : srcloc_source 2802362286 = 654878638 := by decide
example : srcloc_source (srcloc_source 2802362286) = 654878638 := by decide
example : srcloc_is_realtime 654878638 = false := by decide
example : srcloc_source 654878638 = 654878638 := by decide
example : srcloc_source (srcloc_source 654878638) = 654878638 := by decide
example : srcloc_is_realtime 1161830751 = false := by decide
example : srcloc_source 1161830751 = 1161830751 := by decide
example : srcloc_source (srcloc_source 1161830751) = 1161830751 := by decide
example : srcloc_is_realtime 3309314399 = true := by decide
example : srcloc_source 3309314399 = 1161830751 := by decide
example : srcloc_source (srcloc_source 3309314399) = 1161830751 := by decide
example : srcloc_is_realtime 3816266512 = true := by decide
example : srcloc_source 3816266512 = 1668782864 := by decide
example : srcloc_source (srcloc_source 3816266512) = 1668782864 := by decide
example : srcloc_is_realtime 1668782864 = false := by decide
example : srcloc_source 1668782864 = 1668782864 := by decide
example : srcloc_source (srcloc_source 1668782864) = 1668782864 := by decide
example : srcloc_is_realtime 2175734977 = true := by decide
example : srcloc_source 2175734977 = 28251329 := by decide
example : srcloc_source (srcloc_source 2175734977) = 28251329 := by decide
example : srcloc_is_realtime 28251329 = false := by decide
example : srcloc_source 28251329 = 28251329 := by decide
example : srcloc_source (srcloc_source 28251329) = 28251329 := by decide
example : srcloc_is_realtime 535203442 = false := by decide
example : srcloc_source 535203442 = 535203442 := by decide
example : srcloc_source (srcloc_source 535203442) = 535203442 := by decide
example : srcloc_is_realtime 2682687090 = true := by decide
example : srcloc_source 2682687090 = 535203442 := by decide
example : srcloc_source (srcloc_source 2682687090) = 535203442 := by decide
example : srcloc_is_realtime 3189639203 = true := by decide
example : srcloc_source 3189639203 = 1042155555 := by decide
example : srcloc_source (srcloc_source 3189639203) = 1042155555 := by decide
example : srcloc_is_realtime 1042155555 = false := by decide
example : srcloc_source 1042155555 = 1042155555 := by decide
example : srcloc_source (srcloc_source 1042155555) = 1042155555 := by decide
example : srcloc_is_realtime 1549107668 = false := by decide
example : srcloc_source 1549107668 = 1549107668 := by decide
example : srcloc_source (srcloc_source 1549107668) = 1549107668 := by decide
example : srcloc_is_realtime 3696591316 = true := by decide
example : srcloc_source 3696591316 = 1549107668 := by decide
example : srcloc_source (srcloc_source 3696591316) = 1549107668 := by decide
example : srcloc_is_realtime 4203543429 = true := by decide
example : srcloc_source 4203543429 = 2056059781 := by decide
example : srcloc_source (srcloc_source 4203543429) = 2056059781 := by decide
example : srcloc_is_realtime 2056059781 = false := by decide
example : srcloc_source 2056059781 = 2056059781 := by decide
example : srcloc_source (srcloc_source 2056059781) = 2056059781 := by decide
example : srcloc_is_realtime 2563011894 = true := by decide
example : srcloc_source 2563011894 = 415528246 := by decide
example : srcloc_source (srcloc_source 2563011894) = 415528246 := by decide
example : srcloc_is_realtime 415528246 = false := by decide
example : srcloc_source 415528246 = 415528246 := by decide
example : srcloc_source (srcloc_source 415528246) = 415528246 := by decide
example : srcloc_is_realtime 922480359 = false := by decide
example : srcloc_source 922480359 = 922480359 := by decide
example : srcloc_source (srcloc_source 922480359) = 922480359 := by decide
example : srcloc_is_realtime 3069964007 = true := by decide
example : srcloc_source 3069964007 = 922480359 := by decide
example : srcloc_source (srcloc_source 3069964007) = 922480359 := by decide
example : srcloc_is_realtime 3576916120 = true := by decide
example : srcloc_source 3576916120 = 1429432472 := by decide
example : srcloc_source (srcloc_source 3576916120) = 1429432472 := by decide
example : srcloc_is_realtime 1429432472 = false := by decide
example : srcloc_source 1429432472 = 1429432472 := by decide
example : srcloc_source (srcloc_source 1429432472) = 1429432472 := by decide
example : srcloc_is_realtime 1936384585 = false := by decide
example : srcloc_source 1936384585 = 1936384585 := by decide
example : srcloc_source (srcloc_source 1936384585) = 1936384585 := by decide
example : srcloc_is_realtime 4083868233 = true := by decide
example : srcloc_source 4083868233 = 1936384585 := by decide
example : srcloc_source (srcloc_source 4083868233) = 1936384585 := by decide
example : srcloc_is_realtime 295853050 = false := by decide
example : srcloc_source 295853050 = 295853050 := by decide
example : srcloc_source (srcloc_source 295853050) = 295853050 := by decide
example : srcloc_is_realtime 2443336698 = true := by decide
example : srcloc_source 2443336698 = 295853050 := by decide
example : srcloc_source (srcloc_source 2443336698) = 295853050 := by decide
example : srcloc_is_realtime 2950288811 = true := by decide
example : srcloc_source 2950288811 = 802805163 := by decide
example : srcloc_source (srcloc_source 2950288811) = 802805163 := by decide
example : srcloc_is_realtime 802805163 = false := by decide
example : srcloc_source 802805163 = 802805163 := by decide
example : srcloc_source (srcloc_source 802805163) = 802805163 := by decide
example : srcloc_is_realtime 1309757276 = false := by decide
example : srcloc_source 1309757276 = 1309757276 := by decide
example : srcloc_source (srcloc_source 1309757276) = 1309757276 := by decide
example : srcloc_is_realtime 3457240924 = true := by decide
example : srcloc_source 3457240924 = 1309757276 := by decide
example : srcloc_source (srcloc_source 3457240924) = 1309757276 := by decide
example : srcloc_is_realtime 3964193037 = true := by decide
example : srcloc_source 3964193037 = 1816709389 := by decide
example : srcloc_source (srcloc_source 3964193037) = 1816709389 := by decide
example : srcloc_is_realtime 1816709389 = false := by decide
example : srcloc_source 1816709389 = 1816709389 := by decide
example : srcloc_source (srcloc_source 1816709389) = 1816709389 := by decide
example : srcloc_is_realtime 2323661502 = true := by decide
example : srcloc_source 2323661502 = 176177854 := by decide
example : srcloc_source (srcloc_source 2323661502) = 176177854 := by decide
example : srcloc_is_realtime 176177854 = false := by decide
example : srcloc_source 176177854 = 176177854 := by decide
example : srcloc_source (srcloc_source 176177854) = 176177854 := by decide
example : srcloc_is_realtime 683129967 = false := by decide
example : srcloc_source 683129967 = 683129967 := by decide
example : srcloc_source (srcloc_source 683129967) = 683129967 := by decide
example : srcloc_is_realtime 2830613615 = true := by decide
example : srcloc_source 2830613615 = 683129967 := by decide
example : srcloc_source (srcloc_source 2830613615) = 683129967 := by decide
example : srcloc_is_realtime 3337565728 = true := by decide
example : srcloc_source 3337565728 = 1190082080 := by decide
example : srcloc_source (srcloc_source 3337565728) = 1190082080 := by decide
example : srcloc_is_realtime 1190082080 = false := by decide
example : srcloc_source 1190082080 = 1190082080 := by decide
example : srcloc_source (srcloc_source 1190082080) = 1190082080 := by decide
example : srcloc_is_realtime 1697034193 = false := by decide
example : srcloc_source 1697034193 = 1697034193 := by decide
example : srcloc_source (srcloc_source 1697034193) = 1697034193 := by decide
example : srcloc_is_realtime 3844517841 = true := by decide
example : srcloc_source 3844517841 = 1697034193 := by decide
example : srcloc_source (srcloc_source 3844517841) = 1697034193 := by decide
example : srcloc_is_realtime 56502658 = false := by decide
example : srcloc_source 56502658 = 56502658 := by decide
example : srcloc_source (srcloc_source 56502658) = 56502658 := by decide
example : srcloc_is_realtime 2203986306 = true := by decide
example : srcloc_source 2203986306 = 56502658 := by decide
example : srcloc_source (srcloc_source 2203986306) = 56502658 := by decide
example : srcloc_is_realtime 2710938419 = true := by decide
example : srcloc_source 2710938419 = 563454771 := by decide
example : srcloc_source (srcloc_source 2710938419) = 563454771 := by decide
example : srcloc_is_realtime 563454771 = false := by decide
example : srcloc_source 563454771 = 563454771 := by decide
example : srcloc_source (srcloc_source 563454771) = 563454771 := by decide
example : srcloc_is_realtime 1070406884 = false := by decide
example : srcloc_source 1070406884 = 1070406884 := by decide
example : srcloc_source (srcloc_source 1070406884) = 1070406884 := by decide
example : srcloc_is_realtime 3217890532 = true := by decide
example : srcloc_source 3217890532 = 1070406884 := by decide
example : srcloc_source (srcloc_source 3217890532) = 1070406884 := by decide
example : srcloc_is_realtime 3724842645 = true := by decide
example : srcloc_source 3724842645 = 1577358997 := by decide
example : srcloc_source (srcloc_source 3724842645) = 1577358997 := by decide
example : srcloc_is_realtime 1577358997 = false := by decide
example : srcloc_source 1577358997 = 1577358997 := by decide
example : srcloc_source (srcloc_source 1577358997) = 1577358997 := by decide
example : srcloc_is_realtime 2084311110 = false := by decide
example : srcloc_source 2084311110 = 2084311110 := by decide
example : srcloc_source (srcloc_source 2084311110) = 2084311110 := by decide
example : srcloc_is_realtime 4231794758 = true := by decide
example : srcloc_source 4231794758 = 2084311110 := by decide
example : srcloc_source (srcloc_source 4231794758) = 2084311110 := by decide
example : srcloc_is_realtime 443779575 = false := by decide
example : srcloc_source 443779575 = 443779575 := by decide
example : srcloc_source (srcloc_source 443779575) = 443779575 := by decide
example : srcloc_is_realtime 2591263223 = true := by decide
example : srcloc_source 2591263223 = 443779575 := by decide
example : srcloc_source (srcloc_source 2591263223) = 443779575 := by decide
example : srcloc_is_realtime 3098215336 = true := by decide
example : srcloc_source 3098215336 = 950731688 := by decide
example : srcloc_source (srcloc_source 3098215336) = 950731688 := by decide
example : srcloc_is_realtime 950731688 = false := by decide
example : srcloc_source 950731688 = 950731688 := by decide
example : srcloc_source (srcloc_source 950731688) = 950731688 := by decide
example : srcloc_is_realtime 1457683801 = false := by decide
example : srcloc_source 1457683801 = 1457683801 := by decide
example : srcloc_source (srcloc_source 1457683801) = 1457683801 := by decide
example : srcloc_is_realtime 3605167449 = true := by decide
example : srcloc_source 3605167449 = 1457683801 := by decide
example : srcloc_source (srcloc_source 3605167449) = 1457683801 := by decide
example : srcloc_is_realtime 4112119562 = true := by decide
example : srcloc_source 4112119562 = 1964635914 := by decide
example : srcloc_source (srcloc_source 4112119562) = 1964635914 := by decide
example : srcloc_is_realtime 1964635914 = false := by decide
example : srcloc_source 1964635914 = 1964635914 := by decide
example : srcloc_source (srcloc_source 1964635914) = 1964635914 := by decide
example : srcloc_is_realtime 2471588027 = true := by decide
example : srcloc_source 2471588027 = 324104379 := by decide
example : srcloc_source (srcloc_source 2471588027) = 324104379 := by decide
example : srcloc_is_realtime 324104379 = false := by decide
example : srcloc_source 324104379 = 324104379 := by decide
example : srcloc_source (srcloc_source 324104379) = 324104379 := by decide
example : srcloc_is_realtime 831056492 = false := by decide
example : srcloc_source 831056492 = 831056492 := by decide
example : srcloc_source (srcloc_source 831056492) = 831056492 := by decide
example : srcloc_is_realtime 2978540140 = true := by decide
example : srcloc_source 2978540140 = 831056492 := by decide
example : srcloc_source (srcloc_source 2978540140) = 831056492 := by decide
example : srcloc_is_realtime 3485492253 = true := by decide
example : srcloc_source 3485492253 = 1338008605 := by decide
example : srcloc_source (srcloc_source 3485492253) = 1338008605 := by decide
example : srcloc_is_realtime 1338008605 = false := by decide
example : srcloc_source 1338008605 = 1338008605 := by decide
example : srcloc_source (srcloc_source 1338008605) = 1338008605 := by decide
example : srcloc_is_realtime 1844960718 = false := by decide
example : srcloc_source 1844960718 = 1844960718 := by decide
example : srcloc_source (srcloc_source 1844960718) = 1844960718 := by decide
example : srcloc_is_realtime 3992444366 = true := by decide
example : srcloc_source 3992444366 = 1844960718 := by decide
example : srcloc_source (srcloc_source 3992444366) = 1844960718 := by decide
example : srcloc_is_realtime 204429183 = false := by decide
example : srcloc_source 204429183 = 204429183 := by decide
example : srcloc_source (srcloc_source 204429183) = 204429183 := by decide
example : srcloc_is_realtime 2351912831 = true := by decide
example : srcloc_source 2351912831 = 204429183 := by decide
example : srcloc_source (srcloc_source 2351912831) = 204429183 := by decide
example : srcloc_is_realtime 2858864944 = true := by decide
example : srcloc_source 2858864944 = 711381296 := by decide
example : srcloc_source (srcloc_source 2858864944) = 711381296 := by decide
example : srcloc_is_realtime 711381296 = false := by decide
example : srcloc_source 711381296 = 711381296 := by decide
example : srcloc_source (srcloc_source 711381296) = 711381296 := by decide
example : srcloc_is_realtime 1218333409 = false := by decide
example : srcloc_source 1218333409 = 1218333409 := by decide
example : srcloc_source (srcloc_source 1218333409) = 1218333409 := by decide
example : srcloc_is_realtime 3365817057 = true := by decide
example : srcloc_source 3365817057 = 1218333409 := by decide
example : srcloc_source (srcloc_source 3365817057) = 1218333409 := by decide
example : srcloc_is_realtime 3872769170 = true := by decide
example : srcloc_source 3872769170 = 1725285522 := by decide
example : srcloc_source (srcloc_source 3872769170) = 1725285522 := by decide
example : srcloc_is_realtime 1725285522 = false := by decide
example : srcloc_source 1725285522 = 1725285522 := by decide
example : srcloc_source (srcloc_source 1725285522) = 1725285522 := by decide
example : srcloc_is_realtime 2232237635 = true := by decide
example : srcloc_source 2232237635 = 84753987 := by decide
example : srcloc_source (srcloc_source 2232237635) = 84753987 := by decide
example : srcloc_is_realtime 84753987 = false := by decide
example : srcloc_source 84753987 = 84753987 := by decide
example : srcloc_source (srcloc_source 84753987) = 84753987 := by decide
example : srcloc_is_realtime 591706100 = false := by decide
example : srcloc_source 591706100 = 591706100 := by decide
example : srcloc_source (srcloc_source 591706100) = 591706100 := by decide
example : srcloc_is_realtime 2739189748 = true := by decide
example : srcloc_source 2739189748 = 591706100 := by decide
example : srcloc_source (srcloc_source 2739189748) = 591706100 := by decide
example : srcloc_is_realtime 3246141861 = true := by decide
example : srcloc_source 3246141861 = 1098658213 := by decide
example : srcloc_source (srcloc_source 3246141861) = 1098658213 := by decide
example : srcloc_is_realtime 1098658213 = false := by decide
example : srcloc_source 1098658213 = 1098658213 := by decide
example : srcloc_source (srcloc_source 1098658213) = 1098658213 := by decide
example : srcloc_is_realtime 1605610326 = false := by decide
example : srcloc_source 1605610326 = 1605610326 := by decide
example : srcloc_source (srcloc_source 1605610326) = 1605610326 := by decide
example : srcloc_is_realtime 3753093974 = true := by decide
example : srcloc_source 3753093974 = 1605610326 := by decide
example : srcloc_source (srcloc_source 3753093974) = 1605610326 := by decide
example : srcloc_is_realtime 4260046087 = true := by decide
example : srcloc_source 4260046087 = 2112562439 := by decide
example : srcloc_source (srcloc_source 4260046087) = 2112562439 := by decide
example : srcloc_is_realtime 2112562439 = false := by decide
example : srcloc_source 2112562439 = 2112562439 := by decide
example : srcloc_source (srcloc_source 2112562439) = 2112562439 := by decide
example : srcloc_is_realtime 2619514552 = true := by decide
example : srcloc_source 2619514552 = 472030904 := by decide
example : srcloc_source (srcloc_source 2619514552) = 472030904 := by decide
example : srcloc_is_realtime 472030904 = false := by decide
example : srcloc_source 472030904 = 472030904 := by decide
example : srcloc_source (srcloc_source 472030904) = 472030904 := by decide
example : srcloc_is_realtime 978983017 = false := by decide
example : srcloc_source 978983017 = 978983017 := by decide
example : srcloc_source (srcloc_source 978983017) = 978983017 := by decide
example : srcloc_is_realtime 3126466665 = true := by decide
example : srcloc_source 3126466665 = 978983017 := by decide
example : srcloc_source (srcloc_source 3126466665) = 978983017 := by decide
example : srcloc_is_realtime 3633418778 = true := by decide
example : srcloc_source 3633418778 = 1485935130 := by decide
example : srcloc_source (srcloc_source 3633418778) = 1485935130 := by decide
example : srcloc_is_realtime 1485935130 = false := by decide
example : srcloc_source 1485935130 = 1485935130 := by decide
example : srcloc_source (srcloc_source 1485935130) = 1485935130 := by decide
example : srcloc_is_realtime 1992887243 = false := by decide
example : srcloc_source 1992887243 = 1992887243 := by decide
example : srcloc_source (srcloc_source 1992887243) = 1992887243 := by decide
example : srcloc_is_realtime 4140370891 = true := by decide
example : srcloc_source 4140370891 = 1992887243 := by decide
example : srcloc_source (srcloc_source 4140370891) = 1992887243 := by decide
example : srcloc_is_realtime 352355708 = false := by decide
example : srcloc_source 352355708 = 352355708 := by decide
example : srcloc_source (srcloc_source 352355708) = 352355708 := by decide
example : srcloc_is_realtime 2499839356 = true := by decide
example : srcloc_source 2499839356 = 352355708 := by decide
example : srcloc_source (srcloc_source 2499839356) = 352355708 := by decide
example : srcloc_is_realtime 3006791469 = true := by decide
example : srcloc_source 3006791469 = 859307821 := by decide
example : srcloc_source (srcloc_source 3006791469) = 859307821 := by decide
example : srcloc_is_realtime 859307821 = false := by decide
example : srcloc_source 859307821 = 859307821 := by decide
example : srcloc_source (srcloc_source 859307821) = 859307821 := by decide
example : srcloc_is_realtime 1366259934 = false := by decide
example : srcloc_source 1366259934 = 1366259934 := by decide
example : srcloc_source (srcloc_source 1366259934) = 1366259934 := by decide
example : srcloc_is_realtime 3513743582 = true := by decide
example : srcloc_source 3513743582 = 1366259934 := by decide
example : srcloc_source (srcloc_source 3513743582) = 1366259934 := by decide
example : srcloc_is_realtime 4020695695 = true := by decide
example : srcloc_source 4020695695 = 1873212047 := by decide
example : srcloc_source (srcloc_source 4020695695) = 1873212047 := by decide
example : srcloc_is_realtime 1873212047 = false := by decide
example : srcloc_source 1873212047 = 1873212047 := by decide
example : srcloc_source (srcloc_source 1873212047) = 1873212047 := by decide
example : srcloc_is_realtime 2380164160 = true := by decide
example : srcloc_source 2380164160 = 232680512 := by decide
example : srcloc_source (srcloc_source 2380164160) = 232680512 := by decide
example : srcloc_is_realtime 232680512 = false := by decide
example : srcloc_source 232680512 = 232680512 := by decide
example : srcloc_source (srcloc_source 232680512) = 232680512 := by decide
example : srcloc_is_realtime 739632625 = false := by decide
example : srcloc_source 739632625 = 739632625 := by decide
example : srcloc_source (srcloc_source 739632625) = 739632625 := by decide
example : srcloc_is_realtime 2887116273 = true := by decide
example : srcloc_source 2887116273 = 739632625 := by decide
example : srcloc_source (srcloc_source 2887116273) = 739632625 := by decide
example : srcloc_is_realtime 3394068386 = true := by decide
example : srcloc_source 3394068386 = 1246584738 := by decide
example : srcloc_source (srcloc_source 3394068386) = 1246584738 := by decide
example : srcloc_is_realtime 1246584738 = false := by decide
example : srcloc_source 1246584738 = 1246584738 := by decide
example : srcloc_source (srcloc_source 1246584738) = 1246584738 := by decide
example : srcloc_is_realtime 1753536851 = false := by decide
example : srcloc_source 1753536851 = 1753536851 := by decide
example : srcloc_source (srcloc_source 1753536851) = 1753536851 := by decide
example : srcloc_is_realtime 3901020499 = true := by decide
example : srcloc_source 3901020499 = 1753536851 := by decide
example : srcloc_source (srcloc_source 3901020499) = 1753536851 := by decide
example : srcloc_is_realtime 113005316 = false := by decide
example : srcloc_source 113005316 = 113005316 := by decide
example : srcloc_source (srcloc_source 113005316) = 113005316 := by decide
example : srcloc_is_realtime 2260488964 = true := by decide
example : srcloc_source 2260488964 = 113005316 := by decide
example : srcloc_source (srcloc_source 2260488964) = 113005316 := by decide
example : srcloc_is_realtime 2767441077 = true := by decide
example : srcloc_source 2767441077 = 619957429 := by decide
example : srcloc_source (srcloc_source 2767441077) = 619957429 := by decide
example : srcloc_is_realtime 619957429 = false := by decide
example : srcloc_source 619957429 = 619957429 := by decide
example : srcloc_source (srcloc_source 619957429) = 619957429 := by decide
example : srcloc_is_realtime 1126909542 = false := by decide
example : srcloc_source 1126909542 = 1126909542 := by decide
example : srcloc_source (srcloc_source 1126909542) = 1126909542 := by decide
example : srcloc_is_realtime 3274393190 = true := by decide
example : srcloc_source 3274393190 = 1126909542 := by decide
example : srcloc_source (srcloc_source 3274393190) = 1126909542 := by decide
example : srcloc_is_realtime 3781345303 = true := by decide
example : srcloc_source 3781345303 = 1633861655 := by decide
example : srcloc_source (srcloc_source 3781345303) = 1633861655 := by decide
example : srcloc_is_realtime 1633861655 = false := by decide
example : srcloc_source 1633861655 = 1633861655 := by decide
example : srcloc_source (srcloc_source 1633861655) = 1633861655 := by decide
example : srcloc_is_realtime 2140813768 = false := by decide
example : srcloc_source 2140813768 = 2140813768 := by decide
example : srcloc_source (srcloc_source 2140813768) = 2140813768 := by decide
example : srcloc_is_realtime 4288297416 = true := by decide
example : srcloc_source 4288297416 = 2140813768 := by decide
example : srcloc_source (srcloc_source 4288297416) = 2140813768 := by decide
example : srcloc_is_realtime 500282233 = false := by decide
example : srcloc_source 500282233 = 500282233 := by decide
example : srcloc_source (srcloc_source 500282233) = 500282233 := by decide
example : srcloc_is_realtime 2647765881 = true := by decide
example : srcloc_source 2647765881 = 500282233 := by decide
example : srcloc_source (srcloc_source 2647765881) = 500282233 := by decide
example : srcloc_is_realtime 3154717994 = true := by decide
example : srcloc_source 3154717994 = 1007234346 := by decide
example : srcloc_source (srcloc_source 3154717994) = 1007234346 := by decide
example : srcloc_is_realtime 1007234346 = false := by decide
example : srcloc_source 1007234346 = 1007234346 := by decide
example : srcloc_source (srcloc_source 1007234346) = 1007234346 := by decide
example : srcloc_is_realtime 1514186459 = false := by decide
example : srcloc_source 1514186459 = 1514186459 := by decide
example : srcloc_source (srcloc_source 1514186459) = 1514186459 := by decide
example : srcloc_is_realtime 3661670107 = true := by decide
example : srcloc_source 3661670107 = 1514186459 := by decide
example : srcloc_source (srcloc_source 3661670107) = 1514186459 := by decide
example : srcloc_is_realtime 4168622220 = true := by decide
example : srcloc_source 4168622220 = 2021138572 := by decide
example : srcloc_source (srcloc_source 4168622220) = 2021138572 := by decide
example : srcloc_is_realtime 2021138572 = false := by decide
example : srcloc_source 2021138572 = 2021138572 := by decide
example : srcloc_source (srcloc_source 2021138572) = 2021138572 := by decide
example : srcloc_is_realtime 2528090685 = true := by decide
example : srcloc_source 2528090685 = 380607037 := by decide
example : srcloc_source (srcloc_source 2528090685) = 380607037 := by decide
example : srcloc_is_realtime 380607037 = false := by decide
example : srcloc_source 380607037 = 380607037 := by decide
example : srcloc_source (srcloc_source 380607037) = 380607037 := by decide
example : srcloc_is_realtime 887559150 = false := by decide
example : srcloc_source 887559150 = 887559150 := by decide
example : srcloc_source (srcloc_source 887559150) = 887559150 := by decide
example : srcloc_is_realtime 3035042798 = true := by decide
example : srcloc_source 3035042798 = 887559150 := by decide
example : srcloc_source (srcloc_source 3035042798) = 887559150 := by decide
example : srcloc_is_realtime 3541994911 = true := by decide
example : srcloc_source 3541994911 = 1394511263 := by decide
example : srcloc_source (srcloc_source 3541994911) = 1394511263 := by decide
example : srcloc_is_realtime 1394511263 = false := by decide
example : srcloc_source 1394511263 = 1394511263 := by decide
example : srcloc_source (srcloc_source 1394511263) = 1394511263 := by decide
example : srcloc_is_realtime 1901463376 = false := by decide
example : srcloc_source 1901463376 = 1901463376 := by decide
example : srcloc_source (srcloc_source 1901463376) = 1901463376 := by decide
example : srcloc_is_realtime 4048947024 = true := by decide
example : srcloc_source 4048947024 = 1901463376 := by decide
example : srcloc_source (srcloc_source 4048947024) = 1901463376 := by decide
example : srcloc_is_realtime 260931841 = false := by decide
example : srcloc_source 260931841 = 260931841 := by decide
example : srcloc_source (srcloc_source 260931841) = 260931841 := by decide
example : srcloc_is_realtime 2408415489 = true := by decide
example : srcloc_source 2408415489 = 260931841 := by decide
example : srcloc_source (srcloc_source 2408415489) = 260931841 := by decide
example : srcloc_is_realtime 2915367602 = true := by decide
example : srcloc_source 2915367602 = 767883954 := by decide
example : srcloc_source (srcloc_source 2915367602) = 767883954 := by decide
example : srcloc_is_realtime 767883954 = false := by decide
example : srcloc_source 767883954 = 767883954 := by decide
example : srcloc_source (srcloc_source 767883954) = 767883954 := by decide
example : srcloc_is_realtime 1274836067 = false := by decide
example : srcloc_source 1274836067 = 1274836067 := by decide
example : srcloc_source (srcloc_source 1274836067) = 1274836067 := by decide
example : srcloc_is_realtime 3422319715 = true := by decide
example : srcloc_source 3422319715 = 1274836067 := by decide
example : srcloc_source (srcloc_source 3422319715) = 1274836067 := by decide
example : srcloc_is_realtime 3929271828 = true := by decide
example : srcloc_source 3929271828 = 1781788180 := by decide
example : srcloc_source (srcloc_source 3929271828) = 1781788180 := by decide
example : srcloc_is_realtime 1781788180 = false := by decide
example : srcloc_source 1781788180 = 1781788180 := by decide
example : srcloc_source (srcloc_source 1781788180) = 1781788180 := by decide
example : srcloc_is_realtime 2288740293 = true := by decide
example : srcloc_source 2288740293 = 141256645 := by decide
example : srcloc_source (srcloc_source 2288740293) = 141256645 := by decide
example : srcloc_is_realtime 141256645 = false := by decide
example : srcloc_source 141256645 = 141256645 := by decide
example : srcloc_source (srcloc_source 141256645) = 141256645 := by decide
example : srcloc_is_realtime 648208758 = false := by decide
example : srcloc_source 648208758 = 648208758 := by decide
example : srcloc_source (srcloc_source 648208758) = 648208758 := by decide
example : srcloc_is_realtime 2795692406 = true := by decide
example : srcloc_source 2795692406 = 648208758 := by decide
example : srcloc_source (srcloc_source 2795692406) = 648208758 := by decide
example : srcloc_is_realtime 3302644519 = true := by decide
example : srcloc_source 3302644519 = 1155160871 := by decide
example : srcloc_source (srcloc_source 3302644519) = 1155160871 := by decide
example : srcloc_is_realtime 1155160871 = false := by decide
example : srcloc_source 1155160871 = 1155160871 := by decide
example : srcloc_source (srcloc_source 1155160871) = 1155160871 := by decide
example : srcloc_is_realtime 1662112984 = false := by decide
example : srcloc_source 1662112984 = 1662112984 := by decide
example : srcloc_source (srcloc_source 1662112984) = 1662112984 := by decide
example : srcloc_is_realtime 3809596632 = true := by decide
example : srcloc_source 3809596632 = 1662112984 := by decide
example : srcloc_source (srcloc_source 3809596632) = 1662112984 := by decide
example : srcloc_is_realtime 21581449 = false := by decide
example : srcloc_source 21581449 = 21581449 := by decide
example : srcloc_source (srcloc_source 21581449) = 21581449 := by decide
example : srcloc_is_realtime 2169065097 = true := by decide
example : srcloc_source 2169065097 = 21581449 := by decide
example : srcloc_source (srcloc_source 2169065097) = 21581449 := by decide
example : srcloc_is_realtime 2676017210 = true := by decide
example : srcloc_source 2676017210 = 528533562 := by decide
example : srcloc_source (srcloc_source 2676017210) = 528533562 := by decide
example : srcloc_is_realtime 528533562 = false := by decide
example : srcloc_source 528533562 = 528533562 := by decide
example : srcloc_source (srcloc_source 528533562) = 528533562 := by decide
example : srcloc_is_realtime 1035485675 = false := by decide
example : srcloc_source 1035485675 = 1035485675 := by decide
example : srcloc_source (srcloc_source 1035485675) = 1035485675 := by decide
example : srcloc_is_realtime 3182969323 = true := by decide
example : srcloc_source 3182969323 = 1035485675 := by decide
example : srcloc_source (srcloc_source 3182969323) = 1035485675 := by decide
example : srcloc_is_realtime 3689921436 = true := by decide
example : srcloc_source 3689921436 = 1542437788 := by decide
example : srcloc_source (srcloc_source 3689921436) = 1542437788 := by decide
example : srcloc_is_realtime 1542437788 = false := by decide
example : srcloc_source 1542437788 = 1542437788 := by decide
example : srcloc_source (srcloc_source 1542437788) = 1542437788 := by decide
example : srcloc_is_realtime 2049389901 = false := by decide
example : srcloc_source 2049389901 = 2049389901 := by decide
example : srcloc_source (srcloc_source 2049389901) = 2049389901 := by decide
example : srcloc_is_realtime 4196873549 = true := by decide
example : srcloc_source 4196873549 = 2049389901 := by decide
example : srcloc_source (srcloc_source 4196873549) = 2049389901 := by decide
example : srcloc_is_realtime 408858366 = false := by decide
example : srcloc_source 408858366 = 408858366 := by decide
example : srcloc_source (srcloc_source 408858366) = 408858366 := by decide
example : srcloc_is_realtime 2556342014 = true := by decide
example : srcloc_source 2556342014 = 408858366 := by decide
example : srcloc_source (srcloc_source 2556342014) = 408858366 := by decide
example : srcloc_is_realtime 3063294127 = true := by decide
example : srcloc_source 3063294127 = 915810479 := by decide
example : srcloc_source (srcloc_source 3063294127) = 915810479 := by decide
example : srcloc_is_realtime 915810479 = false := by decide
example : srcloc_source 915810479 = 915810479 := by decide
example : srcloc_source (srcloc_source 915810479) = 915810479 := by decide
example : srcloc_is_realtime 1422762592 = false := by decide
example : srcloc_source 1422762592 = 1422762592 := by decide
example : srcloc_source (srcloc_source 1422762592) = 1422762592 := by decide
example : srcloc_is_realtime 3570246240 = true := by decide
example : srcloc_source 3570246240 = 1422762592 := by decide
example : srcloc_source (srcloc_source 3570246240) = 1422762592 := by decide
example : srcloc_is_realtime 4077198353 = true := by decide
example : srcloc_source 4077198353 = 1929714705 := by decide
example : srcloc_source (srcloc_source 4077198353) = 1929714705 := by decide
example : srcloc_is_realtime 1929714705 = false := by decide
example : srcloc_source 1929714705 = 1929714705 := by decide
example : srcloc_source (srcloc_source 1929714705) = 1929714705 := by decide
example : srcloc_is_realtime 2436666818 = true := by decide
example : srcloc_source 2436666818 = 289183170 := by decide
example : srcloc_source (srcloc_source 2436666818) = 289183170 := by decide
example : srcloc_is_realtime 289183170 = false := by decide
example : srcloc_source 289183170 = 289183170 := by decide
example : srcloc_source (srcloc_source 289183170) = 289183170 := by decide
example : srcloc_is_realtime 796135283 = false := by decide
example : srcloc_source 796135283 = 796135283 := by decide
example : srcloc_source (srcloc_source 796135283) = 796135283 := by decide
example : srcloc_is_realtime 2943618931 = true := by decide
example : srcloc_source 2943618931 = 796135283 := by decide
example : srcloc_source (srcloc_source 2943618931) = 796135283 := by decide
example : srcloc_is_realtime 3450571044 = true := by decide
example : srcloc_source 3450571044 = 1303087396 := by decide
example : srcloc_source (srcloc_source 3450571044) = 1303087396 := by decide
example : srcloc_is_realtime 1303087396 = false := by decide
example : srcloc_source 1303087396 = 1303087396 := by decide
example : srcloc_source (srcloc_source 1303087396) = 1303087396 := by decide
example : srcloc_is_realtime 1810039509 = false := by decide
example : srcloc_source 1810039509 = 1810039509 := by decide
example : srcloc_source (srcloc_source 1810039509) = 1810039509 := by decide
example : srcloc_is_realtime 3957523157 = true := by decide
example : srcloc_source 3957523157 = 1810039509 := by decide
example : srcloc_source (srcloc_source 3957523157) = 1810039509 := by decide
example : srcloc_is_realtime 169507974 = false := by decide
example : srcloc_source 169507974 = 169507974 := by decide
example : srcloc_source (srcloc_source 169507974) = 169507974 := by decide
example : srcloc_is_realtime 2316991622 = true := by decide
example : srcloc_source 2316991622 = 169507974 := by decide
example : srcloc_source (srcloc_source 2316991622) = 169507974 := by decide
example : srcloc_is_realtime 2823943735 = true := by decide
example : srcloc_source 2823943735 = 676460087 := by decide
example : srcloc_source (srcloc_source 2823943735) = 676460087 := by decide
example : srcloc_is_realtime 676460087 = false := by decide
example : srcloc_source 676460087 = 676460087 := by decide
example : srcloc_source (srcloc_source 676460087) = 676460087 := by decide
example : srcloc_is_realtime 1183412200 = false := by decide
example : srcloc_source 1183412200 = 1183412200 := by decide
example : srcloc_source (srcloc_source 1183412200) = 1183412200 := by decide
example : srcloc_is_realtime 3330895848 = true := by decide
example : srcloc_source 3330895848 = 1183412200 := by decide
example : srcloc_source (srcloc_source 3330895848) = 1183412200 := by decide
example : srcloc_is_realtime 3837847961 = true := by decide
example : srcloc_source 3837847961 = 1690364313 := by decide
example : srcloc_source (srcloc_source 3837847961) = 1690364313 := by decide
example : srcloc_is_realtime 1690364313 = false := by decide
example : srcloc_source 1690364313 = 1690364313 := by decide
example : srcloc_source (srcloc_source 1690364313) = 1690364313 := by decide
example : srcloc_is_realtime 2197316426 = true := by decide
example : srcloc_source 2197316426 = 49832778 := by decide
example : srcloc_source (srcloc_source 2197316426) = 49832778 := by decide
example : srcloc_is_realtime 49832778 = false := by decide
example : srcloc_source 49832778 = 49832778 := by decide
example : srcloc_source (srcloc_source 49832778) = 49832778 := by decide
example : srcloc_is_realtime 556784891 = false := by decide
example : srcloc_source 556784891 = 556784891 := by decide
example : srcloc_source (srcloc_source 556784891) = 556784891 := by decide
example : srcloc_is_realtime 2704268539 = true := by decide
example : srcloc_source 2704268539 = 556784891 := by decide
example : srcloc_source (srcloc_source 2704268539) = 556784891 := by decide
example : srcloc_is_realtime 3211220652 = true := by decide
example : srcloc_source 3211220652 = 1063737004 := by decide
example : srcloc_source (srcloc_source 3211220652) = 1063737004 := by decide
example : srcloc_is_realtime 1063737004 = false := by decide
example : srcloc_source 1063737004 = 1063737004 := by decide
example : srcloc_source (srcloc_source 1063737004) = 1063737004 := by decide
example : srcloc_is_realtime 1570689117 = false := by decide
example : srcloc_source 1570689117 = 1570689117 := by decide
example : srcloc_source (srcloc_source 1570689117) = 1570689117 := by decide
example : srcloc_is_realtime 3718172765 = true := by decide
example : srcloc_source 3718172765 = 1570689117 := by decide
example : srcloc_source (srcloc_source 3718172765) = 1570689117 := by decide
example : srcloc_is_realtime 4225124878 = true := by decide
example : srcloc_source 4225124878 = 2077641230 := by decide
example : srcloc_source (srcloc_source 4225124878) = 2077641230 := by decide
example : srcloc_is_realtime 2077641230 = false := by decide
example : srcloc_source 2077641230 = 2077641230 := by decide
example : srcloc_source (srcloc_source 2077641230) = 2077641230 := by decide
example : srcloc_is_realtime 2584593343 = true := by decide
example : srcloc_source 2584593343 = 437109695 := by decide
example : srcloc_source (srcloc_source 2584593343) = 437109695 := by decide
example : srcloc_is_realtime 437109695 = false := by decide
example : srcloc_source 437109695 = 437109695 := by decide
example : srcloc_source (srcloc_source 437109695) = 437109695 := by decide
example : srcloc_is_realtime 944061808 = false := by decide
example : srcloc_source 944061808 = 944061808 := by decide
example : srcloc_source (srcloc_source 944061808) = 944061808 := by decide
example : srcloc_is_realtime 3091545456 = true := by decide
example : srcloc_source 3091545456 = 944061808 := by decide
example : srcloc_source (srcloc_source 3091545456) = 944061808 := by decide
example : srcloc_is_realtime 3598497569 = true := by decide
example : srcloc_source 3598497569 = 1451013921 := by decide
example : srcloc_source (srcloc_source 3598497569) = 1451013921 := by decide
example : srcloc_is_realtime 1451013921 = false := by decide
example : srcloc_source 1451013921 = 1451013921 := by decide
example : srcloc_source (srcloc_source 1451013921) = 1451013921 := by decide
example : srcloc_is_realtime 1957966034 = false := by decide
example : srcloc_source 1957966034 = 1957966034 := by decide
example : srcloc_source (srcloc_source 1957966034) = 1957966034 := by decide
example : srcloc_is_realtime 4105449682 = true := by decide
example : srcloc_source 4105449682 = 1957966034 := by decide
example : srcloc_source (srcloc_source 4105449682) = 1957966034 := by decide
example : srcloc_is_realtime 317434499 = false := by decide
example : srcloc_source 317434499 = 317434499 := by decide
example : srcloc_source (srcloc_source 317434499) = 317434499 := by decide
example : srcloc_is_realtime 2464918147 = true := by decide
example : srcloc_source 2464918147 = 317434499 := by decide
example : srcloc_source (srcloc_source 2464918147) = 317434499 := by decide
example : srcloc_is_realtime 2971870260 = true := by decide
example : srcloc_source 2971870260 = 824386612 := by decide
example : srcloc_source (srcloc_source 2971870260) = 824386612 := by decide
example : srcloc_is_realtime 824386612 = false := by decide
example : srcloc_source 824386612 = 824386612 := by decide
example : srcloc_source (srcloc_source 824386612) = 824386612 := by decide
example : srcloc_is_realtime 1331338725 = false := by decide
example : srcloc_source 1331338725 = 1331338725 := by decide
example : srcloc_source (srcloc_source 1331338725) = 1331338725 := by decide
example : srcloc_is_realtime 3478822373 = true := by decide
example : srcloc_source 3478822373 = 1331338725 := by decide
example : srcloc_source (srcloc_source 3478822373) = 1331338725 := by decide
example : srcloc_is_realtime 3985774486 = true := by decide
example : srcloc_source 3985774486 = 1838290838 := by decide
example : srcloc_source (srcloc_source 3985774486) = 1838290838 := by decide
example : srcloc_is_realtime 1838290838 = false := by decide
example : srcloc_source 1838290838 = 1838290838 := by decide
example : srcloc_source (srcloc_source 1838290838) = 1838290838 := by decide
example : srcloc_is_realtime 2345242951 = true := by decide
example : srcloc_source 2345242951 = 197759303 := by decide
example : srcloc_source (srcloc_source 2345242951) = 197759303 := by decide
example : srcloc_is_realtime 197759303 = false := by decide
example : srcloc_source 197759303 = 197759303 := by decide
example : srcloc_source (srcloc_source 197759303) = 197759303 := by decide
example : srcloc_is_realtime 704711416 = false := by decide
example : srcloc_source 704711416 = 704711416 := by decide
example : srcloc_source (srcloc_source 704711416) = 704711416 := by decide
example : srcloc_is_realtime 2852195064 = true := by decide
example : srcloc_source 2852195064 = 704711416 := by decide
example : srcloc_source (srcloc_source 2852195064) = 704711416 := by decide
example : srcloc_is_realtime 3359147177 = true := by decide
example : srcloc_source 3359147177 = 1211663529 := by decide
example : srcloc_source (srcloc_source 3359147177) = 1211663529 := by decide
example : srcloc_is_realtime 1211663529 = false := by decide
example : srcloc_source 1211663529 = 1211663529 := by decide
example : srcloc_source (srcloc_source 1211663529) = 1211663529 := by decide
example : srcloc_is_realtime 1718615642 = false := by decide
example : srcloc_source 1718615642 = 1718615642 := by decide
example : srcloc_source (srcloc_source 1718615642) = 1718615642 := by decide
example : srcloc_is_realtime 3866099290 = true := by decide
example : srcloc_source 3866099290 = 1718615642 := by decide
example : srcloc_source (srcloc_source 3866099290) = 1718615642 := by decide
example : srcloc_is_realtime 78084107 = false := by decide
example : srcloc_source 78084107 = 78084107 := by decide
example : srcloc_source (srcloc_source 78084107) = 78084107 := by decide
example : srcloc_is_realtime 2225567755 = true := by decide
example : srcloc_source 2225567755 = 78084107 := by decide
example : srcloc_source (srcloc_source 2225567755) = 78084107 := by decide
example : srcloc_is_realtime 2732519868 = true := by decide
example : srcloc_source 2732519868 = 585036220 := by decide
example : srcloc_source (srcloc_source 2732519868) = 585036220 := by decide
example : srcloc_is_realtime 585036220 = false := by decide
example : srcloc_source 585036220 = 585036220 := by decide
example : srcloc_source (srcloc_source 585036220) = 585036220 := by decide
example : srcloc_is_realtime 1091988333 = false := by decide
example : srcloc_source 1091988333 = 1091988333 := by decide
example : srcloc_source (srcloc_source 1091988333) = 1091988333 := by decide
example : srcloc_is_realtime 3239471981 = true := by decide
example : srcloc_source 3239471981 = 1091988333 := by decide
example : srcloc_source (srcloc_source 3239471981) = 1091988333 := by decide
example : srcloc_is_realtime 3746424094 = true := by decide
example : srcloc_source 3746424094 = 1598940446 := by decide
example : srcloc_source (srcloc_source 3746424094) = 1598940446 := by decide
example : srcloc_is_realtime 1598940446 = false := by decide
example : srcloc_source 1598940446 = 1598940446 := by decide
example : srcloc_source (srcloc_source 1598940446) = 1598940446 := by decide
example : srcloc_is_realtime 2105892559 = false := by decide
example : srcloc_source 2105892559 = 2105892559 := by decide
example : srcloc_source (srcloc_source 2105892559) = 2105892559 := by decide
example : srcloc_is_realtime 4253376207 = true := by decide
example : srcloc_source 4253376207 = 2105892559 := by decide
example : srcloc_source (srcloc_source 4253376207) = 2105892559 := by decide
example : srcloc_is_realtime 465361024 = false := by decide
example : srcloc_source 465361024 = 465361024 := by decide
example : srcloc_source (srcloc_source 465361024) = 465361024 := by decide
example : srcloc_is_realtime 2612844672 = true := by decide
example : srcloc_source 2612844672 = 465361024 := by decide
example : srcloc_source (srcloc_source 2612844672) = 465361024 := by decide
#print axioms power_mask_factor
#print axioms high_mask_rank
#print axioms high_rank
#print axioms low_rank
#print axioms high_zero
#print axioms none_rank
#print axioms flag_exact
#print axioms flag_false
#print axioms source_route
#print axioms source_rank
#print axioms plain_unchanged
#print axioms tagged_known
#print axioms tagged_unknown
#print axioms absent_preserved
#print axioms source_unflagged
#print axioms source_flag_cleared
#print axioms source_idempotent
#print axioms absent_iff
#print axioms known_roundtrip
#print axioms plain_unknown_not_sentinel
#print axioms last_plain_not_sentinel
end Vesper.CheckSourceLocationProof
