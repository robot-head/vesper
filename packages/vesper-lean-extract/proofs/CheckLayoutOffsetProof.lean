import CheckLayoutOffsetExtract

namespace Vesper.CheckLayoutOffsetProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 4294967296
abbrev MaxField : Int := 2147483647

theorem unsigned_widen (x : UInt32) :
    (UInt64.ofInt (Int.ofNat x.toNat)).toNat=x.toNat := by
  unfold UInt64.ofInt
  have h:=x.toNat_lt
  have hp:0≤(x.toNat:Int) := by omega
  have hq:(x.toNat:Int)<2^64 := by omega
  change (UInt64.ofNat ((Int.ofNat x.toNat) % (2^64:Int)).toNat).toNat = x.toNat
  have he : (Int.ofNat x.toNat) % (2^64:Int) = Int.ofNat x.toNat := Int.emod_eq_of_lt hp hq
  rw [he]
  simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show x.toNat<2^64 by omega)]

theorem next_route (offset : Int32) (size : UInt32) :
    next_offset offset size=
      Int64.ofInt offset.toInt + Int64.ofInt
        (Int.ofNat (UInt64.ofInt (Int.ofNat size.toNat)).toNat) := by
  simp [next_offset,Id.run,pure]

theorem next_rank (offset : Int32) (size : UInt32) :
    (next_offset offset size).toInt=offset.toInt+(size.toNat:Int) := by
  have hlo:=offset.le_toInt
  have hhi:=offset.toInt_lt
  have hs:=size.toNat_lt
  rw [next_route,unsigned_widen,Int64.toInt_add,
    Int64.toInt_ofInt_of_le (by omega : -2^63≤offset.toInt) (by omega : offset.toInt<2^63)]
  have hnat : Int.ofNat size.toNat = (size.toNat:Int) := rfl
  have hcast : (Int64.ofInt (Int.ofNat size.toNat)).toInt = Int.ofNat size.toNat := Int64.toInt_ofInt_of_le (by omega) (by omega)
  rw [hcast,hnat]
  apply Int.bmod_eq_of_le <;> omega

theorem next_bounds (offset : Int32) (size : UInt32) :
    -2147483648≤(next_offset offset size).toInt ∧
      (next_offset offset size).toInt≤6442450942 := by
  have hlo:=offset.le_toInt
  have hhi:=offset.toInt_lt
  have hs:=size.toNat_lt
  rw [next_rank]
  omega

theorem fits_exact (x : Int64) :
    fits_i32 x=true ↔ 0≤x.toInt ∧ x.toInt≤MaxField := by
  simp [fits_i32,Id.run,pure,Int64.le_iff_toInt_le,MaxField]
  split <;> simp_all <;> omega

theorem next_accept (offset : Int32) (size : UInt32) :
    fits_i32 (next_offset offset size)=true ↔
      0≤offset.toInt+(size.toNat:Int) ∧ offset.toInt+(size.toNat:Int)≤MaxField := by
  rw [fits_exact,next_rank]

theorem next_nonnegative_accept (offset : Int32) (size : UInt32) (h:0≤offset.toInt) :
    fits_i32 (next_offset offset size)=true ↔
      (size.toNat:Int)≤MaxField-offset.toInt := by
  rw [next_accept]
  omega

theorem next_safe_narrow (offset : Int32) (size : UInt32)
    (h:fits_i32 (next_offset offset size)=true) :
    (Int32.ofInt (next_offset offset size).toInt).toInt=offset.toInt+(size.toNat:Int) := by
  have hb:=(fits_exact (next_offset offset size)).mp h
  rw [Int32.toInt_ofInt_of_le (by omega : -2^31≤(next_offset offset size).toInt)
    (by unfold MaxField at hb; omega : (next_offset offset size).toInt<2^31),next_rank]

theorem max_rank (a b : UInt32) :
    (max_u32 a b).toNat=max a.toNat b.toNat := by
  by_cases h:b<a
  · have hn:=UInt32.lt_iff_toNat_lt.mp h
    simp [max_u32,Id.run,pure,h,show b.toNat≤a.toNat by omega]
  · have hn:¬b.toNat<a.toNat := fun e=>h (UInt32.lt_iff_toNat_lt.mpr e)
    simp [max_u32,Id.run,pure,h,show a.toNat≤b.toNat by omega]

theorem sub32_exact (a b : UInt32) (h:b.toNat≤a.toNat) :
    (a-b).toNat=a.toNat-b.toNat := by
  simp [UInt32.toNat_sub]
  have ha:=a.toNat_lt
  have hb:=b.toNat_lt
  omega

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

theorem mask32_rank (align : UInt32) (k : Nat) (_hk:k<32)
    (ha:align.toNat=2^k) :
    (~~~(align-1)).toNat=(2^32-1)-(2^k-1) := by
  rw [UInt32.toNat_not,sub32_exact align 1 (by
    have hp:=Nat.two_pow_pos k
    change 1≤align.toNat
    omega),ha]
  try rfl

theorem align_route (offset align : UInt32) :
    align_up offset align=(offset+(align-1)) &&& ~~~(align-1) := by
  simp [align_up,Id.run,pure]

theorem align_wrapped_rank (offset align : UInt32) (k : Nat) (hk:k<32)
    (ha:align.toNat=2^k) :
    (align_up offset align).toNat=
      2^k * (((offset.toNat+2^k-1)%M)/2^k) := by
  have hp:=Nat.two_pow_pos k
  have hsub:(align-1).toNat=2^k-1 := by
    rw [sub32_exact align 1 (by change 1≤align.toNat; omega),ha]
    rfl
  have hx:(offset+(align-1)).toNat<2^32 := (offset+(align-1)).toNat_lt
  rw [align_route,UInt32.toNat_and,mask32_rank align k hk ha,high_mask_rank _ k (by omega) hx,
    UInt32.toNat_add,hsub]
  change 2^k*((offset.toNat+(2^k-1))%M/2^k)=_
  rw [show offset.toNat+(2^k-1)=offset.toNat+2^k-1 by omega]

theorem align_nowrap_rank (offset align : UInt32) (k : Nat) (hk:k<32)
    (ha:align.toNat=2^k) (hn:offset.toNat+2^k-1<M) :
    (align_up offset align).toNat=2^k*((offset.toNat+2^k-1)/2^k) := by
  rw [align_wrapped_rank offset align k hk ha,Nat.mod_eq_of_lt hn]

theorem align_multiple (offset align : UInt32) (k : Nat) (hk:k<32)
    (ha:align.toNat=2^k) :
    (align_up offset align).toNat%2^k=0 := by
  rw [align_wrapped_rank offset align k hk ha,Nat.mul_mod_right]

theorem align_interval (offset align : UInt32) (k : Nat) (hk:k<32)
    (ha:align.toNat=2^k) (hn:offset.toNat+2^k-1<M) :
    offset.toNat≤(align_up offset align).toNat ∧
      (align_up offset align).toNat<offset.toNat+2^k := by
  rw [align_nowrap_rank offset align k hk ha hn]
  have h:=Nat.mod_add_div (offset.toNat+2^k-1) (2^k)
  have hb:=Nat.mod_lt (offset.toNat+2^k-1) (Nat.two_pow_pos k)
  omega

theorem accepted_offset_align_nowrap (offset align : UInt32) (k : Nat) (hk:k<32)
    (ha:align.toNat=2^k) (ho:offset.toNat≤2147483647) :
    offset.toNat+2^k-1<M := by
  have hp:(2:Nat)^k≤2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold M
  omega

theorem accepted_offset_align_interval (offset align : UInt32) (k : Nat) (hk:k<32)
    (ha:align.toNat=2^k) (ho:offset.toNat≤2147483647) :
    offset.toNat≤(align_up offset align).toNat ∧
      (align_up offset align).toNat<offset.toNat+2^k := by
  exact align_interval offset align k hk ha
    (accepted_offset_align_nowrap offset align k hk ha ho)

theorem tail_exact (offset : UInt32) (ho:offset.toNat≤2147483647) :
    (max_u32 (align_up offset 8) 8).toNat=max (8*((offset.toNat+7)/8)) 8 := by
  rw [max_rank,align_nowrap_rank offset 8 3 (by decide) (by decide) (by unfold M; omega)]
  try rfl

theorem tail_bounds (offset : UInt32) (ho:offset.toNat≤2147483647) :
    8≤(max_u32 (align_up offset 8) 8).toNat ∧
      (max_u32 (align_up offset 8) 8).toNat≤2147483648 ∧
      offset.toNat≤(max_u32 (align_up offset 8) 8).toNat ∧
      (max_u32 (align_up offset 8) 8).toNat%8=0 := by
  rw [tail_exact offset ho]
  have h:=Nat.mod_add_div (offset.toNat+7) 8
  have hb:=Nat.mod_lt (offset.toNat+7) (by decide : 0<8)
  by_cases hm:8*((offset.toNat+7)/8)≤8
  · rw [Nat.max_eq_right hm]
    omega
  · rw [Nat.max_eq_left (by omega)]
    omega

-- Actual emitted compiler layout arithmetic controls.
example : next_offset (-2147483648) 0 = (-2147483648) := by decide
example : fits_i32 (-2147483648) = false := by decide
example : next_offset (-2147483648) 1 = (-2147483647) := by decide
example : fits_i32 (-2147483647) = false := by decide
example : next_offset (-2147483648) 2 = (-2147483646) := by decide
example : fits_i32 (-2147483646) = false := by decide
example : next_offset (-2147483648) 7 = (-2147483641) := by decide
example : fits_i32 (-2147483641) = false := by decide
example : next_offset (-2147483648) 2147483647 = (-1) := by decide
example : fits_i32 (-1) = false := by decide
example : next_offset (-2147483648) 2147483648 = 0 := by decide
example : fits_i32 0 = true := by decide
example : next_offset (-2147483648) 2147483649 = 1 := by decide
example : fits_i32 1 = true := by decide
example : next_offset (-2147483648) 4294967294 = 2147483646 := by decide
example : fits_i32 2147483646 = true := by decide
example : next_offset (-2147483648) 4294967295 = 2147483647 := by decide
example : fits_i32 2147483647 = true := by decide
example : next_offset (-2147483647) 0 = (-2147483647) := by decide
example : next_offset (-2147483647) 1 = (-2147483646) := by decide
example : next_offset (-2147483647) 2 = (-2147483645) := by decide
example : fits_i32 (-2147483645) = false := by decide
example : next_offset (-2147483647) 7 = (-2147483640) := by decide
example : fits_i32 (-2147483640) = false := by decide
example : next_offset (-2147483647) 2147483647 = 0 := by decide
example : next_offset (-2147483647) 2147483648 = 1 := by decide
example : next_offset (-2147483647) 2147483649 = 2 := by decide
example : fits_i32 2 = true := by decide
example : next_offset (-2147483647) 4294967294 = 2147483647 := by decide
example : next_offset (-2147483647) 4294967295 = 2147483648 := by decide
example : fits_i32 2147483648 = false := by decide
example : next_offset (-1) 0 = (-1) := by decide
example : next_offset (-1) 1 = 0 := by decide
example : next_offset (-1) 2 = 1 := by decide
example : next_offset (-1) 7 = 6 := by decide
example : fits_i32 6 = true := by decide
example : next_offset (-1) 2147483647 = 2147483646 := by decide
example : next_offset (-1) 2147483648 = 2147483647 := by decide
example : next_offset (-1) 2147483649 = 2147483648 := by decide
example : next_offset (-1) 4294967294 = 4294967293 := by decide
example : fits_i32 4294967293 = false := by decide
example : next_offset (-1) 4294967295 = 4294967294 := by decide
example : fits_i32 4294967294 = false := by decide
example : next_offset 0 0 = 0 := by decide
example : next_offset 0 1 = 1 := by decide
example : next_offset 0 2 = 2 := by decide
example : next_offset 0 7 = 7 := by decide
example : fits_i32 7 = true := by decide
example : next_offset 0 2147483647 = 2147483647 := by decide
example : next_offset 0 2147483648 = 2147483648 := by decide
example : next_offset 0 2147483649 = 2147483649 := by decide
example : fits_i32 2147483649 = false := by decide
example : next_offset 0 4294967294 = 4294967294 := by decide
example : next_offset 0 4294967295 = 4294967295 := by decide
example : fits_i32 4294967295 = false := by decide
example : next_offset 1 0 = 1 := by decide
example : next_offset 1 1 = 2 := by decide
example : next_offset 1 2 = 3 := by decide
example : fits_i32 3 = true := by decide
example : next_offset 1 7 = 8 := by decide
example : fits_i32 8 = true := by decide
example : next_offset 1 2147483647 = 2147483648 := by decide
example : next_offset 1 2147483648 = 2147483649 := by decide
example : next_offset 1 2147483649 = 2147483650 := by decide
example : fits_i32 2147483650 = false := by decide
example : next_offset 1 4294967294 = 4294967295 := by decide
example : next_offset 1 4294967295 = 4294967296 := by decide
example : fits_i32 4294967296 = false := by decide
example : next_offset 7 0 = 7 := by decide
example : next_offset 7 1 = 8 := by decide
example : next_offset 7 2 = 9 := by decide
example : fits_i32 9 = true := by decide
example : next_offset 7 7 = 14 := by decide
example : fits_i32 14 = true := by decide
example : next_offset 7 2147483647 = 2147483654 := by decide
example : fits_i32 2147483654 = false := by decide
example : next_offset 7 2147483648 = 2147483655 := by decide
example : fits_i32 2147483655 = false := by decide
example : next_offset 7 2147483649 = 2147483656 := by decide
example : fits_i32 2147483656 = false := by decide
example : next_offset 7 4294967294 = 4294967301 := by decide
example : fits_i32 4294967301 = false := by decide
example : next_offset 7 4294967295 = 4294967302 := by decide
example : fits_i32 4294967302 = false := by decide
example : next_offset 2147483646 0 = 2147483646 := by decide
example : next_offset 2147483646 1 = 2147483647 := by decide
example : next_offset 2147483646 2 = 2147483648 := by decide
example : next_offset 2147483646 7 = 2147483653 := by decide
example : fits_i32 2147483653 = false := by decide
example : next_offset 2147483646 2147483647 = 4294967293 := by decide
example : next_offset 2147483646 2147483648 = 4294967294 := by decide
example : next_offset 2147483646 2147483649 = 4294967295 := by decide
example : next_offset 2147483646 4294967294 = 6442450940 := by decide
example : fits_i32 6442450940 = false := by decide
example : next_offset 2147483646 4294967295 = 6442450941 := by decide
example : fits_i32 6442450941 = false := by decide
example : next_offset 2147483647 0 = 2147483647 := by decide
example : next_offset 2147483647 1 = 2147483648 := by decide
example : next_offset 2147483647 2 = 2147483649 := by decide
example : next_offset 2147483647 7 = 2147483654 := by decide
example : next_offset 2147483647 2147483647 = 4294967294 := by decide
example : next_offset 2147483647 2147483648 = 4294967295 := by decide
example : next_offset 2147483647 2147483649 = 4294967296 := by decide
example : next_offset 2147483647 4294967294 = 6442450941 := by decide
example : next_offset 2147483647 4294967295 = 6442450942 := by decide
example : fits_i32 6442450942 = false := by decide
example : align_up 0 1 = 0 := by decide
example : align_up 0 2 = 0 := by decide
example : align_up 0 4 = 0 := by decide
example : align_up 0 8 = 0 := by decide
example : align_up 0 16 = 0 := by decide
example : align_up 0 32 = 0 := by decide
example : align_up 0 64 = 0 := by decide
example : align_up 0 128 = 0 := by decide
example : align_up 0 256 = 0 := by decide
example : align_up 0 512 = 0 := by decide
example : align_up 0 1024 = 0 := by decide
example : align_up 0 2048 = 0 := by decide
example : align_up 0 4096 = 0 := by decide
example : align_up 0 8192 = 0 := by decide
example : align_up 0 16384 = 0 := by decide
example : align_up 0 32768 = 0 := by decide
example : align_up 0 65536 = 0 := by decide
example : align_up 0 131072 = 0 := by decide
example : align_up 0 262144 = 0 := by decide
example : align_up 0 524288 = 0 := by decide
example : align_up 0 1048576 = 0 := by decide
example : align_up 0 2097152 = 0 := by decide
example : align_up 0 4194304 = 0 := by decide
example : align_up 0 8388608 = 0 := by decide
example : align_up 0 16777216 = 0 := by decide
example : align_up 0 33554432 = 0 := by decide
example : align_up 0 67108864 = 0 := by decide
example : align_up 0 134217728 = 0 := by decide
example : align_up 0 268435456 = 0 := by decide
example : align_up 0 536870912 = 0 := by decide
example : align_up 0 1073741824 = 0 := by decide
example : align_up 0 2147483648 = 0 := by decide
example : align_up 1 1 = 1 := by decide
example : align_up 1 2 = 2 := by decide
example : align_up 1 4 = 4 := by decide
example : align_up 1 8 = 8 := by decide
example : align_up 1 16 = 16 := by decide
example : align_up 1 32 = 32 := by decide
example : align_up 1 64 = 64 := by decide
example : align_up 1 128 = 128 := by decide
example : align_up 1 256 = 256 := by decide
example : align_up 1 512 = 512 := by decide
example : align_up 1 1024 = 1024 := by decide
example : align_up 1 2048 = 2048 := by decide
example : align_up 1 4096 = 4096 := by decide
example : align_up 1 8192 = 8192 := by decide
example : align_up 1 16384 = 16384 := by decide
example : align_up 1 32768 = 32768 := by decide
example : align_up 1 65536 = 65536 := by decide
example : align_up 1 131072 = 131072 := by decide
example : align_up 1 262144 = 262144 := by decide
example : align_up 1 524288 = 524288 := by decide
example : align_up 1 1048576 = 1048576 := by decide
example : align_up 1 2097152 = 2097152 := by decide
example : align_up 1 4194304 = 4194304 := by decide
example : align_up 1 8388608 = 8388608 := by decide
example : align_up 1 16777216 = 16777216 := by decide
example : align_up 1 33554432 = 33554432 := by decide
example : align_up 1 67108864 = 67108864 := by decide
example : align_up 1 134217728 = 134217728 := by decide
example : align_up 1 268435456 = 268435456 := by decide
example : align_up 1 536870912 = 536870912 := by decide
example : align_up 1 1073741824 = 1073741824 := by decide
example : align_up 1 2147483648 = 2147483648 := by decide
example : align_up 2 1 = 2 := by decide
example : align_up 2 2 = 2 := by decide
example : align_up 2 4 = 4 := by decide
example : align_up 2 8 = 8 := by decide
example : align_up 2 16 = 16 := by decide
example : align_up 2 32 = 32 := by decide
example : align_up 2 64 = 64 := by decide
example : align_up 2 128 = 128 := by decide
example : align_up 2 256 = 256 := by decide
example : align_up 2 512 = 512 := by decide
example : align_up 2 1024 = 1024 := by decide
example : align_up 2 2048 = 2048 := by decide
example : align_up 2 4096 = 4096 := by decide
example : align_up 2 8192 = 8192 := by decide
example : align_up 2 16384 = 16384 := by decide
example : align_up 2 32768 = 32768 := by decide
example : align_up 2 65536 = 65536 := by decide
example : align_up 2 131072 = 131072 := by decide
example : align_up 2 262144 = 262144 := by decide
example : align_up 2 524288 = 524288 := by decide
example : align_up 2 1048576 = 1048576 := by decide
example : align_up 2 2097152 = 2097152 := by decide
example : align_up 2 4194304 = 4194304 := by decide
example : align_up 2 8388608 = 8388608 := by decide
example : align_up 2 16777216 = 16777216 := by decide
example : align_up 2 33554432 = 33554432 := by decide
example : align_up 2 67108864 = 67108864 := by decide
example : align_up 2 134217728 = 134217728 := by decide
example : align_up 2 268435456 = 268435456 := by decide
example : align_up 2 536870912 = 536870912 := by decide
example : align_up 2 1073741824 = 1073741824 := by decide
example : align_up 2 2147483648 = 2147483648 := by decide
example : align_up 7 1 = 7 := by decide
example : align_up 7 2 = 8 := by decide
example : align_up 7 4 = 8 := by decide
example : align_up 7 8 = 8 := by decide
example : align_up 7 16 = 16 := by decide
example : align_up 7 32 = 32 := by decide
example : align_up 7 64 = 64 := by decide
example : align_up 7 128 = 128 := by decide
example : align_up 7 256 = 256 := by decide
example : align_up 7 512 = 512 := by decide
example : align_up 7 1024 = 1024 := by decide
example : align_up 7 2048 = 2048 := by decide
example : align_up 7 4096 = 4096 := by decide
example : align_up 7 8192 = 8192 := by decide
example : align_up 7 16384 = 16384 := by decide
example : align_up 7 32768 = 32768 := by decide
example : align_up 7 65536 = 65536 := by decide
example : align_up 7 131072 = 131072 := by decide
example : align_up 7 262144 = 262144 := by decide
example : align_up 7 524288 = 524288 := by decide
example : align_up 7 1048576 = 1048576 := by decide
example : align_up 7 2097152 = 2097152 := by decide
example : align_up 7 4194304 = 4194304 := by decide
example : align_up 7 8388608 = 8388608 := by decide
example : align_up 7 16777216 = 16777216 := by decide
example : align_up 7 33554432 = 33554432 := by decide
example : align_up 7 67108864 = 67108864 := by decide
example : align_up 7 134217728 = 134217728 := by decide
example : align_up 7 268435456 = 268435456 := by decide
example : align_up 7 536870912 = 536870912 := by decide
example : align_up 7 1073741824 = 1073741824 := by decide
example : align_up 7 2147483648 = 2147483648 := by decide
example : align_up 2147483647 1 = 2147483647 := by decide
example : align_up 2147483647 2 = 2147483648 := by decide
example : align_up 2147483647 4 = 2147483648 := by decide
example : align_up 2147483647 8 = 2147483648 := by decide
example : align_up 2147483647 16 = 2147483648 := by decide
example : align_up 2147483647 32 = 2147483648 := by decide
example : align_up 2147483647 64 = 2147483648 := by decide
example : align_up 2147483647 128 = 2147483648 := by decide
example : align_up 2147483647 256 = 2147483648 := by decide
example : align_up 2147483647 512 = 2147483648 := by decide
example : align_up 2147483647 1024 = 2147483648 := by decide
example : align_up 2147483647 2048 = 2147483648 := by decide
example : align_up 2147483647 4096 = 2147483648 := by decide
example : align_up 2147483647 8192 = 2147483648 := by decide
example : align_up 2147483647 16384 = 2147483648 := by decide
example : align_up 2147483647 32768 = 2147483648 := by decide
example : align_up 2147483647 65536 = 2147483648 := by decide
example : align_up 2147483647 131072 = 2147483648 := by decide
example : align_up 2147483647 262144 = 2147483648 := by decide
example : align_up 2147483647 524288 = 2147483648 := by decide
example : align_up 2147483647 1048576 = 2147483648 := by decide
example : align_up 2147483647 2097152 = 2147483648 := by decide
example : align_up 2147483647 4194304 = 2147483648 := by decide
example : align_up 2147483647 8388608 = 2147483648 := by decide
example : align_up 2147483647 16777216 = 2147483648 := by decide
example : align_up 2147483647 33554432 = 2147483648 := by decide
example : align_up 2147483647 67108864 = 2147483648 := by decide
example : align_up 2147483647 134217728 = 2147483648 := by decide
example : align_up 2147483647 268435456 = 2147483648 := by decide
example : align_up 2147483647 536870912 = 2147483648 := by decide
example : align_up 2147483647 1073741824 = 2147483648 := by decide
example : align_up 2147483647 2147483648 = 2147483648 := by decide
example : align_up 2147483648 1 = 2147483648 := by decide
example : align_up 2147483648 2 = 2147483648 := by decide
example : align_up 2147483648 4 = 2147483648 := by decide
example : align_up 2147483648 8 = 2147483648 := by decide
example : align_up 2147483648 16 = 2147483648 := by decide
example : align_up 2147483648 32 = 2147483648 := by decide
example : align_up 2147483648 64 = 2147483648 := by decide
example : align_up 2147483648 128 = 2147483648 := by decide
example : align_up 2147483648 256 = 2147483648 := by decide
example : align_up 2147483648 512 = 2147483648 := by decide
example : align_up 2147483648 1024 = 2147483648 := by decide
example : align_up 2147483648 2048 = 2147483648 := by decide
example : align_up 2147483648 4096 = 2147483648 := by decide
example : align_up 2147483648 8192 = 2147483648 := by decide
example : align_up 2147483648 16384 = 2147483648 := by decide
example : align_up 2147483648 32768 = 2147483648 := by decide
example : align_up 2147483648 65536 = 2147483648 := by decide
example : align_up 2147483648 131072 = 2147483648 := by decide
example : align_up 2147483648 262144 = 2147483648 := by decide
example : align_up 2147483648 524288 = 2147483648 := by decide
example : align_up 2147483648 1048576 = 2147483648 := by decide
example : align_up 2147483648 2097152 = 2147483648 := by decide
example : align_up 2147483648 4194304 = 2147483648 := by decide
example : align_up 2147483648 8388608 = 2147483648 := by decide
example : align_up 2147483648 16777216 = 2147483648 := by decide
example : align_up 2147483648 33554432 = 2147483648 := by decide
example : align_up 2147483648 67108864 = 2147483648 := by decide
example : align_up 2147483648 134217728 = 2147483648 := by decide
example : align_up 2147483648 268435456 = 2147483648 := by decide
example : align_up 2147483648 536870912 = 2147483648 := by decide
example : align_up 2147483648 1073741824 = 2147483648 := by decide
example : align_up 2147483648 2147483648 = 2147483648 := by decide
example : align_up 2147483649 1 = 2147483649 := by decide
example : align_up 2147483649 2 = 2147483650 := by decide
example : align_up 2147483649 4 = 2147483652 := by decide
example : align_up 2147483649 8 = 2147483656 := by decide
example : align_up 2147483649 16 = 2147483664 := by decide
example : align_up 2147483649 32 = 2147483680 := by decide
example : align_up 2147483649 64 = 2147483712 := by decide
example : align_up 2147483649 128 = 2147483776 := by decide
example : align_up 2147483649 256 = 2147483904 := by decide
example : align_up 2147483649 512 = 2147484160 := by decide
example : align_up 2147483649 1024 = 2147484672 := by decide
example : align_up 2147483649 2048 = 2147485696 := by decide
example : align_up 2147483649 4096 = 2147487744 := by decide
example : align_up 2147483649 8192 = 2147491840 := by decide
example : align_up 2147483649 16384 = 2147500032 := by decide
example : align_up 2147483649 32768 = 2147516416 := by decide
example : align_up 2147483649 65536 = 2147549184 := by decide
example : align_up 2147483649 131072 = 2147614720 := by decide
example : align_up 2147483649 262144 = 2147745792 := by decide
example : align_up 2147483649 524288 = 2148007936 := by decide
example : align_up 2147483649 1048576 = 2148532224 := by decide
example : align_up 2147483649 2097152 = 2149580800 := by decide
example : align_up 2147483649 4194304 = 2151677952 := by decide
example : align_up 2147483649 8388608 = 2155872256 := by decide
example : align_up 2147483649 16777216 = 2164260864 := by decide
example : align_up 2147483649 33554432 = 2181038080 := by decide
example : align_up 2147483649 67108864 = 2214592512 := by decide
example : align_up 2147483649 134217728 = 2281701376 := by decide
example : align_up 2147483649 268435456 = 2415919104 := by decide
example : align_up 2147483649 536870912 = 2684354560 := by decide
example : align_up 2147483649 1073741824 = 3221225472 := by decide
example : align_up 2147483649 2147483648 = 0 := by decide
example : align_up 4294967294 1 = 4294967294 := by decide
example : align_up 4294967294 2 = 4294967294 := by decide
example : align_up 4294967294 4 = 0 := by decide
example : align_up 4294967294 8 = 0 := by decide
example : align_up 4294967294 16 = 0 := by decide
example : align_up 4294967294 32 = 0 := by decide
example : align_up 4294967294 64 = 0 := by decide
example : align_up 4294967294 128 = 0 := by decide
example : align_up 4294967294 256 = 0 := by decide
example : align_up 4294967294 512 = 0 := by decide
example : align_up 4294967294 1024 = 0 := by decide
example : align_up 4294967294 2048 = 0 := by decide
example : align_up 4294967294 4096 = 0 := by decide
example : align_up 4294967294 8192 = 0 := by decide
example : align_up 4294967294 16384 = 0 := by decide
example : align_up 4294967294 32768 = 0 := by decide
example : align_up 4294967294 65536 = 0 := by decide
example : align_up 4294967294 131072 = 0 := by decide
example : align_up 4294967294 262144 = 0 := by decide
example : align_up 4294967294 524288 = 0 := by decide
example : align_up 4294967294 1048576 = 0 := by decide
example : align_up 4294967294 2097152 = 0 := by decide
example : align_up 4294967294 4194304 = 0 := by decide
example : align_up 4294967294 8388608 = 0 := by decide
example : align_up 4294967294 16777216 = 0 := by decide
example : align_up 4294967294 33554432 = 0 := by decide
example : align_up 4294967294 67108864 = 0 := by decide
example : align_up 4294967294 134217728 = 0 := by decide
example : align_up 4294967294 268435456 = 0 := by decide
example : align_up 4294967294 536870912 = 0 := by decide
example : align_up 4294967294 1073741824 = 0 := by decide
example : align_up 4294967294 2147483648 = 0 := by decide
example : align_up 4294967295 1 = 4294967295 := by decide
example : align_up 4294967295 2 = 0 := by decide
example : align_up 4294967295 4 = 0 := by decide
example : align_up 4294967295 8 = 0 := by decide
example : align_up 4294967295 16 = 0 := by decide
example : align_up 4294967295 32 = 0 := by decide
example : align_up 4294967295 64 = 0 := by decide
example : align_up 4294967295 128 = 0 := by decide
example : align_up 4294967295 256 = 0 := by decide
example : align_up 4294967295 512 = 0 := by decide
example : align_up 4294967295 1024 = 0 := by decide
example : align_up 4294967295 2048 = 0 := by decide
example : align_up 4294967295 4096 = 0 := by decide
example : align_up 4294967295 8192 = 0 := by decide
example : align_up 4294967295 16384 = 0 := by decide
example : align_up 4294967295 32768 = 0 := by decide
example : align_up 4294967295 65536 = 0 := by decide
example : align_up 4294967295 131072 = 0 := by decide
example : align_up 4294967295 262144 = 0 := by decide
example : align_up 4294967295 524288 = 0 := by decide
example : align_up 4294967295 1048576 = 0 := by decide
example : align_up 4294967295 2097152 = 0 := by decide
example : align_up 4294967295 4194304 = 0 := by decide
example : align_up 4294967295 8388608 = 0 := by decide
example : align_up 4294967295 16777216 = 0 := by decide
example : align_up 4294967295 33554432 = 0 := by decide
example : align_up 4294967295 67108864 = 0 := by decide
example : align_up 4294967295 134217728 = 0 := by decide
example : align_up 4294967295 268435456 = 0 := by decide
example : align_up 4294967295 536870912 = 0 := by decide
example : align_up 4294967295 1073741824 = 0 := by decide
example : align_up 4294967295 2147483648 = 0 := by decide
example : max_u32 0 0 = 0 := by decide
example : max_u32 0 1 = 1 := by decide
example : max_u32 0 2 = 2 := by decide
example : max_u32 0 7 = 7 := by decide
example : max_u32 0 2147483647 = 2147483647 := by decide
example : max_u32 0 2147483648 = 2147483648 := by decide
example : max_u32 0 2147483649 = 2147483649 := by decide
example : max_u32 0 4294967294 = 4294967294 := by decide
example : max_u32 0 4294967295 = 4294967295 := by decide
example : max_u32 1 0 = 1 := by decide
example : max_u32 1 1 = 1 := by decide
example : max_u32 1 2 = 2 := by decide
example : max_u32 1 7 = 7 := by decide
example : max_u32 1 2147483647 = 2147483647 := by decide
example : max_u32 1 2147483648 = 2147483648 := by decide
example : max_u32 1 2147483649 = 2147483649 := by decide
example : max_u32 1 4294967294 = 4294967294 := by decide
example : max_u32 1 4294967295 = 4294967295 := by decide
example : max_u32 2 0 = 2 := by decide
example : max_u32 2 1 = 2 := by decide
example : max_u32 2 2 = 2 := by decide
example : max_u32 2 7 = 7 := by decide
example : max_u32 2 2147483647 = 2147483647 := by decide
example : max_u32 2 2147483648 = 2147483648 := by decide
example : max_u32 2 2147483649 = 2147483649 := by decide
example : max_u32 2 4294967294 = 4294967294 := by decide
example : max_u32 2 4294967295 = 4294967295 := by decide
example : max_u32 7 0 = 7 := by decide
example : max_u32 7 1 = 7 := by decide
example : max_u32 7 2 = 7 := by decide
example : max_u32 7 7 = 7 := by decide
example : max_u32 7 2147483647 = 2147483647 := by decide
example : max_u32 7 2147483648 = 2147483648 := by decide
example : max_u32 7 2147483649 = 2147483649 := by decide
example : max_u32 7 4294967294 = 4294967294 := by decide
example : max_u32 7 4294967295 = 4294967295 := by decide
example : max_u32 2147483647 0 = 2147483647 := by decide
example : max_u32 2147483647 1 = 2147483647 := by decide
example : max_u32 2147483647 2 = 2147483647 := by decide
example : max_u32 2147483647 7 = 2147483647 := by decide
example : max_u32 2147483647 2147483647 = 2147483647 := by decide
example : max_u32 2147483647 2147483648 = 2147483648 := by decide
example : max_u32 2147483647 2147483649 = 2147483649 := by decide
example : max_u32 2147483647 4294967294 = 4294967294 := by decide
example : max_u32 2147483647 4294967295 = 4294967295 := by decide
example : max_u32 2147483648 0 = 2147483648 := by decide
example : max_u32 2147483648 1 = 2147483648 := by decide
example : max_u32 2147483648 2 = 2147483648 := by decide
example : max_u32 2147483648 7 = 2147483648 := by decide
example : max_u32 2147483648 2147483647 = 2147483648 := by decide
example : max_u32 2147483648 2147483648 = 2147483648 := by decide
example : max_u32 2147483648 2147483649 = 2147483649 := by decide
example : max_u32 2147483648 4294967294 = 4294967294 := by decide
example : max_u32 2147483648 4294967295 = 4294967295 := by decide
example : max_u32 2147483649 0 = 2147483649 := by decide
example : max_u32 2147483649 1 = 2147483649 := by decide
example : max_u32 2147483649 2 = 2147483649 := by decide
example : max_u32 2147483649 7 = 2147483649 := by decide
example : max_u32 2147483649 2147483647 = 2147483649 := by decide
example : max_u32 2147483649 2147483648 = 2147483649 := by decide
example : max_u32 2147483649 2147483649 = 2147483649 := by decide
example : max_u32 2147483649 4294967294 = 4294967294 := by decide
example : max_u32 2147483649 4294967295 = 4294967295 := by decide
example : max_u32 4294967294 0 = 4294967294 := by decide
example : max_u32 4294967294 1 = 4294967294 := by decide
example : max_u32 4294967294 2 = 4294967294 := by decide
example : max_u32 4294967294 7 = 4294967294 := by decide
example : max_u32 4294967294 2147483647 = 4294967294 := by decide
example : max_u32 4294967294 2147483648 = 4294967294 := by decide
example : max_u32 4294967294 2147483649 = 4294967294 := by decide
example : max_u32 4294967294 4294967294 = 4294967294 := by decide
example : max_u32 4294967294 4294967295 = 4294967295 := by decide
example : max_u32 4294967295 0 = 4294967295 := by decide
example : max_u32 4294967295 1 = 4294967295 := by decide
example : max_u32 4294967295 2 = 4294967295 := by decide
example : max_u32 4294967295 7 = 4294967295 := by decide
example : max_u32 4294967295 2147483647 = 4294967295 := by decide
example : max_u32 4294967295 2147483648 = 4294967295 := by decide
example : max_u32 4294967295 2147483649 = 4294967295 := by decide
example : max_u32 4294967295 4294967294 = 4294967295 := by decide
example : max_u32 4294967295 4294967295 = 4294967295 := by decide
example : max_u32 (align_up 0 8) 8 = 8 := by decide
example : max_u32 (align_up 1 8) 8 = 8 := by decide
example : max_u32 (align_up 7 8) 8 = 8 := by decide
example : max_u32 (align_up 8 8) 8 = 8 := by decide
example : max_u32 (align_up 9 8) 8 = 16 := by decide
example : max_u32 (align_up 2147483639 8) 8 = 2147483640 := by decide
example : max_u32 (align_up 2147483640 8) 8 = 2147483640 := by decide
example : max_u32 (align_up 2147483647 8) 8 = 2147483648 := by decide
example : next_offset 8 4294967295 = 4294967303 := by decide
example : align_up 8 8 = 8 := by decide
example : max_u32 8 16 = 16 := by decide
#print axioms unsigned_widen
#print axioms next_route
#print axioms next_rank
#print axioms next_bounds
#print axioms fits_exact
#print axioms next_accept
#print axioms next_nonnegative_accept
#print axioms next_safe_narrow
#print axioms max_rank
#print axioms sub32_exact
#print axioms power_mask_factor
#print axioms high_mask_rank
#print axioms mask32_rank
#print axioms align_route
#print axioms align_wrapped_rank
#print axioms align_nowrap_rank
#print axioms align_multiple
#print axioms align_interval
#print axioms accepted_offset_align_nowrap
#print axioms accepted_offset_align_interval
#print axioms tail_exact
#print axioms tail_bounds
end Vesper.CheckLayoutOffsetProof
