import LexerWordExtract

namespace Vesper.LexerWordProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem cast8_rank (x : UInt64) :
    (UInt8.ofInt (Int.ofNat x.toNat)).toNat=x.toNat%256 := by
  unfold UInt8.ofInt
  change (UInt8.ofNat ((Int.ofNat x.toNat)%256).toNat).toNat=_
  have he : (Int.ofNat x.toNat)%256 = Int.ofNat (x.toNat%256) := by
    change (↑x.toNat:Int) % (↑(256:Nat):Int) = ↑(x.toNat%256)
    rw [Int.natCast_emod]
  rw [he]
  change (UInt8.ofNat (x.toNat%256)).toNat=x.toNat%256
  rw [UInt8.toNat_ofNat',Nat.mod_mod]

theorem shift_count_rank (x n : UInt64) :
    (x >>> n).toNat=x.toNat/2^(n.toNat%64) := by
  change (x.toBitVec >>> (n%64).toNat).toNat=_
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_mod]
  rfl

theorem cast_count (n : UInt32) :
    (UInt64.ofInt ((Int.ofNat n.toNat)%64)).toNat=n.toNat%64 := by
  unfold UInt64.ofInt
  change (UInt64.ofNat (((Int.ofNat n.toNat)%64)%(2^64:Int)).toNat).toNat=_
  have he : (Int.ofNat n.toNat)%64 = Int.ofNat (n.toNat%64) := by
    change (↑n.toNat:Int) % (↑(64:Nat):Int) = ↑(n.toNat%64)
    rw [Int.natCast_emod]
  rw [he]
  have hh : (Int.ofNat (n.toNat%64)) % (2^64:Int) = Int.ofNat (n.toNat%64) :=
    Int.emod_eq_of_lt (by change 0≤(n.toNat%64:Int); omega) (by
      have h:=Nat.mod_lt n.toNat (by decide : 0<64)
      change (n.toNat%64:Int)<2^64
      omega)
  rw [hh]
  change (UInt64.ofNat (n.toNat%64)).toNat=n.toNat%64
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (show n.toNat%64<2^64 by
    have h:=Nat.mod_lt n.toNat (by decide : 0<64); omega)]

theorem field_route (x : UInt64) (n : UInt32) :
    field x n=UInt8.ofInt (Int.ofNat
      (x >>> UInt64.ofInt ((Int.ofNat n.toNat)%64)).toNat) := by
  simp [field,Id.run,pure]

theorem field_rank (x : UInt64) (n : UInt32) :
    (field x n).toNat=x.toNat/2^(n.toNat%64)%256 := by
  rw [field_route,cast8_rank,shift_count_rank,cast_count,Nat.mod_mod]

theorem byte_route (x : UInt64) (i : UInt32) :
    byte_of x i=field x (i*8) := by
  rw [field_route]
  simp [byte_of,Id.run,pure]

theorem byte_rank_periodic (x : UInt64) (i : UInt32) :
    (byte_of x i).toNat=x.toNat/2^(8*(i.toNat%8))%256 := by
  rw [byte_route,field_rank,UInt32.toNat_mul]
  change x.toNat/2^((i.toNat*8%4294967296)%64)%256=_
  rw [Nat.mod_mod_of_dvd _ (by decide : 64∣4294967296)]
  have h:=Nat.mod_add_div i.toNat 8
  have hr: i.toNat%8<8 := Nat.mod_lt _ (by decide)
  have he:(i.toNat*8)%64=8*(i.toNat%8) := by omega
  rw [he]

theorem byte_rank (x : UInt64) (i : UInt32) (h:i.toNat<8) :
    (byte_of x i).toNat=x.toNat/256^i.toNat%256 := by
  rw [byte_rank_periodic,Nat.mod_eq_of_lt h]
  have hp : (2:Nat)^(8*i.toNat)=256^i.toNat := by rw [Nat.pow_mul]
  rw [hp]

theorem byte_bound (x : UInt64) (i : UInt32) :
    (byte_of x i).toNat<256 := (byte_of x i).toNat_lt

theorem prefix_route (x n : UInt64) :
    prefix_word x n=if 8≤n then x else x &&& (shl 1 (narrow (shl n 3))-1) := by
  by_cases hn:8≤n <;> simp [prefix_word,Id.run,pure,hn]

theorem prefix_mask (n : UInt64) (h:n.toNat<8) :
    (shl 1 (narrow (shl n 3))-1).toNat=256^n.toNat-1 := by
  have hn : n.toNat=0 ∨ n.toNat=1 ∨ n.toNat=2 ∨ n.toNat=3 ∨
    n.toNat=4 ∨ n.toNat=5 ∨ n.toNat=6 ∨ n.toNat=7 := by omega
  rcases hn with h0|h0|h0|h0|h0|h0|h0|h0
  all_goals
    have he : n=UInt64.ofNat n.toNat := by
      rw [←UInt64.toNat_inj,UInt64.toNat_ofNat']
      exact (Nat.mod_eq_of_lt n.toNat_lt).symm
    rw [h0] at he
    rw [he]
    decide

theorem prefix_rank (x n : UInt64) :
    (prefix_word x n).toNat=x.toNat % 256^(min n.toNat 8) := by
  rw [prefix_route]
  by_cases h:8≤n
  · have hn:=UInt64.le_iff_toNat_le.mp h
    change 8≤n.toNat at hn
    rw [ite_eq_left h,Nat.min_eq_right hn]
    change x.toNat=x.toNat%18446744073709551616
    exact (Nat.mod_eq_of_lt x.toNat_lt).symm
  · have hn : n.toNat<8 := by
      have he:¬8≤n.toNat := fun ht=>h (UInt64.le_iff_toNat_le.mpr ht)
      omega
    rw [ite_eq_right h,UInt64.toNat_and,prefix_mask n hn,Nat.min_eq_left (by omega)]
    have hp : (256:Nat)^n.toNat=2^(8*n.toNat) := by rw [Nat.pow_mul]
    rw [hp,Nat.and_two_pow_sub_one_eq_mod]

theorem prefix_bound (x n : UInt64) :
    (prefix_word x n).toNat<256^(min n.toNat 8) := by
  rw [prefix_rank]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem prefix_zero (x : UInt64) : prefix_word x 0=0 := by
  apply UInt64.toNat_inj.mp
  rw [prefix_rank]
  change x.toNat%1=0
  omega

theorem prefix_full (x n : UInt64) (h:8≤n.toNat) : prefix_word x n=x := by
  apply UInt64.toNat_inj.mp
  rw [prefix_rank,Nat.min_eq_right h]
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem prefix_idempotent (x n : UInt64) :
    prefix_word (prefix_word x n) n=prefix_word x n := by
  apply UInt64.toNat_inj.mp
  rw [prefix_rank]
  exact Nat.mod_eq_of_lt (prefix_bound x n)

theorem prefix_byte_kept (x n : UInt64) (i : UInt32)
    (hi:i.toNat<8) (hn:i.toNat<min n.toNat 8) :
    byte_of (prefix_word x n) i=byte_of x i := by
  apply UInt8.toNat_inj.mp
  rw [byte_rank _ _ hi,byte_rank _ _ hi,prefix_rank]
  have hd:256^(i.toNat+1)∣256^(min n.toNat 8) := Nat.pow_dvd_pow 256 (by omega)
  have hp:0<256^i.toNat := Nat.pow_pos (by decide)
  have hmul : 256^(i.toNat+1)=256^i.toNat*256 := by rw [Nat.pow_succ]
  calc
    (x.toNat % 256^(min n.toNat 8))/256^i.toNat%256 =
      ((x.toNat % 256^(min n.toNat 8))%(256^i.toNat*256))/256^i.toNat :=
        (Nat.mod_mul_right_div_self _ _ _).symm
    _ = x.toNat%(256^i.toNat*256)/256^i.toNat := by
      rw [←hmul,Nat.mod_mod_of_dvd _ hd]
    _ = x.toNat/256^i.toNat%256 := Nat.mod_mul_right_div_self _ _ _

theorem prefix_byte_zero (x n : UInt64) (i : UInt32)
    (hi:i.toNat<8) (hn:min n.toNat 8≤i.toNat) :
    byte_of (prefix_word x n) i=0 := by
  apply UInt8.toNat_inj.mp
  rw [byte_rank _ _ hi]
  have hb:=prefix_bound x n
  have hp:256^(min n.toNat 8)≤256^i.toNat := Nat.pow_le_pow_right (by decide) hn
  rw [Nat.div_eq_of_lt (by omega)]
  rfl

-- Actual emitted lexer word controls
example : field 0 0 = 0 := by decide
example : byte_of 0 0 = 0 := by decide
example : field 0 1 = 0 := by decide
example : byte_of 0 1 = 0 := by decide
example : field 0 2 = 0 := by decide
example : byte_of 0 2 = 0 := by decide
example : field 0 3 = 0 := by decide
example : byte_of 0 3 = 0 := by decide
example : field 0 4 = 0 := by decide
example : byte_of 0 4 = 0 := by decide
example : field 0 5 = 0 := by decide
example : byte_of 0 5 = 0 := by decide
example : field 0 6 = 0 := by decide
example : byte_of 0 6 = 0 := by decide
example : field 0 7 = 0 := by decide
example : byte_of 0 7 = 0 := by decide
example : field 0 8 = 0 := by decide
example : byte_of 0 8 = 0 := by decide
example : field 0 9 = 0 := by decide
example : byte_of 0 9 = 0 := by decide
example : field 0 15 = 0 := by decide
example : byte_of 0 15 = 0 := by decide
example : field 0 31 = 0 := by decide
example : byte_of 0 31 = 0 := by decide
example : field 0 32 = 0 := by decide
example : byte_of 0 32 = 0 := by decide
example : field 0 39 = 0 := by decide
example : byte_of 0 39 = 0 := by decide
example : field 0 40 = 0 := by decide
example : byte_of 0 40 = 0 := by decide
example : field 0 47 = 0 := by decide
example : byte_of 0 47 = 0 := by decide
example : field 0 48 = 0 := by decide
example : byte_of 0 48 = 0 := by decide
example : field 0 55 = 0 := by decide
example : byte_of 0 55 = 0 := by decide
example : field 0 56 = 0 := by decide
example : byte_of 0 56 = 0 := by decide
example : field 0 57 = 0 := by decide
example : byte_of 0 57 = 0 := by decide
example : field 0 63 = 0 := by decide
example : byte_of 0 63 = 0 := by decide
example : field 0 64 = 0 := by decide
example : byte_of 0 64 = 0 := by decide
example : field 0 65 = 0 := by decide
example : byte_of 0 65 = 0 := by decide
example : field 0 127 = 0 := by decide
example : byte_of 0 127 = 0 := by decide
example : field 0 128 = 0 := by decide
example : byte_of 0 128 = 0 := by decide
example : field 0 255 = 0 := by decide
example : byte_of 0 255 = 0 := by decide
example : field 0 4294967295 = 0 := by decide
example : byte_of 0 4294967295 = 0 := by decide
example : prefix_word 0 0 = 0 := by decide
example : prefix_word 0 1 = 0 := by decide
example : prefix_word 0 2 = 0 := by decide
example : prefix_word 0 3 = 0 := by decide
example : prefix_word 0 4 = 0 := by decide
example : prefix_word 0 5 = 0 := by decide
example : prefix_word 0 6 = 0 := by decide
example : prefix_word 0 7 = 0 := by decide
example : prefix_word 0 8 = 0 := by decide
example : prefix_word 0 9 = 0 := by decide
example : prefix_word 0 255 = 0 := by decide
example : prefix_word 0 18446744073709551615 = 0 := by decide
example : field 1 0 = 1 := by decide
example : byte_of 1 0 = 1 := by decide
example : field 1 1 = 0 := by decide
example : byte_of 1 1 = 0 := by decide
example : field 1 2 = 0 := by decide
example : byte_of 1 2 = 0 := by decide
example : field 1 3 = 0 := by decide
example : byte_of 1 3 = 0 := by decide
example : field 1 4 = 0 := by decide
example : byte_of 1 4 = 0 := by decide
example : field 1 5 = 0 := by decide
example : byte_of 1 5 = 0 := by decide
example : field 1 6 = 0 := by decide
example : byte_of 1 6 = 0 := by decide
example : field 1 7 = 0 := by decide
example : byte_of 1 7 = 0 := by decide
example : field 1 8 = 0 := by decide
example : byte_of 1 8 = 1 := by decide
example : field 1 9 = 0 := by decide
example : byte_of 1 9 = 0 := by decide
example : field 1 15 = 0 := by decide
example : byte_of 1 15 = 0 := by decide
example : field 1 31 = 0 := by decide
example : byte_of 1 31 = 0 := by decide
example : field 1 32 = 0 := by decide
example : byte_of 1 32 = 1 := by decide
example : field 1 39 = 0 := by decide
example : byte_of 1 39 = 0 := by decide
example : field 1 40 = 0 := by decide
example : byte_of 1 40 = 1 := by decide
example : field 1 47 = 0 := by decide
example : byte_of 1 47 = 0 := by decide
example : field 1 48 = 0 := by decide
example : byte_of 1 48 = 1 := by decide
example : field 1 55 = 0 := by decide
example : byte_of 1 55 = 0 := by decide
example : field 1 56 = 0 := by decide
example : byte_of 1 56 = 1 := by decide
example : field 1 57 = 0 := by decide
example : byte_of 1 57 = 0 := by decide
example : field 1 63 = 0 := by decide
example : byte_of 1 63 = 0 := by decide
example : field 1 64 = 1 := by decide
example : byte_of 1 64 = 1 := by decide
example : field 1 65 = 0 := by decide
example : byte_of 1 65 = 0 := by decide
example : field 1 127 = 0 := by decide
example : byte_of 1 127 = 0 := by decide
example : field 1 128 = 1 := by decide
example : byte_of 1 128 = 1 := by decide
example : field 1 255 = 0 := by decide
example : byte_of 1 255 = 0 := by decide
example : field 1 4294967295 = 0 := by decide
example : byte_of 1 4294967295 = 0 := by decide
example : prefix_word 1 0 = 0 := by decide
example : prefix_word 1 1 = 1 := by decide
example : prefix_word 1 2 = 1 := by decide
example : prefix_word 1 3 = 1 := by decide
example : prefix_word 1 4 = 1 := by decide
example : prefix_word 1 5 = 1 := by decide
example : prefix_word 1 6 = 1 := by decide
example : prefix_word 1 7 = 1 := by decide
example : prefix_word 1 8 = 1 := by decide
example : prefix_word 1 9 = 1 := by decide
example : prefix_word 1 255 = 1 := by decide
example : prefix_word 1 18446744073709551615 = 1 := by decide
example : field 255 0 = 255 := by decide
example : byte_of 255 0 = 255 := by decide
example : field 255 1 = 127 := by decide
example : byte_of 255 1 = 0 := by decide
example : field 255 2 = 63 := by decide
example : byte_of 255 2 = 0 := by decide
example : field 255 3 = 31 := by decide
example : byte_of 255 3 = 0 := by decide
example : field 255 4 = 15 := by decide
example : byte_of 255 4 = 0 := by decide
example : field 255 5 = 7 := by decide
example : byte_of 255 5 = 0 := by decide
example : field 255 6 = 3 := by decide
example : byte_of 255 6 = 0 := by decide
example : field 255 7 = 1 := by decide
example : byte_of 255 7 = 0 := by decide
example : field 255 8 = 0 := by decide
example : byte_of 255 8 = 255 := by decide
example : field 255 9 = 0 := by decide
example : byte_of 255 9 = 0 := by decide
example : field 255 15 = 0 := by decide
example : byte_of 255 15 = 0 := by decide
example : field 255 31 = 0 := by decide
example : byte_of 255 31 = 0 := by decide
example : field 255 32 = 0 := by decide
example : byte_of 255 32 = 255 := by decide
example : field 255 39 = 0 := by decide
example : byte_of 255 39 = 0 := by decide
example : field 255 40 = 0 := by decide
example : byte_of 255 40 = 255 := by decide
example : field 255 47 = 0 := by decide
example : byte_of 255 47 = 0 := by decide
example : field 255 48 = 0 := by decide
example : byte_of 255 48 = 255 := by decide
example : field 255 55 = 0 := by decide
example : byte_of 255 55 = 0 := by decide
example : field 255 56 = 0 := by decide
example : byte_of 255 56 = 255 := by decide
example : field 255 57 = 0 := by decide
example : byte_of 255 57 = 0 := by decide
example : field 255 63 = 0 := by decide
example : byte_of 255 63 = 0 := by decide
example : field 255 64 = 255 := by decide
example : byte_of 255 64 = 255 := by decide
example : field 255 65 = 127 := by decide
example : byte_of 255 65 = 0 := by decide
example : field 255 127 = 0 := by decide
example : byte_of 255 127 = 0 := by decide
example : field 255 128 = 255 := by decide
example : byte_of 255 128 = 255 := by decide
example : field 255 255 = 0 := by decide
example : byte_of 255 255 = 0 := by decide
example : field 255 4294967295 = 0 := by decide
example : byte_of 255 4294967295 = 0 := by decide
example : prefix_word 255 0 = 0 := by decide
example : prefix_word 255 1 = 255 := by decide
example : prefix_word 255 2 = 255 := by decide
example : prefix_word 255 3 = 255 := by decide
example : prefix_word 255 4 = 255 := by decide
example : prefix_word 255 5 = 255 := by decide
example : prefix_word 255 6 = 255 := by decide
example : prefix_word 255 7 = 255 := by decide
example : prefix_word 255 8 = 255 := by decide
example : prefix_word 255 9 = 255 := by decide
example : prefix_word 255 255 = 255 := by decide
example : prefix_word 255 18446744073709551615 = 255 := by decide
example : field 256 0 = 0 := by decide
example : byte_of 256 0 = 0 := by decide
example : field 256 1 = 128 := by decide
example : byte_of 256 1 = 1 := by decide
example : field 256 2 = 64 := by decide
example : byte_of 256 2 = 0 := by decide
example : field 256 3 = 32 := by decide
example : byte_of 256 3 = 0 := by decide
example : field 256 4 = 16 := by decide
example : byte_of 256 4 = 0 := by decide
example : field 256 5 = 8 := by decide
example : byte_of 256 5 = 0 := by decide
example : field 256 6 = 4 := by decide
example : byte_of 256 6 = 0 := by decide
example : field 256 7 = 2 := by decide
example : byte_of 256 7 = 0 := by decide
example : field 256 8 = 1 := by decide
example : byte_of 256 8 = 0 := by decide
example : field 256 9 = 0 := by decide
example : byte_of 256 9 = 1 := by decide
example : field 256 15 = 0 := by decide
example : byte_of 256 15 = 0 := by decide
example : field 256 31 = 0 := by decide
example : byte_of 256 31 = 0 := by decide
example : field 256 32 = 0 := by decide
example : byte_of 256 32 = 0 := by decide
example : field 256 39 = 0 := by decide
example : byte_of 256 39 = 0 := by decide
example : field 256 40 = 0 := by decide
example : byte_of 256 40 = 0 := by decide
example : field 256 47 = 0 := by decide
example : byte_of 256 47 = 0 := by decide
example : field 256 48 = 0 := by decide
example : byte_of 256 48 = 0 := by decide
example : field 256 55 = 0 := by decide
example : byte_of 256 55 = 0 := by decide
example : field 256 56 = 0 := by decide
example : byte_of 256 56 = 0 := by decide
example : field 256 57 = 0 := by decide
example : byte_of 256 57 = 1 := by decide
example : field 256 63 = 0 := by decide
example : byte_of 256 63 = 0 := by decide
example : field 256 64 = 0 := by decide
example : byte_of 256 64 = 0 := by decide
example : field 256 65 = 128 := by decide
example : byte_of 256 65 = 1 := by decide
example : field 256 127 = 0 := by decide
example : byte_of 256 127 = 0 := by decide
example : field 256 128 = 0 := by decide
example : byte_of 256 128 = 0 := by decide
example : field 256 255 = 0 := by decide
example : byte_of 256 255 = 0 := by decide
example : field 256 4294967295 = 0 := by decide
example : byte_of 256 4294967295 = 0 := by decide
example : prefix_word 256 0 = 0 := by decide
example : prefix_word 256 1 = 0 := by decide
example : prefix_word 256 2 = 256 := by decide
example : prefix_word 256 3 = 256 := by decide
example : prefix_word 256 4 = 256 := by decide
example : prefix_word 256 5 = 256 := by decide
example : prefix_word 256 6 = 256 := by decide
example : prefix_word 256 7 = 256 := by decide
example : prefix_word 256 8 = 256 := by decide
example : prefix_word 256 9 = 256 := by decide
example : prefix_word 256 255 = 256 := by decide
example : prefix_word 256 18446744073709551615 = 256 := by decide
example : field 65535 0 = 255 := by decide
example : byte_of 65535 0 = 255 := by decide
example : field 65535 1 = 255 := by decide
example : byte_of 65535 1 = 255 := by decide
example : field 65535 2 = 255 := by decide
example : byte_of 65535 2 = 0 := by decide
example : field 65535 3 = 255 := by decide
example : byte_of 65535 3 = 0 := by decide
example : field 65535 4 = 255 := by decide
example : byte_of 65535 4 = 0 := by decide
example : field 65535 5 = 255 := by decide
example : byte_of 65535 5 = 0 := by decide
example : field 65535 6 = 255 := by decide
example : byte_of 65535 6 = 0 := by decide
example : field 65535 7 = 255 := by decide
example : byte_of 65535 7 = 0 := by decide
example : field 65535 8 = 255 := by decide
example : byte_of 65535 8 = 255 := by decide
example : field 65535 9 = 127 := by decide
example : byte_of 65535 9 = 255 := by decide
example : field 65535 15 = 1 := by decide
example : byte_of 65535 15 = 0 := by decide
example : field 65535 31 = 0 := by decide
example : byte_of 65535 31 = 0 := by decide
example : field 65535 32 = 0 := by decide
example : byte_of 65535 32 = 255 := by decide
example : field 65535 39 = 0 := by decide
example : byte_of 65535 39 = 0 := by decide
example : field 65535 40 = 0 := by decide
example : byte_of 65535 40 = 255 := by decide
example : field 65535 47 = 0 := by decide
example : byte_of 65535 47 = 0 := by decide
example : field 65535 48 = 0 := by decide
example : byte_of 65535 48 = 255 := by decide
example : field 65535 55 = 0 := by decide
example : byte_of 65535 55 = 0 := by decide
example : field 65535 56 = 0 := by decide
example : byte_of 65535 56 = 255 := by decide
example : field 65535 57 = 0 := by decide
example : byte_of 65535 57 = 255 := by decide
example : field 65535 63 = 0 := by decide
example : byte_of 65535 63 = 0 := by decide
example : field 65535 64 = 255 := by decide
example : byte_of 65535 64 = 255 := by decide
example : field 65535 65 = 255 := by decide
example : byte_of 65535 65 = 255 := by decide
example : field 65535 127 = 0 := by decide
example : byte_of 65535 127 = 0 := by decide
example : field 65535 128 = 255 := by decide
example : byte_of 65535 128 = 255 := by decide
example : field 65535 255 = 0 := by decide
example : byte_of 65535 255 = 0 := by decide
example : field 65535 4294967295 = 0 := by decide
example : byte_of 65535 4294967295 = 0 := by decide
example : prefix_word 65535 0 = 0 := by decide
example : prefix_word 65535 1 = 255 := by decide
example : prefix_word 65535 2 = 65535 := by decide
example : prefix_word 65535 3 = 65535 := by decide
example : prefix_word 65535 4 = 65535 := by decide
example : prefix_word 65535 5 = 65535 := by decide
example : prefix_word 65535 6 = 65535 := by decide
example : prefix_word 65535 7 = 65535 := by decide
example : prefix_word 65535 8 = 65535 := by decide
example : prefix_word 65535 9 = 65535 := by decide
example : prefix_word 65535 255 = 65535 := by decide
example : prefix_word 65535 18446744073709551615 = 65535 := by decide
example : field 65536 0 = 0 := by decide
example : byte_of 65536 0 = 0 := by decide
example : field 65536 1 = 0 := by decide
example : byte_of 65536 1 = 0 := by decide
example : field 65536 2 = 0 := by decide
example : byte_of 65536 2 = 1 := by decide
example : field 65536 3 = 0 := by decide
example : byte_of 65536 3 = 0 := by decide
example : field 65536 4 = 0 := by decide
example : byte_of 65536 4 = 0 := by decide
example : field 65536 5 = 0 := by decide
example : byte_of 65536 5 = 0 := by decide
example : field 65536 6 = 0 := by decide
example : byte_of 65536 6 = 0 := by decide
example : field 65536 7 = 0 := by decide
example : byte_of 65536 7 = 0 := by decide
example : field 65536 8 = 0 := by decide
example : byte_of 65536 8 = 0 := by decide
example : field 65536 9 = 128 := by decide
example : byte_of 65536 9 = 0 := by decide
example : field 65536 15 = 2 := by decide
example : byte_of 65536 15 = 0 := by decide
example : field 65536 31 = 0 := by decide
example : byte_of 65536 31 = 0 := by decide
example : field 65536 32 = 0 := by decide
example : byte_of 65536 32 = 0 := by decide
example : field 65536 39 = 0 := by decide
example : byte_of 65536 39 = 0 := by decide
example : field 65536 40 = 0 := by decide
example : byte_of 65536 40 = 0 := by decide
example : field 65536 47 = 0 := by decide
example : byte_of 65536 47 = 0 := by decide
example : field 65536 48 = 0 := by decide
example : byte_of 65536 48 = 0 := by decide
example : field 65536 55 = 0 := by decide
example : byte_of 65536 55 = 0 := by decide
example : field 65536 56 = 0 := by decide
example : byte_of 65536 56 = 0 := by decide
example : field 65536 57 = 0 := by decide
example : byte_of 65536 57 = 0 := by decide
example : field 65536 63 = 0 := by decide
example : byte_of 65536 63 = 0 := by decide
example : field 65536 64 = 0 := by decide
example : byte_of 65536 64 = 0 := by decide
example : field 65536 65 = 0 := by decide
example : byte_of 65536 65 = 0 := by decide
example : field 65536 127 = 0 := by decide
example : byte_of 65536 127 = 0 := by decide
example : field 65536 128 = 0 := by decide
example : byte_of 65536 128 = 0 := by decide
example : field 65536 255 = 0 := by decide
example : byte_of 65536 255 = 0 := by decide
example : field 65536 4294967295 = 0 := by decide
example : byte_of 65536 4294967295 = 0 := by decide
example : prefix_word 65536 0 = 0 := by decide
example : prefix_word 65536 1 = 0 := by decide
example : prefix_word 65536 2 = 0 := by decide
example : prefix_word 65536 3 = 65536 := by decide
example : prefix_word 65536 4 = 65536 := by decide
example : prefix_word 65536 5 = 65536 := by decide
example : prefix_word 65536 6 = 65536 := by decide
example : prefix_word 65536 7 = 65536 := by decide
example : prefix_word 65536 8 = 65536 := by decide
example : prefix_word 65536 9 = 65536 := by decide
example : prefix_word 65536 255 = 65536 := by decide
example : prefix_word 65536 18446744073709551615 = 65536 := by decide
example : field 81985529216486895 0 = 239 := by decide
example : byte_of 81985529216486895 0 = 239 := by decide
example : field 81985529216486895 1 = 247 := by decide
example : byte_of 81985529216486895 1 = 205 := by decide
example : field 81985529216486895 2 = 123 := by decide
example : byte_of 81985529216486895 2 = 171 := by decide
example : field 81985529216486895 3 = 189 := by decide
example : byte_of 81985529216486895 3 = 137 := by decide
example : field 81985529216486895 4 = 222 := by decide
example : byte_of 81985529216486895 4 = 103 := by decide
example : field 81985529216486895 5 = 111 := by decide
example : byte_of 81985529216486895 5 = 69 := by decide
example : field 81985529216486895 6 = 55 := by decide
example : byte_of 81985529216486895 6 = 35 := by decide
example : field 81985529216486895 7 = 155 := by decide
example : byte_of 81985529216486895 7 = 1 := by decide
example : field 81985529216486895 8 = 205 := by decide
example : byte_of 81985529216486895 8 = 239 := by decide
example : field 81985529216486895 9 = 230 := by decide
example : byte_of 81985529216486895 9 = 205 := by decide
example : field 81985529216486895 15 = 87 := by decide
example : byte_of 81985529216486895 15 = 1 := by decide
example : field 81985529216486895 31 = 207 := by decide
example : byte_of 81985529216486895 31 = 1 := by decide
example : field 81985529216486895 32 = 103 := by decide
example : byte_of 81985529216486895 32 = 239 := by decide
example : field 81985529216486895 39 = 138 := by decide
example : byte_of 81985529216486895 39 = 1 := by decide
example : field 81985529216486895 40 = 69 := by decide
example : byte_of 81985529216486895 40 = 239 := by decide
example : field 81985529216486895 47 = 70 := by decide
example : byte_of 81985529216486895 47 = 1 := by decide
example : field 81985529216486895 48 = 35 := by decide
example : byte_of 81985529216486895 48 = 239 := by decide
example : field 81985529216486895 55 = 2 := by decide
example : byte_of 81985529216486895 55 = 1 := by decide
example : field 81985529216486895 56 = 1 := by decide
example : byte_of 81985529216486895 56 = 239 := by decide
example : field 81985529216486895 57 = 0 := by decide
example : byte_of 81985529216486895 57 = 205 := by decide
example : field 81985529216486895 63 = 0 := by decide
example : byte_of 81985529216486895 63 = 1 := by decide
example : field 81985529216486895 64 = 239 := by decide
example : byte_of 81985529216486895 64 = 239 := by decide
example : field 81985529216486895 65 = 247 := by decide
example : byte_of 81985529216486895 65 = 205 := by decide
example : field 81985529216486895 127 = 0 := by decide
example : byte_of 81985529216486895 127 = 1 := by decide
example : field 81985529216486895 128 = 239 := by decide
example : byte_of 81985529216486895 128 = 239 := by decide
example : field 81985529216486895 255 = 0 := by decide
example : byte_of 81985529216486895 255 = 1 := by decide
example : field 81985529216486895 4294967295 = 0 := by decide
example : byte_of 81985529216486895 4294967295 = 1 := by decide
example : prefix_word 81985529216486895 0 = 0 := by decide
example : prefix_word 81985529216486895 1 = 239 := by decide
example : prefix_word 81985529216486895 2 = 52719 := by decide
example : prefix_word 81985529216486895 3 = 11259375 := by decide
example : prefix_word 81985529216486895 4 = 2309737967 := by decide
example : prefix_word 81985529216486895 5 = 444691369455 := by decide
example : prefix_word 81985529216486895 6 = 76310993685999 := by decide
example : prefix_word 81985529216486895 7 = 9927935178558959 := by decide
example : prefix_word 81985529216486895 8 = 81985529216486895 := by decide
example : prefix_word 81985529216486895 9 = 81985529216486895 := by decide
example : prefix_word 81985529216486895 255 = 81985529216486895 := by decide
example : prefix_word 81985529216486895 18446744073709551615 = 81985529216486895 := by decide
example : field 18364758544493064720 0 = 16 := by decide
example : byte_of 18364758544493064720 0 = 16 := by decide
example : field 18364758544493064720 1 = 8 := by decide
example : byte_of 18364758544493064720 1 = 50 := by decide
example : field 18364758544493064720 2 = 132 := by decide
example : byte_of 18364758544493064720 2 = 84 := by decide
example : field 18364758544493064720 3 = 66 := by decide
example : byte_of 18364758544493064720 3 = 118 := by decide
example : field 18364758544493064720 4 = 33 := by decide
example : byte_of 18364758544493064720 4 = 152 := by decide
example : field 18364758544493064720 5 = 144 := by decide
example : byte_of 18364758544493064720 5 = 186 := by decide
example : field 18364758544493064720 6 = 200 := by decide
example : byte_of 18364758544493064720 6 = 220 := by decide
example : field 18364758544493064720 7 = 100 := by decide
example : byte_of 18364758544493064720 7 = 254 := by decide
example : field 18364758544493064720 8 = 50 := by decide
example : byte_of 18364758544493064720 8 = 16 := by decide
example : field 18364758544493064720 9 = 25 := by decide
example : byte_of 18364758544493064720 9 = 50 := by decide
example : field 18364758544493064720 15 = 168 := by decide
example : byte_of 18364758544493064720 15 = 254 := by decide
example : field 18364758544493064720 31 = 48 := by decide
example : byte_of 18364758544493064720 31 = 254 := by decide
example : field 18364758544493064720 32 = 152 := by decide
example : byte_of 18364758544493064720 32 = 16 := by decide
example : field 18364758544493064720 39 = 117 := by decide
example : byte_of 18364758544493064720 39 = 254 := by decide
example : field 18364758544493064720 40 = 186 := by decide
example : byte_of 18364758544493064720 40 = 16 := by decide
example : field 18364758544493064720 47 = 185 := by decide
example : byte_of 18364758544493064720 47 = 254 := by decide
example : field 18364758544493064720 48 = 220 := by decide
example : byte_of 18364758544493064720 48 = 16 := by decide
example : field 18364758544493064720 55 = 253 := by decide
example : byte_of 18364758544493064720 55 = 254 := by decide
example : field 18364758544493064720 56 = 254 := by decide
example : byte_of 18364758544493064720 56 = 16 := by decide
example : field 18364758544493064720 57 = 127 := by decide
example : byte_of 18364758544493064720 57 = 50 := by decide
example : field 18364758544493064720 63 = 1 := by decide
example : byte_of 18364758544493064720 63 = 254 := by decide
example : field 18364758544493064720 64 = 16 := by decide
example : byte_of 18364758544493064720 64 = 16 := by decide
example : field 18364758544493064720 65 = 8 := by decide
example : byte_of 18364758544493064720 65 = 50 := by decide
example : field 18364758544493064720 127 = 1 := by decide
example : byte_of 18364758544493064720 127 = 254 := by decide
example : field 18364758544493064720 128 = 16 := by decide
example : byte_of 18364758544493064720 128 = 16 := by decide
example : field 18364758544493064720 255 = 1 := by decide
example : byte_of 18364758544493064720 255 = 254 := by decide
example : field 18364758544493064720 4294967295 = 1 := by decide
example : byte_of 18364758544493064720 4294967295 = 254 := by decide
example : prefix_word 18364758544493064720 0 = 0 := by decide
example : prefix_word 18364758544493064720 1 = 16 := by decide
example : prefix_word 18364758544493064720 2 = 12816 := by decide
example : prefix_word 18364758544493064720 3 = 5517840 := by decide
example : prefix_word 18364758544493064720 4 = 1985229328 := by decide
example : prefix_word 18364758544493064720 5 = 654820258320 := by decide
example : prefix_word 18364758544493064720 6 = 205163983024656 := by decide
example : prefix_word 18364758544493064720 7 = 62129658859368976 := by decide
example : prefix_word 18364758544493064720 8 = 18364758544493064720 := by decide
example : prefix_word 18364758544493064720 9 = 18364758544493064720 := by decide
example : prefix_word 18364758544493064720 255 = 18364758544493064720 := by decide
example : prefix_word 18364758544493064720 18446744073709551615 = 18364758544493064720 := by decide
example : field 9295287796750460250 0 = 90 := by decide
example : byte_of 9295287796750460250 0 = 90 := by decide
example : field 9295287796750460250 1 = 173 := by decide
example : byte_of 9295287796750460250 1 = 165 := by decide
example : field 9295287796750460250 2 = 86 := by decide
example : byte_of 9295287796750460250 2 = 85 := by decide
example : field 9295287796750460250 3 = 171 := by decide
example : byte_of 9295287796750460250 3 = 170 := by decide
example : field 9295287796750460250 4 = 85 := by decide
example : byte_of 9295287796750460250 4 = 0 := by decide
example : field 9295287796750460250 5 = 42 := by decide
example : byte_of 9295287796750460250 5 = 127 := by decide
example : field 9295287796750460250 6 = 149 := by decide
example : byte_of 9295287796750460250 6 = 255 := by decide
example : field 9295287796750460250 7 = 74 := by decide
example : byte_of 9295287796750460250 7 = 128 := by decide
example : field 9295287796750460250 8 = 165 := by decide
example : byte_of 9295287796750460250 8 = 90 := by decide
example : field 9295287796750460250 9 = 210 := by decide
example : byte_of 9295287796750460250 9 = 165 := by decide
example : field 9295287796750460250 15 = 171 := by decide
example : byte_of 9295287796750460250 15 = 128 := by decide
example : field 9295287796750460250 31 = 1 := by decide
example : byte_of 9295287796750460250 31 = 128 := by decide
example : field 9295287796750460250 32 = 0 := by decide
example : byte_of 9295287796750460250 32 = 90 := by decide
example : field 9295287796750460250 39 = 254 := by decide
example : byte_of 9295287796750460250 39 = 128 := by decide
example : field 9295287796750460250 40 = 127 := by decide
example : byte_of 9295287796750460250 40 = 90 := by decide
example : field 9295287796750460250 47 = 254 := by decide
example : byte_of 9295287796750460250 47 = 128 := by decide
example : field 9295287796750460250 48 = 255 := by decide
example : byte_of 9295287796750460250 48 = 90 := by decide
example : field 9295287796750460250 55 = 1 := by decide
example : byte_of 9295287796750460250 55 = 128 := by decide
example : field 9295287796750460250 56 = 128 := by decide
example : byte_of 9295287796750460250 56 = 90 := by decide
example : field 9295287796750460250 57 = 64 := by decide
example : byte_of 9295287796750460250 57 = 165 := by decide
example : field 9295287796750460250 63 = 1 := by decide
example : byte_of 9295287796750460250 63 = 128 := by decide
example : field 9295287796750460250 64 = 90 := by decide
example : byte_of 9295287796750460250 64 = 90 := by decide
example : field 9295287796750460250 65 = 173 := by decide
example : byte_of 9295287796750460250 65 = 165 := by decide
example : field 9295287796750460250 127 = 1 := by decide
example : byte_of 9295287796750460250 127 = 128 := by decide
example : field 9295287796750460250 128 = 90 := by decide
example : byte_of 9295287796750460250 128 = 90 := by decide
example : field 9295287796750460250 255 = 1 := by decide
example : byte_of 9295287796750460250 255 = 128 := by decide
example : field 9295287796750460250 4294967295 = 1 := by decide
example : byte_of 9295287796750460250 4294967295 = 128 := by decide
example : prefix_word 9295287796750460250 0 = 0 := by decide
example : prefix_word 9295287796750460250 1 = 90 := by decide
example : prefix_word 9295287796750460250 2 = 42330 := by decide
example : prefix_word 9295287796750460250 3 = 5612890 := by decide
example : prefix_word 9295287796750460250 4 = 2857739610 := by decide
example : prefix_word 9295287796750460250 5 = 2857739610 := by decide
example : prefix_word 9295287796750460250 6 = 139640834467162 := by decide
example : prefix_word 9295287796750460250 7 = 71915759895684442 := by decide
example : prefix_word 9295287796750460250 8 = 9295287796750460250 := by decide
example : prefix_word 9295287796750460250 9 = 9295287796750460250 := by decide
example : prefix_word 9295287796750460250 255 = 9295287796750460250 := by decide
example : prefix_word 9295287796750460250 18446744073709551615 = 9295287796750460250 := by decide
example : field 9223372036854775808 0 = 0 := by decide
example : byte_of 9223372036854775808 0 = 0 := by decide
example : field 9223372036854775808 1 = 0 := by decide
example : byte_of 9223372036854775808 1 = 0 := by decide
example : field 9223372036854775808 2 = 0 := by decide
example : byte_of 9223372036854775808 2 = 0 := by decide
example : field 9223372036854775808 3 = 0 := by decide
example : byte_of 9223372036854775808 3 = 0 := by decide
example : field 9223372036854775808 4 = 0 := by decide
example : byte_of 9223372036854775808 4 = 0 := by decide
example : field 9223372036854775808 5 = 0 := by decide
example : byte_of 9223372036854775808 5 = 0 := by decide
example : field 9223372036854775808 6 = 0 := by decide
example : byte_of 9223372036854775808 6 = 0 := by decide
example : field 9223372036854775808 7 = 0 := by decide
example : byte_of 9223372036854775808 7 = 128 := by decide
example : field 9223372036854775808 8 = 0 := by decide
example : byte_of 9223372036854775808 8 = 0 := by decide
example : field 9223372036854775808 9 = 0 := by decide
example : byte_of 9223372036854775808 9 = 0 := by decide
example : field 9223372036854775808 15 = 0 := by decide
example : byte_of 9223372036854775808 15 = 128 := by decide
example : field 9223372036854775808 31 = 0 := by decide
example : byte_of 9223372036854775808 31 = 128 := by decide
example : field 9223372036854775808 32 = 0 := by decide
example : byte_of 9223372036854775808 32 = 0 := by decide
example : field 9223372036854775808 39 = 0 := by decide
example : byte_of 9223372036854775808 39 = 128 := by decide
example : field 9223372036854775808 40 = 0 := by decide
example : byte_of 9223372036854775808 40 = 0 := by decide
example : field 9223372036854775808 47 = 0 := by decide
example : byte_of 9223372036854775808 47 = 128 := by decide
example : field 9223372036854775808 48 = 0 := by decide
example : byte_of 9223372036854775808 48 = 0 := by decide
example : field 9223372036854775808 55 = 0 := by decide
example : byte_of 9223372036854775808 55 = 128 := by decide
example : field 9223372036854775808 56 = 128 := by decide
example : byte_of 9223372036854775808 56 = 0 := by decide
example : field 9223372036854775808 57 = 64 := by decide
example : byte_of 9223372036854775808 57 = 0 := by decide
example : field 9223372036854775808 63 = 1 := by decide
example : byte_of 9223372036854775808 63 = 128 := by decide
example : field 9223372036854775808 64 = 0 := by decide
example : byte_of 9223372036854775808 64 = 0 := by decide
example : field 9223372036854775808 65 = 0 := by decide
example : byte_of 9223372036854775808 65 = 0 := by decide
example : field 9223372036854775808 127 = 1 := by decide
example : byte_of 9223372036854775808 127 = 128 := by decide
example : field 9223372036854775808 128 = 0 := by decide
example : byte_of 9223372036854775808 128 = 0 := by decide
example : field 9223372036854775808 255 = 1 := by decide
example : byte_of 9223372036854775808 255 = 128 := by decide
example : field 9223372036854775808 4294967295 = 1 := by decide
example : byte_of 9223372036854775808 4294967295 = 128 := by decide
example : prefix_word 9223372036854775808 0 = 0 := by decide
example : prefix_word 9223372036854775808 1 = 0 := by decide
example : prefix_word 9223372036854775808 2 = 0 := by decide
example : prefix_word 9223372036854775808 3 = 0 := by decide
example : prefix_word 9223372036854775808 4 = 0 := by decide
example : prefix_word 9223372036854775808 5 = 0 := by decide
example : prefix_word 9223372036854775808 6 = 0 := by decide
example : prefix_word 9223372036854775808 7 = 0 := by decide
example : prefix_word 9223372036854775808 8 = 9223372036854775808 := by decide
example : prefix_word 9223372036854775808 9 = 9223372036854775808 := by decide
example : prefix_word 9223372036854775808 255 = 9223372036854775808 := by decide
example : prefix_word 9223372036854775808 18446744073709551615 = 9223372036854775808 := by decide
example : field 18446744073709551615 0 = 255 := by decide
example : byte_of 18446744073709551615 0 = 255 := by decide
example : field 18446744073709551615 1 = 255 := by decide
example : byte_of 18446744073709551615 1 = 255 := by decide
example : field 18446744073709551615 2 = 255 := by decide
example : byte_of 18446744073709551615 2 = 255 := by decide
example : field 18446744073709551615 3 = 255 := by decide
example : byte_of 18446744073709551615 3 = 255 := by decide
example : field 18446744073709551615 4 = 255 := by decide
example : byte_of 18446744073709551615 4 = 255 := by decide
example : field 18446744073709551615 5 = 255 := by decide
example : byte_of 18446744073709551615 5 = 255 := by decide
example : field 18446744073709551615 6 = 255 := by decide
example : byte_of 18446744073709551615 6 = 255 := by decide
example : field 18446744073709551615 7 = 255 := by decide
example : byte_of 18446744073709551615 7 = 255 := by decide
example : field 18446744073709551615 8 = 255 := by decide
example : byte_of 18446744073709551615 8 = 255 := by decide
example : field 18446744073709551615 9 = 255 := by decide
example : byte_of 18446744073709551615 9 = 255 := by decide
example : field 18446744073709551615 15 = 255 := by decide
example : byte_of 18446744073709551615 15 = 255 := by decide
example : field 18446744073709551615 31 = 255 := by decide
example : byte_of 18446744073709551615 31 = 255 := by decide
example : field 18446744073709551615 32 = 255 := by decide
example : byte_of 18446744073709551615 32 = 255 := by decide
example : field 18446744073709551615 39 = 255 := by decide
example : byte_of 18446744073709551615 39 = 255 := by decide
example : field 18446744073709551615 40 = 255 := by decide
example : byte_of 18446744073709551615 40 = 255 := by decide
example : field 18446744073709551615 47 = 255 := by decide
example : byte_of 18446744073709551615 47 = 255 := by decide
example : field 18446744073709551615 48 = 255 := by decide
example : byte_of 18446744073709551615 48 = 255 := by decide
example : field 18446744073709551615 55 = 255 := by decide
example : byte_of 18446744073709551615 55 = 255 := by decide
example : field 18446744073709551615 56 = 255 := by decide
example : byte_of 18446744073709551615 56 = 255 := by decide
example : field 18446744073709551615 57 = 127 := by decide
example : byte_of 18446744073709551615 57 = 255 := by decide
example : field 18446744073709551615 63 = 1 := by decide
example : byte_of 18446744073709551615 63 = 255 := by decide
example : field 18446744073709551615 64 = 255 := by decide
example : byte_of 18446744073709551615 64 = 255 := by decide
example : field 18446744073709551615 65 = 255 := by decide
example : byte_of 18446744073709551615 65 = 255 := by decide
example : field 18446744073709551615 127 = 1 := by decide
example : byte_of 18446744073709551615 127 = 255 := by decide
example : field 18446744073709551615 128 = 255 := by decide
example : byte_of 18446744073709551615 128 = 255 := by decide
example : field 18446744073709551615 255 = 1 := by decide
example : byte_of 18446744073709551615 255 = 255 := by decide
example : field 18446744073709551615 4294967295 = 1 := by decide
example : byte_of 18446744073709551615 4294967295 = 255 := by decide
example : prefix_word 18446744073709551615 0 = 0 := by decide
example : prefix_word 18446744073709551615 1 = 255 := by decide
example : prefix_word 18446744073709551615 2 = 65535 := by decide
example : prefix_word 18446744073709551615 3 = 16777215 := by decide
example : prefix_word 18446744073709551615 4 = 4294967295 := by decide
example : prefix_word 18446744073709551615 5 = 1099511627775 := by decide
example : prefix_word 18446744073709551615 6 = 281474976710655 := by decide
example : prefix_word 18446744073709551615 7 = 72057594037927935 := by decide
example : prefix_word 18446744073709551615 8 = 18446744073709551615 := by decide
example : prefix_word 18446744073709551615 9 = 18446744073709551615 := by decide
example : prefix_word 18446744073709551615 255 = 18446744073709551615 := by decide
example : prefix_word 18446744073709551615 18446744073709551615 = 18446744073709551615 := by decide
example : field 18446744073709551360 0 = 0 := by decide
example : byte_of 18446744073709551360 0 = 0 := by decide
example : field 18446744073709551360 1 = 128 := by decide
example : byte_of 18446744073709551360 1 = 255 := by decide
example : field 18446744073709551360 2 = 192 := by decide
example : byte_of 18446744073709551360 2 = 255 := by decide
example : field 18446744073709551360 3 = 224 := by decide
example : byte_of 18446744073709551360 3 = 255 := by decide
example : field 18446744073709551360 4 = 240 := by decide
example : byte_of 18446744073709551360 4 = 255 := by decide
example : field 18446744073709551360 5 = 248 := by decide
example : byte_of 18446744073709551360 5 = 255 := by decide
example : field 18446744073709551360 6 = 252 := by decide
example : byte_of 18446744073709551360 6 = 255 := by decide
example : field 18446744073709551360 7 = 254 := by decide
example : byte_of 18446744073709551360 7 = 255 := by decide
example : field 18446744073709551360 8 = 255 := by decide
example : byte_of 18446744073709551360 8 = 0 := by decide
example : field 18446744073709551360 9 = 255 := by decide
example : byte_of 18446744073709551360 9 = 255 := by decide
example : field 18446744073709551360 15 = 255 := by decide
example : byte_of 18446744073709551360 15 = 255 := by decide
example : field 18446744073709551360 31 = 255 := by decide
example : byte_of 18446744073709551360 31 = 255 := by decide
example : field 18446744073709551360 32 = 255 := by decide
example : byte_of 18446744073709551360 32 = 0 := by decide
example : field 18446744073709551360 39 = 255 := by decide
example : byte_of 18446744073709551360 39 = 255 := by decide
example : field 18446744073709551360 40 = 255 := by decide
example : byte_of 18446744073709551360 40 = 0 := by decide
example : field 18446744073709551360 47 = 255 := by decide
example : byte_of 18446744073709551360 47 = 255 := by decide
example : field 18446744073709551360 48 = 255 := by decide
example : byte_of 18446744073709551360 48 = 0 := by decide
example : field 18446744073709551360 55 = 255 := by decide
example : byte_of 18446744073709551360 55 = 255 := by decide
example : field 18446744073709551360 56 = 255 := by decide
example : byte_of 18446744073709551360 56 = 0 := by decide
example : field 18446744073709551360 57 = 127 := by decide
example : byte_of 18446744073709551360 57 = 255 := by decide
example : field 18446744073709551360 63 = 1 := by decide
example : byte_of 18446744073709551360 63 = 255 := by decide
example : field 18446744073709551360 64 = 0 := by decide
example : byte_of 18446744073709551360 64 = 0 := by decide
example : field 18446744073709551360 65 = 128 := by decide
example : byte_of 18446744073709551360 65 = 255 := by decide
example : field 18446744073709551360 127 = 1 := by decide
example : byte_of 18446744073709551360 127 = 255 := by decide
example : field 18446744073709551360 128 = 0 := by decide
example : byte_of 18446744073709551360 128 = 0 := by decide
example : field 18446744073709551360 255 = 1 := by decide
example : byte_of 18446744073709551360 255 = 255 := by decide
example : field 18446744073709551360 4294967295 = 1 := by decide
example : byte_of 18446744073709551360 4294967295 = 255 := by decide
example : prefix_word 18446744073709551360 0 = 0 := by decide
example : prefix_word 18446744073709551360 1 = 0 := by decide
example : prefix_word 18446744073709551360 2 = 65280 := by decide
example : prefix_word 18446744073709551360 3 = 16776960 := by decide
example : prefix_word 18446744073709551360 4 = 4294967040 := by decide
example : prefix_word 18446744073709551360 5 = 1099511627520 := by decide
example : prefix_word 18446744073709551360 6 = 281474976710400 := by decide
example : prefix_word 18446744073709551360 7 = 72057594037927680 := by decide
example : prefix_word 18446744073709551360 8 = 18446744073709551360 := by decide
example : prefix_word 18446744073709551360 9 = 18446744073709551360 := by decide
example : prefix_word 18446744073709551360 255 = 18446744073709551360 := by decide
example : prefix_word 18446744073709551360 18446744073709551615 = 18446744073709551360 := by decide
#print axioms cast8_rank
#print axioms shift_count_rank
#print axioms cast_count
#print axioms field_route
#print axioms field_rank
#print axioms byte_route
#print axioms byte_rank_periodic
#print axioms byte_rank
#print axioms byte_bound
#print axioms prefix_route
#print axioms prefix_mask
#print axioms prefix_rank
#print axioms prefix_bound
#print axioms prefix_zero
#print axioms prefix_full
#print axioms prefix_idempotent
#print axioms prefix_byte_kept
#print axioms prefix_byte_zero
end Vesper.LexerWordProof
