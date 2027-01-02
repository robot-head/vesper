import FieldModeWordExtract

namespace Vesper.FieldModeWordProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem widen8 (x : UInt8) :
    (UInt64.ofInt (Int.ofNat x.toNat)).toNat=x.toNat := by
  unfold UInt64.ofInt
  have hp:0≤(x.toNat:Int) := by omega
  have hq:(x.toNat:Int)<2^64 := by have h:=x.toNat_lt; omega
  have he : (Int.ofNat x.toNat)%(2^64:Int)=Int.ofNat x.toNat := Int.emod_eq_of_lt hp hq
  rw [he]
  change (UInt64.ofNat x.toNat).toNat=x.toNat
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by have h:=x.toNat_lt; omega)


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


theorem or_low (a b n : Nat) (ha:a%2^n=0) (hb:b<2^n) :
    a ||| b=a+b := by
  have e:=Nat.mod_add_div a (2^n)
  rw [ha,Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n)+b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]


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


theorem temperature_shift (t : UInt8) :
    (wrapping_shl_u64 (UInt64.ofInt (Int.ofNat t.toNat)) 8).toNat=256*t.toNat := by
  have hc : UInt64.ofBitVec ((1:UInt64).toBitVec.rotateLeft (8:UInt32).toNat)=256 := by decide
  simp only [wrapping_shl_u64, «$block_wrapping_shl_u64_0», Id.run, Pure.pure]
  change (UInt64.ofInt (Int.ofNat t.toNat) * UInt64.ofBitVec ((1:UInt64).toBitVec.rotateLeft (8:UInt32).toNat)).toNat=_
  rw [hc,UInt64.toNat_mul,widen8]
  change (t.toNat*256)%18446744073709551616=_
  have ht:=t.toNat_lt
  omega

theorem mode_route (m : UInt64) (t:UInt8) :
    mode_word m t=m ||| wrapping_shl_u64 (UInt64.ofInt (Int.ofNat t.toNat)) 8 := by
  simp [mode_word,Id.run,pure]

theorem arbitrary_mode_rank (m : UInt64) (t : UInt8) :
    (mode_word m t).toNat=m.toNat ||| (256*t.toNat) := by
  rw [mode_route,UInt64.toNat_or,temperature_shift]

theorem byte_mode_rank (m : UInt64) (t : UInt8) (h:m.toNat<256) :
    (mode_word m t).toNat=m.toNat+256*t.toNat := by
  rw [arbitrary_mode_rank,Nat.or_comm,or_low _ _ 8 (by omega) h,Nat.add_comm]

theorem field_route (f : Field) :
    field_mode_word f=mode_word (UInt64.ofInt (Int.ofNat f.modality.toNat)) f.temperature := by
  simp [field_mode_word,Id.run,pure]

theorem field_rank (f : Field) :
    (field_mode_word f).toNat=f.modality.toNat+256*f.temperature.toNat := by
  rw [field_route,byte_mode_rank,widen8]
  rw [widen8]
  exact f.modality.toNat_lt

theorem field_word_bound (f : Field) :
    (field_mode_word f).toNat<65536 := by
  rw [field_rank]
  have h1:=f.modality.toNat_lt
  have h2:=f.temperature.toNat_lt
  omega

theorem decoder_name (n t : UInt32) (w : UInt64) :
    (field_of_mode_word n t w).name=n := by
  simp [field_of_mode_word,Id.run,pure]

theorem decoder_ty (n t : UInt32) (w : UInt64) :
    (field_of_mode_word n t w).ty=t := by
  simp [field_of_mode_word,Id.run,pure]

theorem decoder_modality (n t : UInt32) (w : UInt64) :
    (field_of_mode_word n t w).modality.toNat=w.toNat%256 := by
  simp only [field_of_mode_word,«$block_field_of_mode_word_0»,Id.run,Pure.pure]
  exact cast8_rank w

theorem decoder_temperature (n t : UInt32) (w : UInt64) :
    (field_of_mode_word n t w).temperature.toNat=w.toNat/256%256 := by
  simp only [field_of_mode_word,«$block_field_of_mode_word_0»,Id.run,Pure.pure]
  rw [cast8_rank,shift_nat _ _ (by decide)]
  rfl

theorem encoder_modality (f : Field) :
    (field_mode_word f).toNat%256=f.modality.toNat := by
  rw [field_rank]
  have h:=f.modality.toNat_lt
  omega

theorem encoder_temperature (f : Field) :
    (field_mode_word f).toNat/256%256=f.temperature.toNat := by
  rw [field_rank]
  have h:=f.modality.toNat_lt
  have ht:=f.temperature.toNat_lt
  omega

theorem full_record_roundtrip (f : Field) :
    field_of_mode_word f.name f.ty (field_mode_word f)=f := by
  have hn:=decoder_name f.name f.ty (field_mode_word f)
  have ht:=decoder_ty f.name f.ty (field_mode_word f)
  have hm:=decoder_modality f.name f.ty (field_mode_word f)
  have htemp:=decoder_temperature f.name f.ty (field_mode_word f)
  rw [encoder_modality] at hm
  rw [encoder_temperature] at htemp
  have hme:=UInt8.toNat_inj.mp hm
  have hte:=UInt8.toNat_inj.mp htemp
  cases f
  simp_all [field_of_mode_word]

theorem raw_reencode (n t : UInt32) (w : UInt64) :
    (field_mode_word (field_of_mode_word n t w)).toNat=w.toNat%65536 := by
  rw [field_rank,decoder_modality,decoder_temperature]
  omega

theorem raw_exact_iff (n t : UInt32) (w : UInt64) :
    field_mode_word (field_of_mode_word n t w)=w ↔ w.toNat<65536 := by
  rw [←UInt64.toNat_inj,raw_reencode]
  constructor
  · intro h
    have hb:=Nat.mod_lt w.toNat (by decide : 0<65536)
    omega
  · intro h
    exact Nat.mod_eq_of_lt h

theorem raw_projection_idempotent (n t : UInt32) (w : UInt64) :
    field_mode_word (field_of_mode_word n t (field_mode_word (field_of_mode_word n t w)))=
      field_mode_word (field_of_mode_word n t w) :=
  (raw_exact_iff n t _).mpr (field_word_bound _)

-- Actual emitted field-mode word controls
example : mode_word 0 0=0 := by decide
example : mode_word 0 1=256 := by decide
example : mode_word 0 2=512 := by decide
example : mode_word 0 3=768 := by decide
example : mode_word 0 127=32512 := by decide
example : mode_word 0 128=32768 := by decide
example : mode_word 0 254=65024 := by decide
example : mode_word 0 255=65280 := by decide
example : mode_word 1 0=1 := by decide
example : mode_word 1 1=257 := by decide
example : mode_word 1 2=513 := by decide
example : mode_word 1 3=769 := by decide
example : mode_word 1 127=32513 := by decide
example : mode_word 1 128=32769 := by decide
example : mode_word 1 254=65025 := by decide
example : mode_word 1 255=65281 := by decide
example : mode_word 2 0=2 := by decide
example : mode_word 2 1=258 := by decide
example : mode_word 2 2=514 := by decide
example : mode_word 2 3=770 := by decide
example : mode_word 2 127=32514 := by decide
example : mode_word 2 128=32770 := by decide
example : mode_word 2 254=65026 := by decide
example : mode_word 2 255=65282 := by decide
example : mode_word 3 0=3 := by decide
example : mode_word 3 1=259 := by decide
example : mode_word 3 2=515 := by decide
example : mode_word 3 3=771 := by decide
example : mode_word 3 127=32515 := by decide
example : mode_word 3 128=32771 := by decide
example : mode_word 3 254=65027 := by decide
example : mode_word 3 255=65283 := by decide
example : mode_word 127 0=127 := by decide
example : mode_word 127 1=383 := by decide
example : mode_word 127 2=639 := by decide
example : mode_word 127 3=895 := by decide
example : mode_word 127 127=32639 := by decide
example : mode_word 127 128=32895 := by decide
example : mode_word 127 254=65151 := by decide
example : mode_word 127 255=65407 := by decide
example : mode_word 128 0=128 := by decide
example : mode_word 128 1=384 := by decide
example : mode_word 128 2=640 := by decide
example : mode_word 128 3=896 := by decide
example : mode_word 128 127=32640 := by decide
example : mode_word 128 128=32896 := by decide
example : mode_word 128 254=65152 := by decide
example : mode_word 128 255=65408 := by decide
example : mode_word 254 0=254 := by decide
example : mode_word 254 1=510 := by decide
example : mode_word 254 2=766 := by decide
example : mode_word 254 3=1022 := by decide
example : mode_word 254 127=32766 := by decide
example : mode_word 254 128=33022 := by decide
example : mode_word 254 254=65278 := by decide
example : mode_word 254 255=65534 := by decide
example : mode_word 255 0=255 := by decide
example : mode_word 255 1=511 := by decide
example : mode_word 255 2=767 := by decide
example : mode_word 255 3=1023 := by decide
example : mode_word 255 127=32767 := by decide
example : mode_word 255 128=33023 := by decide
example : mode_word 255 254=65279 := by decide
example : mode_word 255 255=65535 := by decide
example : (field_of_mode_word 0 42 0).modality=0 := by decide
example : (field_of_mode_word 0 42 0).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 0)=0 := by decide
example : (field_of_mode_word 1 42 0).modality=0 := by decide
example : (field_of_mode_word 1 42 0).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 0)=0 := by decide
example : (field_of_mode_word 4294967295 42 0).modality=0 := by decide
example : (field_of_mode_word 4294967295 42 0).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 0)=0 := by decide
example : (field_of_mode_word 0 42 1).modality=1 := by decide
example : (field_of_mode_word 0 42 1).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 1)=1 := by decide
example : (field_of_mode_word 1 42 1).modality=1 := by decide
example : (field_of_mode_word 1 42 1).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 1)=1 := by decide
example : (field_of_mode_word 4294967295 42 1).modality=1 := by decide
example : (field_of_mode_word 4294967295 42 1).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 1)=1 := by decide
example : (field_of_mode_word 0 42 255).modality=255 := by decide
example : (field_of_mode_word 0 42 255).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 255)=255 := by decide
example : (field_of_mode_word 1 42 255).modality=255 := by decide
example : (field_of_mode_word 1 42 255).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 255)=255 := by decide
example : (field_of_mode_word 4294967295 42 255).modality=255 := by decide
example : (field_of_mode_word 4294967295 42 255).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 255)=255 := by decide
example : (field_of_mode_word 0 42 256).modality=0 := by decide
example : (field_of_mode_word 0 42 256).temperature=1 := by decide
example : field_mode_word (field_of_mode_word 0 42 256)=256 := by decide
example : (field_of_mode_word 1 42 256).modality=0 := by decide
example : (field_of_mode_word 1 42 256).temperature=1 := by decide
example : field_mode_word (field_of_mode_word 1 42 256)=256 := by decide
example : (field_of_mode_word 4294967295 42 256).modality=0 := by decide
example : (field_of_mode_word 4294967295 42 256).temperature=1 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 256)=256 := by decide
example : (field_of_mode_word 0 42 257).modality=1 := by decide
example : (field_of_mode_word 0 42 257).temperature=1 := by decide
example : field_mode_word (field_of_mode_word 0 42 257)=257 := by decide
example : (field_of_mode_word 1 42 257).modality=1 := by decide
example : (field_of_mode_word 1 42 257).temperature=1 := by decide
example : field_mode_word (field_of_mode_word 1 42 257)=257 := by decide
example : (field_of_mode_word 4294967295 42 257).modality=1 := by decide
example : (field_of_mode_word 4294967295 42 257).temperature=1 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 257)=257 := by decide
example : (field_of_mode_word 0 42 65534).modality=254 := by decide
example : (field_of_mode_word 0 42 65534).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 0 42 65534)=65534 := by decide
example : (field_of_mode_word 1 42 65534).modality=254 := by decide
example : (field_of_mode_word 1 42 65534).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 1 42 65534)=65534 := by decide
example : (field_of_mode_word 4294967295 42 65534).modality=254 := by decide
example : (field_of_mode_word 4294967295 42 65534).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 65534)=65534 := by decide
example : (field_of_mode_word 0 42 65535).modality=255 := by decide
example : (field_of_mode_word 0 42 65535).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 0 42 65535)=65535 := by decide
example : (field_of_mode_word 1 42 65535).modality=255 := by decide
example : (field_of_mode_word 1 42 65535).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 1 42 65535)=65535 := by decide
example : (field_of_mode_word 4294967295 42 65535).modality=255 := by decide
example : (field_of_mode_word 4294967295 42 65535).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 65535)=65535 := by decide
example : (field_of_mode_word 0 42 65536).modality=0 := by decide
example : (field_of_mode_word 0 42 65536).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 65536)=0 := by decide
example : (field_of_mode_word 1 42 65536).modality=0 := by decide
example : (field_of_mode_word 1 42 65536).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 65536)=0 := by decide
example : (field_of_mode_word 4294967295 42 65536).modality=0 := by decide
example : (field_of_mode_word 4294967295 42 65536).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 65536)=0 := by decide
example : (field_of_mode_word 0 42 65537).modality=1 := by decide
example : (field_of_mode_word 0 42 65537).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 65537)=1 := by decide
example : (field_of_mode_word 1 42 65537).modality=1 := by decide
example : (field_of_mode_word 1 42 65537).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 65537)=1 := by decide
example : (field_of_mode_word 4294967295 42 65537).modality=1 := by decide
example : (field_of_mode_word 4294967295 42 65537).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 65537)=1 := by decide
example : (field_of_mode_word 0 42 4294967295).modality=255 := by decide
example : (field_of_mode_word 0 42 4294967295).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 0 42 4294967295)=65535 := by decide
example : (field_of_mode_word 1 42 4294967295).modality=255 := by decide
example : (field_of_mode_word 1 42 4294967295).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 1 42 4294967295)=65535 := by decide
example : (field_of_mode_word 4294967295 42 4294967295).modality=255 := by decide
example : (field_of_mode_word 4294967295 42 4294967295).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 4294967295)=65535 := by decide
example : (field_of_mode_word 0 42 4294967296).modality=0 := by decide
example : (field_of_mode_word 0 42 4294967296).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 4294967296)=0 := by decide
example : (field_of_mode_word 1 42 4294967296).modality=0 := by decide
example : (field_of_mode_word 1 42 4294967296).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 4294967296)=0 := by decide
example : (field_of_mode_word 4294967295 42 4294967296).modality=0 := by decide
example : (field_of_mode_word 4294967295 42 4294967296).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 4294967296)=0 := by decide
example : (field_of_mode_word 0 42 9223372036854775808).modality=0 := by decide
example : (field_of_mode_word 0 42 9223372036854775808).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 0 42 9223372036854775808)=0 := by decide
example : (field_of_mode_word 1 42 9223372036854775808).modality=0 := by decide
example : (field_of_mode_word 1 42 9223372036854775808).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 1 42 9223372036854775808)=0 := by decide
example : (field_of_mode_word 4294967295 42 9223372036854775808).modality=0 := by decide
example : (field_of_mode_word 4294967295 42 9223372036854775808).temperature=0 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 9223372036854775808)=0 := by decide
example : (field_of_mode_word 0 42 18446744073709551615).modality=255 := by decide
example : (field_of_mode_word 0 42 18446744073709551615).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 0 42 18446744073709551615)=65535 := by decide
example : (field_of_mode_word 1 42 18446744073709551615).modality=255 := by decide
example : (field_of_mode_word 1 42 18446744073709551615).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 1 42 18446744073709551615)=65535 := by decide
example : (field_of_mode_word 4294967295 42 18446744073709551615).modality=255 := by decide
example : (field_of_mode_word 4294967295 42 18446744073709551615).temperature=255 := by decide
example : field_mode_word (field_of_mode_word 4294967295 42 18446744073709551615)=65535 := by decide
example : mode_word 256 1=256 := by decide
example : (field_of_mode_word 1 2 256).modality=0 := by decide
example : (field_of_mode_word 1 2 0).name=1 := by decide
example : (field_of_mode_word 1 2 0).ty=2 := by decide
example : field_mode_word (field_of_mode_word 1 2 256)=256 := by decide
#print axioms widen8
#print axioms cast8_rank
#print axioms or_low
#print axioms shift_nat
#print axioms temperature_shift
#print axioms mode_route
#print axioms arbitrary_mode_rank
#print axioms byte_mode_rank
#print axioms field_route
#print axioms field_rank
#print axioms field_word_bound
#print axioms decoder_name
#print axioms decoder_ty
#print axioms decoder_modality
#print axioms decoder_temperature
#print axioms encoder_modality
#print axioms encoder_temperature
#print axioms full_record_roundtrip
#print axioms raw_reencode
#print axioms raw_exact_iff
#print axioms raw_projection_idempotent
end Vesper.FieldModeWordProof
