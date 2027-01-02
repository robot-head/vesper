import GenericDefaultWordExtract

namespace Vesper.GenericDefaultWordProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def highCode (f : Option UInt64) : Nat :=
  match f with
  | none => 0
  | some i => (i.toNat+1)%72057594037927936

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

theorem shl8 (x : UInt64) :
    (x <<< (8:UInt64)).toNat=(x.toNat*256)%18446744073709551616 := by
  change (x.toBitVec <<< (8:Nat)).toNat=_
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rfl

theorem shr8 (x : UInt64) :
    (x >>> (8:UInt64)).toNat=x.toNat/256 := by
  change (x.toBitVec >>> (8:Nat)).toNat=_
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem or_low (a b n : Nat) (ha:a%2^n=0) (hb:b<2^n) :
    a ||| b=a+b := by
  have e:=Nat.mod_add_div a (2^n)
  rw [ha,Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n)+b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]

theorem generic_route (b : UInt8) (f : Option UInt64) :
    generic_word b f=UInt64.ofInt (Int.ofNat b.toNat) |||
      ((match f with | none=>0 | some i=>i+1) <<< (8:UInt64)) := by
  have hc : UInt64.ofInt 8 = 8 := by decide
  cases f <;> simp [generic_word,Id.run,pure,hc]

theorem shifted_rank (x : UInt64) :
    (x <<< (8:UInt64)).toNat=256*(x.toNat%72057594037927936) := by
  rw [shl8]
  omega

theorem word_rank (b : UInt8) (f : Option UInt64) :
    (generic_word b f).toNat=b.toNat+256*highCode f := by
  rw [generic_route,UInt64.toNat_or,widen8,shifted_rank]
  cases f with
  | none =>
    simp [highCode]
  | some i =>
    rw [UInt64.toNat_add]
    change b.toNat ||| (256*((i.toNat+1)%18446744073709551616%72057594037927936))=_
    rw [Nat.mod_mod_of_dvd _ (by decide : 72057594037927936∣18446744073709551616)]
    change b.toNat ||| (256*((i.toNat+1)%72057594037927936)) = b.toNat+256*((i.toNat+1)%72057594037927936)
    rw [Nat.or_comm,or_low _ _ 8 (by omega) b.toNat_lt]
    omega

theorem low_bound_preserved (b : UInt8) (f : Option UInt64) :
    (generic_word b f).toNat%256=b.toNat := by
  rw [word_rank]
  have hb:=b.toNat_lt
  omega

theorem high_code_exact (b : UInt8) (f : Option UInt64) :
    (generic_word b f).toNat/256=highCode f := by
  rw [word_rank]
  have hb:=b.toNat_lt
  omega

theorem decoder_route (w : UInt64) :
    generic_fallback w=if w >>> (8:UInt64)=0 then none else some ((w >>> (8:UInt64))-1) := by
  have hc : UInt64.ofInt 8 = 8 := by decide
  by_cases h:w >>> (8:UInt64)=0 <;>
    simp [generic_fallback,Id.run,pure,h,hc]

theorem decoder_none (w : UInt64) :
    generic_fallback w=none ↔ w.toNat<256 := by
  rw [decoder_route]
  have hh: w >>> (8:UInt64)=0 ↔ w.toNat<256 := by
    rw [←UInt64.toNat_inj,shr8]
    change w.toNat/256=0 ↔ _
    omega
  by_cases h:w >>> (8:UInt64)=0
  · simp [h,(hh.mp h)]
  · have he:¬w.toNat<256 := fun ht=>h (hh.mpr ht)
    simp [h,he]

theorem decoder_some_rank (w : UInt64) (h:256≤w.toNat) :
    ∃ i : UInt64, generic_fallback w=some i ∧ i.toNat=w.toNat/256-1 := by
  have hh: w >>> (8:UInt64) ≠0 := by
    intro he
    have hq:=congrArg UInt64.toNat he
    rw [shr8] at hq
    change w.toNat/256=0 at hq
    omega
  refine ⟨(w >>> (8:UInt64))-1,?_,?_⟩
  · rw [decoder_route]
    simp [hh]
  · rw [UInt64.toNat_sub,shr8]
    change (18446744073709551616-1+w.toNat/256)%18446744073709551616=w.toNat/256-1
    have hw:=w.toNat_lt
    omega

theorem decoder_some_exact (w i : UInt64) :
    generic_fallback w=some i ↔
      256≤w.toNat ∧ i.toNat=w.toNat/256-1 := by
  constructor
  · intro he
    have hw:256≤w.toNat := by
      by_cases h:w.toNat<256
      · rw [(decoder_none w).mpr h] at he
        contradiction
      · omega
    obtain ⟨j,hj,hr⟩:=decoder_some_rank w hw
    rw [he] at hj
    have h := Option.some.inj hj
    exact ⟨hw,by rw [h,hr]⟩
  · intro ⟨hw,hi⟩
    obtain ⟨j,hj,hr⟩:=decoder_some_rank w hw
    have he:j=i := UInt64.toNat_inj.mp (by rw [hr,hi])
    rw [hj,he]

theorem decoded_absent (b : UInt8) :
    generic_fallback (generic_word b none)=none := by
  apply (decoder_none _).mpr
  rw [word_rank]
  simp [highCode]
  exact b.toNat_lt

theorem roundtrip_some_iff (b : UInt8) (i : UInt64) :
    generic_fallback (generic_word b (some i))=some i ↔ i.toNat≤72057594037927934 := by
  rw [decoder_some_exact,high_code_exact,word_rank]
  change (256≤b.toNat+256*((i.toNat+1)%72057594037927936) ∧
    i.toNat=(i.toNat+1)%72057594037927936-1) ↔ _
  have hb:=b.toNat_lt
  constructor
  · intro h
    have hr:=Nat.mod_lt (i.toNat+1) (by decide : 0<72057594037927936)
    omega
  · intro h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem some_aliases_absent_iff (b : UInt8) (i : UInt64) :
    generic_fallback (generic_word b (some i))=none ↔
      (i.toNat+1)%72057594037927936=0 := by
  rw [decoder_none,word_rank]
  change b.toNat+256*((i.toNat+1)%72057594037927936)<256 ↔ _
  have hb:=b.toNat_lt
  omega

theorem some_modular_alias (b : UInt8) (i : UInt64)
    (h:(i.toNat+1)%72057594037927936≠0) :
    ∃ j : UInt64, generic_fallback (generic_word b (some i))=some j ∧
      j.toNat=(i.toNat+1)%72057594037927936-1 := by
  have hw:256≤(generic_word b (some i)).toNat := by
    rw [word_rank]
    change 256≤b.toNat+256*((i.toNat+1)%72057594037927936)
    omega
  obtain ⟨j,hj,hr⟩:=decoder_some_rank (generic_word b (some i)) hw
  rw [high_code_exact] at hr
  exact ⟨j,hj,hr⟩

theorem decode_reencode (w : UInt64) :
    generic_word (UInt8.ofNat (w.toNat%256)) (generic_fallback w)=w := by
  apply UInt64.toNat_inj.mp
  rw [word_rank,UInt8.toNat_ofNat',Nat.mod_mod]
  by_cases hw:w.toNat<256
  · rw [(decoder_none w).mpr hw]
    simp [highCode,Nat.mod_eq_of_lt hw]
  · obtain ⟨j,hj,hr⟩:=decoder_some_rank w (by omega)
    rw [hj]
    change w.toNat%256+256*((j.toNat+1)%72057594037927936)=w.toNat
    have hb:=w.toNat_lt
    have hz:(j.toNat+1)%72057594037927936=w.toNat/256 := by
      rw [hr,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hz]
    omega

theorem exact_last_fallback (b : UInt8) :
    generic_fallback (generic_word b (some 72057594037927934))=some 72057594037927934 :=
  (roundtrip_some_iff b _).mpr (by decide)

theorem first_unrepresentable (b : UInt8) :
    generic_fallback (generic_word b (some 72057594037927935))=none :=
  (some_aliases_absent_iff b _).mpr (by decide)

-- Actual emitted generic metadata encoding controls
example : generic_word 0 none = 0 := by decide
example : generic_fallback (generic_word 0 none)=none := by decide
example : generic_word 0 (some 0)=256 := by decide
example : generic_fallback (generic_word 0 (some 0))=some 0 := by decide
example : generic_word 0 (some 1)=512 := by decide
example : generic_fallback (generic_word 0 (some 1))=some 1 := by decide
example : generic_word 0 (some 2)=768 := by decide
example : generic_fallback (generic_word 0 (some 2))=some 2 := by decide
example : generic_word 0 (some 123456)=31604992 := by decide
example : generic_fallback (generic_word 0 (some 123456))=some 123456 := by decide
example : generic_word 0 (some 4294967295)=1099511627776 := by decide
example : generic_fallback (generic_word 0 (some 4294967295))=some 4294967295 := by decide
example : generic_word 0 (some 4294967296)=1099511628032 := by decide
example : generic_fallback (generic_word 0 (some 4294967296))=some 4294967296 := by decide
example : generic_word 0 (some 72057594037927934)=18446744073709551360 := by decide
example : generic_fallback (generic_word 0 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 0 (some 72057594037927935)=0 := by decide
example : generic_fallback (generic_word 0 (some 72057594037927935))=none := by decide
example : generic_word 0 (some 72057594037927936)=256 := by decide
example : generic_fallback (generic_word 0 (some 72057594037927936))=some 0 := by decide
example : generic_word 0 (some 72057594037927937)=512 := by decide
example : generic_fallback (generic_word 0 (some 72057594037927937))=some 1 := by decide
example : generic_word 0 (some 144115188075855871)=0 := by decide
example : generic_fallback (generic_word 0 (some 144115188075855871))=none := by decide
example : generic_word 0 (some 144115188075855872)=256 := by decide
example : generic_fallback (generic_word 0 (some 144115188075855872))=some 0 := by decide
example : generic_word 0 (some 18446744073709551614)=18446744073709551360 := by decide
example : generic_fallback (generic_word 0 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 0 (some 18446744073709551615)=0 := by decide
example : generic_fallback (generic_word 0 (some 18446744073709551615))=none := by decide
example : generic_word 1 none = 1 := by decide
example : generic_fallback (generic_word 1 none)=none := by decide
example : generic_word 1 (some 0)=257 := by decide
example : generic_fallback (generic_word 1 (some 0))=some 0 := by decide
example : generic_word 1 (some 1)=513 := by decide
example : generic_fallback (generic_word 1 (some 1))=some 1 := by decide
example : generic_word 1 (some 2)=769 := by decide
example : generic_fallback (generic_word 1 (some 2))=some 2 := by decide
example : generic_word 1 (some 123456)=31604993 := by decide
example : generic_fallback (generic_word 1 (some 123456))=some 123456 := by decide
example : generic_word 1 (some 4294967295)=1099511627777 := by decide
example : generic_fallback (generic_word 1 (some 4294967295))=some 4294967295 := by decide
example : generic_word 1 (some 4294967296)=1099511628033 := by decide
example : generic_fallback (generic_word 1 (some 4294967296))=some 4294967296 := by decide
example : generic_word 1 (some 72057594037927934)=18446744073709551361 := by decide
example : generic_fallback (generic_word 1 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 1 (some 72057594037927935)=1 := by decide
example : generic_fallback (generic_word 1 (some 72057594037927935))=none := by decide
example : generic_word 1 (some 72057594037927936)=257 := by decide
example : generic_fallback (generic_word 1 (some 72057594037927936))=some 0 := by decide
example : generic_word 1 (some 72057594037927937)=513 := by decide
example : generic_fallback (generic_word 1 (some 72057594037927937))=some 1 := by decide
example : generic_word 1 (some 144115188075855871)=1 := by decide
example : generic_fallback (generic_word 1 (some 144115188075855871))=none := by decide
example : generic_word 1 (some 144115188075855872)=257 := by decide
example : generic_fallback (generic_word 1 (some 144115188075855872))=some 0 := by decide
example : generic_word 1 (some 18446744073709551614)=18446744073709551361 := by decide
example : generic_fallback (generic_word 1 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 1 (some 18446744073709551615)=1 := by decide
example : generic_fallback (generic_word 1 (some 18446744073709551615))=none := by decide
example : generic_word 4 none = 4 := by decide
example : generic_fallback (generic_word 4 none)=none := by decide
example : generic_word 4 (some 0)=260 := by decide
example : generic_fallback (generic_word 4 (some 0))=some 0 := by decide
example : generic_word 4 (some 1)=516 := by decide
example : generic_fallback (generic_word 4 (some 1))=some 1 := by decide
example : generic_word 4 (some 2)=772 := by decide
example : generic_fallback (generic_word 4 (some 2))=some 2 := by decide
example : generic_word 4 (some 123456)=31604996 := by decide
example : generic_fallback (generic_word 4 (some 123456))=some 123456 := by decide
example : generic_word 4 (some 4294967295)=1099511627780 := by decide
example : generic_fallback (generic_word 4 (some 4294967295))=some 4294967295 := by decide
example : generic_word 4 (some 4294967296)=1099511628036 := by decide
example : generic_fallback (generic_word 4 (some 4294967296))=some 4294967296 := by decide
example : generic_word 4 (some 72057594037927934)=18446744073709551364 := by decide
example : generic_fallback (generic_word 4 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 4 (some 72057594037927935)=4 := by decide
example : generic_fallback (generic_word 4 (some 72057594037927935))=none := by decide
example : generic_word 4 (some 72057594037927936)=260 := by decide
example : generic_fallback (generic_word 4 (some 72057594037927936))=some 0 := by decide
example : generic_word 4 (some 72057594037927937)=516 := by decide
example : generic_fallback (generic_word 4 (some 72057594037927937))=some 1 := by decide
example : generic_word 4 (some 144115188075855871)=4 := by decide
example : generic_fallback (generic_word 4 (some 144115188075855871))=none := by decide
example : generic_word 4 (some 144115188075855872)=260 := by decide
example : generic_fallback (generic_word 4 (some 144115188075855872))=some 0 := by decide
example : generic_word 4 (some 18446744073709551614)=18446744073709551364 := by decide
example : generic_fallback (generic_word 4 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 4 (some 18446744073709551615)=4 := by decide
example : generic_fallback (generic_word 4 (some 18446744073709551615))=none := by decide
example : generic_word 5 none = 5 := by decide
example : generic_fallback (generic_word 5 none)=none := by decide
example : generic_word 5 (some 0)=261 := by decide
example : generic_fallback (generic_word 5 (some 0))=some 0 := by decide
example : generic_word 5 (some 1)=517 := by decide
example : generic_fallback (generic_word 5 (some 1))=some 1 := by decide
example : generic_word 5 (some 2)=773 := by decide
example : generic_fallback (generic_word 5 (some 2))=some 2 := by decide
example : generic_word 5 (some 123456)=31604997 := by decide
example : generic_fallback (generic_word 5 (some 123456))=some 123456 := by decide
example : generic_word 5 (some 4294967295)=1099511627781 := by decide
example : generic_fallback (generic_word 5 (some 4294967295))=some 4294967295 := by decide
example : generic_word 5 (some 4294967296)=1099511628037 := by decide
example : generic_fallback (generic_word 5 (some 4294967296))=some 4294967296 := by decide
example : generic_word 5 (some 72057594037927934)=18446744073709551365 := by decide
example : generic_fallback (generic_word 5 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 5 (some 72057594037927935)=5 := by decide
example : generic_fallback (generic_word 5 (some 72057594037927935))=none := by decide
example : generic_word 5 (some 72057594037927936)=261 := by decide
example : generic_fallback (generic_word 5 (some 72057594037927936))=some 0 := by decide
example : generic_word 5 (some 72057594037927937)=517 := by decide
example : generic_fallback (generic_word 5 (some 72057594037927937))=some 1 := by decide
example : generic_word 5 (some 144115188075855871)=5 := by decide
example : generic_fallback (generic_word 5 (some 144115188075855871))=none := by decide
example : generic_word 5 (some 144115188075855872)=261 := by decide
example : generic_fallback (generic_word 5 (some 144115188075855872))=some 0 := by decide
example : generic_word 5 (some 18446744073709551614)=18446744073709551365 := by decide
example : generic_fallback (generic_word 5 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 5 (some 18446744073709551615)=5 := by decide
example : generic_fallback (generic_word 5 (some 18446744073709551615))=none := by decide
example : generic_word 13 none = 13 := by decide
example : generic_fallback (generic_word 13 none)=none := by decide
example : generic_word 13 (some 0)=269 := by decide
example : generic_fallback (generic_word 13 (some 0))=some 0 := by decide
example : generic_word 13 (some 1)=525 := by decide
example : generic_fallback (generic_word 13 (some 1))=some 1 := by decide
example : generic_word 13 (some 2)=781 := by decide
example : generic_fallback (generic_word 13 (some 2))=some 2 := by decide
example : generic_word 13 (some 123456)=31605005 := by decide
example : generic_fallback (generic_word 13 (some 123456))=some 123456 := by decide
example : generic_word 13 (some 4294967295)=1099511627789 := by decide
example : generic_fallback (generic_word 13 (some 4294967295))=some 4294967295 := by decide
example : generic_word 13 (some 4294967296)=1099511628045 := by decide
example : generic_fallback (generic_word 13 (some 4294967296))=some 4294967296 := by decide
example : generic_word 13 (some 72057594037927934)=18446744073709551373 := by decide
example : generic_fallback (generic_word 13 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 13 (some 72057594037927935)=13 := by decide
example : generic_fallback (generic_word 13 (some 72057594037927935))=none := by decide
example : generic_word 13 (some 72057594037927936)=269 := by decide
example : generic_fallback (generic_word 13 (some 72057594037927936))=some 0 := by decide
example : generic_word 13 (some 72057594037927937)=525 := by decide
example : generic_fallback (generic_word 13 (some 72057594037927937))=some 1 := by decide
example : generic_word 13 (some 144115188075855871)=13 := by decide
example : generic_fallback (generic_word 13 (some 144115188075855871))=none := by decide
example : generic_word 13 (some 144115188075855872)=269 := by decide
example : generic_fallback (generic_word 13 (some 144115188075855872))=some 0 := by decide
example : generic_word 13 (some 18446744073709551614)=18446744073709551373 := by decide
example : generic_fallback (generic_word 13 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 13 (some 18446744073709551615)=13 := by decide
example : generic_fallback (generic_word 13 (some 18446744073709551615))=none := by decide
example : generic_word 127 none = 127 := by decide
example : generic_fallback (generic_word 127 none)=none := by decide
example : generic_word 127 (some 0)=383 := by decide
example : generic_fallback (generic_word 127 (some 0))=some 0 := by decide
example : generic_word 127 (some 1)=639 := by decide
example : generic_fallback (generic_word 127 (some 1))=some 1 := by decide
example : generic_word 127 (some 2)=895 := by decide
example : generic_fallback (generic_word 127 (some 2))=some 2 := by decide
example : generic_word 127 (some 123456)=31605119 := by decide
example : generic_fallback (generic_word 127 (some 123456))=some 123456 := by decide
example : generic_word 127 (some 4294967295)=1099511627903 := by decide
example : generic_fallback (generic_word 127 (some 4294967295))=some 4294967295 := by decide
example : generic_word 127 (some 4294967296)=1099511628159 := by decide
example : generic_fallback (generic_word 127 (some 4294967296))=some 4294967296 := by decide
example : generic_word 127 (some 72057594037927934)=18446744073709551487 := by decide
example : generic_fallback (generic_word 127 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 127 (some 72057594037927935)=127 := by decide
example : generic_fallback (generic_word 127 (some 72057594037927935))=none := by decide
example : generic_word 127 (some 72057594037927936)=383 := by decide
example : generic_fallback (generic_word 127 (some 72057594037927936))=some 0 := by decide
example : generic_word 127 (some 72057594037927937)=639 := by decide
example : generic_fallback (generic_word 127 (some 72057594037927937))=some 1 := by decide
example : generic_word 127 (some 144115188075855871)=127 := by decide
example : generic_fallback (generic_word 127 (some 144115188075855871))=none := by decide
example : generic_word 127 (some 144115188075855872)=383 := by decide
example : generic_fallback (generic_word 127 (some 144115188075855872))=some 0 := by decide
example : generic_word 127 (some 18446744073709551614)=18446744073709551487 := by decide
example : generic_fallback (generic_word 127 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 127 (some 18446744073709551615)=127 := by decide
example : generic_fallback (generic_word 127 (some 18446744073709551615))=none := by decide
example : generic_word 128 none = 128 := by decide
example : generic_fallback (generic_word 128 none)=none := by decide
example : generic_word 128 (some 0)=384 := by decide
example : generic_fallback (generic_word 128 (some 0))=some 0 := by decide
example : generic_word 128 (some 1)=640 := by decide
example : generic_fallback (generic_word 128 (some 1))=some 1 := by decide
example : generic_word 128 (some 2)=896 := by decide
example : generic_fallback (generic_word 128 (some 2))=some 2 := by decide
example : generic_word 128 (some 123456)=31605120 := by decide
example : generic_fallback (generic_word 128 (some 123456))=some 123456 := by decide
example : generic_word 128 (some 4294967295)=1099511627904 := by decide
example : generic_fallback (generic_word 128 (some 4294967295))=some 4294967295 := by decide
example : generic_word 128 (some 4294967296)=1099511628160 := by decide
example : generic_fallback (generic_word 128 (some 4294967296))=some 4294967296 := by decide
example : generic_word 128 (some 72057594037927934)=18446744073709551488 := by decide
example : generic_fallback (generic_word 128 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 128 (some 72057594037927935)=128 := by decide
example : generic_fallback (generic_word 128 (some 72057594037927935))=none := by decide
example : generic_word 128 (some 72057594037927936)=384 := by decide
example : generic_fallback (generic_word 128 (some 72057594037927936))=some 0 := by decide
example : generic_word 128 (some 72057594037927937)=640 := by decide
example : generic_fallback (generic_word 128 (some 72057594037927937))=some 1 := by decide
example : generic_word 128 (some 144115188075855871)=128 := by decide
example : generic_fallback (generic_word 128 (some 144115188075855871))=none := by decide
example : generic_word 128 (some 144115188075855872)=384 := by decide
example : generic_fallback (generic_word 128 (some 144115188075855872))=some 0 := by decide
example : generic_word 128 (some 18446744073709551614)=18446744073709551488 := by decide
example : generic_fallback (generic_word 128 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 128 (some 18446744073709551615)=128 := by decide
example : generic_fallback (generic_word 128 (some 18446744073709551615))=none := by decide
example : generic_word 255 none = 255 := by decide
example : generic_fallback (generic_word 255 none)=none := by decide
example : generic_word 255 (some 0)=511 := by decide
example : generic_fallback (generic_word 255 (some 0))=some 0 := by decide
example : generic_word 255 (some 1)=767 := by decide
example : generic_fallback (generic_word 255 (some 1))=some 1 := by decide
example : generic_word 255 (some 2)=1023 := by decide
example : generic_fallback (generic_word 255 (some 2))=some 2 := by decide
example : generic_word 255 (some 123456)=31605247 := by decide
example : generic_fallback (generic_word 255 (some 123456))=some 123456 := by decide
example : generic_word 255 (some 4294967295)=1099511628031 := by decide
example : generic_fallback (generic_word 255 (some 4294967295))=some 4294967295 := by decide
example : generic_word 255 (some 4294967296)=1099511628287 := by decide
example : generic_fallback (generic_word 255 (some 4294967296))=some 4294967296 := by decide
example : generic_word 255 (some 72057594037927934)=18446744073709551615 := by decide
example : generic_fallback (generic_word 255 (some 72057594037927934))=some 72057594037927934 := by decide
example : generic_word 255 (some 72057594037927935)=255 := by decide
example : generic_fallback (generic_word 255 (some 72057594037927935))=none := by decide
example : generic_word 255 (some 72057594037927936)=511 := by decide
example : generic_fallback (generic_word 255 (some 72057594037927936))=some 0 := by decide
example : generic_word 255 (some 72057594037927937)=767 := by decide
example : generic_fallback (generic_word 255 (some 72057594037927937))=some 1 := by decide
example : generic_word 255 (some 144115188075855871)=255 := by decide
example : generic_fallback (generic_word 255 (some 144115188075855871))=none := by decide
example : generic_word 255 (some 144115188075855872)=511 := by decide
example : generic_fallback (generic_word 255 (some 144115188075855872))=some 0 := by decide
example : generic_word 255 (some 18446744073709551614)=18446744073709551615 := by decide
example : generic_fallback (generic_word 255 (some 18446744073709551614))=some 72057594037927934 := by decide
example : generic_word 255 (some 18446744073709551615)=255 := by decide
example : generic_fallback (generic_word 255 (some 18446744073709551615))=none := by decide
example : generic_fallback 0=none := by decide
example : generic_word 0 (generic_fallback 0)=0 := by decide
example : generic_fallback 1=none := by decide
example : generic_word 1 (generic_fallback 1)=1 := by decide
example : generic_fallback 255=none := by decide
example : generic_word 255 (generic_fallback 255)=255 := by decide
example : generic_fallback 256=some 0 := by decide
example : generic_word 0 (generic_fallback 256)=256 := by decide
example : generic_fallback 257=some 0 := by decide
example : generic_word 1 (generic_fallback 257)=257 := by decide
example : generic_fallback 511=some 0 := by decide
example : generic_word 255 (generic_fallback 511)=511 := by decide
example : generic_fallback 512=some 1 := by decide
example : generic_word 0 (generic_fallback 512)=512 := by decide
example : generic_fallback 18446744073709551615=some 72057594037927934 := by decide
example : generic_word 255 (generic_fallback 18446744073709551615)=18446744073709551615 := by decide
example : generic_fallback 18446744073709551360=some 72057594037927934 := by decide
example : generic_word 0 (generic_fallback 18446744073709551360)=18446744073709551360 := by decide
example : generic_fallback 18446744073709551359=some 72057594037927933 := by decide
example : generic_word 255 (generic_fallback 18446744073709551359)=18446744073709551359 := by decide
#print axioms widen8
#print axioms shl8
#print axioms shr8
#print axioms or_low
#print axioms generic_route
#print axioms shifted_rank
#print axioms word_rank
#print axioms low_bound_preserved
#print axioms high_code_exact
#print axioms decoder_route
#print axioms decoder_none
#print axioms decoder_some_rank
#print axioms decoder_some_exact
#print axioms decoded_absent
#print axioms roundtrip_some_iff
#print axioms some_aliases_absent_iff
#print axioms some_modular_alias
#print axioms decode_reencode
#print axioms exact_last_fallback
#print axioms first_unrepresentable
end Vesper.GenericDefaultWordProof
