import ScalarKindImmediateExtract

namespace Vesper.ScalarKindImmediateProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def width (k : Nat) : Nat :=
  if k=1 ∨ k=6 then 8 else if k=2 ∨ k=7 then 16
  else if k=3 ∨ k=8 then 32 else 64

def unsigned (k : Nat) : Prop := 1≤k ∧ k≤5
def narrow (k : Nat) : Prop := (1≤k ∧ k≤3) ∨ (6≤k ∧ k≤8)
abbrev valid (k : Nat) : Prop := 1≤k ∧ k≤10

def maxMath (k : Nat) : Nat :=
  if 1≤k ∧ k≤5 then 2^(width k)-1 else 2^(width k-1)-1

def minMagMath (k : Nat) : Nat :=
  if 1≤k ∧ k≤5 then 0 else 2^(width k-1)

def minMath (k : Nat) : Int := -(minMagMath k : Int)

def maxImmMath (k : Nat) : Int :=
  if k=4 ∨ k=5 then -1 else (maxMath k : Int)

theorem unsigned_guard (k : UInt64) :
    kind_unsigned k=true ↔ unsigned k.toNat := by
  simp [kind_unsigned,Id.run,pure,UInt64.le_iff_toNat_le,unsigned]
  split <;> simp_all <;> omega

theorem narrow_guard (k : UInt64) :
    narrow_kind k=true ↔ narrow k.toNat := by
  simp [narrow_kind,Id.run,pure,UInt64.le_iff_toNat_le,narrow]
  (repeat' split) <;> simp_all <;> omega

theorem all_word_kinds :
    ∀ n : Fin 11, 1≤n.val →
      let k:=UInt64.ofNat n.val
      (kind_max_imm k).toInt=maxImmMath n.val ∧
      (kind_min_imm k).toInt=minMath n.val ∧
      (max_magnitude k).toNat=maxMath n.val ∧
      (min_magnitude k).toNat=minMagMath n.val := by
  decide

theorem finite_narrow_width :
    ∀ n : Fin 9,
      ((1≤n.val ∧ n.val≤3) ∨ (6≤n.val ∧ n.val≤8)) →
      (kind_bits (UInt64.ofNat n.val)).toNat=width n.val := by
  decide

theorem finite_unsigned_mask :
    ∀ n : Fin 4, 1≤n.val →
      (kind_mask (UInt64.ofNat n.val)).toInt=(2^(width n.val)-1:Nat) := by
  decide

theorem finite_signed_min :
    ∀ n : Fin 9, 6≤n.val →
      (narrow_min (UInt64.ofNat n.val)).toInt=minMath n.val := by
  decide

theorem finite_max_payload :
    ∀ n : Fin 11, 1≤n.val →
      ((kind_max_imm (UInt64.ofNat n.val)).toInt % (2^64:Int)).toNat=maxMath n.val := by
  decide

theorem finite_min_payload :
    ∀ n : Fin 11, 1≤n.val →
      ((kind_min_imm (UInt64.ofNat n.val)).toInt % (2^64:Int)).toNat=
        (2^64-minMagMath n.val)%2^64 := by
  decide

theorem of_rank (k : UInt64) : UInt64.ofNat k.toNat=k := by
  rw [←UInt64.toNat_inj,UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt k.toNat_lt

theorem word_imm_and_magnitudes (k : UInt64) (h:valid k.toNat) :
    (kind_max_imm k).toInt=maxImmMath k.toNat ∧
    (kind_min_imm k).toInt=minMath k.toNat ∧
    (max_magnitude k).toNat=maxMath k.toNat ∧
    (min_magnitude k).toNat=minMagMath k.toNat := by
  have he:=all_word_kinds ⟨k.toNat,by have hb:=h.2; omega⟩ h.1
  simpa only [of_rank] using he

theorem narrow_width (k : UInt64) (h:narrow_kind k=true) :
    (kind_bits k).toNat=width k.toNat := by
  have hn:=(narrow_guard k).mp h
  have hb : k.toNat<9 := by unfold narrow at hn; omega
  have he:=finite_narrow_width ⟨k.toNat,hb⟩ hn
  simpa only [of_rank] using he

theorem narrow_unsigned_mask (k : UInt64) (h:narrow_kind k=true) (hu:kind_unsigned k=true) :
    (kind_mask k).toInt=(2^(width k.toNat)-1:Nat) := by
  have hn:=(narrow_guard k).mp h
  have hu':=(unsigned_guard k).mp hu
  unfold narrow unsigned at *
  have hb:k.toNat<4 := by omega
  have he:=finite_unsigned_mask ⟨k.toNat,hb⟩ hu'.1
  simpa only [of_rank] using he

theorem narrow_signed_min (k : UInt64) (h:narrow_kind k=true) (hu:kind_unsigned k=false) :
    (narrow_min k).toInt=minMath k.toNat := by
  have hn:=(narrow_guard k).mp h
  have hu' : ¬unsigned k.toNat := by
    intro hz
    have he:=(unsigned_guard k).mpr hz
    simp [hu] at he
  unfold narrow unsigned at *
  have hb:k.toNat<9 := by omega
  have hlo:6≤k.toNat := by omega
  have he:=finite_signed_min ⟨k.toNat,hb⟩ hlo
  simpa only [of_rank] using he

theorem max_payload (k : UInt64) (h:valid k.toNat) :
    ((kind_max_imm k).toInt % (2^64:Int)).toNat=maxMath k.toNat := by
  have he:=finite_max_payload ⟨k.toNat,by have hb:=h.2; omega⟩ h.1
  simpa only [of_rank] using he

theorem min_payload (k : UInt64) (h:valid k.toNat) :
    ((kind_min_imm k).toInt % (2^64:Int)).toNat=
      (2^64-minMagMath k.toNat)%2^64 := by
  have he:=finite_min_payload ⟨k.toNat,by have hb:=h.2; omega⟩ h.1
  simpa only [of_rank] using he

theorem finite_payload_matches_magnitude :
    ∀ n : Fin 11, 1≤n.val →
      ((kind_max_imm (UInt64.ofNat n.val)).toInt % (2^64:Int)).toNat=
        (max_magnitude (UInt64.ofNat n.val)).toNat := by decide

theorem payload_matches_magnitude (k : UInt64) (h:valid k.toNat) :
    ((kind_max_imm k).toInt % (2^64:Int)).toNat=(max_magnitude k).toNat := by
  rw [max_payload k h,(word_imm_and_magnitudes k h).2.2.1]

theorem zero_min_unsigned (k : UInt64) (h:kind_unsigned k=true) :
    kind_min_imm k=0 ∧ min_magnitude k=0 := by
  simp [kind_min_imm,min_magnitude,Id.run,pure,h]

theorem u64_max_imm :
    kind_max_imm 4 = -1 ∧ max_magnitude 4=18446744073709551615 := by decide

theorem usize_max_imm :
    kind_max_imm 5 = -1 ∧ max_magnitude 5=18446744073709551615 := by decide

theorem i64_min_imm :
    kind_min_imm 9 = -9223372036854775808 ∧ min_magnitude 9=9223372036854775808 := by decide

theorem isize_min_imm :
    kind_min_imm 10 = -9223372036854775808 ∧ min_magnitude 10=9223372036854775808 := by decide

theorem wide_tags_not_word_narrow :
    narrow_kind 11=false ∧ narrow_kind 12=false := by decide

-- Actual emitted scalar kind immediate controls
example : kind_unsigned 0=false := by decide
example : narrow_kind 0=false := by decide
example : kind_unsigned 1=true := by decide
example : narrow_kind 1=true := by decide
example : kind_max_imm 1=255 := by decide
example : kind_min_imm 1=0 := by decide
example : max_magnitude 1=255 := by decide
example : min_magnitude 1=0 := by decide
example : kind_bits 1=8 := by decide
example : kind_mask 1=255 := by decide
example : kind_unsigned 2=true := by decide
example : narrow_kind 2=true := by decide
example : kind_max_imm 2=65535 := by decide
example : kind_min_imm 2=0 := by decide
example : max_magnitude 2=65535 := by decide
example : min_magnitude 2=0 := by decide
example : kind_bits 2=16 := by decide
example : kind_mask 2=65535 := by decide
example : kind_unsigned 3=true := by decide
example : narrow_kind 3=true := by decide
example : kind_max_imm 3=4294967295 := by decide
example : kind_min_imm 3=0 := by decide
example : max_magnitude 3=4294967295 := by decide
example : min_magnitude 3=0 := by decide
example : kind_bits 3=32 := by decide
example : kind_mask 3=4294967295 := by decide
example : kind_unsigned 4=true := by decide
example : narrow_kind 4=false := by decide
example : kind_max_imm 4=-1 := by decide
example : kind_min_imm 4=0 := by decide
example : max_magnitude 4=18446744073709551615 := by decide
example : min_magnitude 4=0 := by decide
example : kind_unsigned 5=true := by decide
example : narrow_kind 5=false := by decide
example : kind_max_imm 5=-1 := by decide
example : kind_min_imm 5=0 := by decide
example : max_magnitude 5=18446744073709551615 := by decide
example : min_magnitude 5=0 := by decide
example : kind_unsigned 6=false := by decide
example : narrow_kind 6=true := by decide
example : kind_max_imm 6=127 := by decide
example : kind_min_imm 6=-128 := by decide
example : max_magnitude 6=127 := by decide
example : min_magnitude 6=128 := by decide
example : kind_bits 6=8 := by decide
example : narrow_min 6=-128 := by decide
example : kind_unsigned 7=false := by decide
example : narrow_kind 7=true := by decide
example : kind_max_imm 7=32767 := by decide
example : kind_min_imm 7=-32768 := by decide
example : max_magnitude 7=32767 := by decide
example : min_magnitude 7=32768 := by decide
example : kind_bits 7=16 := by decide
example : narrow_min 7=-32768 := by decide
example : kind_unsigned 8=false := by decide
example : narrow_kind 8=true := by decide
example : kind_max_imm 8=2147483647 := by decide
example : kind_min_imm 8=-2147483648 := by decide
example : max_magnitude 8=2147483647 := by decide
example : min_magnitude 8=2147483648 := by decide
example : kind_bits 8=32 := by decide
example : narrow_min 8=-2147483648 := by decide
example : kind_unsigned 9=false := by decide
example : narrow_kind 9=false := by decide
example : kind_max_imm 9=9223372036854775807 := by decide
example : kind_min_imm 9=-9223372036854775808 := by decide
example : max_magnitude 9=9223372036854775807 := by decide
example : min_magnitude 9=9223372036854775808 := by decide
example : kind_unsigned 10=false := by decide
example : narrow_kind 10=false := by decide
example : kind_max_imm 10=9223372036854775807 := by decide
example : kind_min_imm 10=-9223372036854775808 := by decide
example : max_magnitude 10=9223372036854775807 := by decide
example : min_magnitude 10=9223372036854775808 := by decide
example : kind_unsigned 11=false := by decide
example : narrow_kind 11=false := by decide
example : kind_unsigned 12=false := by decide
example : narrow_kind 12=false := by decide
example : kind_unsigned 13=false := by decide
example : narrow_kind 13=false := by decide
example : kind_unsigned 14=false := by decide
example : narrow_kind 14=false := by decide
example : kind_unsigned 255=false := by decide
example : narrow_kind 255=false := by decide
example : kind_unsigned 256=false := by decide
example : narrow_kind 256=false := by decide
example : kind_unsigned 65535=false := by decide
example : narrow_kind 65535=false := by decide
example : kind_unsigned 4294967295=false := by decide
example : narrow_kind 4294967295=false := by decide
example : kind_unsigned 18446744073709551615=false := by decide
example : narrow_kind 18446744073709551615=false := by decide
#print axioms unsigned_guard
#print axioms narrow_guard
#print axioms all_word_kinds
#print axioms finite_narrow_width
#print axioms finite_unsigned_mask
#print axioms finite_signed_min
#print axioms finite_max_payload
#print axioms finite_min_payload
#print axioms of_rank
#print axioms word_imm_and_magnitudes
#print axioms narrow_width
#print axioms narrow_unsigned_mask
#print axioms narrow_signed_min
#print axioms max_payload
#print axioms min_payload
#print axioms finite_payload_matches_magnitude
#print axioms payload_matches_magnitude
#print axioms zero_min_unsigned
#print axioms u64_max_imm
#print axioms usize_max_imm
#print axioms i64_min_imm
#print axioms isize_min_imm
#print axioms wide_tags_not_word_narrow
end Vesper.ScalarKindImmediateProof
