import FrontLiteralLeafExtract

namespace Vesper.FrontLiteralLeafProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def hexRank (n : Nat) : Nat :=
  if 48≤n ∧ n≤57 then n-48
  else if 65≤n ∧ n≤70 then n-55
  else if 97≤n ∧ n≤102 then n-87
  else 16

def radixRank (n : Nat) : Nat :=
  if n=66 ∨ n=98 then 2
  else if n=79 ∨ n=111 then 8
  else if n=88 ∨ n=120 then 16
  else 10

abbrev isScalar (n : Nat) : Prop :=
  n≤1114111 ∧ (n<55296 ∨ 57343<n)

theorem hex_all_bytes :
    ∀ n : Fin 256, (hex_value (UInt8.ofNat n.val)).toNat=hexRank n.val := by
  decide

theorem radix_all_bytes :
    ∀ n : Fin 256, (integer_radix (UInt8.ofNat n.val)).toNat=radixRank n.val := by
  decide

theorem word8_roundtrip (x : UInt8) :
    UInt8.ofNat x.toNat = x := by
  rw [←UInt8.toNat_inj,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem hex_exact (x : UInt8) :
    (hex_value x).toNat=hexRank x.toNat := by
  have h:=hex_all_bytes ⟨x.toNat,x.toNat_lt⟩
  change (hex_value (UInt8.ofNat x.toNat)).toNat=hexRank x.toNat at h
  simpa only [word8_roundtrip] using h

theorem radix_exact (x : UInt8) :
    (integer_radix x).toNat=radixRank x.toNat := by
  have h:=radix_all_bytes ⟨x.toNat,x.toNat_lt⟩
  change (integer_radix (UInt8.ofNat x.toNat)).toNat=radixRank x.toNat at h
  simpa only [word8_roundtrip] using h

theorem hex_domain (x : UInt8) :
    (hex_value x).toNat<16 ↔
      (48≤x.toNat ∧ x.toNat≤57) ∨
      (65≤x.toNat ∧ x.toNat≤70) ∨
      (97≤x.toNat ∧ x.toNat≤102) := by
  rw [hex_exact]; unfold hexRank
  (repeat' split) <;> omega

theorem hex_invalid (x : UInt8) :
    (hex_value x).toNat=16 ↔
      ¬((48≤x.toNat ∧ x.toNat≤57) ∨
      (65≤x.toNat ∧ x.toNat≤70) ∨
      (97≤x.toNat ∧ x.toNat≤102)) := by
  rw [hex_exact]; unfold hexRank
  (repeat' split) <;> omega

theorem hex_bound (x : UInt8) : (hex_value x).toNat≤16 := by
  rw [hex_exact]; unfold hexRank
  (repeat' split) <;> omega

theorem hex_case_agrees (upper lower : UInt8) (h:65≤upper.toNat ∧ upper.toNat≤70)
    (hl:lower.toNat=upper.toNat+32) :
    hex_value upper=hex_value lower := by
  apply UInt64.toNat_inj.mp
  rw [hex_exact,hex_exact]
  unfold hexRank
  (repeat' split) <;> omega

theorem radix_members (x : UInt8) :
    (integer_radix x).toNat=2 ∨ (integer_radix x).toNat=8 ∨
      (integer_radix x).toNat=16 ∨ (integer_radix x).toNat=10 := by
  rw [radix_exact]; unfold radixRank
  (repeat' split) <;> omega

theorem radix_default (x : UInt8) :
    (integer_radix x).toNat=10 ↔
      x.toNat≠66 ∧ x.toNat≠98 ∧ x.toNat≠79 ∧ x.toNat≠111 ∧
      x.toNat≠88 ∧ x.toNat≠120 := by
  rw [radix_exact]; unfold radixRank
  (repeat' split) <;> omega

theorem scalar_guard (v : UInt64) :
    (1114111:UInt64)<v ∨ ((55296:UInt64)≤v ∧ v≤57343) ↔ ¬isScalar v.toNat := by
  simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  change 1114111<v.toNat ∨ (55296≤v.toNat ∧ v.toNat≤57343) ↔ _
  unfold isScalar
  omega

theorem scalar_route (v next : UInt64) :
    scalar_escape v next =
      if isScalar v.toNat
      then some (UInt32.ofInt (Int.ofNat v.toNat),next)
      else none := by
  have hg:=scalar_guard v
  by_cases h:isScalar v.toNat
  · have htop : ¬ (1114111:UInt64)<v := by
      intro ht
      exact (hg.mp (Or.inl ht)) h
    have hsur : ¬ ((55296:UInt64)≤v ∧ v≤57343) := by
      intro hs
      exact (hg.mp (Or.inr hs)) h
    by_cases hs:(55296:UInt64)≤v
    · have he : ¬ v≤(57343:UInt64) := fun hv=>hsur ⟨hs,hv⟩
      simp [scalar_escape,Id.run,pure,htop,hs,he,h]
    · simp [scalar_escape,Id.run,pure,htop,hs,h]
  · rcases hg.mpr h with ht|⟨hl,hh⟩
    · simp [scalar_escape,Id.run,pure,ht,h]
    · by_cases ht:(1114111:UInt64)<v
      · simp [scalar_escape,Id.run,pure,ht,h]
      · simp [scalar_escape,Id.run,pure,ht,hl,hh,h]

theorem scalar_cast (v : UInt64) (h:v.toNat≤1114111) :
    (UInt32.ofInt (Int.ofNat v.toNat)).toNat=v.toNat := by
  unfold UInt32.ofInt
  have hp:0≤Int.ofNat v.toNat := by change 0≤(v.toNat:Int); omega
  have hq:Int.ofNat v.toNat<2^32 := by change (v.toNat:Int)<4294967296; omega
  rw [Int.emod_eq_of_lt hp hq]
  simp [Nat.mod_eq_of_lt (show v.toNat<2^32 by omega)]

theorem scalar_none (v next : UInt64) :
    scalar_escape v next=none ↔ ¬isScalar v.toNat := by
  rw [scalar_route]
  split <;> simp_all

theorem scalar_some (v next : UInt64) (h:isScalar v.toNat) :
    ∃ value : UInt32, scalar_escape v next=some (value,next) ∧ value.toNat=v.toNat := by
  refine ⟨UInt32.ofInt (Int.ofNat v.toNat),?_,scalar_cast v h.1⟩
  rw [scalar_route]
  simp [h]

theorem scalar_preserves_value_position (v next : UInt64) (value : UInt32) (pos : UInt64)
    (h:scalar_escape v next=some (value,pos)) :
    isScalar v.toNat ∧ value.toNat=v.toNat ∧ pos=next := by
  rw [scalar_route] at h
  split at h
  · rename_i hs
    have hex := Option.some.inj h
    have hc := congrArg Prod.fst hex
    have hp := congrArg Prod.snd hex
    change UInt32.ofInt (Int.ofNat v.toNat)=value at hc
    change next=pos at hp
    exact ⟨hs,by rw [←hc,scalar_cast v hs.1],hp.symm⟩
  · contradiction

theorem scalar_no_surrogate (v next : UInt64) (h:55296≤v.toNat ∧ v.toNat≤57343) :
    scalar_escape v next=none := by
  apply (scalar_none v next).mpr
  unfold isScalar
  omega

theorem scalar_no_oversize (v next : UInt64) (h:1114111<v.toNat) :
    scalar_escape v next=none := by
  apply (scalar_none v next).mpr
  unfold isScalar
  omega

theorem scalar_valid_zero (next : UInt64) :
    scalar_escape 0 next=some (0,next) := by
  rw [scalar_route]
  rfl

theorem scalar_valid_max (next : UInt64) :
    scalar_escape 1114111 next=some (1114111,next) := by
  rw [scalar_route]
  rfl

-- Actual emitted literal-leaf controls
example : (hex_value 0).toNat=16 := by decide
example : (integer_radix 0).toNat=10 := by decide
example : (hex_value 1).toNat=16 := by decide
example : (integer_radix 1).toNat=10 := by decide
example : (hex_value 2).toNat=16 := by decide
example : (integer_radix 2).toNat=10 := by decide
example : (hex_value 3).toNat=16 := by decide
example : (integer_radix 3).toNat=10 := by decide
example : (hex_value 4).toNat=16 := by decide
example : (integer_radix 4).toNat=10 := by decide
example : (hex_value 5).toNat=16 := by decide
example : (integer_radix 5).toNat=10 := by decide
example : (hex_value 6).toNat=16 := by decide
example : (integer_radix 6).toNat=10 := by decide
example : (hex_value 7).toNat=16 := by decide
example : (integer_radix 7).toNat=10 := by decide
example : (hex_value 8).toNat=16 := by decide
example : (integer_radix 8).toNat=10 := by decide
example : (hex_value 9).toNat=16 := by decide
example : (integer_radix 9).toNat=10 := by decide
example : (hex_value 10).toNat=16 := by decide
example : (integer_radix 10).toNat=10 := by decide
example : (hex_value 11).toNat=16 := by decide
example : (integer_radix 11).toNat=10 := by decide
example : (hex_value 12).toNat=16 := by decide
example : (integer_radix 12).toNat=10 := by decide
example : (hex_value 13).toNat=16 := by decide
example : (integer_radix 13).toNat=10 := by decide
example : (hex_value 14).toNat=16 := by decide
example : (integer_radix 14).toNat=10 := by decide
example : (hex_value 15).toNat=16 := by decide
example : (integer_radix 15).toNat=10 := by decide
example : (hex_value 16).toNat=16 := by decide
example : (integer_radix 16).toNat=10 := by decide
example : (hex_value 17).toNat=16 := by decide
example : (integer_radix 17).toNat=10 := by decide
example : (hex_value 18).toNat=16 := by decide
example : (integer_radix 18).toNat=10 := by decide
example : (hex_value 19).toNat=16 := by decide
example : (integer_radix 19).toNat=10 := by decide
example : (hex_value 20).toNat=16 := by decide
example : (integer_radix 20).toNat=10 := by decide
example : (hex_value 21).toNat=16 := by decide
example : (integer_radix 21).toNat=10 := by decide
example : (hex_value 22).toNat=16 := by decide
example : (integer_radix 22).toNat=10 := by decide
example : (hex_value 23).toNat=16 := by decide
example : (integer_radix 23).toNat=10 := by decide
example : (hex_value 24).toNat=16 := by decide
example : (integer_radix 24).toNat=10 := by decide
example : (hex_value 25).toNat=16 := by decide
example : (integer_radix 25).toNat=10 := by decide
example : (hex_value 26).toNat=16 := by decide
example : (integer_radix 26).toNat=10 := by decide
example : (hex_value 27).toNat=16 := by decide
example : (integer_radix 27).toNat=10 := by decide
example : (hex_value 28).toNat=16 := by decide
example : (integer_radix 28).toNat=10 := by decide
example : (hex_value 29).toNat=16 := by decide
example : (integer_radix 29).toNat=10 := by decide
example : (hex_value 30).toNat=16 := by decide
example : (integer_radix 30).toNat=10 := by decide
example : (hex_value 31).toNat=16 := by decide
example : (integer_radix 31).toNat=10 := by decide
example : (hex_value 32).toNat=16 := by decide
example : (integer_radix 32).toNat=10 := by decide
example : (hex_value 33).toNat=16 := by decide
example : (integer_radix 33).toNat=10 := by decide
example : (hex_value 34).toNat=16 := by decide
example : (integer_radix 34).toNat=10 := by decide
example : (hex_value 35).toNat=16 := by decide
example : (integer_radix 35).toNat=10 := by decide
example : (hex_value 36).toNat=16 := by decide
example : (integer_radix 36).toNat=10 := by decide
example : (hex_value 37).toNat=16 := by decide
example : (integer_radix 37).toNat=10 := by decide
example : (hex_value 38).toNat=16 := by decide
example : (integer_radix 38).toNat=10 := by decide
example : (hex_value 39).toNat=16 := by decide
example : (integer_radix 39).toNat=10 := by decide
example : (hex_value 40).toNat=16 := by decide
example : (integer_radix 40).toNat=10 := by decide
example : (hex_value 41).toNat=16 := by decide
example : (integer_radix 41).toNat=10 := by decide
example : (hex_value 42).toNat=16 := by decide
example : (integer_radix 42).toNat=10 := by decide
example : (hex_value 43).toNat=16 := by decide
example : (integer_radix 43).toNat=10 := by decide
example : (hex_value 44).toNat=16 := by decide
example : (integer_radix 44).toNat=10 := by decide
example : (hex_value 45).toNat=16 := by decide
example : (integer_radix 45).toNat=10 := by decide
example : (hex_value 46).toNat=16 := by decide
example : (integer_radix 46).toNat=10 := by decide
example : (hex_value 47).toNat=16 := by decide
example : (integer_radix 47).toNat=10 := by decide
example : (hex_value 48).toNat=0 := by decide
example : (integer_radix 48).toNat=10 := by decide
example : (hex_value 49).toNat=1 := by decide
example : (integer_radix 49).toNat=10 := by decide
example : (hex_value 50).toNat=2 := by decide
example : (integer_radix 50).toNat=10 := by decide
example : (hex_value 51).toNat=3 := by decide
example : (integer_radix 51).toNat=10 := by decide
example : (hex_value 52).toNat=4 := by decide
example : (integer_radix 52).toNat=10 := by decide
example : (hex_value 53).toNat=5 := by decide
example : (integer_radix 53).toNat=10 := by decide
example : (hex_value 54).toNat=6 := by decide
example : (integer_radix 54).toNat=10 := by decide
example : (hex_value 55).toNat=7 := by decide
example : (integer_radix 55).toNat=10 := by decide
example : (hex_value 56).toNat=8 := by decide
example : (integer_radix 56).toNat=10 := by decide
example : (hex_value 57).toNat=9 := by decide
example : (integer_radix 57).toNat=10 := by decide
example : (hex_value 58).toNat=16 := by decide
example : (integer_radix 58).toNat=10 := by decide
example : (hex_value 59).toNat=16 := by decide
example : (integer_radix 59).toNat=10 := by decide
example : (hex_value 60).toNat=16 := by decide
example : (integer_radix 60).toNat=10 := by decide
example : (hex_value 61).toNat=16 := by decide
example : (integer_radix 61).toNat=10 := by decide
example : (hex_value 62).toNat=16 := by decide
example : (integer_radix 62).toNat=10 := by decide
example : (hex_value 63).toNat=16 := by decide
example : (integer_radix 63).toNat=10 := by decide
example : (hex_value 64).toNat=16 := by decide
example : (integer_radix 64).toNat=10 := by decide
example : (hex_value 65).toNat=10 := by decide
example : (integer_radix 65).toNat=10 := by decide
example : (hex_value 66).toNat=11 := by decide
example : (integer_radix 66).toNat=2 := by decide
example : (hex_value 67).toNat=12 := by decide
example : (integer_radix 67).toNat=10 := by decide
example : (hex_value 68).toNat=13 := by decide
example : (integer_radix 68).toNat=10 := by decide
example : (hex_value 69).toNat=14 := by decide
example : (integer_radix 69).toNat=10 := by decide
example : (hex_value 70).toNat=15 := by decide
example : (integer_radix 70).toNat=10 := by decide
example : (hex_value 71).toNat=16 := by decide
example : (integer_radix 71).toNat=10 := by decide
example : (hex_value 72).toNat=16 := by decide
example : (integer_radix 72).toNat=10 := by decide
example : (hex_value 73).toNat=16 := by decide
example : (integer_radix 73).toNat=10 := by decide
example : (hex_value 74).toNat=16 := by decide
example : (integer_radix 74).toNat=10 := by decide
example : (hex_value 75).toNat=16 := by decide
example : (integer_radix 75).toNat=10 := by decide
example : (hex_value 76).toNat=16 := by decide
example : (integer_radix 76).toNat=10 := by decide
example : (hex_value 77).toNat=16 := by decide
example : (integer_radix 77).toNat=10 := by decide
example : (hex_value 78).toNat=16 := by decide
example : (integer_radix 78).toNat=10 := by decide
example : (hex_value 79).toNat=16 := by decide
example : (integer_radix 79).toNat=8 := by decide
example : (hex_value 80).toNat=16 := by decide
example : (integer_radix 80).toNat=10 := by decide
example : (hex_value 81).toNat=16 := by decide
example : (integer_radix 81).toNat=10 := by decide
example : (hex_value 82).toNat=16 := by decide
example : (integer_radix 82).toNat=10 := by decide
example : (hex_value 83).toNat=16 := by decide
example : (integer_radix 83).toNat=10 := by decide
example : (hex_value 84).toNat=16 := by decide
example : (integer_radix 84).toNat=10 := by decide
example : (hex_value 85).toNat=16 := by decide
example : (integer_radix 85).toNat=10 := by decide
example : (hex_value 86).toNat=16 := by decide
example : (integer_radix 86).toNat=10 := by decide
example : (hex_value 87).toNat=16 := by decide
example : (integer_radix 87).toNat=10 := by decide
example : (hex_value 88).toNat=16 := by decide
example : (integer_radix 88).toNat=16 := by decide
example : (hex_value 89).toNat=16 := by decide
example : (integer_radix 89).toNat=10 := by decide
example : (hex_value 90).toNat=16 := by decide
example : (integer_radix 90).toNat=10 := by decide
example : (hex_value 91).toNat=16 := by decide
example : (integer_radix 91).toNat=10 := by decide
example : (hex_value 92).toNat=16 := by decide
example : (integer_radix 92).toNat=10 := by decide
example : (hex_value 93).toNat=16 := by decide
example : (integer_radix 93).toNat=10 := by decide
example : (hex_value 94).toNat=16 := by decide
example : (integer_radix 94).toNat=10 := by decide
example : (hex_value 95).toNat=16 := by decide
example : (integer_radix 95).toNat=10 := by decide
example : (hex_value 96).toNat=16 := by decide
example : (integer_radix 96).toNat=10 := by decide
example : (hex_value 97).toNat=10 := by decide
example : (integer_radix 97).toNat=10 := by decide
example : (hex_value 98).toNat=11 := by decide
example : (integer_radix 98).toNat=2 := by decide
example : (hex_value 99).toNat=12 := by decide
example : (integer_radix 99).toNat=10 := by decide
example : (hex_value 100).toNat=13 := by decide
example : (integer_radix 100).toNat=10 := by decide
example : (hex_value 101).toNat=14 := by decide
example : (integer_radix 101).toNat=10 := by decide
example : (hex_value 102).toNat=15 := by decide
example : (integer_radix 102).toNat=10 := by decide
example : (hex_value 103).toNat=16 := by decide
example : (integer_radix 103).toNat=10 := by decide
example : (hex_value 104).toNat=16 := by decide
example : (integer_radix 104).toNat=10 := by decide
example : (hex_value 105).toNat=16 := by decide
example : (integer_radix 105).toNat=10 := by decide
example : (hex_value 106).toNat=16 := by decide
example : (integer_radix 106).toNat=10 := by decide
example : (hex_value 107).toNat=16 := by decide
example : (integer_radix 107).toNat=10 := by decide
example : (hex_value 108).toNat=16 := by decide
example : (integer_radix 108).toNat=10 := by decide
example : (hex_value 109).toNat=16 := by decide
example : (integer_radix 109).toNat=10 := by decide
example : (hex_value 110).toNat=16 := by decide
example : (integer_radix 110).toNat=10 := by decide
example : (hex_value 111).toNat=16 := by decide
example : (integer_radix 111).toNat=8 := by decide
example : (hex_value 112).toNat=16 := by decide
example : (integer_radix 112).toNat=10 := by decide
example : (hex_value 113).toNat=16 := by decide
example : (integer_radix 113).toNat=10 := by decide
example : (hex_value 114).toNat=16 := by decide
example : (integer_radix 114).toNat=10 := by decide
example : (hex_value 115).toNat=16 := by decide
example : (integer_radix 115).toNat=10 := by decide
example : (hex_value 116).toNat=16 := by decide
example : (integer_radix 116).toNat=10 := by decide
example : (hex_value 117).toNat=16 := by decide
example : (integer_radix 117).toNat=10 := by decide
example : (hex_value 118).toNat=16 := by decide
example : (integer_radix 118).toNat=10 := by decide
example : (hex_value 119).toNat=16 := by decide
example : (integer_radix 119).toNat=10 := by decide
example : (hex_value 120).toNat=16 := by decide
example : (integer_radix 120).toNat=16 := by decide
example : (hex_value 121).toNat=16 := by decide
example : (integer_radix 121).toNat=10 := by decide
example : (hex_value 122).toNat=16 := by decide
example : (integer_radix 122).toNat=10 := by decide
example : (hex_value 123).toNat=16 := by decide
example : (integer_radix 123).toNat=10 := by decide
example : (hex_value 124).toNat=16 := by decide
example : (integer_radix 124).toNat=10 := by decide
example : (hex_value 125).toNat=16 := by decide
example : (integer_radix 125).toNat=10 := by decide
example : (hex_value 126).toNat=16 := by decide
example : (integer_radix 126).toNat=10 := by decide
example : (hex_value 127).toNat=16 := by decide
example : (integer_radix 127).toNat=10 := by decide
example : (hex_value 128).toNat=16 := by decide
example : (integer_radix 128).toNat=10 := by decide
example : (hex_value 129).toNat=16 := by decide
example : (integer_radix 129).toNat=10 := by decide
example : (hex_value 130).toNat=16 := by decide
example : (integer_radix 130).toNat=10 := by decide
example : (hex_value 131).toNat=16 := by decide
example : (integer_radix 131).toNat=10 := by decide
example : (hex_value 132).toNat=16 := by decide
example : (integer_radix 132).toNat=10 := by decide
example : (hex_value 133).toNat=16 := by decide
example : (integer_radix 133).toNat=10 := by decide
example : (hex_value 134).toNat=16 := by decide
example : (integer_radix 134).toNat=10 := by decide
example : (hex_value 135).toNat=16 := by decide
example : (integer_radix 135).toNat=10 := by decide
example : (hex_value 136).toNat=16 := by decide
example : (integer_radix 136).toNat=10 := by decide
example : (hex_value 137).toNat=16 := by decide
example : (integer_radix 137).toNat=10 := by decide
example : (hex_value 138).toNat=16 := by decide
example : (integer_radix 138).toNat=10 := by decide
example : (hex_value 139).toNat=16 := by decide
example : (integer_radix 139).toNat=10 := by decide
example : (hex_value 140).toNat=16 := by decide
example : (integer_radix 140).toNat=10 := by decide
example : (hex_value 141).toNat=16 := by decide
example : (integer_radix 141).toNat=10 := by decide
example : (hex_value 142).toNat=16 := by decide
example : (integer_radix 142).toNat=10 := by decide
example : (hex_value 143).toNat=16 := by decide
example : (integer_radix 143).toNat=10 := by decide
example : (hex_value 144).toNat=16 := by decide
example : (integer_radix 144).toNat=10 := by decide
example : (hex_value 145).toNat=16 := by decide
example : (integer_radix 145).toNat=10 := by decide
example : (hex_value 146).toNat=16 := by decide
example : (integer_radix 146).toNat=10 := by decide
example : (hex_value 147).toNat=16 := by decide
example : (integer_radix 147).toNat=10 := by decide
example : (hex_value 148).toNat=16 := by decide
example : (integer_radix 148).toNat=10 := by decide
example : (hex_value 149).toNat=16 := by decide
example : (integer_radix 149).toNat=10 := by decide
example : (hex_value 150).toNat=16 := by decide
example : (integer_radix 150).toNat=10 := by decide
example : (hex_value 151).toNat=16 := by decide
example : (integer_radix 151).toNat=10 := by decide
example : (hex_value 152).toNat=16 := by decide
example : (integer_radix 152).toNat=10 := by decide
example : (hex_value 153).toNat=16 := by decide
example : (integer_radix 153).toNat=10 := by decide
example : (hex_value 154).toNat=16 := by decide
example : (integer_radix 154).toNat=10 := by decide
example : (hex_value 155).toNat=16 := by decide
example : (integer_radix 155).toNat=10 := by decide
example : (hex_value 156).toNat=16 := by decide
example : (integer_radix 156).toNat=10 := by decide
example : (hex_value 157).toNat=16 := by decide
example : (integer_radix 157).toNat=10 := by decide
example : (hex_value 158).toNat=16 := by decide
example : (integer_radix 158).toNat=10 := by decide
example : (hex_value 159).toNat=16 := by decide
example : (integer_radix 159).toNat=10 := by decide
example : (hex_value 160).toNat=16 := by decide
example : (integer_radix 160).toNat=10 := by decide
example : (hex_value 161).toNat=16 := by decide
example : (integer_radix 161).toNat=10 := by decide
example : (hex_value 162).toNat=16 := by decide
example : (integer_radix 162).toNat=10 := by decide
example : (hex_value 163).toNat=16 := by decide
example : (integer_radix 163).toNat=10 := by decide
example : (hex_value 164).toNat=16 := by decide
example : (integer_radix 164).toNat=10 := by decide
example : (hex_value 165).toNat=16 := by decide
example : (integer_radix 165).toNat=10 := by decide
example : (hex_value 166).toNat=16 := by decide
example : (integer_radix 166).toNat=10 := by decide
example : (hex_value 167).toNat=16 := by decide
example : (integer_radix 167).toNat=10 := by decide
example : (hex_value 168).toNat=16 := by decide
example : (integer_radix 168).toNat=10 := by decide
example : (hex_value 169).toNat=16 := by decide
example : (integer_radix 169).toNat=10 := by decide
example : (hex_value 170).toNat=16 := by decide
example : (integer_radix 170).toNat=10 := by decide
example : (hex_value 171).toNat=16 := by decide
example : (integer_radix 171).toNat=10 := by decide
example : (hex_value 172).toNat=16 := by decide
example : (integer_radix 172).toNat=10 := by decide
example : (hex_value 173).toNat=16 := by decide
example : (integer_radix 173).toNat=10 := by decide
example : (hex_value 174).toNat=16 := by decide
example : (integer_radix 174).toNat=10 := by decide
example : (hex_value 175).toNat=16 := by decide
example : (integer_radix 175).toNat=10 := by decide
example : (hex_value 176).toNat=16 := by decide
example : (integer_radix 176).toNat=10 := by decide
example : (hex_value 177).toNat=16 := by decide
example : (integer_radix 177).toNat=10 := by decide
example : (hex_value 178).toNat=16 := by decide
example : (integer_radix 178).toNat=10 := by decide
example : (hex_value 179).toNat=16 := by decide
example : (integer_radix 179).toNat=10 := by decide
example : (hex_value 180).toNat=16 := by decide
example : (integer_radix 180).toNat=10 := by decide
example : (hex_value 181).toNat=16 := by decide
example : (integer_radix 181).toNat=10 := by decide
example : (hex_value 182).toNat=16 := by decide
example : (integer_radix 182).toNat=10 := by decide
example : (hex_value 183).toNat=16 := by decide
example : (integer_radix 183).toNat=10 := by decide
example : (hex_value 184).toNat=16 := by decide
example : (integer_radix 184).toNat=10 := by decide
example : (hex_value 185).toNat=16 := by decide
example : (integer_radix 185).toNat=10 := by decide
example : (hex_value 186).toNat=16 := by decide
example : (integer_radix 186).toNat=10 := by decide
example : (hex_value 187).toNat=16 := by decide
example : (integer_radix 187).toNat=10 := by decide
example : (hex_value 188).toNat=16 := by decide
example : (integer_radix 188).toNat=10 := by decide
example : (hex_value 189).toNat=16 := by decide
example : (integer_radix 189).toNat=10 := by decide
example : (hex_value 190).toNat=16 := by decide
example : (integer_radix 190).toNat=10 := by decide
example : (hex_value 191).toNat=16 := by decide
example : (integer_radix 191).toNat=10 := by decide
example : (hex_value 192).toNat=16 := by decide
example : (integer_radix 192).toNat=10 := by decide
example : (hex_value 193).toNat=16 := by decide
example : (integer_radix 193).toNat=10 := by decide
example : (hex_value 194).toNat=16 := by decide
example : (integer_radix 194).toNat=10 := by decide
example : (hex_value 195).toNat=16 := by decide
example : (integer_radix 195).toNat=10 := by decide
example : (hex_value 196).toNat=16 := by decide
example : (integer_radix 196).toNat=10 := by decide
example : (hex_value 197).toNat=16 := by decide
example : (integer_radix 197).toNat=10 := by decide
example : (hex_value 198).toNat=16 := by decide
example : (integer_radix 198).toNat=10 := by decide
example : (hex_value 199).toNat=16 := by decide
example : (integer_radix 199).toNat=10 := by decide
example : (hex_value 200).toNat=16 := by decide
example : (integer_radix 200).toNat=10 := by decide
example : (hex_value 201).toNat=16 := by decide
example : (integer_radix 201).toNat=10 := by decide
example : (hex_value 202).toNat=16 := by decide
example : (integer_radix 202).toNat=10 := by decide
example : (hex_value 203).toNat=16 := by decide
example : (integer_radix 203).toNat=10 := by decide
example : (hex_value 204).toNat=16 := by decide
example : (integer_radix 204).toNat=10 := by decide
example : (hex_value 205).toNat=16 := by decide
example : (integer_radix 205).toNat=10 := by decide
example : (hex_value 206).toNat=16 := by decide
example : (integer_radix 206).toNat=10 := by decide
example : (hex_value 207).toNat=16 := by decide
example : (integer_radix 207).toNat=10 := by decide
example : (hex_value 208).toNat=16 := by decide
example : (integer_radix 208).toNat=10 := by decide
example : (hex_value 209).toNat=16 := by decide
example : (integer_radix 209).toNat=10 := by decide
example : (hex_value 210).toNat=16 := by decide
example : (integer_radix 210).toNat=10 := by decide
example : (hex_value 211).toNat=16 := by decide
example : (integer_radix 211).toNat=10 := by decide
example : (hex_value 212).toNat=16 := by decide
example : (integer_radix 212).toNat=10 := by decide
example : (hex_value 213).toNat=16 := by decide
example : (integer_radix 213).toNat=10 := by decide
example : (hex_value 214).toNat=16 := by decide
example : (integer_radix 214).toNat=10 := by decide
example : (hex_value 215).toNat=16 := by decide
example : (integer_radix 215).toNat=10 := by decide
example : (hex_value 216).toNat=16 := by decide
example : (integer_radix 216).toNat=10 := by decide
example : (hex_value 217).toNat=16 := by decide
example : (integer_radix 217).toNat=10 := by decide
example : (hex_value 218).toNat=16 := by decide
example : (integer_radix 218).toNat=10 := by decide
example : (hex_value 219).toNat=16 := by decide
example : (integer_radix 219).toNat=10 := by decide
example : (hex_value 220).toNat=16 := by decide
example : (integer_radix 220).toNat=10 := by decide
example : (hex_value 221).toNat=16 := by decide
example : (integer_radix 221).toNat=10 := by decide
example : (hex_value 222).toNat=16 := by decide
example : (integer_radix 222).toNat=10 := by decide
example : (hex_value 223).toNat=16 := by decide
example : (integer_radix 223).toNat=10 := by decide
example : (hex_value 224).toNat=16 := by decide
example : (integer_radix 224).toNat=10 := by decide
example : (hex_value 225).toNat=16 := by decide
example : (integer_radix 225).toNat=10 := by decide
example : (hex_value 226).toNat=16 := by decide
example : (integer_radix 226).toNat=10 := by decide
example : (hex_value 227).toNat=16 := by decide
example : (integer_radix 227).toNat=10 := by decide
example : (hex_value 228).toNat=16 := by decide
example : (integer_radix 228).toNat=10 := by decide
example : (hex_value 229).toNat=16 := by decide
example : (integer_radix 229).toNat=10 := by decide
example : (hex_value 230).toNat=16 := by decide
example : (integer_radix 230).toNat=10 := by decide
example : (hex_value 231).toNat=16 := by decide
example : (integer_radix 231).toNat=10 := by decide
example : (hex_value 232).toNat=16 := by decide
example : (integer_radix 232).toNat=10 := by decide
example : (hex_value 233).toNat=16 := by decide
example : (integer_radix 233).toNat=10 := by decide
example : (hex_value 234).toNat=16 := by decide
example : (integer_radix 234).toNat=10 := by decide
example : (hex_value 235).toNat=16 := by decide
example : (integer_radix 235).toNat=10 := by decide
example : (hex_value 236).toNat=16 := by decide
example : (integer_radix 236).toNat=10 := by decide
example : (hex_value 237).toNat=16 := by decide
example : (integer_radix 237).toNat=10 := by decide
example : (hex_value 238).toNat=16 := by decide
example : (integer_radix 238).toNat=10 := by decide
example : (hex_value 239).toNat=16 := by decide
example : (integer_radix 239).toNat=10 := by decide
example : (hex_value 240).toNat=16 := by decide
example : (integer_radix 240).toNat=10 := by decide
example : (hex_value 241).toNat=16 := by decide
example : (integer_radix 241).toNat=10 := by decide
example : (hex_value 242).toNat=16 := by decide
example : (integer_radix 242).toNat=10 := by decide
example : (hex_value 243).toNat=16 := by decide
example : (integer_radix 243).toNat=10 := by decide
example : (hex_value 244).toNat=16 := by decide
example : (integer_radix 244).toNat=10 := by decide
example : (hex_value 245).toNat=16 := by decide
example : (integer_radix 245).toNat=10 := by decide
example : (hex_value 246).toNat=16 := by decide
example : (integer_radix 246).toNat=10 := by decide
example : (hex_value 247).toNat=16 := by decide
example : (integer_radix 247).toNat=10 := by decide
example : (hex_value 248).toNat=16 := by decide
example : (integer_radix 248).toNat=10 := by decide
example : (hex_value 249).toNat=16 := by decide
example : (integer_radix 249).toNat=10 := by decide
example : (hex_value 250).toNat=16 := by decide
example : (integer_radix 250).toNat=10 := by decide
example : (hex_value 251).toNat=16 := by decide
example : (integer_radix 251).toNat=10 := by decide
example : (hex_value 252).toNat=16 := by decide
example : (integer_radix 252).toNat=10 := by decide
example : (hex_value 253).toNat=16 := by decide
example : (integer_radix 253).toNat=10 := by decide
example : (hex_value 254).toNat=16 := by decide
example : (integer_radix 254).toNat=10 := by decide
example : (hex_value 255).toNat=16 := by decide
example : (integer_radix 255).toNat=10 := by decide
example : scalar_escape 0 0 = some (0,0) := by decide
example : scalar_escape 0 1 = some (0,1) := by decide
example : scalar_escape 0 42 = some (0,42) := by decide
example : scalar_escape 0 4294967295 = some (0,4294967295) := by decide
example : scalar_escape 0 4294967296 = some (0,4294967296) := by decide
example : scalar_escape 0 18446744073709551615 = some (0,18446744073709551615) := by decide
example : scalar_escape 1 0 = some (1,0) := by decide
example : scalar_escape 1 1 = some (1,1) := by decide
example : scalar_escape 1 42 = some (1,42) := by decide
example : scalar_escape 1 4294967295 = some (1,4294967295) := by decide
example : scalar_escape 1 4294967296 = some (1,4294967296) := by decide
example : scalar_escape 1 18446744073709551615 = some (1,18446744073709551615) := by decide
example : scalar_escape 31 0 = some (31,0) := by decide
example : scalar_escape 31 1 = some (31,1) := by decide
example : scalar_escape 31 42 = some (31,42) := by decide
example : scalar_escape 31 4294967295 = some (31,4294967295) := by decide
example : scalar_escape 31 4294967296 = some (31,4294967296) := by decide
example : scalar_escape 31 18446744073709551615 = some (31,18446744073709551615) := by decide
example : scalar_escape 32 0 = some (32,0) := by decide
example : scalar_escape 32 1 = some (32,1) := by decide
example : scalar_escape 32 42 = some (32,42) := by decide
example : scalar_escape 32 4294967295 = some (32,4294967295) := by decide
example : scalar_escape 32 4294967296 = some (32,4294967296) := by decide
example : scalar_escape 32 18446744073709551615 = some (32,18446744073709551615) := by decide
example : scalar_escape 127 0 = some (127,0) := by decide
example : scalar_escape 127 1 = some (127,1) := by decide
example : scalar_escape 127 42 = some (127,42) := by decide
example : scalar_escape 127 4294967295 = some (127,4294967295) := by decide
example : scalar_escape 127 4294967296 = some (127,4294967296) := by decide
example : scalar_escape 127 18446744073709551615 = some (127,18446744073709551615) := by decide
example : scalar_escape 128 0 = some (128,0) := by decide
example : scalar_escape 128 1 = some (128,1) := by decide
example : scalar_escape 128 42 = some (128,42) := by decide
example : scalar_escape 128 4294967295 = some (128,4294967295) := by decide
example : scalar_escape 128 4294967296 = some (128,4294967296) := by decide
example : scalar_escape 128 18446744073709551615 = some (128,18446744073709551615) := by decide
example : scalar_escape 255 0 = some (255,0) := by decide
example : scalar_escape 255 1 = some (255,1) := by decide
example : scalar_escape 255 42 = some (255,42) := by decide
example : scalar_escape 255 4294967295 = some (255,4294967295) := by decide
example : scalar_escape 255 4294967296 = some (255,4294967296) := by decide
example : scalar_escape 255 18446744073709551615 = some (255,18446744073709551615) := by decide
example : scalar_escape 256 0 = some (256,0) := by decide
example : scalar_escape 256 1 = some (256,1) := by decide
example : scalar_escape 256 42 = some (256,42) := by decide
example : scalar_escape 256 4294967295 = some (256,4294967295) := by decide
example : scalar_escape 256 4294967296 = some (256,4294967296) := by decide
example : scalar_escape 256 18446744073709551615 = some (256,18446744073709551615) := by decide
example : scalar_escape 55294 0 = some (55294,0) := by decide
example : scalar_escape 55294 1 = some (55294,1) := by decide
example : scalar_escape 55294 42 = some (55294,42) := by decide
example : scalar_escape 55294 4294967295 = some (55294,4294967295) := by decide
example : scalar_escape 55294 4294967296 = some (55294,4294967296) := by decide
example : scalar_escape 55294 18446744073709551615 = some (55294,18446744073709551615) := by decide
example : scalar_escape 55295 0 = some (55295,0) := by decide
example : scalar_escape 55295 1 = some (55295,1) := by decide
example : scalar_escape 55295 42 = some (55295,42) := by decide
example : scalar_escape 55295 4294967295 = some (55295,4294967295) := by decide
example : scalar_escape 55295 4294967296 = some (55295,4294967296) := by decide
example : scalar_escape 55295 18446744073709551615 = some (55295,18446744073709551615) := by decide
example : scalar_escape 55296 0 = none := by decide
example : scalar_escape 55296 1 = none := by decide
example : scalar_escape 55296 42 = none := by decide
example : scalar_escape 55296 4294967295 = none := by decide
example : scalar_escape 55296 4294967296 = none := by decide
example : scalar_escape 55296 18446744073709551615 = none := by decide
example : scalar_escape 55297 0 = none := by decide
example : scalar_escape 55297 1 = none := by decide
example : scalar_escape 55297 42 = none := by decide
example : scalar_escape 55297 4294967295 = none := by decide
example : scalar_escape 55297 4294967296 = none := by decide
example : scalar_escape 55297 18446744073709551615 = none := by decide
example : scalar_escape 57342 0 = none := by decide
example : scalar_escape 57342 1 = none := by decide
example : scalar_escape 57342 42 = none := by decide
example : scalar_escape 57342 4294967295 = none := by decide
example : scalar_escape 57342 4294967296 = none := by decide
example : scalar_escape 57342 18446744073709551615 = none := by decide
example : scalar_escape 57343 0 = none := by decide
example : scalar_escape 57343 1 = none := by decide
example : scalar_escape 57343 42 = none := by decide
example : scalar_escape 57343 4294967295 = none := by decide
example : scalar_escape 57343 4294967296 = none := by decide
example : scalar_escape 57343 18446744073709551615 = none := by decide
example : scalar_escape 57344 0 = some (57344,0) := by decide
example : scalar_escape 57344 1 = some (57344,1) := by decide
example : scalar_escape 57344 42 = some (57344,42) := by decide
example : scalar_escape 57344 4294967295 = some (57344,4294967295) := by decide
example : scalar_escape 57344 4294967296 = some (57344,4294967296) := by decide
example : scalar_escape 57344 18446744073709551615 = some (57344,18446744073709551615) := by decide
example : scalar_escape 57345 0 = some (57345,0) := by decide
example : scalar_escape 57345 1 = some (57345,1) := by decide
example : scalar_escape 57345 42 = some (57345,42) := by decide
example : scalar_escape 57345 4294967295 = some (57345,4294967295) := by decide
example : scalar_escape 57345 4294967296 = some (57345,4294967296) := by decide
example : scalar_escape 57345 18446744073709551615 = some (57345,18446744073709551615) := by decide
example : scalar_escape 65535 0 = some (65535,0) := by decide
example : scalar_escape 65535 1 = some (65535,1) := by decide
example : scalar_escape 65535 42 = some (65535,42) := by decide
example : scalar_escape 65535 4294967295 = some (65535,4294967295) := by decide
example : scalar_escape 65535 4294967296 = some (65535,4294967296) := by decide
example : scalar_escape 65535 18446744073709551615 = some (65535,18446744073709551615) := by decide
example : scalar_escape 65536 0 = some (65536,0) := by decide
example : scalar_escape 65536 1 = some (65536,1) := by decide
example : scalar_escape 65536 42 = some (65536,42) := by decide
example : scalar_escape 65536 4294967295 = some (65536,4294967295) := by decide
example : scalar_escape 65536 4294967296 = some (65536,4294967296) := by decide
example : scalar_escape 65536 18446744073709551615 = some (65536,18446744073709551615) := by decide
example : scalar_escape 1114110 0 = some (1114110,0) := by decide
example : scalar_escape 1114110 1 = some (1114110,1) := by decide
example : scalar_escape 1114110 42 = some (1114110,42) := by decide
example : scalar_escape 1114110 4294967295 = some (1114110,4294967295) := by decide
example : scalar_escape 1114110 4294967296 = some (1114110,4294967296) := by decide
example : scalar_escape 1114110 18446744073709551615 = some (1114110,18446744073709551615) := by decide
example : scalar_escape 1114111 0 = some (1114111,0) := by decide
example : scalar_escape 1114111 1 = some (1114111,1) := by decide
example : scalar_escape 1114111 42 = some (1114111,42) := by decide
example : scalar_escape 1114111 4294967295 = some (1114111,4294967295) := by decide
example : scalar_escape 1114111 4294967296 = some (1114111,4294967296) := by decide
example : scalar_escape 1114111 18446744073709551615 = some (1114111,18446744073709551615) := by decide
example : scalar_escape 1114112 0 = none := by decide
example : scalar_escape 1114112 1 = none := by decide
example : scalar_escape 1114112 42 = none := by decide
example : scalar_escape 1114112 4294967295 = none := by decide
example : scalar_escape 1114112 4294967296 = none := by decide
example : scalar_escape 1114112 18446744073709551615 = none := by decide
example : scalar_escape 1114113 0 = none := by decide
example : scalar_escape 1114113 1 = none := by decide
example : scalar_escape 1114113 42 = none := by decide
example : scalar_escape 1114113 4294967295 = none := by decide
example : scalar_escape 1114113 4294967296 = none := by decide
example : scalar_escape 1114113 18446744073709551615 = none := by decide
example : scalar_escape 4294967295 0 = none := by decide
example : scalar_escape 4294967295 1 = none := by decide
example : scalar_escape 4294967295 42 = none := by decide
example : scalar_escape 4294967295 4294967295 = none := by decide
example : scalar_escape 4294967295 4294967296 = none := by decide
example : scalar_escape 4294967295 18446744073709551615 = none := by decide
example : scalar_escape 4294967296 0 = none := by decide
example : scalar_escape 4294967296 1 = none := by decide
example : scalar_escape 4294967296 42 = none := by decide
example : scalar_escape 4294967296 4294967295 = none := by decide
example : scalar_escape 4294967296 4294967296 = none := by decide
example : scalar_escape 4294967296 18446744073709551615 = none := by decide
example : scalar_escape 9223372036854775808 0 = none := by decide
example : scalar_escape 9223372036854775808 1 = none := by decide
example : scalar_escape 9223372036854775808 42 = none := by decide
example : scalar_escape 9223372036854775808 4294967295 = none := by decide
example : scalar_escape 9223372036854775808 4294967296 = none := by decide
example : scalar_escape 9223372036854775808 18446744073709551615 = none := by decide
example : scalar_escape 18446744073709551615 0 = none := by decide
example : scalar_escape 18446744073709551615 1 = none := by decide
example : scalar_escape 18446744073709551615 42 = none := by decide
example : scalar_escape 18446744073709551615 4294967295 = none := by decide
example : scalar_escape 18446744073709551615 4294967296 = none := by decide
example : scalar_escape 18446744073709551615 18446744073709551615 = none := by decide
#print axioms hex_all_bytes
#print axioms radix_all_bytes
#print axioms word8_roundtrip
#print axioms hex_exact
#print axioms radix_exact
#print axioms hex_domain
#print axioms hex_invalid
#print axioms hex_bound
#print axioms hex_case_agrees
#print axioms radix_members
#print axioms radix_default
#print axioms scalar_guard
#print axioms scalar_route
#print axioms scalar_cast
#print axioms scalar_none
#print axioms scalar_some
#print axioms scalar_preserves_value_position
#print axioms scalar_no_surrogate
#print axioms scalar_no_oversize
#print axioms scalar_valid_zero
#print axioms scalar_valid_max
end Vesper.FrontLiteralLeafProof
