import LexerPunctuationExtract

namespace Vesper.LexerPunctuationProof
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


def cell (info : UInt64) (shift : Nat) : Nat :=
  info.toNat / 2^shift % 256

theorem cell8 (info : UInt64) : (field info 8).toNat=cell info 8 := by
  rw [field_rank]; rfl

theorem cell16 (info : UInt64) : (field info 16).toNat=cell info 16 := by
  rw [field_rank]; rfl

theorem cell24 (info : UInt64) : (field info 24).toNat=cell info 24 := by
  rw [field_rank]; rfl

theorem cell32 (info : UInt64) : (field info 32).toNat=cell info 32 := by
  rw [field_rank]; rfl

theorem cell40 (info : UInt64) : (field info 40).toNat=cell info 40 := by
  rw [field_rank]; rfl

theorem add_route (pos n : UInt64) : add pos n=pos+n := by
  simp [add,Id.run,pure]

theorem inc_route (pos : UInt64) : inc pos=pos+1 := by
  simp [inc,Id.run,pure]

theorem punct_route (pos info : UInt64) (d : UInt8) :
    punct pos info d =
      if d=field info 16 then (field info 24,pos+2)
      else if d=field info 32 then (field info 40,pos+2)
      else (field info 8,pos+1) := by
  by_cases h1:d=field info 16 <;> by_cases h2:d=field info 32 <;>
    simp [punct,Id.run,pure,add_route,inc_route,h1,h2]

def punctSpec (pos info : UInt64) (d : UInt8) : Nat × Nat :=
  if d.toNat=cell info 16 then (cell info 24,(pos.toNat+2)%18446744073709551616)
  else if d.toNat=cell info 32 then (cell info 40,(pos.toNat+2)%18446744073709551616)
  else (cell info 8,(pos.toNat+1)%18446744073709551616)

theorem punct_rank (pos info : UInt64) (d : UInt8) :
    ((punct pos info d).1.toNat,(punct pos info d).2.toNat)=punctSpec pos info d := by
  rw [punct_route]
  unfold punctSpec
  by_cases h1:d=field info 16
  · have he:=congrArg UInt8.toNat h1
    rw [cell16] at he
    simp [h1,he,cell16,cell24,UInt64.toNat_add]
  · have he : d.toNat≠cell info 16 := by
      intro h
      apply h1
      apply UInt8.toNat_inj.mp
      rw [cell16]
      exact h
    by_cases h2:d=field info 32
    · have he2:=congrArg UInt8.toNat h2
      rw [cell32] at he2
      simp only [ite_eq_right h1,ite_eq_left h2,ite_eq_right he,ite_eq_left he2,
        Prod.fst,Prod.snd,cell40,UInt64.toNat_add]
      rfl
    · have he2 : d.toNat≠cell info 32 := by
        intro h
        apply h2
        apply UInt8.toNat_inj.mp
        rw [cell32]
        exact h
      simp [h1,h2,he,he2,cell8,cell16,cell32,UInt64.toNat_add]

theorem first_match_priority (pos info : UInt64) (d : UInt8)
    (h:d.toNat=cell info 16) :
    (punct pos info d).1.toNat=cell info 24 ∧
      (punct pos info d).2.toNat=(pos.toNat+2)%18446744073709551616 := by
  have he:=punct_rank pos info d
  simp [punctSpec,h] at he
  exact he

theorem second_match (pos info : UInt64) (d : UInt8)
    (h:d.toNat≠cell info 16) (h2:d.toNat=cell info 32) :
    (punct pos info d).1.toNat=cell info 40 ∧
      (punct pos info d).2.toNat=(pos.toNat+2)%18446744073709551616 := by
  have he:=punct_rank pos info d
  unfold punctSpec at he
  rw [ite_eq_right h] at he
  rw [ite_eq_left h2] at he
  exact Prod.mk.inj he

theorem fallback (pos info : UInt64) (d : UInt8)
    (h:d.toNat≠cell info 16) (h2:d.toNat≠cell info 32) :
    (punct pos info d).1.toNat=cell info 8 ∧
      (punct pos info d).2.toNat=(pos.toNat+1)%18446744073709551616 := by
  have he:=punct_rank pos info d
  simp [punctSpec,h,h2] at he
  exact he

theorem punct_cursor (pos info : UInt64) (d : UInt8) :
    (punct pos info d).2.toNat=
      (pos.toNat+(if d.toNat=cell info 16 ∨ d.toNat=cell info 32 then 2 else 1))%18446744073709551616 := by
  have h:=punct_rank pos info d
  have he:=congrArg Prod.snd h
  unfold punctSpec at he
  by_cases h1:d.toNat=cell info 16 <;> by_cases h2:d.toNat=cell info 32 <;> simp_all

theorem punct_cursor_nonwrap (pos info : UInt64) (d : UInt8) (h:pos.toNat≤18446744073709551613) :
    pos.toNat<(punct pos info d).2.toNat ∧ (punct pos info d).2.toNat≤pos.toNat+2 := by
  rw [punct_cursor]
  split <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem dots_route (pos : UInt64) (d e : UInt8) :
    dots pos d e=if d≠46 then (42,pos+1)
      else if e=61 then (76,pos+3) else (75,pos+2) := by
  by_cases hd:d=46 <;> by_cases he:e=61 <;>
    simp [dots,Id.run,pure,add_route,inc_route,hd,he]

def dotsWidth (d e : UInt8) : Nat := if d≠46 then 1 else if e=61 then 3 else 2
def dotsKind (d e : UInt8) : Nat := if d≠46 then 42 else if e=61 then 76 else 75

theorem dots_rank (pos : UInt64) (d e : UInt8) :
    ((dots pos d e).1.toNat,(dots pos d e).2.toNat)=
      (dotsKind d e,(pos.toNat+dotsWidth d e)%18446744073709551616) := by
  rw [dots_route]
  unfold dotsKind dotsWidth
  by_cases hd:d=46 <;> by_cases he:e=61 <;>
    simp [hd,he,UInt64.toNat_add]

theorem dots_width_bounds (d e : UInt8) : 1≤dotsWidth d e ∧ dotsWidth d e≤3 := by
  unfold dotsWidth
  (repeat' split) <;> omega

theorem dots_cursor_nonwrap (pos : UInt64) (d e : UInt8) (h:pos.toNat≤18446744073709551612) :
    (dots pos d e).2.toNat=pos.toNat+dotsWidth d e ∧
      pos.toNat<(dots pos d e).2.toNat ∧ (dots pos d e).2.toNat≤pos.toNat+3 := by
  have he:=congrArg Prod.snd (dots_rank pos d e)
  change (dots pos d e).2.toNat=(pos.toNat+dotsWidth d e)%18446744073709551616 at he
  have hb:=dots_width_bounds d e
  rw [he,Nat.mod_eq_of_lt (by omega)]
  omega

theorem dots_exact_cases (pos : UInt64) (d e : UInt8) :
    ((dots pos d e).1.toNat=42 ↔ d≠46) ∧
    ((dots pos d e).1.toNat=75 ↔ d=46 ∧ e≠61) ∧
    ((dots pos d e).1.toNat=76 ↔ d=46 ∧ e=61) := by
  rw [dots_route]
  by_cases hd:d=46 <;> by_cases he:e=61 <;> simp [hd,he]

-- Actual emitted punctuation selection controls
example : punct 0 0 0 = (0,2) := by decide
example : punct 0 0 255 = (0,1) := by decide
example : punct 0 0 0 = (0,2) := by decide
example : punct 0 0 0 = (0,2) := by decide
example : punct 0 0 46 = (0,1) := by decide
example : punct 0 0 61 = (0,1) := by decide
example : punct 42 0 0 = (0,44) := by decide
example : punct 42 0 255 = (0,43) := by decide
example : punct 42 0 0 = (0,44) := by decide
example : punct 42 0 0 = (0,44) := by decide
example : punct 42 0 46 = (0,43) := by decide
example : punct 42 0 61 = (0,43) := by decide
example : punct 18446744073709551613 0 0 = (0,18446744073709551615) := by decide
example : punct 18446744073709551613 0 255 = (0,18446744073709551614) := by decide
example : punct 18446744073709551613 0 0 = (0,18446744073709551615) := by decide
example : punct 18446744073709551613 0 0 = (0,18446744073709551615) := by decide
example : punct 18446744073709551613 0 46 = (0,18446744073709551614) := by decide
example : punct 18446744073709551613 0 61 = (0,18446744073709551614) := by decide
example : punct 18446744073709551615 0 0 = (0,1) := by decide
example : punct 18446744073709551615 0 255 = (0,0) := by decide
example : punct 18446744073709551615 0 0 = (0,1) := by decide
example : punct 18446744073709551615 0 0 = (0,1) := by decide
example : punct 18446744073709551615 0 46 = (0,0) := by decide
example : punct 18446744073709551615 0 61 = (0,0) := by decide
example : punct 0 18446744073709551615 0 = (255,1) := by decide
example : punct 0 18446744073709551615 255 = (255,2) := by decide
example : punct 0 18446744073709551615 255 = (255,2) := by decide
example : punct 0 18446744073709551615 255 = (255,2) := by decide
example : punct 0 18446744073709551615 46 = (255,1) := by decide
example : punct 0 18446744073709551615 61 = (255,1) := by decide
example : punct 42 18446744073709551615 0 = (255,43) := by decide
example : punct 42 18446744073709551615 255 = (255,44) := by decide
example : punct 42 18446744073709551615 255 = (255,44) := by decide
example : punct 42 18446744073709551615 255 = (255,44) := by decide
example : punct 42 18446744073709551615 46 = (255,43) := by decide
example : punct 42 18446744073709551615 61 = (255,43) := by decide
example : punct 18446744073709551613 18446744073709551615 0 = (255,18446744073709551614) := by decide
example : punct 18446744073709551613 18446744073709551615 255 = (255,18446744073709551615) := by decide
example : punct 18446744073709551613 18446744073709551615 255 = (255,18446744073709551615) := by decide
example : punct 18446744073709551613 18446744073709551615 255 = (255,18446744073709551615) := by decide
example : punct 18446744073709551613 18446744073709551615 46 = (255,18446744073709551614) := by decide
example : punct 18446744073709551613 18446744073709551615 61 = (255,18446744073709551614) := by decide
example : punct 18446744073709551615 18446744073709551615 0 = (255,0) := by decide
example : punct 18446744073709551615 18446744073709551615 255 = (255,1) := by decide
example : punct 18446744073709551615 18446744073709551615 255 = (255,1) := by decide
example : punct 18446744073709551615 18446744073709551615 255 = (255,1) := by decide
example : punct 18446744073709551615 18446744073709551615 46 = (255,0) := by decide
example : punct 18446744073709551615 18446744073709551615 61 = (255,0) := by decide
example : punct 0 81985529216486895 0 = (205,1) := by decide
example : punct 0 81985529216486895 255 = (205,1) := by decide
example : punct 0 81985529216486895 171 = (137,2) := by decide
example : punct 0 81985529216486895 103 = (69,2) := by decide
example : punct 0 81985529216486895 46 = (205,1) := by decide
example : punct 0 81985529216486895 61 = (205,1) := by decide
example : punct 42 81985529216486895 0 = (205,43) := by decide
example : punct 42 81985529216486895 255 = (205,43) := by decide
example : punct 42 81985529216486895 171 = (137,44) := by decide
example : punct 42 81985529216486895 103 = (69,44) := by decide
example : punct 42 81985529216486895 46 = (205,43) := by decide
example : punct 42 81985529216486895 61 = (205,43) := by decide
example : punct 18446744073709551613 81985529216486895 0 = (205,18446744073709551614) := by decide
example : punct 18446744073709551613 81985529216486895 255 = (205,18446744073709551614) := by decide
example : punct 18446744073709551613 81985529216486895 171 = (137,18446744073709551615) := by decide
example : punct 18446744073709551613 81985529216486895 103 = (69,18446744073709551615) := by decide
example : punct 18446744073709551613 81985529216486895 46 = (205,18446744073709551614) := by decide
example : punct 18446744073709551613 81985529216486895 61 = (205,18446744073709551614) := by decide
example : punct 18446744073709551615 81985529216486895 0 = (205,0) := by decide
example : punct 18446744073709551615 81985529216486895 255 = (205,0) := by decide
example : punct 18446744073709551615 81985529216486895 171 = (137,1) := by decide
example : punct 18446744073709551615 81985529216486895 103 = (69,1) := by decide
example : punct 18446744073709551615 81985529216486895 46 = (205,0) := by decide
example : punct 18446744073709551615 81985529216486895 61 = (205,0) := by decide
example : punct 0 103617365086208 0 = (16,1) := by decide
example : punct 0 103617365086208 255 = (16,1) := by decide
example : punct 0 103617365086208 61 = (76,2) := by decide
example : punct 0 103617365086208 61 = (76,2) := by decide
example : punct 0 103617365086208 46 = (16,1) := by decide
example : punct 0 103617365086208 61 = (76,2) := by decide
example : punct 42 103617365086208 0 = (16,43) := by decide
example : punct 42 103617365086208 255 = (16,43) := by decide
example : punct 42 103617365086208 61 = (76,44) := by decide
example : punct 42 103617365086208 61 = (76,44) := by decide
example : punct 42 103617365086208 46 = (16,43) := by decide
example : punct 42 103617365086208 61 = (76,44) := by decide
example : punct 18446744073709551613 103617365086208 0 = (16,18446744073709551614) := by decide
example : punct 18446744073709551613 103617365086208 255 = (16,18446744073709551614) := by decide
example : punct 18446744073709551613 103617365086208 61 = (76,18446744073709551615) := by decide
example : punct 18446744073709551613 103617365086208 61 = (76,18446744073709551615) := by decide
example : punct 18446744073709551613 103617365086208 46 = (16,18446744073709551614) := by decide
example : punct 18446744073709551613 103617365086208 61 = (76,18446744073709551615) := by decide
example : punct 18446744073709551615 103617365086208 0 = (16,0) := by decide
example : punct 18446744073709551615 103617365086208 255 = (16,0) := by decide
example : punct 18446744073709551615 103617365086208 61 = (76,1) := by decide
example : punct 18446744073709551615 103617365086208 61 = (76,1) := by decide
example : punct 18446744073709551615 103617365086208 46 = (16,0) := by decide
example : punct 18446744073709551615 103617365086208 61 = (76,1) := by decide
example : punct 0 168489557961216 0 = (42,1) := by decide
example : punct 0 168489557961216 255 = (42,1) := by decide
example : punct 0 168489557961216 64 = (136,2) := by decide
example : punct 0 168489557961216 61 = (153,2) := by decide
example : punct 0 168489557961216 46 = (42,1) := by decide
example : punct 0 168489557961216 61 = (153,2) := by decide
example : punct 42 168489557961216 0 = (42,43) := by decide
example : punct 42 168489557961216 255 = (42,43) := by decide
example : punct 42 168489557961216 64 = (136,44) := by decide
example : punct 42 168489557961216 61 = (153,44) := by decide
example : punct 42 168489557961216 46 = (42,43) := by decide
example : punct 42 168489557961216 61 = (153,44) := by decide
example : punct 18446744073709551613 168489557961216 0 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 168489557961216 255 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 168489557961216 64 = (136,18446744073709551615) := by decide
example : punct 18446744073709551613 168489557961216 61 = (153,18446744073709551615) := by decide
example : punct 18446744073709551613 168489557961216 46 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 168489557961216 61 = (153,18446744073709551615) := by decide
example : punct 18446744073709551615 168489557961216 0 = (42,0) := by decide
example : punct 18446744073709551615 168489557961216 255 = (42,0) := by decide
example : punct 18446744073709551615 168489557961216 64 = (136,1) := by decide
example : punct 18446744073709551615 168489557961216 61 = (153,1) := by decide
example : punct 18446744073709551615 168489557961216 46 = (42,0) := by decide
example : punct 18446744073709551615 168489557961216 61 = (153,1) := by decide
example : punct 0 168502442863104 0 = (42,1) := by decide
example : punct 0 168502442863104 255 = (42,1) := by decide
example : punct 0 168502442863104 64 = (136,2) := by decide
example : punct 0 168502442863104 64 = (136,2) := by decide
example : punct 0 168502442863104 46 = (42,1) := by decide
example : punct 0 168502442863104 61 = (42,1) := by decide
example : punct 42 168502442863104 0 = (42,43) := by decide
example : punct 42 168502442863104 255 = (42,43) := by decide
example : punct 42 168502442863104 64 = (136,44) := by decide
example : punct 42 168502442863104 64 = (136,44) := by decide
example : punct 42 168502442863104 46 = (42,43) := by decide
example : punct 42 168502442863104 61 = (42,43) := by decide
example : punct 18446744073709551613 168502442863104 0 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 168502442863104 255 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 168502442863104 64 = (136,18446744073709551615) := by decide
example : punct 18446744073709551613 168502442863104 64 = (136,18446744073709551615) := by decide
example : punct 18446744073709551613 168502442863104 46 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 168502442863104 61 = (42,18446744073709551614) := by decide
example : punct 18446744073709551615 168502442863104 0 = (42,0) := by decide
example : punct 18446744073709551615 168502442863104 255 = (42,0) := by decide
example : punct 18446744073709551615 168502442863104 64 = (136,1) := by decide
example : punct 18446744073709551615 168502442863104 64 = (136,1) := by decide
example : punct 18446744073709551615 168502442863104 46 = (42,0) := by decide
example : punct 18446744073709551615 168502442863104 61 = (42,0) := by decide
example : punct 0 280377746801152 0 = (136,2) := by decide
example : punct 0 280377746801152 255 = (66,1) := by decide
example : punct 0 280377746801152 0 = (136,2) := by decide
example : punct 0 280377746801152 0 = (136,2) := by decide
example : punct 0 280377746801152 46 = (66,1) := by decide
example : punct 0 280377746801152 61 = (66,1) := by decide
example : punct 42 280377746801152 0 = (136,44) := by decide
example : punct 42 280377746801152 255 = (66,43) := by decide
example : punct 42 280377746801152 0 = (136,44) := by decide
example : punct 42 280377746801152 0 = (136,44) := by decide
example : punct 42 280377746801152 46 = (66,43) := by decide
example : punct 42 280377746801152 61 = (66,43) := by decide
example : punct 18446744073709551613 280377746801152 0 = (136,18446744073709551615) := by decide
example : punct 18446744073709551613 280377746801152 255 = (66,18446744073709551614) := by decide
example : punct 18446744073709551613 280377746801152 0 = (136,18446744073709551615) := by decide
example : punct 18446744073709551613 280377746801152 0 = (136,18446744073709551615) := by decide
example : punct 18446744073709551613 280377746801152 46 = (66,18446744073709551614) := by decide
example : punct 18446744073709551613 280377746801152 61 = (66,18446744073709551614) := by decide
example : punct 18446744073709551615 280377746801152 0 = (136,1) := by decide
example : punct 18446744073709551615 280377746801152 255 = (66,0) := by decide
example : punct 18446744073709551615 280377746801152 0 = (136,1) := by decide
example : punct 18446744073709551615 280377746801152 0 = (136,1) := by decide
example : punct 18446744073709551615 280377746801152 46 = (66,0) := by decide
example : punct 18446744073709551615 280377746801152 61 = (66,0) := by decide
example : punct 0 10752 0 = (0,2) := by decide
example : punct 0 10752 255 = (42,1) := by decide
example : punct 0 10752 0 = (0,2) := by decide
example : punct 0 10752 0 = (0,2) := by decide
example : punct 0 10752 46 = (42,1) := by decide
example : punct 0 10752 61 = (42,1) := by decide
example : punct 42 10752 0 = (0,44) := by decide
example : punct 42 10752 255 = (42,43) := by decide
example : punct 42 10752 0 = (0,44) := by decide
example : punct 42 10752 0 = (0,44) := by decide
example : punct 42 10752 46 = (42,43) := by decide
example : punct 42 10752 61 = (42,43) := by decide
example : punct 18446744073709551613 10752 0 = (0,18446744073709551615) := by decide
example : punct 18446744073709551613 10752 255 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 10752 0 = (0,18446744073709551615) := by decide
example : punct 18446744073709551613 10752 0 = (0,18446744073709551615) := by decide
example : punct 18446744073709551613 10752 46 = (42,18446744073709551614) := by decide
example : punct 18446744073709551613 10752 61 = (42,18446744073709551614) := by decide
example : punct 18446744073709551615 10752 0 = (0,1) := by decide
example : punct 18446744073709551615 10752 255 = (42,0) := by decide
example : punct 18446744073709551615 10752 0 = (0,1) := by decide
example : punct 18446744073709551615 10752 0 = (0,1) := by decide
example : punct 18446744073709551615 10752 46 = (42,0) := by decide
example : punct 18446744073709551615 10752 61 = (42,0) := by decide
example : dots 0 0 0 = (42,1) := by decide
example : dots 0 0 45 = (42,1) := by decide
example : dots 0 0 46 = (42,1) := by decide
example : dots 0 0 60 = (42,1) := by decide
example : dots 0 0 61 = (42,1) := by decide
example : dots 0 0 255 = (42,1) := by decide
example : dots 0 45 0 = (42,1) := by decide
example : dots 0 45 45 = (42,1) := by decide
example : dots 0 45 46 = (42,1) := by decide
example : dots 0 45 60 = (42,1) := by decide
example : dots 0 45 61 = (42,1) := by decide
example : dots 0 45 255 = (42,1) := by decide
example : dots 0 46 0 = (75,2) := by decide
example : dots 0 46 45 = (75,2) := by decide
example : dots 0 46 46 = (75,2) := by decide
example : dots 0 46 60 = (75,2) := by decide
example : dots 0 46 61 = (76,3) := by decide
example : dots 0 46 255 = (75,2) := by decide
example : dots 0 47 0 = (42,1) := by decide
example : dots 0 47 45 = (42,1) := by decide
example : dots 0 47 46 = (42,1) := by decide
example : dots 0 47 60 = (42,1) := by decide
example : dots 0 47 61 = (42,1) := by decide
example : dots 0 47 255 = (42,1) := by decide
example : dots 0 61 0 = (42,1) := by decide
example : dots 0 61 45 = (42,1) := by decide
example : dots 0 61 46 = (42,1) := by decide
example : dots 0 61 60 = (42,1) := by decide
example : dots 0 61 61 = (42,1) := by decide
example : dots 0 61 255 = (42,1) := by decide
example : dots 0 255 0 = (42,1) := by decide
example : dots 0 255 45 = (42,1) := by decide
example : dots 0 255 46 = (42,1) := by decide
example : dots 0 255 60 = (42,1) := by decide
example : dots 0 255 61 = (42,1) := by decide
example : dots 0 255 255 = (42,1) := by decide
example : dots 42 0 0 = (42,43) := by decide
example : dots 42 0 45 = (42,43) := by decide
example : dots 42 0 46 = (42,43) := by decide
example : dots 42 0 60 = (42,43) := by decide
example : dots 42 0 61 = (42,43) := by decide
example : dots 42 0 255 = (42,43) := by decide
example : dots 42 45 0 = (42,43) := by decide
example : dots 42 45 45 = (42,43) := by decide
example : dots 42 45 46 = (42,43) := by decide
example : dots 42 45 60 = (42,43) := by decide
example : dots 42 45 61 = (42,43) := by decide
example : dots 42 45 255 = (42,43) := by decide
example : dots 42 46 0 = (75,44) := by decide
example : dots 42 46 45 = (75,44) := by decide
example : dots 42 46 46 = (75,44) := by decide
example : dots 42 46 60 = (75,44) := by decide
example : dots 42 46 61 = (76,45) := by decide
example : dots 42 46 255 = (75,44) := by decide
example : dots 42 47 0 = (42,43) := by decide
example : dots 42 47 45 = (42,43) := by decide
example : dots 42 47 46 = (42,43) := by decide
example : dots 42 47 60 = (42,43) := by decide
example : dots 42 47 61 = (42,43) := by decide
example : dots 42 47 255 = (42,43) := by decide
example : dots 42 61 0 = (42,43) := by decide
example : dots 42 61 45 = (42,43) := by decide
example : dots 42 61 46 = (42,43) := by decide
example : dots 42 61 60 = (42,43) := by decide
example : dots 42 61 61 = (42,43) := by decide
example : dots 42 61 255 = (42,43) := by decide
example : dots 42 255 0 = (42,43) := by decide
example : dots 42 255 45 = (42,43) := by decide
example : dots 42 255 46 = (42,43) := by decide
example : dots 42 255 60 = (42,43) := by decide
example : dots 42 255 61 = (42,43) := by decide
example : dots 42 255 255 = (42,43) := by decide
example : dots 18446744073709551613 0 0 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 0 45 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 0 46 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 0 60 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 0 61 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 0 255 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 45 0 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 45 45 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 45 46 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 45 60 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 45 61 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 45 255 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 46 0 = (75,18446744073709551615) := by decide
example : dots 18446744073709551613 46 45 = (75,18446744073709551615) := by decide
example : dots 18446744073709551613 46 46 = (75,18446744073709551615) := by decide
example : dots 18446744073709551613 46 60 = (75,18446744073709551615) := by decide
example : dots 18446744073709551613 46 61 = (76,0) := by decide
example : dots 18446744073709551613 46 255 = (75,18446744073709551615) := by decide
example : dots 18446744073709551613 47 0 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 47 45 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 47 46 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 47 60 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 47 61 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 47 255 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 61 0 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 61 45 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 61 46 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 61 60 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 61 61 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 61 255 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 255 0 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 255 45 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 255 46 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 255 60 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 255 61 = (42,18446744073709551614) := by decide
example : dots 18446744073709551613 255 255 = (42,18446744073709551614) := by decide
example : dots 18446744073709551615 0 0 = (42,0) := by decide
example : dots 18446744073709551615 0 45 = (42,0) := by decide
example : dots 18446744073709551615 0 46 = (42,0) := by decide
example : dots 18446744073709551615 0 60 = (42,0) := by decide
example : dots 18446744073709551615 0 61 = (42,0) := by decide
example : dots 18446744073709551615 0 255 = (42,0) := by decide
example : dots 18446744073709551615 45 0 = (42,0) := by decide
example : dots 18446744073709551615 45 45 = (42,0) := by decide
example : dots 18446744073709551615 45 46 = (42,0) := by decide
example : dots 18446744073709551615 45 60 = (42,0) := by decide
example : dots 18446744073709551615 45 61 = (42,0) := by decide
example : dots 18446744073709551615 45 255 = (42,0) := by decide
example : dots 18446744073709551615 46 0 = (75,1) := by decide
example : dots 18446744073709551615 46 45 = (75,1) := by decide
example : dots 18446744073709551615 46 46 = (75,1) := by decide
example : dots 18446744073709551615 46 60 = (75,1) := by decide
example : dots 18446744073709551615 46 61 = (76,2) := by decide
example : dots 18446744073709551615 46 255 = (75,1) := by decide
example : dots 18446744073709551615 47 0 = (42,0) := by decide
example : dots 18446744073709551615 47 45 = (42,0) := by decide
example : dots 18446744073709551615 47 46 = (42,0) := by decide
example : dots 18446744073709551615 47 60 = (42,0) := by decide
example : dots 18446744073709551615 47 61 = (42,0) := by decide
example : dots 18446744073709551615 47 255 = (42,0) := by decide
example : dots 18446744073709551615 61 0 = (42,0) := by decide
example : dots 18446744073709551615 61 45 = (42,0) := by decide
example : dots 18446744073709551615 61 46 = (42,0) := by decide
example : dots 18446744073709551615 61 60 = (42,0) := by decide
example : dots 18446744073709551615 61 61 = (42,0) := by decide
example : dots 18446744073709551615 61 255 = (42,0) := by decide
example : dots 18446744073709551615 255 0 = (42,0) := by decide
example : dots 18446744073709551615 255 45 = (42,0) := by decide
example : dots 18446744073709551615 255 46 = (42,0) := by decide
example : dots 18446744073709551615 255 60 = (42,0) := by decide
example : dots 18446744073709551615 255 61 = (42,0) := by decide
example : dots 18446744073709551615 255 255 = (42,0) := by decide
#print axioms cast8_rank
#print axioms shift_count_rank
#print axioms cast_count
#print axioms field_route
#print axioms field_rank
#print axioms cell8
#print axioms cell16
#print axioms cell24
#print axioms cell32
#print axioms cell40
#print axioms add_route
#print axioms inc_route
#print axioms punct_route
#print axioms punct_rank
#print axioms first_match_priority
#print axioms second_match
#print axioms fallback
#print axioms punct_cursor
#print axioms punct_cursor_nonwrap
#print axioms dots_route
#print axioms dots_rank
#print axioms dots_width_bounds
#print axioms dots_cursor_nonwrap
#print axioms dots_exact_cases
end Vesper.LexerPunctuationProof
