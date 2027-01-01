import SpanSortKeyExtract
namespace Vesper.SpanSortKeyProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem or_low (a b n : Nat) (ha : a % 2^n = 0) (hb : b < 2^n) :
    a ||| b = a+b := by
  have e := Nat.mod_add_div a (2^n)
  rw [ha, Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n) + b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]




abbrev fileRank (x : SpanRow) : Nat := x.start.toNat/4294967296
abbrev offsetRank (x : SpanRow) : Nat := x.start.toNat%4294967296
abbrev lengthRank (x : SpanRow) : Nat := min (x.end.toNat-x.start.toNat) 63

def tailRank (x : SpanRow) : Nat :=
  if offsetRank x≥33554431 then 2147483647
  else offsetRank x*64+lengthRank x

def coarseRank (x : SpanRow) : Nat :=
  if fileRank x≥2047 then 4398046511103
  else fileRank x*2147483648+tailRank x

theorem file_word_rank (x : SpanRow) :
    (x.start >>> (32:UInt64)).toNat=fileRank x := by
  change (x.start.toBitVec >>> (32:Nat)).toNat=_
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem offset_word_rank (x : SpanRow) :
    (x.start &&& (4294967295:UInt64)).toNat=offsetRank x := by
  rw [UInt64.toNat_and]
  change x.start.toNat &&& (2^32-1)=x.start.toNat%2^32
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem shift_rank (x : UInt64) (n : UInt64) (h:n.toNat<64) :
    (x <<< n).toNat=(x.toNat*2^n.toNat)%18446744073709551616 := by
  change (x.toBitVec <<< (n%64).toNat).toNat=_
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,UInt64.toNat_mod]
  change (x.toNat*2^(n.toNat%64))%18446744073709551616=_
  rw [Nat.mod_eq_of_lt h]

def sizeWord (x : SpanRow) : UInt64 :=
  if x.end<x.start then 0
  else if 63≤x.end-x.start then 63 else x.end-x.start

theorem size_rank (x : SpanRow) : (sizeWord x).toNat=lengthRank x := by
  by_cases h:x.end<x.start
  · have hn:=UInt64.lt_iff_toNat_lt.mp h
    have hz:x.end.toNat-x.start.toNat=0 := by omega
    simp [sizeWord,h,lengthRank,hz]
  · have hn:¬x.end.toNat<x.start.toNat := fun he=>h (UInt64.lt_iff_toNat_lt.mpr he)
    have he:(x.end-x.start).toNat=x.end.toNat-x.start.toNat := by
      rw [UInt64.toNat_sub]
      have h1:=x.end.toNat_lt
      have h2:=x.start.toNat_lt
      omega
    by_cases h2:(63:UInt64)≤x.end-x.start
    · have hb:=UInt64.le_iff_toNat_le.mp h2
      rw [he] at hb
      change 63≤x.end.toNat-x.start.toNat at hb
      simp [sizeWord,h,h2,lengthRank,Nat.min_eq_right hb]
    · have hb:¬63≤x.end.toNat-x.start.toNat := by
        intro ht
        apply h2
        apply UInt64.le_iff_toNat_le.mpr
        rw [he]
        exact ht
      simp [sizeWord,h,h2,he,lengthRank,Nat.min_eq_left (show x.end.toNat-x.start.toNat≤63 by omega)]

theorem span_route (x : SpanRow) (i : UInt64) :
    span_key x i=
      let f:=x.start >>> (32:UInt64)
      let a:=x.start &&& 4294967295
      let b:=f <<< (53:UInt64)
      if 2047≤f then (~~~(4194303:UInt64)) ||| i
      else if 33554431≤a then b ||| (33554431 <<< (28:UInt64)) ||| (63 <<< (22:UInt64)) ||| i
      else b ||| (a <<< (28:UInt64)) ||| (sizeWord x <<< (22:UInt64)) ||| i := by
  have hc32 : UInt64.ofInt 32=32 := by decide
  have hc53 : UInt64.ofInt 53=53 := by decide
  have hc28 : UInt64.ofInt 28=28 := by decide
  have hc22 : UInt64.ofInt 22=22 := by decide
  by_cases hf:2047≤x.start >>> (32:UInt64) <;>
    by_cases ha:33554431≤x.start &&& (4294967295:UInt64) <;>
    by_cases hz:x.end<x.start <;> by_cases hd:63≤x.end-x.start <;>
    simp [span_key,Id.run,pure,hc32,hc53,hc28,hc22,hf,ha,hz,hd,sizeWord]

theorem tail_bound (x : SpanRow) : tailRank x<2147483648 := by
  unfold tailRank
  have hl:lengthRank x≤63 := Nat.min_le_right _ _
  split <;> omega

theorem coarse_bound (x : SpanRow) : coarseRank x<4398046511104 := by
  unfold coarseRank
  have ht:=tail_bound x
  split <;> omega

theorem pack_rank (f a n i : Nat) (_hf:f<2048) (ha:a<33554432) (hn:n<64) (hi:i<4194304) :
    ((f*9007199254740992 ||| a*268435456) ||| n*4194304) ||| i =
      f*9007199254740992+a*268435456+n*4194304+i := by
  have h1 : f*9007199254740992 ||| a*268435456 = f*9007199254740992+a*268435456 :=
    or_low _ _ 53 (by omega) (by omega)
  rw [h1]
  have h2 : (f*9007199254740992+a*268435456) ||| n*4194304 =
      f*9007199254740992+a*268435456+n*4194304 := or_low _ _ 28 (by omega) (by omega)
  rw [h2]
  exact or_low _ _ 22 (by omega) hi

theorem key_rank (x : SpanRow) (i : UInt64) (hi:i.toNat<4194304) :
    (span_key x i).toNat=coarseRank x*4194304+i.toNat := by
  rw [span_route]
  by_cases hf:2047≤x.start >>> (32:UInt64)
  · have hfr:=UInt64.le_iff_toNat_le.mp hf
    rw [file_word_rank] at hfr
    change 2047≤fileRank x at hfr
    simp only [hf,ite_true,UInt64.toNat_or,UInt64.toNat_not,coarseRank,ite_eq_left hfr]
    change (18446744073705357312 ||| i.toNat) = 4398046511103*4194304+i.toNat
    rw [or_low _ _ 22 (by decide) hi]
  · have hfr : fileRank x<2047 := by
      have h : ¬2047≤fileRank x := fun ht=>hf (UInt64.le_iff_toNat_le.mpr (by rw [file_word_rank]; exact ht))
      omega
    have hshift : ((x.start >>> (32:UInt64)) <<< (53:UInt64)).toNat=fileRank x*9007199254740992 := by
      rw [shift_rank _ _ (by decide),file_word_rank]
      change (fileRank x*9007199254740992)%18446744073709551616=_
      rw [Nat.mod_eq_of_lt (by omega)]
    have hlen:lengthRank x<64 := by
      change min (x.end.toNat-x.start.toNat) 63<64
      have h:=Nat.min_le_right (x.end.toNat-x.start.toNat) 63
      omega
    by_cases ha:33554431≤x.start &&& (4294967295:UInt64)
    · have har:=UInt64.le_iff_toNat_le.mp ha
      rw [offset_word_rank] at har
      change 33554431≤offsetRank x at har
      simp only [hf,ha,ite_false,ite_true,UInt64.toNat_or,hshift,coarseRank,tailRank,
        ite_eq_right (show ¬2047≤fileRank x by omega),ite_eq_left har]
      change ((fileRank x*9007199254740992 ||| 33554431*268435456) ||| 63*4194304) ||| i.toNat=
        (fileRank x*2147483648+2147483647)*4194304+i.toNat
      rw [pack_rank _ _ _ _ (by omega) (by decide) (by decide) hi]
      omega
    · have har:offsetRank x<33554431 := by
        have hn : ¬33554431≤offsetRank x := fun ht=>ha (UInt64.le_iff_toNat_le.mpr (by rw [offset_word_rank]; exact ht))
        omega
      have hash : ((x.start &&& (4294967295:UInt64)) <<< (28:UInt64)).toNat=offsetRank x*268435456 := by
        rw [shift_rank _ _ (by decide),offset_word_rank]
        change (offsetRank x*268435456)%18446744073709551616=_
        rw [Nat.mod_eq_of_lt (by omega)]
      have hsize : (sizeWord x <<< (22:UInt64)).toNat=lengthRank x*4194304 := by
        rw [shift_rank _ _ (by decide),size_rank]
        change (lengthRank x*4194304)%18446744073709551616=_
        rw [Nat.mod_eq_of_lt (by omega)]
      simp only [hf,ha,ite_false,UInt64.toNat_or,hshift,hash,hsize,coarseRank,tailRank,
        ite_eq_right (show ¬2047≤fileRank x by omega),ite_eq_right (show ¬33554431≤offsetRank x by omega)]
      rw [pack_rank _ _ _ _ (by omega) (by omega) hlen hi]
      omega

theorem index_preserved (x : SpanRow) (i : UInt64) (hi:i.toNat<4194304) :
    (span_key x i).toNat%4194304=i.toNat := by
  rw [key_rank x i hi]
  omega

theorem prefix_exact (x : SpanRow) (i : UInt64) (hi:i.toNat<4194304) :
    (span_key x i).toNat/4194304=coarseRank x := by
  rw [key_rank x i hi]
  omega

theorem tail_mono (a b : SpanRow)
    (ho:offsetRank a≤offsetRank b)
    (hs:offsetRank a=offsetRank b → lengthRank a≤lengthRank b) :
    tailRank a≤tailRank b := by
  unfold tailRank
  have hla:lengthRank a≤63:=Nat.min_le_right _ _
  have hlb:lengthRank b≤63:=Nat.min_le_right _ _
  by_cases he:offsetRank a=offsetRank b
  · have hl:=hs he
    (repeat' split) <;> omega
  · (repeat' split) <;> omega

theorem coarse_lex_mono (a b : SpanRow)
    (hs:a.start.toNat≤b.start.toNat)
    (he:a.start.toNat=b.start.toNat → a.end.toNat≤b.end.toNat) :
    coarseRank a≤coarseRank b := by
  have hfa:fileRank a≤fileRank b := by
    change a.start.toNat/4294967296≤b.start.toNat/4294967296
    omega
  have hta:=tail_bound a
  have htb:=tail_bound b
  unfold coarseRank
  by_cases hf:fileRank a=fileRank b
  · have ho:offsetRank a≤offsetRank b := by
      change a.start.toNat%4294967296≤b.start.toNat%4294967296
      have hf' : a.start.toNat/4294967296=b.start.toNat/4294967296 := hf
      omega
    have hlt:offsetRank a=offsetRank b → lengthRank a≤lengthRank b := by
      intro h
      have hstart:a.start.toNat=b.start.toNat := by
        have ho' : a.start.toNat%4294967296=b.start.toNat%4294967296 := h
        have hf' : a.start.toNat/4294967296=b.start.toNat/4294967296 := hf
        omega
      have hend:=he hstart
      unfold lengthRank
      by_cases h1:a.end.toNat-a.start.toNat≤63 <;>
        by_cases h2:b.end.toNat-b.start.toNat≤63 <;>
        simp [Nat.min_eq_left, Nat.min_eq_right,h1,h2] <;> omega
    have htail:=tail_mono a b ho hlt
    (repeat' split) <;> omega
  · (repeat' split) <;> omega

theorem strict_prefix_implies_lex (a b : SpanRow)
    (i j : UInt64) (hi:i.toNat<4194304) (hj:j.toNat<4194304)
    (h:(span_key a i).toNat/4194304<(span_key b j).toNat/4194304) :
    a.start.toNat<b.start.toNat ∨
      (a.start.toNat=b.start.toNat ∧ a.end.toNat<b.end.toNat) := by
  rw [prefix_exact a i hi,prefix_exact b j hj] at h
  by_cases hs:a.start.toNat<b.start.toNat
  · exact Or.inl hs
  · by_cases he:a.start.toNat=b.start.toNat
    · by_cases hend:a.end.toNat<b.end.toNat
      · exact Or.inr ⟨he,hend⟩
      · have hc:=coarse_lex_mono b a (by omega) (by intro h; omega)
        omega
    · have hc:=coarse_lex_mono b a (by omega) (by intro h; omega)
      omega

theorem index_independent (x : SpanRow) (i j : UInt64)
    (hi:i.toNat<4194304) (hj:j.toNat<4194304) :
    (span_key x i).toNat/4194304=(span_key x j).toNat/4194304 := by
  rw [prefix_exact x i hi,prefix_exact x j hj]

-- Actual emitted compressed span key controls
example : span_key (SpanRow.mk 0 18446744073709551615 42) 0=264241152 := by decide
example : span_key (SpanRow.mk 0 18446744073709551615 42) 1=264241153 := by decide
example : span_key (SpanRow.mk 0 18446744073709551615 42) 4194303=268435455 := by decide
example : span_key (SpanRow.mk 0 0 42) 0=0 := by decide
example : span_key (SpanRow.mk 0 0 42) 1=1 := by decide
example : span_key (SpanRow.mk 0 0 42) 4194303=4194303 := by decide
example : span_key (SpanRow.mk 0 1 42) 0=4194304 := by decide
example : span_key (SpanRow.mk 0 1 42) 1=4194305 := by decide
example : span_key (SpanRow.mk 0 1 42) 4194303=8388607 := by decide
example : span_key (SpanRow.mk 0 62 42) 0=260046848 := by decide
example : span_key (SpanRow.mk 0 62 42) 1=260046849 := by decide
example : span_key (SpanRow.mk 0 62 42) 4194303=264241151 := by decide
example : span_key (SpanRow.mk 0 63 42) 0=264241152 := by decide
example : span_key (SpanRow.mk 0 63 42) 1=264241153 := by decide
example : span_key (SpanRow.mk 0 63 42) 4194303=268435455 := by decide
example : span_key (SpanRow.mk 0 64 42) 0=264241152 := by decide
example : span_key (SpanRow.mk 0 64 42) 1=264241153 := by decide
example : span_key (SpanRow.mk 0 64 42) 4194303=268435455 := by decide
example : span_key (SpanRow.mk 0 255 42) 0=264241152 := by decide
example : span_key (SpanRow.mk 0 255 42) 1=264241153 := by decide
example : span_key (SpanRow.mk 0 255 42) 4194303=268435455 := by decide
example : span_key (SpanRow.mk 1 0 42) 0=268435456 := by decide
example : span_key (SpanRow.mk 1 0 42) 1=268435457 := by decide
example : span_key (SpanRow.mk 1 0 42) 4194303=272629759 := by decide
example : span_key (SpanRow.mk 1 1 42) 0=268435456 := by decide
example : span_key (SpanRow.mk 1 1 42) 1=268435457 := by decide
example : span_key (SpanRow.mk 1 1 42) 4194303=272629759 := by decide
example : span_key (SpanRow.mk 1 2 42) 0=272629760 := by decide
example : span_key (SpanRow.mk 1 2 42) 1=272629761 := by decide
example : span_key (SpanRow.mk 1 2 42) 4194303=276824063 := by decide
example : span_key (SpanRow.mk 1 63 42) 0=528482304 := by decide
example : span_key (SpanRow.mk 1 63 42) 1=528482305 := by decide
example : span_key (SpanRow.mk 1 63 42) 4194303=532676607 := by decide
example : span_key (SpanRow.mk 1 64 42) 0=532676608 := by decide
example : span_key (SpanRow.mk 1 64 42) 1=532676609 := by decide
example : span_key (SpanRow.mk 1 64 42) 4194303=536870911 := by decide
example : span_key (SpanRow.mk 1 65 42) 0=532676608 := by decide
example : span_key (SpanRow.mk 1 65 42) 1=532676609 := by decide
example : span_key (SpanRow.mk 1 65 42) 4194303=536870911 := by decide
example : span_key (SpanRow.mk 1 256 42) 0=532676608 := by decide
example : span_key (SpanRow.mk 1 256 42) 1=532676609 := by decide
example : span_key (SpanRow.mk 1 256 42) 4194303=536870911 := by decide
example : span_key (SpanRow.mk 2 1 42) 0=536870912 := by decide
example : span_key (SpanRow.mk 2 1 42) 1=536870913 := by decide
example : span_key (SpanRow.mk 2 1 42) 4194303=541065215 := by decide
example : span_key (SpanRow.mk 2 2 42) 0=536870912 := by decide
example : span_key (SpanRow.mk 2 2 42) 1=536870913 := by decide
example : span_key (SpanRow.mk 2 2 42) 4194303=541065215 := by decide
example : span_key (SpanRow.mk 2 3 42) 0=541065216 := by decide
example : span_key (SpanRow.mk 2 3 42) 1=541065217 := by decide
example : span_key (SpanRow.mk 2 3 42) 4194303=545259519 := by decide
example : span_key (SpanRow.mk 2 64 42) 0=796917760 := by decide
example : span_key (SpanRow.mk 2 64 42) 1=796917761 := by decide
example : span_key (SpanRow.mk 2 64 42) 4194303=801112063 := by decide
example : span_key (SpanRow.mk 2 65 42) 0=801112064 := by decide
example : span_key (SpanRow.mk 2 65 42) 1=801112065 := by decide
example : span_key (SpanRow.mk 2 65 42) 4194303=805306367 := by decide
example : span_key (SpanRow.mk 2 66 42) 0=801112064 := by decide
example : span_key (SpanRow.mk 2 66 42) 1=801112065 := by decide
example : span_key (SpanRow.mk 2 66 42) 4194303=805306367 := by decide
example : span_key (SpanRow.mk 2 257 42) 0=801112064 := by decide
example : span_key (SpanRow.mk 2 257 42) 1=801112065 := by decide
example : span_key (SpanRow.mk 2 257 42) 4194303=805306367 := by decide
example : span_key (SpanRow.mk 33554430 33554429 42) 0=9007198717870080 := by decide
example : span_key (SpanRow.mk 33554430 33554429 42) 1=9007198717870081 := by decide
example : span_key (SpanRow.mk 33554430 33554429 42) 4194303=9007198722064383 := by decide
example : span_key (SpanRow.mk 33554430 33554430 42) 0=9007198717870080 := by decide
example : span_key (SpanRow.mk 33554430 33554430 42) 1=9007198717870081 := by decide
example : span_key (SpanRow.mk 33554430 33554430 42) 4194303=9007198722064383 := by decide
example : span_key (SpanRow.mk 33554430 33554431 42) 0=9007198722064384 := by decide
example : span_key (SpanRow.mk 33554430 33554431 42) 1=9007198722064385 := by decide
example : span_key (SpanRow.mk 33554430 33554431 42) 4194303=9007198726258687 := by decide
example : span_key (SpanRow.mk 33554430 33554492 42) 0=9007198977916928 := by decide
example : span_key (SpanRow.mk 33554430 33554492 42) 1=9007198977916929 := by decide
example : span_key (SpanRow.mk 33554430 33554492 42) 4194303=9007198982111231 := by decide
example : span_key (SpanRow.mk 33554430 33554493 42) 0=9007198982111232 := by decide
example : span_key (SpanRow.mk 33554430 33554493 42) 1=9007198982111233 := by decide
example : span_key (SpanRow.mk 33554430 33554493 42) 4194303=9007198986305535 := by decide
example : span_key (SpanRow.mk 33554430 33554494 42) 0=9007198982111232 := by decide
example : span_key (SpanRow.mk 33554430 33554494 42) 1=9007198982111233 := by decide
example : span_key (SpanRow.mk 33554430 33554494 42) 4194303=9007198986305535 := by decide
example : span_key (SpanRow.mk 33554430 33554685 42) 0=9007198982111232 := by decide
example : span_key (SpanRow.mk 33554430 33554685 42) 1=9007198982111233 := by decide
example : span_key (SpanRow.mk 33554430 33554685 42) 4194303=9007198986305535 := by decide
example : span_key (SpanRow.mk 33554431 33554430 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554430 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554430 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554431 33554431 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554431 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554431 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554431 33554432 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554432 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554432 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554431 33554493 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554493 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554493 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554431 33554494 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554494 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554494 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554431 33554495 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554495 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554495 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554431 33554686 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554431 33554686 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554431 33554686 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554431 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554431 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554431 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554432 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554432 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554432 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554433 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554433 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554433 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554494 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554494 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554494 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554495 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554495 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554495 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554496 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554496 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554496 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 33554432 33554687 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 33554432 33554687 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 33554432 33554687 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967294 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967294 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967294 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967295 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967295 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967295 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967296 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967296 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967296 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967357 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967357 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967357 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967358 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967358 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967358 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967359 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967359 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967359 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967295 4294967550 42) 0=9007199250546688 := by decide
example : span_key (SpanRow.mk 4294967295 4294967550 42) 1=9007199250546689 := by decide
example : span_key (SpanRow.mk 4294967295 4294967550 42) 4194303=9007199254740991 := by decide
example : span_key (SpanRow.mk 4294967296 4294967295 42) 0=9007199254740992 := by decide
example : span_key (SpanRow.mk 4294967296 4294967295 42) 1=9007199254740993 := by decide
example : span_key (SpanRow.mk 4294967296 4294967295 42) 4194303=9007199258935295 := by decide
example : span_key (SpanRow.mk 4294967296 4294967296 42) 0=9007199254740992 := by decide
example : span_key (SpanRow.mk 4294967296 4294967296 42) 1=9007199254740993 := by decide
example : span_key (SpanRow.mk 4294967296 4294967296 42) 4194303=9007199258935295 := by decide
example : span_key (SpanRow.mk 4294967296 4294967297 42) 0=9007199258935296 := by decide
example : span_key (SpanRow.mk 4294967296 4294967297 42) 1=9007199258935297 := by decide
example : span_key (SpanRow.mk 4294967296 4294967297 42) 4194303=9007199263129599 := by decide
example : span_key (SpanRow.mk 4294967296 4294967358 42) 0=9007199514787840 := by decide
example : span_key (SpanRow.mk 4294967296 4294967358 42) 1=9007199514787841 := by decide
example : span_key (SpanRow.mk 4294967296 4294967358 42) 4194303=9007199518982143 := by decide
example : span_key (SpanRow.mk 4294967296 4294967359 42) 0=9007199518982144 := by decide
example : span_key (SpanRow.mk 4294967296 4294967359 42) 1=9007199518982145 := by decide
example : span_key (SpanRow.mk 4294967296 4294967359 42) 4194303=9007199523176447 := by decide
example : span_key (SpanRow.mk 4294967296 4294967360 42) 0=9007199518982144 := by decide
example : span_key (SpanRow.mk 4294967296 4294967360 42) 1=9007199518982145 := by decide
example : span_key (SpanRow.mk 4294967296 4294967360 42) 4194303=9007199523176447 := by decide
example : span_key (SpanRow.mk 4294967296 4294967551 42) 0=9007199518982144 := by decide
example : span_key (SpanRow.mk 4294967296 4294967551 42) 1=9007199518982145 := by decide
example : span_key (SpanRow.mk 4294967296 4294967551 42) 4194303=9007199523176447 := by decide
example : span_key (SpanRow.mk 4294967297 4294967296 42) 0=9007199523176448 := by decide
example : span_key (SpanRow.mk 4294967297 4294967296 42) 1=9007199523176449 := by decide
example : span_key (SpanRow.mk 4294967297 4294967296 42) 4194303=9007199527370751 := by decide
example : span_key (SpanRow.mk 4294967297 4294967297 42) 0=9007199523176448 := by decide
example : span_key (SpanRow.mk 4294967297 4294967297 42) 1=9007199523176449 := by decide
example : span_key (SpanRow.mk 4294967297 4294967297 42) 4194303=9007199527370751 := by decide
example : span_key (SpanRow.mk 4294967297 4294967298 42) 0=9007199527370752 := by decide
example : span_key (SpanRow.mk 4294967297 4294967298 42) 1=9007199527370753 := by decide
example : span_key (SpanRow.mk 4294967297 4294967298 42) 4194303=9007199531565055 := by decide
example : span_key (SpanRow.mk 4294967297 4294967359 42) 0=9007199783223296 := by decide
example : span_key (SpanRow.mk 4294967297 4294967359 42) 1=9007199783223297 := by decide
example : span_key (SpanRow.mk 4294967297 4294967359 42) 4194303=9007199787417599 := by decide
example : span_key (SpanRow.mk 4294967297 4294967360 42) 0=9007199787417600 := by decide
example : span_key (SpanRow.mk 4294967297 4294967360 42) 1=9007199787417601 := by decide
example : span_key (SpanRow.mk 4294967297 4294967360 42) 4194303=9007199791611903 := by decide
example : span_key (SpanRow.mk 4294967297 4294967361 42) 0=9007199787417600 := by decide
example : span_key (SpanRow.mk 4294967297 4294967361 42) 1=9007199787417601 := by decide
example : span_key (SpanRow.mk 4294967297 4294967361 42) 4194303=9007199791611903 := by decide
example : span_key (SpanRow.mk 4294967297 4294967552 42) 0=9007199787417600 := by decide
example : span_key (SpanRow.mk 4294967297 4294967552 42) 1=9007199787417601 := by decide
example : span_key (SpanRow.mk 4294967297 4294967552 42) 4194303=9007199791611903 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087615 42) 0=18428729675200069632 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087615 42) 1=18428729675200069633 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087615 42) 4194303=18428729675204263935 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087616 42) 0=18428729675200069632 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087616 42) 1=18428729675200069633 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087616 42) 4194303=18428729675204263935 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087617 42) 0=18428729675204263936 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087617 42) 1=18428729675204263937 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087617 42) 4194303=18428729675208458239 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087678 42) 0=18428729675460116480 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087678 42) 1=18428729675460116481 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087678 42) 4194303=18428729675464310783 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087679 42) 0=18428729675464310784 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087679 42) 1=18428729675464310785 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087679 42) 4194303=18428729675468505087 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087680 42) 0=18428729675464310784 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087680 42) 1=18428729675464310785 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087680 42) 4194303=18428729675468505087 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087871 42) 0=18428729675464310784 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087871 42) 1=18428729675464310785 := by decide
example : span_key (SpanRow.mk 8787503087616 8787503087871 42) 4194303=18428729675468505087 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642045 42) 0=18437736873917939712 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642045 42) 1=18437736873917939713 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642045 42) 4194303=18437736873922134015 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642046 42) 0=18437736873917939712 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642046 42) 1=18437736873917939713 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642046 42) 4194303=18437736873922134015 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642047 42) 0=18437736873922134016 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642047 42) 1=18437736873922134017 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642047 42) 4194303=18437736873926328319 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642108 42) 0=18437736874177986560 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642108 42) 1=18437736874177986561 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642108 42) 4194303=18437736874182180863 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642109 42) 0=18437736874182180864 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642109 42) 1=18437736874182180865 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642109 42) 4194303=18437736874186375167 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642110 42) 0=18437736874182180864 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642110 42) 1=18437736874182180865 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642110 42) 4194303=18437736874186375167 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642301 42) 0=18437736874182180864 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642301 42) 1=18437736874182180865 := by decide
example : span_key (SpanRow.mk 8787536642046 8787536642301 42) 4194303=18437736874186375167 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642046 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642046 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642046 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642047 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642047 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642047 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642048 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642048 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642048 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642109 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642109 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642109 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642110 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642110 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642110 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642111 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642111 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642111 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642302 42) 0=18437736874450616320 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642302 42) 1=18437736874450616321 := by decide
example : span_key (SpanRow.mk 8787536642047 8787536642302 42) 4194303=18437736874454810623 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054911 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054911 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054911 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054912 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054912 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054912 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054913 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054913 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054913 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054974 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054974 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054974 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054975 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054975 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054975 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054976 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054976 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798054976 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798055167 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798055167 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8791798054912 8791798055167 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022207 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022207 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022207 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022208 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022208 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022208 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022209 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022209 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022209 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022270 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022270 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022270 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022271 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022271 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022271 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022272 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022272 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022272 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022463 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022463 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 8796093022208 8796093022463 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 18446744073709551614 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 18446744073709551614 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 18446744073709551614 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 18446744073709551615 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 18446744073709551615 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 18446744073709551615 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 0 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 0 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 0 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 61 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 61 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 61 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 62 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 62 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 62 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 63 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 63 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 63 42) 4194303=18446744073709551615 := by decide
example : span_key (SpanRow.mk 18446744073709551615 254 42) 0=18446744073705357312 := by decide
example : span_key (SpanRow.mk 18446744073709551615 254 42) 1=18446744073705357313 := by decide
example : span_key (SpanRow.mk 18446744073709551615 254 42) 4194303=18446744073709551615 := by decide
#print axioms or_low
#print axioms file_word_rank
#print axioms offset_word_rank
#print axioms shift_rank
#print axioms size_rank
#print axioms span_route
#print axioms tail_bound
#print axioms coarse_bound
#print axioms pack_rank
#print axioms key_rank
#print axioms index_preserved
#print axioms prefix_exact
#print axioms tail_mono
#print axioms coarse_lex_mono
#print axioms strict_prefix_implies_lex
#print axioms index_independent
end Vesper.SpanSortKeyProof
