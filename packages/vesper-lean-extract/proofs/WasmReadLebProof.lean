import WasmReadLebExtract
namespace Vesper.WasmReadLebProof
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
abbrev M : Nat := 18446744073709551616

theorem shl_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shl_u64 x n).toNat = (x.toNat * 2^n.toNat) % M := by
  have hp : 2^n.toNat < 2^64 := Nat.pow_lt_pow_right (by decide) hn
  have hr : 1 < 2^(64-n.toNat) := Nat.one_lt_two_pow (by omega)
  simp [wrapping_shl_u64, Id.run, pure, UInt64.toNat_mul, UInt64.toNat_ofBitVec,
    BitVec.toNat_rotateLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hr, M]


theorem or_low (a b n : Nat) (ha : a % 2^n = 0) (hb : b < 2^n) :
    a ||| b = a+b := by
  have e := Nat.mod_add_div a (2^n)
  rw [ha, Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n) + b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]

def byteAt (bytes : Array UInt8) (pos : UInt64) : UInt8 :=
  (bytes[pos.toNat]?).getD 0

def shiftOf (i : Nat) : UInt32 := UInt32.ofNat (7*i)

def payload (b : UInt8) : UInt64 :=
  UInt64.ofInt (Int.ofNat (b &&& 127).toNat)

def chunk (i : Nat) (b : UInt8) : UInt64 :=
  wrapping_shl_u64 (payload b) (shiftOf i)

def combined (i : Nat) (acc : UInt64) (b : UInt8) : UInt64 := acc ||| chunk i b

theorem payload_rank (b : UInt8) : (payload b).toNat=b.toNat%128 := by
  have h: (b &&& 127).toNat=b.toNat%128 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  simp [payload,UInt64.ofInt,h]
  have hb:=b.toNat_lt
  omega

theorem more_iff (b : UInt8) : (b &&& 128)=0 ↔ b.toNat<128 := by
  have hfinite : ∀ n : Fin 256, (UInt8.ofNat n.val &&& 128)=0 ↔ n.val<128 := by decide
  have hx:UInt8.ofNat b.toNat=b:=by
    rw [←UInt8.toNat_inj,UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt b.toNat_lt
  have h:=hfinite ⟨b.toNat,b.toNat_lt⟩
  change (UInt8.ofNat b.toNat &&& 128)=0 ↔ b.toNat<128 at h
  simpa [hx] using h

theorem shift_rank (i : Nat) (hi:i<10) : (shiftOf i).toNat=7*i := by
  rw [shiftOf,UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem chunk_rank (i : Nat) (b : UInt8) (hi:i<10) :
    (chunk i b).toNat=(b.toNat%128*2^(7*i))%M := by
  unfold chunk
  rw [shl_nat _ _ (by rw [shift_rank i hi]; omega),payload_rank,shift_rank i hi]

theorem pow_divides_word (i : Nat) (hi:i<10) : 2^(7*i)∣M := by
  change 2^(7*i)∣2^64
  exact Nat.pow_dvd_pow 2 (by omega)

theorem chunk_lower_clear (i : Nat) (b : UInt8) (hi:i<10) :
    (chunk i b).toNat%2^(7*i)=0 := by
  rw [chunk_rank i b hi,Nat.mod_mod_of_dvd _ (pow_divides_word i hi)]
  exact Nat.mul_mod_left _ _

theorem combined_rank (i : Nat) (acc : UInt64) (b : UInt8)
    (hi:i<10) (ha:acc.toNat<2^(7*i)) :
    (combined i acc b).toNat=(acc.toNat+(b.toNat%128)*2^(7*i))%M := by
  unfold combined
  rw [UInt64.toNat_or,Nat.or_comm,or_low _ _ _ (chunk_lower_clear i b hi) ha]
  have hbound : (chunk i b).toNat+acc.toNat<M := by
    have h: (acc ||| chunk i b).toNat<M := (acc ||| chunk i b).toNat_lt
    rw [UInt64.toNat_or,Nat.or_comm,or_low _ _ _ (chunk_lower_clear i b hi) ha] at h
    exact h
  rw [←Nat.mod_eq_of_lt hbound,chunk_rank i b hi]
  let x:=b.toNat%128*2^(7*i)
  change (x%M+acc.toNat)%M=(acc.toNat+x)%M
  rw [Nat.add_mod (x%M) acc.toNat M,Nat.mod_mod,Nat.add_mod acc.toNat x M,Nat.add_comm]

theorem combined_bound (i : Nat) (acc : UInt64) (b : UInt8)
    (hi:i<10) (ha:acc.toNat<2^(7*i)) :
    (combined i acc b).toNat<2^(7*(i+1)) := by
  have hb:b.toNat%128<128:=Nat.mod_lt _ (by decide)
  have hmul:(b.toNat%128)*2^(7*i)≤127*2^(7*i):=Nat.mul_le_mul_right _ (by omega)
  have hfull:acc.toNat+(b.toNat%128)*2^(7*i)<128*2^(7*i):=by omega
  rw [combined_rank i acc b hi ha]
  have hmod: (acc.toNat+(b.toNat%128)*2^(7*i))%M≤acc.toNat+(b.toNat%128)*2^(7*i):=Nat.mod_le _ _
  rw [show 7*(i+1)=7*i+7 by omega,Nat.pow_add]
  change _<2^(7*i)*128
  omega

def scan (bytes : Array UInt8) : Nat → Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, pos, acc => (acc,pos)
  | n+1, i, pos, acc =>
    let b:=byteAt bytes pos
    let a:=combined i acc b
    if (b &&& 128)=0 then (a,pos+1)
    else scan bytes n (i+1) (pos+1) a

def rankScan (bytes : Array UInt8) : Nat → Nat → UInt64 → Nat → Nat × UInt64
  | 0, _, pos, acc => (acc,pos)
  | n+1, i, pos, acc =>
    let b:=byteAt bytes pos
    let a:=(acc+b.toNat%128*2^(7*i))%M
    if b.toNat<128 then (a,pos+1)
    else rankScan bytes n (i+1) (pos+1) a

theorem scan_rank (bytes : Array UInt8) (n i : Nat) (pos acc : UInt64)
    (hi:i+n≤10) (ha:acc.toNat<2^(7*i)) :
    ((scan bytes n i pos acc).1.toNat,(scan bytes n i pos acc).2)=rankScan bytes n i pos acc.toNat := by
  induction n generalizing i pos acc with
  | zero => rfl
  | succ n ih =>
    let b:=byteAt bytes pos
    have hb:=combined_rank i acc b (by omega) ha
    have hbound:=combined_bound i acc b (by omega) ha
    by_cases h:b.toNat<128
    · have hz: (b &&& 128)=0:=(more_iff b).mpr h
      simp [scan,rankScan,show byteAt bytes pos=b by rfl,h,hz,hb]
    · have hz: ¬(b &&& 128)=0:=fun hh=>h ((more_iff b).mp hh)
      simp only [scan,rankScan,show byteAt bytes pos=b by rfl,h,hz,ite_false]
      rw [←hb]
      exact ih (i+1) (pos+1) (combined i acc b) (by omega) hbound

theorem advance_rank (pos : UInt64) (n : Nat) (h:pos.toNat+n<M) :
    (pos+UInt64.ofNat n).toNat=pos.toNat+n := by
  rw [UInt64.toNat_add,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : n<M),Nat.mod_eq_of_lt h]

theorem scan_cursor (bytes : Array UInt8) (n i : Nat) (pos acc : UInt64) :
    ∃ used : Nat, used≤n ∧ (n>0 → used>0) ∧
      (scan bytes n i pos acc).2=pos+UInt64.ofNat used := by
  induction n generalizing i pos acc with
  | zero => exact ⟨0,by omega,by omega,by simp [scan]⟩
  | succ n ih =>
    by_cases h:(byteAt bytes pos &&& 128)=0
    · exact ⟨1,by omega,by omega,by simp [scan,h]⟩
    · obtain ⟨used,hb,hp,he⟩:=ih (i+1) (pos+1) (combined i acc (byteAt bytes pos))
      refine ⟨used+1,by omega,by omega,?_⟩
      simp only [scan,h,ite_false,he]
      simp [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm]

def usedGroups (bytes : Array UInt8) : Nat→UInt64→Nat
  | 0, _ => 0
  | n+1, pos => if (byteAt bytes pos).toNat<128 then 1
      else 1+usedGroups bytes n (pos+1)

theorem used_bounds (bytes : Array UInt8) (n : Nat) (pos : UInt64) :
    usedGroups bytes n pos≤n ∧ (n>0→usedGroups bytes n pos>0) := by
  induction n generalizing pos with
  | zero => simp [usedGroups]
  | succ n ih =>
    simp only [usedGroups]
    split
    · omega
    · have h:=ih (pos+1)
      omega

theorem exact_cursor (bytes : Array UInt8) (n i : Nat) (pos acc : UInt64) :
    (scan bytes n i pos acc).2=pos+UInt64.ofNat (usedGroups bytes n pos) := by
  induction n generalizing i pos acc with
  | zero => simp [scan,usedGroups]
  | succ n ih =>
    by_cases h:(byteAt bytes pos).toNat<128
    · have hz: (byteAt bytes pos &&& 128)=0:=(more_iff _).mpr h
      simp [scan,usedGroups,h,hz]
    · have hz: ¬(byteAt bytes pos &&& 128)=0:=fun hh=>h ((more_iff _).mp hh)
      simp only [scan,usedGroups,h,hz,ite_false,ih]
      simp [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm]

theorem used_exact (bytes : Array UInt8) (before tail : Nat) (pos : UInt64)
    (hmore:∀ j, j<before → (byteAt bytes (pos+UInt64.ofNat j)).toNat≥128)
    (hstop:(byteAt bytes (pos+UInt64.ofNat before)).toNat<128) :
    usedGroups bytes (before+1+tail) pos=before+1 := by
  induction before generalizing pos with
  | zero =>
    have h:(byteAt bytes pos).toNat<128:=by simpa using hstop
    rw [show 0+1+tail=tail+1 by omega]
    simp [usedGroups,h]
  | succ before ih =>
    have h:¬(byteAt bytes pos).toNat<128:=by
      have hh:=hmore 0 (by omega)
      simp at hh
      omega
    have hmore':∀ j, j<before → (byteAt bytes ((pos+1)+UInt64.ofNat j)).toNat≥128 := by
      intro j hj
      have hh:=hmore (j+1) (by omega)
      simpa [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm] using hh
    have hstop':(byteAt bytes ((pos+1)+UInt64.ofNat before)).toNat<128 := by
      simpa [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm] using hstop
    rw [show before+1+1+tail=(before+1+tail)+1 by omega,usedGroups]
    simp only [h,ite_false]
    rw [ih (pos+1) hmore' hstop']
    omega

theorem unwrap_eq {T : Type} (x : Option T) (fallback : T) :
    «Option::unwrap_or» x fallback=x.getD fallback := by
  cases x <;> rfl

theorem word_index (i : Nat) (hi:i≤10) : (UInt64.ofNat i).toNat=i := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem source_shift (i : Nat) (hi:i<10) :
    UInt32.ofInt (Int.ofNat (UInt64.ofNat i).toNat)*7=shiftOf i := by
  rw [←UInt32.toNat_inj,shift_rank i hi,UInt32.toNat_mul,word_index i (by omega)]
  simp [UInt32.ofInt]
  omega

theorem loop_end (fuel : Nat) (pos acc : UInt64) (bytes : Array UInt8) :
    «$block_read_leb_1$fuel» (m := Option) (fuel+2) 10 10 acc pos bytes=some (acc,pos) := by rfl

theorem loop_stop (fuel i : Nat) (pos acc : UInt64) (bytes : Array UInt8)
    (hi:i<10) (h:(byteAt bytes pos &&& 128)=0) :
    «$block_read_leb_1$fuel» (m := Option) (fuel+5) (UInt64.ofNat i) 10 acc pos bytes=
      some (combined i acc (byteAt bytes pos),pos+1) := by
  have hidx : UInt64.ofNat i < (10:UInt64) := UInt64.lt_iff_toNat_lt.mpr (by rw [word_index i (by omega)]; exact hi)
  have hs:=source_shift i hi
  simp at hs
  unfold byteAt at h
  simp [«$block_read_leb_1$fuel»,«$block_read_leb_2$fuel»,hidx,unwrap_eq,hs,
    byteAt,combined,chunk,payload,h]

theorem loop_step (fuel i : Nat) (pos acc : UInt64) (bytes : Array UInt8)
    (hi:i<10) (h:¬(byteAt bytes pos &&& 128)=0) :
    «$block_read_leb_1$fuel» (m := Option) (fuel+5) (UInt64.ofNat i) 10 acc pos bytes=
      «$block_read_leb_1$fuel» (m := Option) fuel (UInt64.ofNat (i+1)) 10 (combined i acc (byteAt bytes pos)) (pos+1) bytes := by
  have hidx : UInt64.ofNat i < (10:UInt64) := UInt64.lt_iff_toNat_lt.mpr (by rw [word_index i (by omega)]; exact hi)
  have hs:=source_shift i hi
  simp at hs
  unfold byteAt at h
  simp [«$block_read_leb_1$fuel»,«$block_read_leb_2$fuel»,«$block_read_leb_5$fuel»,«$block_read_leb_6$fuel»,«$block_read_leb_8$fuel»,
    hidx,unwrap_eq,hs,byteAt,combined,chunk,payload,h,UInt64.ofNat_add]

theorem emitted_scan (bytes : Array UInt8) (n extra i : Nat) (pos acc : UInt64)
    (hi:i+n=10) :
    «$block_read_leb_1$fuel» (m := Option) (extra+5*n+2)
        (UInt64.ofNat i) 10 acc pos bytes=some (scan bytes n i pos acc) := by
  induction n generalizing i pos acc with
  | zero =>
    have he:i=10:=by omega
    subst i
    simpa [scan] using loop_end extra pos acc bytes
  | succ n ih =>
    rw [show extra+5*(n+1)+2=(extra+5*n+2)+5 by omega]
    have hb:i<10:=by omega
    by_cases h:(byteAt bytes pos &&& 128)=0
    · rw [loop_stop _ _ _ _ _ hb h]
      simp [scan,h]
    · rw [loop_step _ _ _ _ _ hb h,ih (i+1) _ _ (by omega)]
      simp [scan,h]

theorem actual_entry (extra : Nat) (bytes : Array UInt8) (pos : UInt64) :
    «read_leb$fuel» (m := Option) (extra+54) bytes pos=some (scan bytes 10 0 pos 0) := by
  rw [show extra+54=(extra+5*10+2)+2 by omega]
  simp [«read_leb$fuel»]
  exact emitted_scan bytes 10 extra 0 pos 0 (by decide)

theorem actual_rank (extra : Nat) (bytes : Array UInt8) (pos : UInt64) :
    ∃ ret : UInt64 × UInt64,
      «read_leb$fuel» (m := Option) (extra+54) bytes pos=some ret ∧
      (ret.1.toNat,ret.2)=rankScan bytes 10 0 pos 0 := by
  exact ⟨scan bytes 10 0 pos 0,actual_entry extra bytes pos,
    scan_rank bytes 10 0 pos 0 (by decide) (by decide)⟩

theorem tenth_truncates (b : UInt8) :
    (chunk 9 b).toNat=(b.toNat%2)*9223372036854775808 := by
  rw [chunk_rank 9 b (by decide)]
  change (b.toNat%128*9223372036854775808)%18446744073709551616=_
  omega

theorem actual_cursor (extra : Nat) (bytes : Array UInt8) (pos : UInt64) :
    ∃ ret : UInt64 × UInt64,
      «read_leb$fuel» (m := Option) (extra+54) bytes pos=some ret ∧
      ret.2=pos+UInt64.ofNat (usedGroups bytes 10 pos) ∧
      0<usedGroups bytes 10 pos ∧ usedGroups bytes 10 pos≤10 := by
  have hb:=used_bounds bytes 10 pos
  exact ⟨scan bytes 10 0 pos 0,actual_entry extra bytes pos,exact_cursor bytes 10 0 pos 0,hb.2 (by decide),hb.1⟩

theorem actual_cursor_unwrapped (extra : Nat) (bytes : Array UInt8) (pos : UInt64)
    (h:pos.toNat+10<M) :
    ∃ ret : UInt64 × UInt64,
      «read_leb$fuel» (m := Option) (extra+54) bytes pos=some ret ∧
      ret.2.toNat=pos.toNat+usedGroups bytes 10 pos := by
  obtain ⟨ret,he,hc,hlo,hhi⟩:=actual_cursor extra bytes pos
  refine ⟨ret,he,?_⟩
  rw [hc,advance_rank _ _ (by omega)]

theorem actual_first_terminal (extra before : Nat) (bytes : Array UInt8) (pos : UInt64)
    (hb:before<10)
    (hmore:∀ j,j<before→(byteAt bytes (pos+UInt64.ofNat j)).toNat≥128)
    (hstop:(byteAt bytes (pos+UInt64.ofNat before)).toNat<128) :
    ∃ ret : UInt64 × UInt64,
      «read_leb$fuel» (m := Option) (extra+54) bytes pos=some ret ∧
      ret.2=pos+UInt64.ofNat (before+1) := by
  have hu:=used_exact bytes before (9-before) pos hmore hstop
  rw [show before+1+(9-before)=10 by omega] at hu
  obtain ⟨ret,he,hc,_,_⟩:=actual_cursor extra bytes pos
  exact ⟨ret,he,hc.trans (by rw [hu])⟩


example : «read_leb$fuel» (m := Option) 150 #[17,42,0,99] 2=some (0,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[0] 0=some (0,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,1,99] 2=some (1,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[1] 0=some (1,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,2,99] 2=some (2,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[2] 0=some (2,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,63,99] 2=some (63,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[63] 0=some (63,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,64,99] 2=some (64,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[64] 0=some (64,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,127,99] 2=some (127,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[127] 0=some (127,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,1,99] 2=some (128,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,1] 0=some (128,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,1,99] 2=some (129,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,1] 0=some (129,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,1,99] 2=some (255,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,1] 0=some (255,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,2,99] 2=some (256,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,2] 0=some (256,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,255,255,255,255,255,255,1,99] 2=some (18446744073709551615,12) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,255,255,255,255,1] 0=some (18446744073709551615,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,126,99] 2=some (126,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[126] 0=some (126,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,1,99] 2=some (130,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,1] 0=some (130,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,127,99] 2=some (16382,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,127] 0=some (16382,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,127,99] 2=some (16383,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,127] 0=some (16383,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,1,99] 2=some (16384,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,1] 0=some (16384,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,1,99] 2=some (16385,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,1] 0=some (16385,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,1,99] 2=some (16386,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,1] 0=some (16386,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,127,99] 2=some (2097150,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,127] 0=some (2097150,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,127,99] 2=some (2097151,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,127] 0=some (2097151,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,1,99] 2=some (2097152,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,1] 0=some (2097152,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,1,99] 2=some (2097153,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,1] 0=some (2097153,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,1,99] 2=some (2097154,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,1] 0=some (2097154,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,255,127,99] 2=some (268435454,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,255,127] 0=some (268435454,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,127,99] 2=some (268435455,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,127] 0=some (268435455,4) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,128,1,99] 2=some (268435456,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,1] 0=some (268435456,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,128,1,99] 2=some (268435457,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,128,1] 0=some (268435457,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,128,1,99] 2=some (268435458,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,128,1] 0=some (268435458,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,255,255,127,99] 2=some (34359738366,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,255,255,127] 0=some (34359738366,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,255,127,99] 2=some (34359738367,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,127] 0=some (34359738367,5) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,128,128,1,99] 2=some (34359738368,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,1] 0=some (34359738368,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,128,128,1,99] 2=some (34359738369,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,128,128,1] 0=some (34359738369,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,128,128,1,99] 2=some (34359738370,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,128,128,1] 0=some (34359738370,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,255,255,255,127,99] 2=some (4398046511102,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,255,255,255,127] 0=some (4398046511102,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,255,255,127,99] 2=some (4398046511103,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,127] 0=some (4398046511103,6) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,128,128,128,1,99] 2=some (4398046511104,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,128,1] 0=some (4398046511104,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,128,128,128,1,99] 2=some (4398046511105,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,128,128,128,1] 0=some (4398046511105,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,128,128,128,1,99] 2=some (4398046511106,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,128,128,128,1] 0=some (4398046511106,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,255,255,255,255,127,99] 2=some (562949953421310,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,255,255,255,255,127] 0=some (562949953421310,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,255,255,255,127,99] 2=some (562949953421311,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,255,127] 0=some (562949953421311,7) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,128,128,128,128,1,99] 2=some (562949953421312,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,128,128,1] 0=some (562949953421312,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,128,128,128,128,1,99] 2=some (562949953421313,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,128,128,128,128,1] 0=some (562949953421313,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,128,128,128,128,1,99] 2=some (562949953421314,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,128,128,128,128,1] 0=some (562949953421314,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,255,255,255,255,255,127,99] 2=some (72057594037927934,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,255,255,255,255,255,127] 0=some (72057594037927934,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,255,255,255,255,127,99] 2=some (72057594037927935,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,255,255,127] 0=some (72057594037927935,8) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,128,128,128,128,128,1,99] 2=some (72057594037927936,11) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,128,128,128,1] 0=some (72057594037927936,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,128,128,128,128,128,1,99] 2=some (72057594037927937,11) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,128,128,128,128,128,1] 0=some (72057594037927937,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,128,128,128,128,128,1,99] 2=some (72057594037927938,11) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,128,128,128,128,128,1] 0=some (72057594037927938,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,254,255,255,255,255,255,255,255,127,99] 2=some (9223372036854775806,11) := by decide
example : «read_leb$fuel» (m := Option) 150 #[254,255,255,255,255,255,255,255,127] 0=some (9223372036854775806,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,255,255,255,255,255,255,255,255,127,99] 2=some (9223372036854775807,11) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,255,255,255,127] 0=some (9223372036854775807,9) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,128,128,128,128,128,128,128,128,128,1,99] 2=some (9223372036854775808,12) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,128,128,128,128,1] 0=some (9223372036854775808,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,129,128,128,128,128,128,128,128,128,1,99] 2=some (9223372036854775809,12) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129,128,128,128,128,128,128,128,128,1] 0=some (9223372036854775809,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,42,130,128,128,128,128,128,128,128,128,1,99] 2=some (9223372036854775810,12) := by decide
example : «read_leb$fuel» (m := Option) 150 #[130,128,128,128,128,128,128,128,128,1] 0=some (9223372036854775810,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[] 0=some (0,1) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128] 0=some (0,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[129] 0=some (1,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255] 0=some (127,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,0] 0=some (0,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,128,128,128,128,2] 0=some (0,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,255,255,255,255,127] 0=some (18446744073709551615,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[128,128,128,128,128,128,128,128,128,255,99] 0=some (9223372036854775808,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[255,255,255,255,255,255,255,255,255,255,42] 0=some (18446744073709551615,10) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17,128,1,42] 1=some (128,3) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17] 1=some (0,2) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17] 18446744073709551615=some (0,0) := by decide
example : «read_leb$fuel» (m := Option) 150 #[17] 18446744073709551614=some (0,18446744073709551615) := by decide

example : «read_leb$fuel» (m := Option) 54 #[255,255,255,255,255,255,255,255,255,255,42] 0=some (18446744073709551615,10) := by decide
example : «read_leb$fuel» (m := Option) 53 #[255,255,255,255,255,255,255,255,255,255,42] 0=none := by decide
example : «read_leb$fuel» (m := Option) 51 #[255,255,255,255,255,255,255,255,255,1] 0=some (18446744073709551615,10) := by decide
example : «read_leb$fuel» (m := Option) 50 #[255,255,255,255,255,255,255,255,255,1] 0=none := by decide
example : «read_leb$fuel» (m := Option) 6 #[] 18446744073709551615=some (0,0) := by decide
example : «read_leb$fuel» (m := Option) 5 #[] 18446744073709551615=none := by decide

#print axioms tenth_truncates
#print axioms actual_cursor
#print axioms actual_cursor_unwrapped
#print axioms actual_first_terminal
#print axioms shl_nat
#print axioms or_low
#print axioms payload_rank
#print axioms more_iff
#print axioms shift_rank
#print axioms chunk_rank
#print axioms pow_divides_word
#print axioms chunk_lower_clear
#print axioms combined_rank
#print axioms combined_bound
#print axioms scan_rank
#print axioms advance_rank
#print axioms scan_cursor
#print axioms used_bounds
#print axioms exact_cursor
#print axioms used_exact
#print axioms unwrap_eq
#print axioms word_index
#print axioms source_shift
#print axioms loop_end
#print axioms loop_stop
#print axioms loop_step
#print axioms emitted_scan
#print axioms actual_entry
#print axioms actual_rank
end Vesper.WasmReadLebProof
