import WasmTypeScanExtract
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace Vesper.WasmTypeScan.Reader

abbrev M : Nat := 18446744073709551616

def byteAt (bytes : Array UInt8) (pos : UInt64) : UInt8 :=
  (bytes[pos.toNat]?).getD 0

def shiftOf (i : Nat) : UInt32 := UInt32.ofNat (7*i)

def payload (b : UInt8) : UInt64 :=
  UInt64.ofInt (Int.ofNat (b &&& 127).toNat)

def chunk (i : Nat) (b : UInt8) : UInt64 :=
  wrapping_shl_u64 (payload b) (shiftOf i)

def combined (i : Nat) (acc : UInt64) (b : UInt8) : UInt64 := acc ||| chunk i b

def scan (bytes : Array UInt8) : Nat → Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, pos, acc => (acc,pos)
  | n+1, i, pos, acc =>
    let b:=byteAt bytes pos
    let a:=combined i acc b
    if (b &&& 128)=0 then (a,pos+1)
    else scan bytes n (i+1) (pos+1) a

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

theorem unwrap_eq {T : Type} (x : Option T) (fallback : T) :
    «Option::unwrap_or» x fallback=x.getD fallback := by
  cases x <;> rfl

theorem word_index (i : Nat) (hi:i≤10) : (UInt64.ofNat i).toNat=i := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem shift_rank (i : Nat) (hi:i<10) : (shiftOf i).toNat=7*i := by
  rw [shiftOf,UInt32.toNat_ofNat']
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

#print axioms advance_rank
#print axioms scan_cursor
#print axioms unwrap_eq
#print axioms word_index
#print axioms shift_rank
#print axioms source_shift
#print axioms loop_end
#print axioms loop_stop
#print axioms loop_step
#print axioms emitted_scan
#print axioms actual_entry
end Vesper.WasmTypeScan.Reader

namespace Vesper.WasmTypeScan
open Reader

def readWord (bytes : Array UInt8) (pos : UInt64) : UInt64 × UInt64 :=
  scan bytes 10 0 pos 0

def isRef (b : UInt8) : Prop := b=99 ∨ b=100
instance (b:UInt8) : Decidable (isRef b) := inferInstanceAs (Decidable (b=99 ∨ b=100))

def skipOne (bytes : Array UInt8) (pos : UInt64) : UInt64 :=
  if isRef (byteAt bytes pos) then (readWord bytes (pos+1)).2 else pos+1

def skipRows (bytes : Array UInt8) : Nat→UInt64→UInt64
  | 0, pos => pos
  | n+1, pos => skipRows bytes n (skipOne bytes pos)

def skipCount (bytes : Array UInt8) (pos : UInt64) : Nat :=
  (readWord bytes pos).1.toNat

def skipModel (bytes : Array UInt8) (pos : UInt64) : UInt64 :=
  skipRows bytes (skipCount bytes pos) (readWord bytes pos).2

theorem readWord_exact (fuel : Nat) (bytes : Array UInt8) (pos : UInt64) (h:54≤fuel) :
    «read_leb$fuel» (m := Option) fuel bytes pos=some (readWord bytes pos) := by
  have hf:fuel=(fuel-54)+54:=by omega
  rw [hf]
  exact actual_entry (fuel-54) bytes pos

theorem readWord_cursor (bytes : Array UInt8) (pos : UInt64) :
    ∃ used : Nat, 0<used ∧ used≤10 ∧ (readWord bytes pos).2=pos+UInt64.ofNat used := by
  obtain ⟨used,hb,hp,he⟩:=scan_cursor bytes 10 0 pos 0
  exact ⟨used,hp (by decide),hb,he⟩

theorem skipOne_cursor (bytes : Array UInt8) (pos : UInt64) :
    ∃ used : Nat, 0<used ∧ used≤11 ∧ skipOne bytes pos=pos+UInt64.ofNat used := by
  by_cases h:isRef (byteAt bytes pos)
  · obtain ⟨used,hl,hh,he⟩:=readWord_cursor bytes (pos+1)
    refine ⟨used+1,by omega,by omega,?_⟩
    rw [skipOne,ite_eq_left h,he,UInt64.ofNat_add]
    simp [UInt64.add_assoc,UInt64.add_comm]
  · exact ⟨1,by decide,by decide,by simp [skipOne,h]⟩

theorem skipRows_cursor (bytes : Array UInt8) (n : Nat) (pos : UInt64) :
    ∃ used : Nat, n≤used ∧ used≤11*n ∧ skipRows bytes n pos=pos+UInt64.ofNat used := by
  induction n generalizing pos with
  | zero => exact ⟨0,by omega,by omega,by simp [skipRows]⟩
  | succ n ih =>
    obtain ⟨k,klo,khi,ke⟩:=skipOne_cursor bytes pos
    obtain ⟨j,jlo,jhi,je⟩:=ih (skipOne bytes pos)
    refine ⟨j+k,by omega,by omega,?_⟩
    rw [skipRows,je,ke,UInt64.ofNat_add]
    simp [UInt64.add_assoc,UInt64.add_comm]

theorem skipModel_cursor (bytes : Array UInt8) (pos : UInt64) :
    ∃ used : Nat, 1+skipCount bytes pos≤used ∧ used≤10+11*skipCount bytes pos ∧
      skipModel bytes pos=pos+UInt64.ofNat used := by
  obtain ⟨k,klo,khi,ke⟩:=readWord_cursor bytes pos
  obtain ⟨j,jlo,jhi,je⟩:=skipRows_cursor bytes (skipCount bytes pos) (readWord bytes pos).2
  refine ⟨j+k,by omega,by omega,?_⟩
  rw [skipModel,je,ke,UInt64.ofNat_add]
  simp [UInt64.add_assoc,UInt64.add_comm]

theorem skipModel_no_wrap (bytes : Array UInt8) (pos : UInt64)
    (h:pos.toNat+10+11*skipCount bytes pos<M) :
    pos.toNat+1+skipCount bytes pos≤(skipModel bytes pos).toNat ∧
    (skipModel bytes pos).toNat≤pos.toNat+10+11*skipCount bytes pos := by
  obtain ⟨k,kl,kh,he⟩:=skipModel_cursor bytes pos
  rw [he,advance_rank _ _ (by omega)]
  omega

def forms (bytes : Array UInt8) : Nat→UInt64→Bool
  | 0, _ => false
  | n+1, pos =>
    if pos≥UInt64.ofNat bytes.size then false
    else if byteAt bytes pos=93 then true
    else if byteAt bytes pos≠96 then false
    else forms bytes n (skipModel bytes (skipModel bytes (pos+1)))

def boundedForms (bytes : Array UInt8) (limit : Nat) : Nat→UInt64→Prop
  | 0, _ => True
  | n+1, pos =>
    if pos≥UInt64.ofNat bytes.size then True
    else if byteAt bytes pos=93 then True
    else if byteAt bytes pos≠96 then True
    else let p:=pos+1
         let q:=skipModel bytes p
         skipCount bytes p≤limit ∧ skipCount bytes q≤limit ∧
           boundedForms bytes limit n (skipModel bytes q)

def firstSizePos (bytes : Array UInt8) : UInt64 := (readWord bytes 9).2

def firstCount (bytes : Array UInt8) : Nat :=
  (readWord bytes (firstSizePos bytes)).1.toNat

def firstFormPos (bytes : Array UInt8) : UInt64 :=
  (readWord bytes (firstSizePos bytes)).2

theorem index_rank64 (i : Nat) (hi:i<M) : (UInt64.ofNat i).toNat=i := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hi

theorem index_word (i : Nat) (bound : UInt64) (hi:i=bound.toNat) :
    UInt64.ofNat i=bound := by
  rw [←UInt64.toNat_inj,index_rank64 i (by rw [hi]; exact bound.toNat_lt),hi]

theorem index_before (i : Nat) (bound : UInt64) (hi:i<bound.toNat) :
    UInt64.ofNat i<bound := by
  rw [UInt64.lt_iff_toNat_lt,index_rank64 i (by change i<18446744073709551616; have hb:=bound.toNat_lt; omega)]
  exact hi

theorem skip_loop_exit (fuel : Nat) (bytes : Array UInt8) (bound pos : UInt64) :
    «$block_skip_value_types_1$fuel» (m := Option) (fuel+2) bound bound pos bytes=some ((),pos) := by
  simp [«$block_skip_value_types_1$fuel»]

theorem skip_loop_step (fuel i : Nat) (bound pos : UInt64) (bytes : Array UInt8)
    (hi:i<bound.toNat) (hf:54≤fuel) :
    «$block_skip_value_types_1$fuel» (m := Option) (fuel+7)
      (UInt64.ofNat i) bound pos bytes =
      «$block_skip_value_types_1$fuel» (m := Option) fuel
        (UInt64.ofNat (i+1)) bound (skipOne bytes pos) bytes := by
  have hidx:=index_before i bound hi
  have hre:=readWord_exact (fuel+2) bytes (pos+1) (by omega)
  by_cases h100:byteAt bytes pos=100 <;> by_cases h99:byteAt bytes pos=99 <;>
    simp [byteAt] at h100 h99 <;>
    simp [«$block_skip_value_types_1$fuel»,«$block_skip_value_types_2$fuel»,«$block_skip_value_types_4$fuel»,
      «$block_skip_value_types_5$fuel»,«$block_skip_value_types_6$fuel»,«$block_skip_value_types_7$fuel»,
      «$block_skip_value_types_8$fuel»,«$block_skip_value_types_9$fuel»,«$block_skip_value_types_10$fuel»,
      hidx,unwrap_eq,byteAt,h100,h99,hre,skipOne,isRef,UInt64.ofNat_add]

theorem skip_loop (bytes : Array UInt8) (n extra i : Nat) (bound pos : UInt64)
    (hi:i+n=bound.toNat) :
    «$block_skip_value_types_1$fuel» (m := Option) (extra+7*n+54)
      (UInt64.ofNat i) bound pos bytes=some ((),skipRows bytes n pos) := by
  induction n generalizing i pos with
  | zero =>
    rw [index_word i bound (by omega)]
    simpa [skipRows] using skip_loop_exit (extra+52) bytes bound pos
  | succ n ih =>
    rw [show extra+7*(n+1)+54=(extra+7*n+54)+7 by omega,
      skip_loop_step _ _ _ _ _ (by omega) (by omega),ih (i+1) _ (by omega)]
    rfl

theorem skip_exact (bytes : Array UInt8) (pos : UInt64) (extra : Nat) :
    «skip_value_types$fuel» (m := Option) (extra+7*skipCount bytes pos+56) bytes pos=
      some ((),skipModel bytes pos) := by
  rw [show extra+7*skipCount bytes pos+56=(extra+7*skipCount bytes pos+54)+2 by omega]
  have hread:=readWord_exact (extra+7*skipCount bytes pos+54) bytes pos (by omega)
  simp [«skip_value_types$fuel»,hread]
  exact skip_loop bytes (skipCount bytes pos) extra 0 (readWord bytes pos).1 (readWord bytes pos).2 (by simp [skipCount])

theorem skip_exact_bound (bytes : Array UInt8) (pos : UInt64) (fuel : Nat)
    (h:7*skipCount bytes pos+56≤fuel) :
    «skip_value_types$fuel» (m := Option) fuel bytes pos=some ((),skipModel bytes pos) := by
  have he:=skip_exact bytes pos (fuel-(7*skipCount bytes pos+56))
  rw [show fuel-(7*skipCount bytes pos+56)+7*skipCount bytes pos+56=fuel by omega] at he
  exact he

theorem forms_exit (fuel : Nat) (bytes : Array UInt8) (bound pos : UInt64) :
    «$block_module_declares_continuations_9$fuel» (m := Option) (fuel+2)
      bound bound pos bytes=some false := by
  simp [«$block_module_declares_continuations_9$fuel»]

theorem forms_eof (fuel i : Nat) (bound pos : UInt64) (bytes : Array UInt8)
    (hi:i<bound.toNat) (heof:pos≥UInt64.ofNat bytes.size) :
    «$block_module_declares_continuations_9$fuel» (m := Option) (fuel+9)
      (UInt64.ofNat i) bound pos bytes=some false := by
  have hidx:=index_before i bound hi
  simp [«$block_module_declares_continuations_9$fuel»,«$block_module_declares_continuations_10$fuel»,hidx,heof]

theorem forms_cont (fuel i : Nat) (bound pos : UInt64) (bytes : Array UInt8)
    (hi:i<bound.toNat) (heof:¬pos≥UInt64.ofNat bytes.size)
    (hcont:byteAt bytes pos=93) :
    «$block_module_declares_continuations_9$fuel» (m := Option) (fuel+9)
      (UInt64.ofNat i) bound pos bytes=some true := by
  have hidx:=index_before i bound hi
  unfold byteAt at hcont
  simp [«$block_module_declares_continuations_9$fuel»,«$block_module_declares_continuations_10$fuel»,
    «$block_module_declares_continuations_13$fuel»,«$block_module_declares_continuations_14$fuel»,hidx,heof,unwrap_eq,hcont]

theorem forms_invalid (fuel i : Nat) (bound pos : UInt64) (bytes : Array UInt8)
    (hi:i<bound.toNat) (heof:¬pos≥UInt64.ofNat bytes.size)
    (hcont:byteAt bytes pos≠93) (hfunc:byteAt bytes pos≠96) :
    «$block_module_declares_continuations_9$fuel» (m := Option) (fuel+9)
      (UInt64.ofNat i) bound pos bytes=some false := by
  have hidx:=index_before i bound hi
  unfold byteAt at hcont hfunc
  simp [«$block_module_declares_continuations_9$fuel»,«$block_module_declares_continuations_10$fuel»,
    «$block_module_declares_continuations_13$fuel»,«$block_module_declares_continuations_14$fuel»,
    «$block_module_declares_continuations_17$fuel»,«$block_module_declares_continuations_18$fuel»,
    hidx,heof,unwrap_eq,hcont,hfunc]

theorem forms_step (fuel i limit : Nat) (bound pos : UInt64) (bytes : Array UInt8)
    (hi:i<bound.toNat) (heof:¬pos≥UInt64.ofNat bytes.size)
    (hfunc:byteAt bytes pos=96) (hf:7*limit+56≤fuel)
    (hpar:skipCount bytes (pos+1)≤limit)
    (hres:skipCount bytes (skipModel bytes (pos+1))≤limit) :
    «$block_module_declares_continuations_9$fuel» (m := Option) (fuel+9)
      (UInt64.ofNat i) bound pos bytes=
      «$block_module_declares_continuations_9$fuel» (m := Option) fuel
      (UInt64.ofNat (i+1)) bound (skipModel bytes (skipModel bytes (pos+1))) bytes := by
  have hidx:=index_before i bound hi
  have hp:=skip_exact_bound bytes (pos+1) (fuel+1) (by omega)
  have hr:=skip_exact_bound bytes (skipModel bytes (pos+1)) (fuel+1) (by omega)
  unfold byteAt at hfunc
  simp [«$block_module_declares_continuations_9$fuel»,«$block_module_declares_continuations_10$fuel»,
    «$block_module_declares_continuations_13$fuel»,«$block_module_declares_continuations_14$fuel»,
    «$block_module_declares_continuations_17$fuel»,«$block_module_declares_continuations_18$fuel»,
    «$block_module_declares_continuations_21$fuel»,«$block_module_declares_continuations_22$fuel»,
    «$block_module_declares_continuations_24$fuel»,hidx,heof,unwrap_eq,hfunc,hp,hr,UInt64.ofNat_add]

theorem forms_loop (bytes : Array UInt8) (n extra i limit : Nat) (bound pos : UInt64)
    (hi:i+n=bound.toNat) (hbounded:boundedForms bytes limit n pos) :
    «$block_module_declares_continuations_9$fuel» (m := Option) (extra+9*n+7*limit+56)
        (UInt64.ofNat i) bound pos bytes = some (forms bytes n pos) := by
  induction n generalizing i pos with
  | zero =>
    rw [index_word i bound (by omega)]
    simpa [forms] using forms_exit (extra+7*limit+54) bytes bound pos
  | succ n ih =>
    rw [show extra+9*(n+1)+7*limit+56=(extra+9*n+7*limit+56)+9 by omega]
    by_cases heof:pos≥UInt64.ofNat bytes.size
    · rw [forms_eof _ _ _ _ _ (by omega) heof]
      simp [forms,heof]
    · by_cases hcont:byteAt bytes pos=93
      · rw [forms_cont _ _ _ _ _ (by omega) heof hcont]
        simp [forms,heof,hcont]
      · by_cases hfunc:byteAt bytes pos=96
        · simp [boundedForms,heof,hcont,hfunc] at hbounded
          rw [forms_step _ _ limit _ _ _ (by omega) heof hfunc (by omega) hbounded.1 hbounded.2.1,
            ih (i+1) _ (by omega) hbounded.2.2]
          simp [forms,heof,hcont,hfunc]
        · rw [forms_invalid _ _ _ _ _ (by omega) heof hcont hfunc]
          simp [forms,heof,hcont,hfunc]

theorem first_type_section (bytes : Array UInt8) (extra limit : Nat)
    (hbytes:(8:UInt64)<UInt64.ofNat bytes.size)
    (htype:byteAt bytes 8=1)
    (hbounded:boundedForms bytes limit (firstCount bytes) (firstFormPos bytes)) :
    «module_declares_continuations$fuel» (m := Option) (extra+9*firstCount bytes+7*limit+61) bytes =
      some (forms bytes (firstCount bytes) (firstFormPos bytes)) := by
  let fuel:=extra+9*firstCount bytes+7*limit+56
  rw [show extra+9*firstCount bytes+7*limit+61=fuel+5 by rfl]
  have hs:=readWord_exact (fuel+1) bytes 9 (by dsimp [fuel]; omega)
  have hc:=readWord_exact fuel bytes (firstSizePos bytes) (by dsimp [fuel]; omega)
  unfold byteAt at htype
  simp at htype
  unfold firstSizePos at hc
  simp [«module_declares_continuations$fuel»,«$block_module_declares_continuations_1$fuel»,
    «$block_module_declares_continuations_3$fuel»,hbytes,htype,unwrap_eq,hs,firstSizePos,hc]
  exact forms_loop bytes (firstCount bytes) extra 0 limit (readWord bytes (firstSizePos bytes)).1 (firstFormPos bytes) (by simp [firstCount]) hbounded

theorem skip_actual_no_wrap (bytes : Array UInt8) (pos : UInt64) (fuel : Nat)
    (hf:7*skipCount bytes pos+56≤fuel) (h:pos.toNat+10+11*skipCount bytes pos<M) :
    ∃ next : UInt64,
      «skip_value_types$fuel» (m := Option) fuel bytes pos=some ((),next) ∧
      pos.toNat+1+skipCount bytes pos≤next.toNat ∧
      next.toNat≤pos.toNat+10+11*skipCount bytes pos := by
  obtain ⟨lo,hi⟩:=skipModel_no_wrap bytes pos h
  exact ⟨skipModel bytes pos,skip_exact_bound bytes pos fuel hf,lo,hi⟩


example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,0,55] 2=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,127,55] 2=some ((),4) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,127,55] 2=some ((),4) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,127,55] 2=some ((),4) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,99,0,55] 2=some ((),5) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,99,128,1,55] 2=some ((),6) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,99,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),14) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,100,0,55] 2=some ((),5) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,100,128,1,55] 2=some ((),6) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,1,100,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),14) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,127,127,55] 2=some ((),5) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,127,127,55] 2=some ((),5) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,127,127,55] 2=some ((),5) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,99,0,99,0,55] 2=some ((),7) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,99,128,1,99,128,1,55] 2=some ((),9) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),25) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,100,0,100,0,55] 2=some ((),7) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,100,128,1,100,128,1,55] 2=some ((),9) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,2,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),25) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,127,127,127,55] 2=some ((),6) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,127,127,127,55] 2=some ((),6) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,127,127,127,55] 2=some ((),6) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,99,0,99,0,99,0,55] 2=some ((),9) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,99,128,1,99,128,1,99,128,1,55] 2=some ((),12) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),36) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,100,0,100,0,100,0,55] 2=some ((),9) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,100,128,1,100,128,1,100,128,1,55] 2=some ((),12) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,3,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),36) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,127,127,127,127,127,55] 2=some ((),8) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,127,127,127,127,127,55] 2=some ((),8) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,127,127,127,127,127,55] 2=some ((),8) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,99,0,99,0,99,0,99,0,99,0,55] 2=some ((),13) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,99,128,1,99,128,1,99,128,1,99,128,1,99,128,1,55] 2=some ((),18) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),58) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,100,0,100,0,100,0,100,0,100,0,55] 2=some ((),13) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,100,128,1,100,128,1,100,128,1,100,128,1,100,128,1,55] 2=some ((),18) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,5,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),58) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,127,127,127,127,127,127,127,127,55] 2=some ((),11) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,127,127,127,127,127,127,127,127,55] 2=some ((),11) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,127,127,127,127,127,127,127,127,55] 2=some ((),11) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,99,0,99,0,99,0,99,0,99,0,99,0,99,0,99,0,55] 2=some ((),19) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,99,128,1,99,128,1,99,128,1,99,128,1,99,128,1,99,128,1,99,128,1,99,128,1,55] 2=some ((),27) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,99,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),91) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,100,0,100,0,100,0,100,0,100,0,100,0,100,0,100,0,55] 2=some ((),19) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,100,128,1,100,128,1,100,128,1,100,128,1,100,128,1,100,128,1,100,128,1,100,128,1,55] 2=some ((),27) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[17,42,8,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,100,255,255,255,255,255,255,255,255,255,1,55] 2=some ((),91) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[] 0=some ((),1) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[1,99] 0=some ((),3) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[2,99,128] 0=some ((),5) := by decide
example : «skip_value_types$fuel» (m := Option) 1000 #[] 18446744073709551615=some ((),0) := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,2,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,2,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,4,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,5,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,5,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,5,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,6,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,8,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,8,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,8,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,127,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,255,255,255,255,255,255,255,255,255,1,9,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide

example : «skip_value_types$fuel» (m := Option) 61 #[1,100,255,255,255,255,255,255,255,255,255,255] 0=some ((),12) := by decide
example : «skip_value_types$fuel» (m := Option) 60 #[1,100,255,255,255,255,255,255,255,255,255,255] 0=none := by decide
example : «module_declares_continuations$fuel» (m := Option) 11 #[0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 10 #[0,0,0,0,0,0,0,0,1,0,1,93]=none := by decide
example : «module_declares_continuations$fuel» (m := Option) 21 #[0,0,0,0,0,0,0,0,1,0,2,96,0,0,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 20 #[0,0,0,0,0,0,0,0,1,0,2,96,0,0,93]=none := by decide

#print axioms skip_actual_no_wrap
#print axioms readWord_exact
#print axioms readWord_cursor
#print axioms skipOne_cursor
#print axioms skipRows_cursor
#print axioms skipModel_cursor
#print axioms skipModel_no_wrap
#print axioms index_rank64
#print axioms index_word
#print axioms index_before
#print axioms skip_loop_exit
#print axioms skip_loop_step
#print axioms skip_loop
#print axioms skip_exact
#print axioms skip_exact_bound
#print axioms forms_exit
#print axioms forms_eof
#print axioms forms_cont
#print axioms forms_invalid
#print axioms forms_step
#print axioms forms_loop
#print axioms first_type_section

end Vesper.WasmTypeScan
