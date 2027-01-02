import WasmOuterScanExtract
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace Vesper.WasmOuterScan.Reader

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
end Vesper.WasmOuterScan.Reader

namespace Vesper.WasmOuterScan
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


-- Actual internal outer section header: the decoded size starts immediately
-- after the section ID; its cursor plus its value is the next section.
def sectionSizeRead (bytes : Array UInt8) (pos : UInt64) : UInt64 × UInt64 :=
  readWord bytes (pos+1)

def sectionEnd (bytes : Array UInt8) (pos : UInt64) : UInt64 :=
  (sectionSizeRead bytes pos).2+(sectionSizeRead bytes pos).1

def typeCountAt (bytes : Array UInt8) (pos : UInt64) : Nat :=
  (readWord bytes (sectionSizeRead bytes pos).2).1.toNat

def typePosAt (bytes : Array UInt8) (pos : UInt64) : UInt64 :=
  (readWord bytes (sectionSizeRead bytes pos).2).2

def lengthWord (bytes : Array UInt8) : UInt64 := UInt64.ofNat bytes.size

theorem section_end_rank (bytes : Array UInt8) (pos : UInt64)
    (h:pos.toNat+11+(sectionSizeRead bytes pos).1.toNat<M) :
    ∃ used : Nat, 0<used ∧ used≤10 ∧
      (sectionEnd bytes pos).toNat=pos.toNat+1+used+(sectionSizeRead bytes pos).1.toNat := by
  obtain ⟨used,hlo,hhi,he⟩:=readWord_cursor bytes (pos+1)
  have hp:(pos+1).toNat=pos.toNat+1:=by simpa using advance_rank pos 1 (by omega)
  have hcursor: (sectionSizeRead bytes pos).2.toNat=pos.toNat+1+used:=by
    change (readWord bytes (pos+1)).2.toNat=_
    rw [he,advance_rank _ _ (by rw [hp]; omega),hp]
  refine ⟨used,hlo,hhi,?_⟩
  unfold sectionEnd
  change pos.toNat+11+(sectionSizeRead bytes pos).1.toNat<18446744073709551616 at h
  rw [UInt64.toNat_add,hcursor,Nat.mod_eq_of_lt (by omega)]

theorem section_progress (bytes : Array UInt8) (pos : UInt64)
    (h:pos.toNat+11+(sectionSizeRead bytes pos).1.toNat<M) :
    pos<sectionEnd bytes pos := by
  obtain ⟨used,hlo,hhi,he⟩:=section_end_rank bytes pos h
  rw [UInt64.lt_iff_toNat_lt,he]
  omega

def outerModel (bytes : Array UInt8) : Nat→UInt64→Bool
  | 0, pos =>
    if pos≥lengthWord bytes then false
    else if byteAt bytes pos=1 then forms bytes (typeCountAt bytes pos) (typePosAt bytes pos)
    else false
  | n+1, pos =>
    if pos≥lengthWord bytes then false
    else if byteAt bytes pos=1 then forms bytes (typeCountAt bytes pos) (typePosAt bytes pos)
    else outerModel bytes n (sectionEnd bytes pos)

def boundedOuter (bytes : Array UInt8) (typeLimit rowLimit : Nat) : Nat→UInt64→Prop
  | 0, pos =>
    if pos≥lengthWord bytes then True
    else if byteAt bytes pos=1 then
      typeCountAt bytes pos≤typeLimit ∧ boundedForms bytes rowLimit (typeCountAt bytes pos) (typePosAt bytes pos)
    else False
  | n+1, pos =>
    if pos≥lengthWord bytes then True
    else if byteAt bytes pos=1 then
      typeCountAt bytes pos≤typeLimit ∧ boundedForms bytes rowLimit (typeCountAt bytes pos) (typePosAt bytes pos)
    else pos<sectionEnd bytes pos ∧ sectionEnd bytes pos≤lengthWord bytes ∧
      boundedOuter bytes typeLimit rowLimit n (sectionEnd bytes pos)

def hops (bytes : Array UInt8) : Nat→UInt64→Nat
  | 0, _ => 0
  | n+1, pos =>
    if pos≥lengthWord bytes ∨ byteAt bytes pos=1 then 0
    else 1+hops bytes n (sectionEnd bytes pos)

theorem bounded_hops (bytes : Array UInt8) (n tlimit rlimit : Nat) (pos : UInt64)
    (hb:boundedOuter bytes tlimit rlimit n pos) :
    hops bytes n pos≤n ∧ hops bytes n pos≤(lengthWord bytes).toNat-pos.toNat := by
  induction n generalizing pos with
  | zero => simp [hops]
  | succ n ih =>
    by_cases heof:pos≥lengthWord bytes
    · simp [hops,heof]
    · by_cases htype:byteAt bytes pos=1
      · simp [hops,htype]
      · simp [boundedOuter,heof,htype] at hb
        have h:=ih (sectionEnd bytes pos) hb.2.2
        have hprogress:=UInt64.lt_iff_toNat_lt.mp hb.1
        have hend:=UInt64.le_iff_toNat_le.mp hb.2.1
        simp only [hops,heof,htype,or_self,ite_false]
        omega

theorem forms_bound (bytes : Array UInt8) (fuel limit : Nat) (count pos : UInt64)
    (hf:9*count.toNat+7*limit+56≤fuel)
    (hb:boundedForms bytes limit count.toNat pos) :
    «$block_module_declares_continuations_9$fuel» (m := Option) fuel 0 count pos bytes=
      some (forms bytes count.toNat pos) := by
  have he:=forms_loop bytes count.toNat (fuel-(9*count.toNat+7*limit+56)) 0 limit count pos (by omega) hb
  rw [show fuel-(9*count.toNat+7*limit+56)+9*count.toNat+7*limit+56=fuel by omega] at he
  exact he

theorem outer_eof (fuel : Nat) (bytes : Array UInt8) (pos : UInt64)
    (heof:pos≥lengthWord bytes) :
    «$block_module_declares_continuations_1$fuel» (m := Option) (fuel+3) pos bytes=some false := by
  have hn:¬pos<UInt64.ofNat bytes.size:=by
    intro hh
    have h1:=UInt64.lt_iff_toNat_lt.mp hh
    have h2:=UInt64.le_iff_toNat_le.mp heof
    unfold lengthWord at h2
    omega
  simp [«$block_module_declares_continuations_1$fuel»,hn]

theorem outer_type (fuel typeLimit rowLimit : Nat) (bytes : Array UInt8) (pos : UInt64)
    (hpos:pos<lengthWord bytes) (htype:byteAt bytes pos=1)
    (hf:9*typeLimit+7*rowLimit+56≤fuel)
    (hc:typeCountAt bytes pos≤typeLimit)
    (hb:boundedForms bytes rowLimit (typeCountAt bytes pos) (typePosAt bytes pos)) :
    «$block_module_declares_continuations_1$fuel» (m := Option) (fuel+3) pos bytes=
      some (forms bytes (typeCountAt bytes pos) (typePosAt bytes pos)) := by
  have hs:=readWord_exact (fuel+1) bytes (pos+1) (by omega)
  have hread:=readWord_exact fuel bytes (sectionSizeRead bytes pos).2 (by omega)
  have hforms:=forms_bound bytes fuel rowLimit
    (readWord bytes (sectionSizeRead bytes pos).2).1 (typePosAt bytes pos)
    (by change 9*typeCountAt bytes pos+7*rowLimit+56≤fuel; omega) hb
  unfold lengthWord at hpos
  unfold byteAt at htype
  unfold sectionSizeRead at hread
  simp [typePosAt,typeCountAt,sectionSizeRead] at hforms
  simp [«$block_module_declares_continuations_1$fuel»,«$block_module_declares_continuations_3$fuel»,
    hpos,htype,unwrap_eq,hs,hread,sectionSizeRead,typePosAt,typeCountAt]
  exact hforms

theorem outer_step (fuel : Nat) (bytes : Array UInt8) (pos : UInt64)
    (hpos:pos<lengthWord bytes) (hnon:byteAt bytes pos≠1) (hf:54≤fuel) :
    «$block_module_declares_continuations_1$fuel» (m := Option) (fuel+5) pos bytes=
      «$block_module_declares_continuations_1$fuel» (m := Option) fuel (sectionEnd bytes pos) bytes := by
  have hs:=readWord_exact (fuel+3) bytes (pos+1) (by omega)
  unfold lengthWord at hpos
  unfold byteAt at hnon
  simp [«$block_module_declares_continuations_1$fuel»,«$block_module_declares_continuations_3$fuel»,
    «$block_module_declares_continuations_7$fuel»,«$block_module_declares_continuations_8$fuel»,
    «$block_module_declares_continuations_5$fuel»,hpos,hnon,unwrap_eq,hs,sectionEnd,sectionSizeRead]

theorem outer_loop (bytes : Array UInt8) (n extra typeLimit rowLimit : Nat) (pos : UInt64)
    (hbounded:boundedOuter bytes typeLimit rowLimit n pos) :
    «$block_module_declares_continuations_1$fuel» (m := Option) (extra+5*n+9*typeLimit+7*rowLimit+59)
      pos bytes=some (outerModel bytes n pos) := by
  induction n generalizing pos with
  | zero =>
    rw [show extra+5*0+9*typeLimit+7*rowLimit+59=(extra+9*typeLimit+7*rowLimit+56)+3 by omega]
    by_cases heof:pos≥lengthWord bytes
    · rw [outer_eof _ _ _ heof]
      simp [outerModel,heof]
    · by_cases htype:byteAt bytes pos=1
      · simp [boundedOuter,heof,htype] at hbounded
        have hpos:pos<lengthWord bytes:=by
          apply UInt64.lt_iff_toNat_lt.mpr
          have hn:¬(lengthWord bytes).toNat≤pos.toNat:=fun hh=>heof (UInt64.le_iff_toNat_le.mpr hh)
          omega
        rw [outer_type _ typeLimit rowLimit _ _ hpos htype (by omega) hbounded.1 hbounded.2]
        simp [outerModel,heof,htype]
      · simp [boundedOuter,heof,htype] at hbounded
  | succ n ih =>
    by_cases heof:pos≥lengthWord bytes
    · rw [show extra+5*(n+1)+9*typeLimit+7*rowLimit+59=(extra+5*(n+1)+9*typeLimit+7*rowLimit+56)+3 by omega,
        outer_eof _ _ _ heof]
      simp [outerModel,heof]
    · have hpos:pos<lengthWord bytes:=by
          apply UInt64.lt_iff_toNat_lt.mpr
          have hn:¬(lengthWord bytes).toNat≤pos.toNat:=fun hh=>heof (UInt64.le_iff_toNat_le.mpr hh)
          omega
      by_cases htype:byteAt bytes pos=1
      · simp [boundedOuter,heof,htype] at hbounded
        rw [show extra+5*(n+1)+9*typeLimit+7*rowLimit+59=(extra+5*(n+1)+9*typeLimit+7*rowLimit+56)+3 by omega,
            outer_type _ typeLimit rowLimit _ _ hpos htype (by omega) hbounded.1 hbounded.2]
        simp [outerModel,heof,htype]
      · simp [boundedOuter,heof,htype] at hbounded
        rw [show extra+5*(n+1)+9*typeLimit+7*rowLimit+59=(extra+5*n+9*typeLimit+7*rowLimit+59)+5 by omega,
            outer_step _ _ _ hpos htype (by omega),ih (sectionEnd bytes pos) hbounded.2.2]
        simp [outerModel,heof,htype]

theorem actual_outer (bytes : Array UInt8) (n extra typeLimit rowLimit : Nat)
    (hbounded:boundedOuter bytes typeLimit rowLimit n 8) :
    «module_declares_continuations$fuel» (m := Option) (extra+5*n+9*typeLimit+7*rowLimit+61) bytes=
      some (outerModel bytes n 8) := by
  rw [show extra+5*n+9*typeLimit+7*rowLimit+61=(extra+5*n+9*typeLimit+7*rowLimit+59)+2 by omega]
  simp [«module_declares_continuations$fuel»]
  exact outer_loop bytes n extra typeLimit rowLimit 8 hbounded


theorem actual_outer_progress (bytes : Array UInt8) (n extra typeLimit rowLimit : Nat)
    (hbounded:boundedOuter bytes typeLimit rowLimit n 8) :
    «module_declares_continuations$fuel» (m := Option) (extra+5*n+9*typeLimit+7*rowLimit+61) bytes=
      some (outerModel bytes n 8) ∧
    hops bytes n 8≤n ∧ hops bytes n 8≤(lengthWord bytes).toNat-8 := by
  exact ⟨actual_outer bytes n extra typeLimit rowLimit hbounded, bounded_hops bytes n typeLimit rowLimit 8 hbounded⟩


example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,1,0,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,1,0,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,3,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,2,96,1,99,128,1,1,100,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,2,96,1,99,128,1,1,100,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,2,96,1,99,128,1,1,100,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,1,96,1,99,128,1,1,100,1]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100,0,4,93,96,99,100]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,1,127]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,1,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 1000 #[0,0,0,0,0,0,0,0,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,0,129,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128]=some false := by decide

example : «module_declares_continuations$fuel» (m := Option) 10 #[0,0,0,0,0,0,0,0,0,0]=some false := by decide
example : «module_declares_continuations$fuel» (m := Option) 9 #[0,0,0,0,0,0,0,0,0,0]=none := by decide
example : «module_declares_continuations$fuel» (m := Option) 16 #[0,0,0,0,0,0,0,0,0,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 15 #[0,0,0,0,0,0,0,0,0,0,1,0,1,93]=none := by decide
example : «module_declares_continuations$fuel» (m := Option) 21 #[0,0,0,0,0,0,0,0,0,0,2,0,1,0,1,93]=some true := by decide
example : «module_declares_continuations$fuel» (m := Option) 20 #[0,0,0,0,0,0,0,0,0,0,2,0,1,0,1,93]=none := by decide

#print axioms actual_outer_progress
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
#print axioms skip_actual_no_wrap
#print axioms section_end_rank
#print axioms section_progress
#print axioms bounded_hops
#print axioms forms_bound
#print axioms outer_eof
#print axioms outer_type
#print axioms outer_step
#print axioms outer_loop
#print axioms actual_outer
end Vesper.WasmOuterScan
