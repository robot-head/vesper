import ArenaPartialDescriptor

namespace VesperAdmissionBridge
open Vesper.Metatheory.Places (Ty Sh Place Root Mu Pcg FrameOK Prog StackOK rd VT VS VSL)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- The existing typed frame invariant supports recovering a full
-- capability from the actual fully initialized value, even when the
-- enclosing value is partially moved. This is a converse to rd_ok.
theorem vs_full_converse {v : RuntimeVal} {s : Sh} {t : Ty}
    (agree : VS v s) (typed : VT v t) : s.full?=some t := by
  induction s generalizing v t with
  | full ty =>
    have a : VT v ty := by simpa using agree
    have same:=Vesper.Metatheory.Places.vt_unique a typed
    simp [Sh.full?,same]
  | moved ty =>
    have empty : v=.undef := by simpa using agree
    subst v
    exact False.elim (Vesper.Metatheory.Places.vt_not_undef typed)
  | pair a b ihA ihB =>
    cases v <;> simp [VS] at agree
    rename_i lv rv
    cases t <;> simp [VT] at typed
    rename_i lt rt
    simp [Sh.full?,ihA agree.1 typed.1,ihB agree.2 typed.2]

theorem vs_project_converse {v : RuntimeVal} {s : Sh} {t : Ty} {path : BinaryPath}
    (agree : VS v s) (typed : VT (v.at path) t) :
    ∃ target : Sh, s.at path=some target ∧ target.full?=some t := by
  induction path generalizing v s t with
  | nil => exact ⟨s,by simp,vs_full_converse agree (by simpa using typed)⟩
  | cons b path ih =>
    cases s with
    | moved ty =>
      have empty : v=.undef := by simpa using agree
      subst v
      rw [Vesper.Metatheory.Places.undef_at] at typed
      exact False.elim (Vesper.Metatheory.Places.vt_not_undef typed)
    | full ty =>
      cases ty <;> cases v <;>
        simp [VS,VT,Vesper.Metatheory.Places.Val.at] at agree typed
      all_goals try (exact False.elim (Vesper.Metatheory.Places.vt_not_undef typed))
      cases b
      · simpa [Sh.at,Vesper.Metatheory.Places.Val.at] using
          (ih (s:=.full _) (by simpa using agree.1) (by simpa [Vesper.Metatheory.Places.Val.at] using typed))
      · simpa [Sh.at,Vesper.Metatheory.Places.Val.at] using
          (ih (s:=.full _) (by simpa using agree.2) (by simpa [Vesper.Metatheory.Places.Val.at] using typed))
    | pair left right =>
      cases v <;> simp [VS] at agree
      cases b
      · simpa [Sh.at] using ih agree.1 (by simpa [Vesper.Metatheory.Places.Val.at] using typed)
      · simpa [Sh.at] using ih agree.2 (by simpa [Vesper.Metatheory.Places.Val.at] using typed)

theorem mapped_typed_path_exists {p : BinaryPath} {value : RuntimeVal} {root : Ty}
    (typed : VT value root) (valid : Vesper.Metatheory.Places.ValidP value p) :
    ∃ field : Ty, root.at p = some field := by
  induction p generalizing value root with
  | nil => exact ⟨root,by simp⟩
  | cons b tail ih =>
    cases value <;> cases root <;> cases b <;>
      simp [VT,Vesper.Metatheory.Places.ValidP,Ty.at] at typed valid ⊢
    · exact ih typed.1 valid
    · exact ih typed.2 valid

theorem model_read_converse {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (frame : FrameOK P pre pre.length fr G) {q : Place} {t : Ty}
    (typed : VT (rd pre fr q) t) : G.read q=some t := by
  rcases q with ⟨x|b,path⟩
  · cases entry : G.own[x]? with
    | none =>
      have bound : G.own.length≤x := List.getElem?_eq_none_iff.mp entry
      have ownNone : fr.own[x]?=none :=
        List.getElem?_eq_none_iff.mpr (by rw [Vesper.Metatheory.Places.vsl_len frame.vals]; exact bound)
      simp only [rd,Vesper.Metatheory.Places.Frame.get,ownNone,Option.getD_none,Vesper.Metatheory.Places.undef_at] at typed
      exact False.elim (Vesper.Metatheory.Places.vt_not_undef typed)
    | some shape =>
      obtain ⟨v,found,agree⟩:=Vesper.Metatheory.Places.vsl_get frame.vals entry
      have selected : VT (v.at path) t := by simpa [rd,Vesper.Metatheory.Places.frame_get_of found] using typed
      obtain ⟨target,atTarget,full⟩:=vs_project_converse agree selected
      simp [Pcg.read,entry,atTarget,full]
  · cases entry : G.slots[b]? with
    | none =>
      have bound : G.slots.length≤b := List.getElem?_eq_none_iff.mp entry
      have slotNone : fr.slots[b]?=none :=
        List.getElem?_eq_none_iff.mpr (by rw [Vesper.Metatheory.Places.slotsOK_len frame.slots]; exact bound)
      simp only [rd,slotNone] at typed
      exact False.elim (Vesper.Metatheory.Places.vt_not_undef typed)
    | some mt =>
      obtain ⟨loc,found,mode,older,baseTyped⟩:=Vesper.Metatheory.Places.slotsOK_get frame.slots entry
      have selected : VT (((Vesper.Metatheory.Places.stGet pre loc.pos loc.x).at loc.path).at path) t := by
        simpa [rd,found,Vesper.Metatheory.Places.at_append] using typed
      have valid:=Vesper.Metatheory.Places.valid_of_vt_at selected
      obtain ⟨field,atField⟩:=mapped_typed_path_exists baseTyped valid
      have eq:=Vesper.Metatheory.Places.vt_unique (Vesper.Metatheory.Places.vt_at baseTyped atField) selected
      subst field
      simp [Pcg.read,entry,atField]

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.vs_full_converse
#print axioms VesperAdmissionBridge.vs_project_converse
#print axioms VesperAdmissionBridge.model_read_converse

#print axioms VesperAdmissionBridge.mapped_typed_path_exists
