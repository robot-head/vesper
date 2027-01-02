import SoundLoops
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

theorem admission_inner_advance (j k bound pi : UInt64) (param : ParamSig) (path : Array UInt32)
    (ck out : SoundCk) (p : Projections) (f : Nat) (lt : j < k)
    (pathEq : path = admissionPath p pi k.toNat)
    (fit : ∀ i : Nat, (admissionPath p pi i).size < 2^64)
    (h : «$block_declaration_admission_28$fuel» (m := Option) f j k k bound pi param path ck p = some (true,out)) :
    PathSeparated p pi j.toNat k.toNat ∧
    ∃ g < f, «$block_declaration_admission_28$fuel» (m := Option) g (j+1) k k bound pi param path ck p = some (true,out) := by
  cases f with
  | zero => simp [«$block_declaration_admission_28$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«$block_declaration_admission_28$fuel»] at h
    simp only [lt,decide_true,ite_true] at h
    cases f with
    | zero => simp [«$block_declaration_admission_29$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_declaration_admission_29$fuel»] at h
      cases hj : «declared_path$fuel» (m := Option) f p pi j with
      | none => simp [hj] at h
      | some earlier =>
        simp only [hj] at h
        have e : earlier = admissionPath p pi j.toNat := by
          simpa [admissionPath] using admission_path_success p pi j earlier f hj
        change (do let ov ← «overlaps$fuel» (m := Option) f path earlier; if ov then «$block_declaration_admission_31$fuel» (m := Option) f ck else «$block_declaration_admission_32$fuel» (m := Option) f j k k bound pi param path ck p) = _ at h
        cases ho : «overlaps$fuel» (m := Option) f path earlier with
        | none => simp [ho] at h
        | some ov =>
          simp only [ho] at h
          cases ov
          · change «$block_declaration_admission_32$fuel» (m := Option) f j k k bound pi param path ck p = _ at h
            have sep := admission_row_compare p pi j k path earlier f pathEq e
              (by simpa [pathEq] using fit k.toNat) (by simpa [e] using fit j.toNat) ho
            cases f with
            | zero => simp [«$block_declaration_admission_32$fuel»,VesperDiverge.diverge] at h
            | succ f =>
              rw [«$block_declaration_admission_32$fuel»] at h
              cases f with
              | zero => simp [«$block_declaration_admission_33$fuel»,VesperDiverge.diverge] at h
              | succ f =>
                rw [«$block_declaration_admission_33$fuel»] at h
                cases f with
                | zero => simp [«$block_declaration_admission_35$fuel»,VesperDiverge.diverge] at h
                | succ f =>
                  rw [«$block_declaration_admission_35$fuel»] at h
                  exact ⟨sep,f,by omega,h⟩
          · change «$block_declaration_admission_31$fuel» (m := Option) f ck = _ at h
            cases f <;> simp [«$block_declaration_admission_31$fuel»,VesperDiverge.diverge] at h

theorem admission_inner_done (j k bound pi : UInt64) (param : ParamSig) (path : Array UInt32)
    (ck out : SoundCk) (p : Projections) (f : Nat) (lt : ¬ j < k)
    (h : «$block_declaration_admission_28$fuel» (m := Option) f j k k bound pi param path ck p = some (true,out)) :
    ∃ g < f, «$block_declaration_admission_5$fuel» (m := Option) g (k+1) bound pi param ck p = some (true,out) := by
  cases f with
  | zero => simp [«$block_declaration_admission_28$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«$block_declaration_admission_28$fuel»] at h
    simp only [lt,decide_false] at h
    cases f with
    | zero => simp [«$block_declaration_admission_30$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_declaration_admission_30$fuel»] at h
      cases f with
      | zero => simp [«$block_declaration_admission_36$fuel»,VesperDiverge.diverge] at h
      | succ f =>
        rw [«$block_declaration_admission_36$fuel»] at h
        exact ⟨f,by omega,h⟩

theorem admission_all_loops (f : Nat) : OuterAdmissionOK f ∧ InnerAdmissionOK f := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    constructor
    · intro k bound pi param ck out p fit h j t hj lo hi
      have lt : k < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
      obtain ⟨g,hg,newck,path,pathEq,hcall⟩ := admission_outer_enter k bound pi param ck out p f lt h
      obtain ⟨same,later⟩ := (ih g hg).2 0 k bound pi param path newck out p lt pathEq fit hcall
      by_cases eq : t = k.toNat
      · subst t
        exact same j (by simp) hj
      · exact later j t hj (by omega) hi
    · intro j k bound pi param path ck out p klt pathEq fit h
      by_cases lt : j < k
      · obtain ⟨sep,g,hg,hcall⟩ := admission_inner_advance j k bound pi param path ck out p f lt pathEq fit h
        obtain ⟨same,later⟩ := (ih g hg).2 (j+1) k bound pi param path ck out p klt pathEq fit hcall
        refine ⟨?_,later⟩
        intro t lo hi
        by_cases eq : t = j.toNat
        · simpa [eq] using sep
        · have step := admission_word_step j k lt
          exact same t (by omega) hi
      · obtain ⟨g,hg,hcall⟩ := admission_inner_done j k bound pi param path ck out p f lt h
        have jge : k.toNat ≤ j.toNat := by
          have hn : ¬ j.toNat < k.toNat := fun v => lt (UInt64.lt_iff_toNat_lt.mpr v)
          omega
        have step := admission_word_step k bound klt
        refine ⟨?_,?_⟩
        · intro t lo hi; omega
        · intro a b hab lo hi
          exact (ih g hg).1 (k+1) bound pi param ck out p fit hcall a b hab (by omega) hi

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.admission_inner_advance
#print axioms Vesper.CanonicalProjection.admission_inner_done
#print axioms Vesper.CanonicalProjection.admission_all_loops
