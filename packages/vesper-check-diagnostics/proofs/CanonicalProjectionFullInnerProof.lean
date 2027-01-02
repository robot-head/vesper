import FullOuter
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

-- The full output tuple retains all four diagnostic arrays. In success
-- proofs they remain arbitrary, not assumed empty. The tail is reached
-- only once the declaration loop has no remaining paths.
def FullOuterOK (f : Nat) : Prop :=
  ∀ (k bound pi : UInt64) (param : ParamSig) (mixed : Bool) (ck : FullSoundCk)
    (out : FullResult) (ctx : FullArgs) (p : Projections),
    (∀ i : Nat, (admissionPath p pi i).size < 2^64) →
    «$block_full_projections_sound_5$fuel» (m := Option) f k bound pi bound mixed param ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) →
    ∀ j t : Nat, j < t → k.toNat ≤ t → t < bound.toNat → PathSeparated p pi j t

def FullInnerOK (f : Nat) : Prop :=
  ∀ (j k bound pi : UInt64) (param : ParamSig) (mixed : Bool) (path : Array UInt32)
    (ck : FullSoundCk) (out : FullResult) (ctx : FullArgs) (p : Projections),
    k < bound →
    path = admissionPath p pi k.toNat →
    (∀ i : Nat, (admissionPath p pi i).size < 2^64) →
    «$block_full_projections_sound_28$fuel» (m := Option) f j k k bound pi bound mixed param path ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) →
    (∀ t : Nat, j.toNat ≤ t → t < k.toNat → PathSeparated p pi t k.toNat) ∧
    (∀ a b : Nat, a < b → k.toNat < b → b < bound.toNat → PathSeparated p pi a b)
theorem full_inner_advance (j k bound pi : UInt64) (param : ParamSig) (path : Array UInt32)
    (ck : FullSoundCk) (out : FullResult) (ctx : FullArgs) (mixed : Bool) (p : Projections) (f : Nat) (lt : j < k)
    (pathEq : path = admissionPath p pi k.toNat)
    (fit : ∀ i : Nat, (admissionPath p pi i).size < 2^64)
    (h : «$block_full_projections_sound_28$fuel» (m := Option) f j k k bound pi bound mixed param path ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out)) :
    PathSeparated p pi j.toNat k.toNat ∧
    ∃ g < f, «$block_full_projections_sound_28$fuel» (m := Option) g (j+1) k k bound pi bound mixed param path ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) := by
  cases f with
  | zero => simp [«$block_full_projections_sound_28$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«$block_full_projections_sound_28$fuel»] at h
    simp only [lt,decide_true,ite_true] at h
    cases f with
    | zero => simp [«$block_full_projections_sound_29$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_full_projections_sound_29$fuel»] at h
      cases hj : «declared_path$fuel» (m := Option) f p pi j with
      | none => simp [hj] at h
      | some earlier =>
        simp only [hj] at h
        have e : earlier = admissionPath p pi j.toNat := by
          simpa [admissionPath] using admission_path_success p pi j earlier f hj
        change (do let ov ← «overlaps$fuel» (m := Option) f path earlier; if ov then «$block_full_projections_sound_31$fuel» (m := Option) f ck ctx.outside ctx.reborrows ctx.shared ctx.writes else «$block_full_projections_sound_32$fuel» (m := Option) f j k k bound pi bound mixed param path ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses) = _ at h
        cases ho : «overlaps$fuel» (m := Option) f path earlier with
        | none => simp [ho] at h
        | some ov =>
          simp only [ho] at h
          cases ov
          · change «$block_full_projections_sound_32$fuel» (m := Option) f j k k bound pi bound mixed param path ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = _ at h
            have sep := admission_row_compare p pi j k path earlier f pathEq e
              (by simpa [pathEq] using fit k.toNat) (by simpa [e] using fit j.toNat) ho
            cases f with
            | zero => simp [«$block_full_projections_sound_32$fuel»,VesperDiverge.diverge] at h
            | succ f =>
              rw [«$block_full_projections_sound_32$fuel»] at h
              cases f with
              | zero => simp [«$block_full_projections_sound_33$fuel»,VesperDiverge.diverge] at h
              | succ f =>
                rw [«$block_full_projections_sound_33$fuel»] at h
                cases f with
                | zero => simp [«$block_full_projections_sound_35$fuel»,VesperDiverge.diverge] at h
                | succ f =>
                  rw [«$block_full_projections_sound_35$fuel»] at h
                  exact ⟨sep,f,by omega,h⟩
          · change «$block_full_projections_sound_31$fuel» (m := Option) f ck ctx.outside ctx.reborrows ctx.shared ctx.writes = _ at h
            cases f <;> simp [«$block_full_projections_sound_31$fuel»,VesperDiverge.diverge] at h

theorem full_inner_done (j k bound pi : UInt64) (param : ParamSig) (path : Array UInt32)
    (ck : FullSoundCk) (out : FullResult) (ctx : FullArgs) (mixed : Bool) (p : Projections) (f : Nat) (lt : ¬ j < k)
    (h : «$block_full_projections_sound_28$fuel» (m := Option) f j k k bound pi bound mixed param path ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out)) :
    ∃ g < f, «$block_full_projections_sound_5$fuel» (m := Option) g (k+1) bound pi bound mixed param ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) := by
  cases f with
  | zero => simp [«$block_full_projections_sound_28$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«$block_full_projections_sound_28$fuel»] at h
    simp only [lt,decide_false] at h
    cases f with
    | zero => simp [«$block_full_projections_sound_30$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_full_projections_sound_30$fuel»] at h
      cases f with
      | zero => simp [«$block_full_projections_sound_36$fuel»,VesperDiverge.diverge] at h
      | succ f =>
        rw [«$block_full_projections_sound_36$fuel»] at h
        exact ⟨f,by omega,h⟩

theorem full_all_loops (f : Nat) : FullOuterOK f ∧ FullInnerOK f := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    constructor
    · intro k bound pi param mixed ck out ctx p fit h j t hj lo hi
      have lt : k < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
      obtain ⟨g,hg,chosen,newck,path,pathEq,hcall⟩ := full_outer_enter k bound pi param ck out ctx mixed p f lt h
      obtain ⟨same,later⟩ := (ih g hg).2 0 k bound pi param chosen path newck out ctx p lt pathEq fit hcall
      by_cases eq : t = k.toNat
      · subst t
        exact same j (by simp) hj
      · exact later j t hj (by omega) hi
    · intro j k bound pi param mixed path ck out ctx p klt pathEq fit h
      by_cases lt : j < k
      · obtain ⟨sep,g,hg,hcall⟩ := full_inner_advance j k bound pi param path ck out ctx mixed p f lt pathEq fit h
        obtain ⟨same,later⟩ := (ih g hg).2 (j+1) k bound pi param mixed path ck out ctx p klt pathEq fit hcall
        refine ⟨?_,later⟩
        intro t lo hi
        by_cases eq : t = j.toNat
        · simpa [eq] using sep
        · have step := admission_word_step j k lt
          exact same t (by omega) hi
      · obtain ⟨g,hg,hcall⟩ := full_inner_done j k bound pi param path ck out ctx mixed p f lt h
        have jge : k.toNat ≤ j.toNat := by
          have hn : ¬ j.toNat < k.toNat := fun v => lt (UInt64.lt_iff_toNat_lt.mpr v)
          omega
        have step := admission_word_step k bound klt
        refine ⟨?_,?_⟩
        · intro t lo hi; omega
        · intro a b hab lo hi
          exact (ih g hg).1 (k+1) bound pi param mixed ck out ctx p fit hcall a b hab (by omega) hi

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.full_inner_advance
#print axioms Vesper.CanonicalProjection.full_inner_done
#print axioms Vesper.CanonicalProjection.full_all_loops
