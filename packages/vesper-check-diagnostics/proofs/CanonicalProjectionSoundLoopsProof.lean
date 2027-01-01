import SoundPairs
import SoundOverlapSuccess
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

def PathSeparated (p : Projections) (pi : UInt64) (j k : Nat) : Prop :=
  ¬ (declaredRow p (path_at p pi j.toUInt64)).2 <+:
      (declaredRow p (path_at p pi k.toUInt64)).2 ∧
  ¬ (declaredRow p (path_at p pi k.toUInt64)).2 <+:
      (declaredRow p (path_at p pi j.toUInt64)).2

theorem admission_word_step (i bound : UInt64) (lt : i < bound) :
    (i+1).toNat = i.toNat+1 := by
  have lt' := UInt64.lt_iff_toNat_lt.mp lt
  simp [UInt64.toNat_add, Nat.mod_eq_of_lt (show i.toNat+1 < 2^64 by
    have := bound.toNat_lt; omega)]

theorem admission_row_compare (p : Projections) (pi j k : UInt64) (path earlier : Array UInt32)
    (f : Nat) (hp : path = admissionPath p pi k.toNat)
    (he : earlier = admissionPath p pi j.toNat)
    (ha : path.size < 2^64) (hb : earlier.size < 2^64)
    (h : «overlaps$fuel» (m := Option) f path earlier = some false) :
    PathSeparated p pi j.toNat k.toNat := by
  obtain ⟨x,y⟩ := admission_overlap_false path earlier f ha hb h
  rw [hp,he,admission_path_row,admission_path_row] at x y
  exact ⟨y,x⟩

-- Both loops are mutually recursive in the normal emitted CFG.
def OuterAdmissionOK (f : Nat) : Prop :=
  ∀ (k bound pi : UInt64) (param : ParamSig) (ck out : SoundCk) (p : Projections),
    (∀ i : Nat, (admissionPath p pi i).size < 2^64) →
    «$block_declaration_admission_5$fuel» (m := Option) f k bound pi param ck p = some (true,out) →
    ∀ j t : Nat, j < t → k.toNat ≤ t → t < bound.toNat → PathSeparated p pi j t

def InnerAdmissionOK (f : Nat) : Prop :=
  ∀ (j k bound pi : UInt64) (param : ParamSig) (path : Array UInt32)
    (ck out : SoundCk) (p : Projections),
    k < bound →
    path = admissionPath p pi k.toNat →
    (∀ i : Nat, (admissionPath p pi i).size < 2^64) →
    «$block_declaration_admission_28$fuel» (m := Option) f j k k bound pi param path ck p = some (true,out) →
    (∀ t : Nat, j.toNat ≤ t → t < k.toNat → PathSeparated p pi t k.toNat) ∧
    (∀ a b : Nat, a < b → k.toNat < b → b < bound.toNat → PathSeparated p pi a b)

theorem admission_outer_enter (k bound pi : UInt64) (param : ParamSig) (ck out : SoundCk)
    (p : Projections) (f : Nat) (lt : k < bound)
    (h : «$block_declaration_admission_5$fuel» (m := Option) f k bound pi param ck p = some (true,out)) :
    ∃ g < f, ∃ newck : SoundCk, ∃ path : Array UInt32,
      path = admissionPath p pi k.toNat ∧
      «$block_declaration_admission_28$fuel» (m := Option) g 0 k k bound pi param path newck p = some (true,out) := by
  cases f with
  | zero => simp [«$block_declaration_admission_5$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«$block_declaration_admission_5$fuel»] at h
    simp only [lt,decide_true,ite_true] at h
    cases f with
    | zero => simp [«$block_declaration_admission_6$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_declaration_admission_6$fuel»] at h
      -- First reduce both pass branches to the same block10.
      have go : ∃ g < f+2,
        «$block_declaration_admission_10$fuel» (m := Option) g k bound pi k param ck p = some (true,out) := by
        change (if path_pass p pi k != param.pass then _ else _) = _ at h
        split at h
        · cases f with
          | zero => simp [«$block_declaration_admission_8$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            rw [«$block_declaration_admission_8$fuel»] at h
            change (if param.pass != 1 then _ else _) = _ at h
            split at h
            · cases f <;> simp [«$block_declaration_admission_11$fuel»,VesperDiverge.diverge] at h
              rename_i f
              cases f <;> simp [«$block_declaration_admission_13$fuel»,«$block_declaration_admission_14$fuel»,VesperDiverge.diverge] at h
              rename_i f
              cases f <;> simp [] at h
            · cases f with
              | zero => simp [«$block_declaration_admission_12$fuel»,VesperDiverge.diverge] at h
              | succ f =>
                rw [«$block_declaration_admission_12$fuel»] at h
                cases f with
                | zero => simp [«$block_declaration_admission_13$fuel»,VesperDiverge.diverge] at h
                | succ f =>
                  rw [«$block_declaration_admission_13$fuel»] at h
                  change (if path_pass p pi k != 0 then _ else _) = _ at h
                  split at h
                  · cases f <;> simp [«$block_declaration_admission_14$fuel»,VesperDiverge.diverge] at h
                  · cases f with
                    | zero => simp [«$block_declaration_admission_15$fuel»,VesperDiverge.diverge] at h
                    | succ f =>
                      rw [«$block_declaration_admission_15$fuel»] at h
                      cases f with
                      | zero => simp [«$block_declaration_admission_16$fuel»,VesperDiverge.diverge] at h
                      | succ f =>
                        rw [«$block_declaration_admission_16$fuel»] at h
                        exact ⟨f,by omega,h⟩
        · cases f with
          | zero => simp [«$block_declaration_admission_9$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            rw [«$block_declaration_admission_9$fuel»] at h
            exact ⟨f,by omega,h⟩
      obtain ⟨g,hg,hgcall⟩ := go
      cases g with
      | zero => simp [«$block_declaration_admission_10$fuel»,VesperDiverge.diverge] at hgcall
      | succ g =>
        rw [«$block_declaration_admission_10$fuel»] at hgcall
        cases hp : «declared_path$fuel» (m := Option) g p pi k with
        | none => simp [hp] at hgcall
        | some path =>
          simp only [hp] at hgcall
          change (if path.size.toUInt64 == 0 then _ else _) = _ at hgcall
          have pathEq : path = admissionPath p pi k.toNat := by
            simpa [admissionPath] using admission_path_success p pi k path g hp
          have next : ∃ t < g+1, ∃ newck : SoundCk,
            «$block_declaration_admission_26$fuel» (m := Option) t k bound pi k param path newck p = some (true,out) := by
            split at hgcall
            · cases g <;> simp [«$block_declaration_admission_18$fuel»,VesperDiverge.diverge] at hgcall
              rename_i g
              cases g <;> simp [«$block_declaration_admission_20$fuel»,«$block_declaration_admission_24$fuel»,VesperDiverge.diverge] at hgcall
              rename_i g
              cases g <;> simp [] at hgcall
            · cases g with
              | zero => simp [«$block_declaration_admission_19$fuel»,VesperDiverge.diverge] at hgcall
              | succ g =>
                rw [«$block_declaration_admission_19$fuel»] at hgcall
                cases hf : «field_path$fuel» (m := Option) g ck param.ty path with
                | none => simp [hf] at hgcall
                | some result =>
                  rcases result with ⟨ty,newck⟩
                  simp only [hf] at hgcall
                  change (if «Option::is_none» ty then _ else _) = _ at hgcall
                  have through : ∃ t < g+1, ∃ reject : Bool,
                    «$block_declaration_admission_23$fuel» (m := Option) t k bound pi k param path newck p reject = some (true,out) := by
                    split at hgcall
                    · cases g with
                      | zero => simp [«$block_declaration_admission_21$fuel»,VesperDiverge.diverge] at hgcall
                      | succ g =>
                        rw [«$block_declaration_admission_21$fuel»] at hgcall
                        cases hc : «column_path$fuel» (m := Option) g newck param.ty path with
                        | none => simp [hc] at hgcall
                        | some col =>
                          simp only [hc] at hgcall
                          change «$block_declaration_admission_23$fuel» (m := Option) g k bound pi k param path newck p (!col) = _ at hgcall
                          exact ⟨g,by omega,!col,hgcall⟩
                    · cases g with
                      | zero => simp [«$block_declaration_admission_22$fuel»,VesperDiverge.diverge] at hgcall
                      | succ g =>
                        rw [«$block_declaration_admission_22$fuel»] at hgcall
                        exact ⟨g,by omega,false,hgcall⟩
                  obtain ⟨t,ht,reject,hcall⟩ := through
                  cases t with
                  | zero => simp [«$block_declaration_admission_23$fuel»,VesperDiverge.diverge] at hcall
                  | succ t =>
                    rw [«$block_declaration_admission_23$fuel»] at hcall
                    cases t with
                    | zero => simp [«$block_declaration_admission_20$fuel»,VesperDiverge.diverge] at hcall
                    | succ t =>
                      rw [«$block_declaration_admission_20$fuel»] at hcall
                      cases reject
                      · change «$block_declaration_admission_25$fuel» (m := Option) t k bound pi k param path newck p = _ at hcall
                        cases t with
                        | zero => simp [«$block_declaration_admission_25$fuel»,VesperDiverge.diverge] at hcall
                        | succ t =>
                          rw [«$block_declaration_admission_25$fuel»] at hcall
                          exact ⟨t,by omega,newck,hcall⟩
                      · change «$block_declaration_admission_24$fuel» (m := Option) t newck = _ at hcall
                        cases t <;> simp [«$block_declaration_admission_24$fuel»,VesperDiverge.diverge] at hcall
          obtain ⟨t,ht,newck,hcall⟩ := next
          cases t with
          | zero => simp [«$block_declaration_admission_26$fuel»,VesperDiverge.diverge] at hcall
          | succ t =>
            rw [«$block_declaration_admission_26$fuel»] at hcall
            exact ⟨t,by omega,newck,path,pathEq,hcall⟩
end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.admission_word_step
#print axioms Vesper.CanonicalProjection.admission_row_compare
#print axioms Vesper.CanonicalProjection.admission_outer_enter
