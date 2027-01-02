import SoundPathSuccess
import ProjectionCorrespondenceLinked
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

theorem admission_overlap_false_scan (a b : Array UInt32) (i bound : UInt64) (f : Nat)
    (h : «$block_projection_paths_overlap_4$fuel» (m := Option) f i bound a b = some false) :
    ∃ k : Nat, i.toNat ≤ k ∧ k < bound.toNat ∧ a[k]?.getD 0 ≠ b[k]?.getD 0 := by
  induction f using Nat.strongRecOn generalizing i with
  | ind f ih =>
    cases f with
    | zero => simp [«$block_projection_paths_overlap_4$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_projection_paths_overlap_4$fuel»] at h
      by_cases lt : i < bound
      · simp only [lt,decide_true,ite_true] at h
        cases f with
        | zero => simp [«$block_projection_paths_overlap_5$fuel»,VesperDiverge.diverge] at h
        | succ f =>
          rw [«$block_projection_paths_overlap_5$fuel»] at h
          change (if projection_symbol a i != projection_symbol b i then
            «$block_projection_paths_overlap_7$fuel» (m := Option) f a
            else «$block_projection_paths_overlap_8$fuel» (m := Option) f i bound a b) = some false at h
          by_cases eq : projection_symbol a i = projection_symbol b i
          · simp only [eq,bne_self_eq_false] at h
            cases f with
            | zero => simp [«$block_projection_paths_overlap_8$fuel»,VesperDiverge.diverge] at h
            | succ f =>
              rw [«$block_projection_paths_overlap_8$fuel»] at h
              cases f with
              | zero => simp [«$block_projection_paths_overlap_9$fuel»,VesperDiverge.diverge] at h
              | succ f =>
                rw [«$block_projection_paths_overlap_9$fuel»] at h
                cases f with
                | zero => simp [«$block_projection_paths_overlap_11$fuel»,VesperDiverge.diverge] at h
                | succ f =>
                  rw [«$block_projection_paths_overlap_11$fuel»] at h
                  change «$block_projection_paths_overlap_4$fuel» (m := Option) f (i+1) bound a b = some false at h
                  obtain ⟨k,lo,hi,ne⟩ := ih f (by omega) (i+1) h
                  have lt' := UInt64.lt_iff_toNat_lt.mp lt
                  have step : (i+1).toNat = i.toNat+1 := by
                    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (show i.toNat+1 < 2^64 by
                      have := bound.toNat_lt; omega)]
                  exact ⟨k,by omega,hi,ne⟩
          · have symbol_eq (x : Array UInt32) : projection_symbol x i = x[i.toNat]?.getD 0 := by
              simp [projection_symbol, Id.run, pure]
              cases x[i.toNat]? <;> simp [«Option::unwrap_or»]
            exact ⟨i.toNat,by omega,UInt64.lt_iff_toNat_lt.mp lt,by simpa [symbol_eq] using eq⟩
      · simp only [lt,decide_false] at h
        cases f <;> simp [«$block_projection_paths_overlap_6$fuel»,VesperDiverge.diverge] at h

theorem admission_overlap_false (a b : Array UInt32) (f : Nat)
    (ha : a.size < 2^64) (hb : b.size < 2^64)
    (h : «overlaps$fuel» (m := Option) f a b = some false) :
    ¬ a.toList <+: b.toList ∧ ¬ b.toList <+: a.toList := by
  cases f with
  | zero => simp [«overlaps$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«overlaps$fuel»] at h
    cases e : «projection_paths_overlap$fuel» (m := Option) f a b <;> simp [e] at h
    rename_i value
    subst value
    cases f with
    | zero => simp [«projection_paths_overlap$fuel», VesperDiverge.diverge] at e
    | succ f =>
      rw [«projection_paths_overlap$fuel»] at e
      cases f with
      | zero => simp [«$block_projection_paths_overlap_0$fuel»,VesperDiverge.diverge] at e
      | succ f =>
        rw [«$block_projection_paths_overlap_0$fuel»] at e
        have hlt : a.size.toUInt64 < b.size.toUInt64 ↔ a.size < b.size := by
          simp [UInt64.lt_iff_toNat_lt,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
        by_cases lt : a.size < b.size
        · have lt' := hlt.mpr lt
          simp only [lt',decide_true,ite_true] at e
          cases f with
          | zero => simp [«$block_projection_paths_overlap_1$fuel»,VesperDiverge.diverge] at e
          | succ f =>
            rw [«$block_projection_paths_overlap_1$fuel»] at e
            cases f with
            | zero => simp [«$block_projection_paths_overlap_3$fuel»,VesperDiverge.diverge] at e
            | succ f =>
              rw [«$block_projection_paths_overlap_3$fuel»] at e
              obtain ⟨k,lo,hi,ne⟩ := admission_overlap_false_scan a b 0 a.size.toUInt64 f e
              have hi' : k < min a.size b.size := by simpa [Nat.min_eq_left (by omega : a.size ≤ b.size),Nat.mod_eq_of_lt ha] using hi
              have fixed := Vesper.ProjectionCorrespondence.replay_scan a b ha hb
              have no : ¬ ∀ k : Nat, k < min a.size b.size → a[k]?.getD 0 = b[k]?.getD 0 :=
                fun p => ne (p k hi')
              simp only [decide_eq_false_iff_not.mpr no] at fixed
              have p := Vesper.ProjectionCorrespondence.replay_prefix a b ha hb
              rw [fixed] at p
              exact ⟨fun x => by have bad := p.mpr (Or.inl x); contradiction,
                fun x => by have bad := p.mpr (Or.inr x); contradiction⟩
        · have lt' : ¬ a.size.toUInt64 < b.size.toUInt64 := fun z => lt (hlt.mp z)
          simp only [lt',decide_false] at e
          cases f with
          | zero => simp [«$block_projection_paths_overlap_2$fuel»,VesperDiverge.diverge] at e
          | succ f =>
            rw [«$block_projection_paths_overlap_2$fuel»] at e
            cases f with
            | zero => simp [«$block_projection_paths_overlap_3$fuel»,VesperDiverge.diverge] at e
            | succ f =>
              rw [«$block_projection_paths_overlap_3$fuel»] at e
              obtain ⟨k,lo,hi,ne⟩ := admission_overlap_false_scan a b 0 b.size.toUInt64 f e
              have hi' : k < min a.size b.size := by simpa [Nat.min_eq_right (by omega : b.size ≤ a.size),Nat.mod_eq_of_lt hb] using hi
              have fixed := Vesper.ProjectionCorrespondence.replay_scan a b ha hb
              have no : ¬ ∀ k : Nat, k < min a.size b.size → a[k]?.getD 0 = b[k]?.getD 0 :=
                fun p => ne (p k hi')
              simp only [decide_eq_false_iff_not.mpr no] at fixed
              have p := Vesper.ProjectionCorrespondence.replay_prefix a b ha hb
              rw [fixed] at p
              exact ⟨fun x => by have bad := p.mpr (Or.inl x); contradiction,
                fun x => by have bad := p.mpr (Or.inr x); contradiction⟩
end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.admission_overlap_false_scan
#print axioms Vesper.CanonicalProjection.admission_overlap_false
