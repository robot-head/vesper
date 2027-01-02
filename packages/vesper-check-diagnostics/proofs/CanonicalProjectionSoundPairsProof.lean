import DirectUnique
-- ProjectionCorrespondence's exact main proof is replayed against expanded
-- Extract import; no theorem body edit.
import ProjectionCorrespondenceLinked
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

def admissionPath (p : Projections) (pi : UInt64) (k : Nat) : Array UInt32 :=
  let d := path_at p pi k.toUInt64
  appendSymbols p d 0 d.len.toNat #[]

theorem admission_path_row (p : Projections) (pi : UInt64) (k : Nat) :
    (admissionPath p pi k).toList = (declaredRow p (path_at p pi k.toUInt64)).2 := by
  unfold admissionPath
  rw [declared_symbols_order]
  rfl

theorem admission_nonprefix (p : Projections) (pi : UInt64) (j k : Nat)
    (hj : (admissionPath p pi j).size < 2^64)
    (hk : (admissionPath p pi k).size < 2^64)
    (test : «projection_paths_overlap$fuel» (m := Option)
      (5 * min (admissionPath p pi k).size (admissionPath p pi j).size + 6)
      (admissionPath p pi k) (admissionPath p pi j) = some false) :
    ¬ (declaredRow p (path_at p pi j.toUInt64)).2 <+:
      (declaredRow p (path_at p pi k.toUInt64)).2 ∧
    ¬ (declaredRow p (path_at p pi k.toUInt64)).2 <+:
      (declaredRow p (path_at p pi j.toUInt64)).2 := by
  have h := Vesper.ProjectionCorrespondence.replay_prefix
    (admissionPath p pi k) (admissionPath p pi j) hk hj
  rw [test] at h
  rw [admission_path_row,admission_path_row] at h
  constructor
  · intro x; have bad := h.mpr (Or.inr x); contradiction
  · intro x; have bad := h.mpr (Or.inl x); contradiction

-- Use exact canonical previously verified declRows. The loop theorem must
-- establish this index relation for every earlier j; not assume it.
theorem admission_pairs_canonical (p : Projections) (pi : UInt64)
    (all : ∀ j k : Nat, j < k → k < (path_count p pi).toNat →
      ¬ (declaredRow p (path_at p pi j.toUInt64)).2 <+:
        (declaredRow p (path_at p pi k.toUInt64)).2 ∧
      ¬ (declaredRow p (path_at p pi k.toUInt64)).2 <+:
        (declaredRow p (path_at p pi j.toUInt64)).2) :
    (declRows p pi (path_count p pi)).Pairwise
      (fun a b => ¬ a.2 <+: b.2 ∧ ¬ b.2 <+: a.2) := by
  rw [List.pairwise_iff_getElem]
  intro j k hj hk hjk
  have bound : k < (path_count p pi).toNat := by
    simpa [declRows] using hk
  simpa [declRows] using all j k hjk bound

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.admission_path_row
#print axioms Vesper.CanonicalProjection.admission_nonprefix
#print axioms Vesper.CanonicalProjection.admission_pairs_canonical
