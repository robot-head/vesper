import JointTyped
namespace VesperAdmissionBridge
open VesperActualAdmission
set_option maxRecDepth 16000
set_option maxHeartbeats 0

-- Explicit adapter counterexamples on the main model. These are not
-- claims of source behavior or standalone graph certificates.
private def same : UVersion := ⟨3,8,42⟩
private def leftLoan : ULoan := ⟨⟨10,[0]⟩,true,same,same⟩
private def rightLoan : ULoan := ⟨⟨20,[0]⟩,true,same,same⟩

theorem root_preserved_check : Vesper.UpdateCorrespondence.checked [leftLoan,rightLoan]=true := by decide +kernel
#print axioms root_preserved_check

theorem root_collapsed_check : Vesper.UpdateCorrespondence.checked
    [leftLoan,{rightLoan with place := ⟨10,[0]⟩}]=false := by decide +kernel
#print axioms root_collapsed_check

theorem stale_version_check : Vesper.UpdateCorrespondence.checked
    [{leftLoan with current := ⟨3,8,43⟩}]=false := by decide +kernel
#print axioms stale_version_check

theorem nonbinary_not_roundtrip :
    Vesper.UpdateCorrespondence.pathWords (binaryPath [2]) ≠ [2] := by decide +kernel
#print axioms nonbinary_not_roundtrip

theorem bad_offset_not_stored :
    ¬ Vesper.UpdateCorrespondence.Stored [0,0,0,1,1,0] ⟨3,2⟩ [0,1] := by
  intro hs
  have ho := Vesper.UpdateCorrespondence.stored_word hs 0 (by decide)
  have hh : Vesper.UpdateCorrespondence.poolRead [0,0,0,1,1,0] 3 0=some 1 := by decide +kernel
  rw [hh] at ho
  contradiction
#print axioms bad_offset_not_stored
end VesperAdmissionBridge
