import M3
namespace Vesper.VpkgMutant3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 6000
private def observed := «name_code$fuel» (m := Option) replayFuel #[194,128]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some 6 := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.VpkgMutant3
