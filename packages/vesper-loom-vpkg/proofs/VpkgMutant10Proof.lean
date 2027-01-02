import M10
namespace Vesper.VpkgMutant10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 6000
private def observed := «portable_path$fuel» (m := Option) replayFuel #[115,114,99,47,46,71,105,84,47,104,111,111,107,115]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some false := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.VpkgMutant10
