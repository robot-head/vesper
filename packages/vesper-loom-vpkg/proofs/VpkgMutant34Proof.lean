import M34
namespace Vesper.VpkgMutant34
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 6000
private def observed := «padding» 0
theorem changed : observed = 512 := by decide +kernel
theorem rejects_original : observed ≠ 0 := by decide +kernel
#print axioms changed
#print axioms rejects_original
end Vesper.VpkgMutant34
