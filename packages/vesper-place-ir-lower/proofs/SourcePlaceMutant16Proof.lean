import M16
namespace Vesper.SourcePlaceMutant16
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 2400
private def observed := «observe$fuel» (m := Option) replayFuel #[1,0,1,1,2,2,10,20,1,0,0,5,21,30,0,2,0,0,0,1,0,0,1,1,1,2,0,0,1,2,0,7,12,4294967295,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,1,1,8,0,1,0,1,0,1,0]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some #[2,0,2,1,4294967296,1,1,1,1,2,3,1,1,2,0,1,1,1,0,0,0,0,4,1,0,0,0,4,1,4,0,0,3,0,1,1,0,1,1,2,2,2] := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.SourcePlaceMutant16
