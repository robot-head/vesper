import M0
namespace Vesper.LowerFlushMutant0
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 10000
private def observed := «observe$fuel» (m := Option) replayFuel #[0,1,6,0,1,10,1,11,2,13,10,2,13,11,1,15,1,0,0,0,0,0,0,2,4294967295,4294967295,1,1,4,100,110,1,0,1,0,0,1,0,6,255,0,0]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some #[23,0,1,0,0,0,1,0,1,0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,23,0,3,3,0,0,0,6,3,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,1,80,0,9,0,2,18,5,2,9,4,0,0,0,13,1,14,4,0,1,4,18,0,1,0,1,100,110,1,1,2,0,4,18,0,1,0,0,0,1,1,0] := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.LowerFlushMutant0
