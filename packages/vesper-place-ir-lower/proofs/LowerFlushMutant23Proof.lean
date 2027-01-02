import M23
namespace Vesper.LowerFlushMutant23
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 10000
private def observed := «observe$fuel» (m := Option) replayFuel #[2,1,6,0,1,10,1,11,2,13,10,2,13,11,1,15,1,0,1,0,0,1,10,20,0,0,0,0,0,1,4294967295,2,0,2,100,110,1,0,0,0,0,0,0,0,0,100,110,1,0,0,1,42,0,0,1,1,6,0]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some #[32,1,0,0,0,1,10,20,1,0,0,0,2,0,1,1,1,0,0,0,0,0,0,0,0,0,42,1,0,0,0,0,0,32,0,1,0,0,3,8,8,3,3,0,0,0,6,3,6,3,0,0,0,0,0,1,4,0,0,0,6,0,0,0,0,0,1,80,0,17,0,1,27,5,1,17,4,0,2,0,26,1,2,0,1,100,110,1,0,0,0,2,21,4,1,1,100,110,0,0,0,0,0,25,1,1,0,0,0,1,1,0] := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.LowerFlushMutant23
