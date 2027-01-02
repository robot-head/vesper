import M36
namespace Vesper.LowerFlushMutant36
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 10000
private def observed := «observe$fuel» (m := Option) replayFuel #[0,1,6,0,1,10,1,11,2,13,10,2,13,11,1,15,1,0,0,0,0,0,0,1,4294967295,3,0,0,100,110,1,0,0,1,5,0,0,15,100,110,1,0,1,2,8,0,9,0,0,4,100,110,1,0,1,1,3,0,0,1,2,6,10,9223372036854775809,1,10,20,9223372036854775809,0,9223372036854775808,1,30,40]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some #[27,0,1,0,0,0,3,0,1,1,1,2,1,0,0,0,2,0,5,8,9,3,2,0,0,0,0,0,27,0,3,3,0,0,0,6,3,6,3,6,3,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,1,80,0,13,0,1,22,5,1,13,4,0,3,0,21,1,3,0,1,100,110,0,0,0,0,0,17,1,1,1,100,110,1,0,1,0,15,18,2,2,1,100,110,1,1,2,0,4,20,1,1,0,0,0,1,1,10,9223372036854775809,1,10,20,18,0,9223372036854775808,1,30,40] := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.LowerFlushMutant36
