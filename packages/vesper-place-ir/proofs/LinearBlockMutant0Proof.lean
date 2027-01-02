import M0
namespace Vesper.LinearBlockMutant0
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 2400
private def observed := «observe$fuel» (m := Option) replayFuel #[18446744073709551615,80,19,0,20,0,0,12,14,1,1,25,0,0,0,0,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,0,0,0,1,1,1,2,1,3,2,5,2,7,1,8,1,9,1,10,1,11,2,13,1,10,11,12,13,10,13,11,14,15,16,99,13,12,13,1,1,0,23,1,19,4,0,1,0,24,1,1,0,0,0,0,0,2,0,11,0,12,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,1,0,3,0,0,0,0,0,0,0,0,0,42,0,1,6]
theorem returns : observed.isSome = true := by decide +kernel
theorem rejects_original : observed ≠ some #[1,1,12,0,13,0,14,1,17,1,0,1,0] := by decide +kernel
#print axioms returns
#print axioms rejects_original
end Vesper.LinearBlockMutant0
