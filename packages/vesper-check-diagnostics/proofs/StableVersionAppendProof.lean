import Append
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem observed_0 : «observe_append$fuel» (m := Option) replayFuel #[] #[] = some #[7,2,2,7,2,2,7,2,6,7,2,2,7,2,6,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_0
theorem observed_1 : «observe_append$fuel» (m := Option) replayFuel #[21] #[21] = some #[7,2,2,7,2,0,7,2,6,7,2,0,7,2,4,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_1
theorem observed_2 : «observe_append$fuel» (m := Option) replayFuel #[22] #[22] = some #[7,2,2,3,8,5,7,2,6,3,8,5,3,8,5,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_2
theorem observed_3 : «observe_append$fuel» (m := Option) replayFuel #[21,31] #[21,31] = some #[7,2,2,3,8,3,7,2,6,3,8,3,3,8,7,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_3
theorem observed_4 : «observe_append$fuel» (m := Option) replayFuel #[21,32] #[21,32] = some #[7,2,2,3,8,4,7,2,6,3,8,4,3,8,8,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_4
theorem observed_5 : «observe_append$fuel» (m := Option) replayFuel #[21,99] #[21,99] = some #[7,2,2,5,0,0,7,2,6,5,0,0,5,0,0,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_5
theorem observed_6 : «observe_append$fuel» (m := Option) replayFuel #[99] #[99] = some #[7,2,2,5,0,0,7,2,6,5,0,0,5,0,0,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_6
theorem observed_7 : «observe_append$fuel» (m := Option) replayFuel #[22,31] #[22,31] = some #[7,2,2,5,0,0,7,2,6,5,0,0,5,0,0,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,8,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_7
end Vesper
