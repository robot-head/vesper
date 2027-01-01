import Full
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem observed_0 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] false 0 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,3,3,8,3,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,3,31,3,8,7,32,7,2,4,21,3,8,5,22,1,3,8,90,90,1,20,0,2,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_0
theorem observed_1 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] false 0 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,7,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,0,20,0,2,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_1
theorem observed_2 : «observe$fuel» (m := Option) replayFuel #[21,31] #[22] false 0 = some #[7,2,2,3,8,3,7,2,4,7,2,4,3,8,3,3,8,3,1,6,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,7,2,0,21,3,8,7,22,1,3,8,90,90,1,20,0,2,0,0,1,10,7,2,4] := by decide +kernel
#print axioms observed_2
theorem observed_3 : «observe$fuel» (m := Option) replayFuel #[21] #[21,31] false 0 = some #[7,2,2,7,2,0,7,2,6,7,2,6,7,2,4,7,2,0,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,0,20,0,1,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_3
theorem observed_4 : «observe$fuel» (m := Option) replayFuel #[] #[21,31] false 0 = some #[7,2,2,7,2,2,7,2,6,7,2,6,7,2,6,7,2,2,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,0,20,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_4
theorem observed_5 : «observe$fuel» (m := Option) replayFuel #[] #[] false 1 = some #[7,2,2,7,2,2,7,2,2,7,2,2,7,2,2,7,2,2,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,20,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_5
theorem observed_6 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] false 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,20,0,2,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_6
theorem observed_7 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] true 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,19,0,4,0,0,0,1,1,10,7,2,2] := by decide +kernel
#print axioms observed_7
theorem observed_8 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] true 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,19,0,4,0,0,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_8
theorem observed_9 : «observe$fuel» (m := Option) replayFuel #[21] #[21,31] true 1 = some #[7,2,2,7,2,0,7,2,2,7,2,2,7,2,0,7,2,0,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,19,0,3,0,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_9
theorem observed_10 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21] true 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,19,0,3,0,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_10
theorem observed_11 : «observe$fuel» (m := Option) replayFuel #[21,31] #[22] true 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,19,0,3,0,0,1,1,10,7,2,2] := by decide +kernel
#print axioms observed_11
theorem observed_12 : «observe$fuel» (m := Option) replayFuel #[21,31] #[99] false 0 = some #[7,2,2,3,8,3,5,0,0,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,20,0,2,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_12
theorem observed_13 : «observe$fuel» (m := Option) replayFuel #[21,99] #[22] false 0 = some #[7,2,2,5,0,0,7,2,4,7,2,4,5,0,0,5,0,0,1,6,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,7,2,0,21,3,8,7,22,1,3,8,90,90,0,20,0,1,0,1,10,7,2,4] := by decide +kernel
#print axioms observed_13
theorem observed_14 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] false 2 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,3,3,8,3,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,3,31,3,8,7,32,7,2,4,21,3,8,5,22,1,3,8,90,90,1,20,0,2,0,0,2,10,7,2,2,10,7,2,6] := by decide +kernel
#print axioms observed_14
theorem observed_15 : «observe$fuel» (m := Option) replayFuel #[21,31] #[22] false 3 = some #[7,2,2,5,0,0,7,2,4,7,2,4,5,0,0,3,8,3,1,6,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,7,2,0,21,3,8,7,22,1,3,8,90,90,0,20,0,0,1,10,7,2,4] := by decide +kernel
#print axioms observed_15
theorem observed_16 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] true 4 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,19,0,4,0,0,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_16
theorem observed_17 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] true 5 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,19,0,4,0,0,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_17
theorem observed_18 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] true 5 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,19,0,4,0,0,0,1,1,10,7,2,2] := by decide +kernel
#print axioms observed_18
theorem observed_19 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] true 6 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,19,0,4,0,0,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_19
theorem observed_20 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] true 7 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,0,1,4,0,0,0,1,1,10,7,2,2] := by decide +kernel
#print axioms observed_20
theorem observed_21 : «observe$fuel» (m := Option) replayFuel #[] #[] false 0 = some #[7,2,2,7,2,2,3,8,7,3,8,7,3,8,7,7,2,2,0,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,20,0,0,1,10,3,8,7] := by decide +kernel
#print axioms observed_21
theorem observed_22 : «observe$fuel» (m := Option) replayFuel #[21,31] #[] true 0 = some #[7,2,2,3,8,3,3,8,7,3,8,7,5,0,0,3,8,3,0,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,20,0,0,1,10,3,8,7] := by decide +kernel
#print axioms observed_22
theorem observed_23 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] false 8 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,3,3,8,3,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,1,20,0,2,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_23
theorem observed_24 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] false 9 = some #[7,2,2,3,8,3,7,2,6,7,2,6,8,8,3,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,8,8,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,0,20,0,2,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_24
theorem observed_25 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] false 10 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,9,3,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,9,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,0,20,0,2,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_25
theorem observed_26 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,31] false 11 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,4,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,4,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90,0,20,0,2,0,0,1,10,7,2,6] := by decide +kernel
#print axioms observed_26
theorem observed_27 : «observe$fuel» (m := Option) replayFuel #[21,31] #[21,32] false 6 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,0,20,0,2,0,0,1,10,7,2,2] := by decide +kernel
#print axioms observed_27
end Vesper
