import Core
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem observed_0 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 0 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,3,3,8,3,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,3,31,3,8,7,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_0
theorem observed_1 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 0 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,7,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_1
theorem observed_2 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[22] 0 = some #[7,2,2,3,8,3,7,2,4,7,2,4,3,8,3,3,8,3,1,6,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,7,2,0,21,3,8,7,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_2
theorem observed_3 : «observe_core$fuel» (m := Option) replayFuel #[21] #[21,31] 0 = some #[7,2,2,7,2,0,7,2,6,7,2,6,7,2,4,7,2,0,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_3
theorem observed_4 : «observe_core$fuel» (m := Option) replayFuel #[] #[21,31] 0 = some #[7,2,2,7,2,2,7,2,6,7,2,6,7,2,6,7,2,2,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,7,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_4
theorem observed_5 : «observe_core$fuel» (m := Option) replayFuel #[] #[] 1 = some #[7,2,2,7,2,2,7,2,2,7,2,2,7,2,2,7,2,2,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_5
theorem observed_6 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_6
theorem observed_7 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_7
theorem observed_8 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_8
theorem observed_9 : «observe_core$fuel» (m := Option) replayFuel #[21] #[21,31] 1 = some #[7,2,2,7,2,0,7,2,2,7,2,2,7,2,0,7,2,0,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_9
theorem observed_10 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21] 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_10
theorem observed_11 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[22] 1 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_11
theorem observed_12 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[99] 0 = some #[7,2,2,3,8,3,5,0,0,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_12
theorem observed_13 : «observe_core$fuel» (m := Option) replayFuel #[21,99] #[22] 0 = some #[7,2,2,5,0,0,7,2,4,7,2,4,5,0,0,5,0,0,1,6,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,7,2,0,21,3,8,7,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_13
theorem observed_14 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 2 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,3,3,8,3,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,3,31,3,8,7,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_14
theorem observed_15 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[22] 3 = some #[7,2,2,3,8,3,7,2,4,7,2,4,3,8,3,3,8,3,1,6,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,7,2,0,21,3,8,7,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_15
theorem observed_16 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 4 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_16
theorem observed_17 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 5 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_17
theorem observed_18 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 5 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_18
theorem observed_19 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 6 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_19
theorem observed_20 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 7 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_20
theorem observed_21 : «observe_core$fuel» (m := Option) replayFuel #[] #[] 0 = some #[7,2,2,7,2,2,3,8,7,3,8,7,3,8,7,7,2,2,0,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_21
theorem observed_22 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[] 0 = some #[7,2,2,3,8,3,3,8,7,3,8,7,5,0,0,3,8,3,0,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_22
theorem observed_23 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 8 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,3,3,8,3,1,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_23
theorem observed_24 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 9 = some #[7,2,2,3,8,3,7,2,6,7,2,6,8,8,3,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,8,8,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_24
theorem observed_25 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 10 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,9,3,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,9,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_25
theorem observed_26 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,31] 11 = some #[7,2,2,3,8,3,7,2,6,7,2,6,3,8,4,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,8,4,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_26
theorem observed_27 : «observe_core$fuel» (m := Option) replayFuel #[21,31] #[21,32] 6 = some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms observed_27
end Vesper
