import WasmImportPureExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 1800
theorem observed_0 : «observe_conversion$fuel» (m:=Option) replayFuel 0 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 2, 66, 0] := by decide +kernel
#print axioms observed_0
theorem observed_1 : «observe_conversion$fuel» (m:=Option) replayFuel 127 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 173] := by decide +kernel
#print axioms observed_1
theorem observed_2 : «observe_conversion$fuel» (m:=Option) replayFuel 126 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 172] := by decide +kernel
#print axioms observed_2
theorem observed_3 : «observe_conversion$fuel» (m:=Option) replayFuel 125 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 173] := by decide +kernel
#print axioms observed_3
theorem observed_4 : «observe_conversion$fuel» (m:=Option) replayFuel 124 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 172] := by decide +kernel
#print axioms observed_4
theorem observed_5 : «observe_conversion$fuel» (m:=Option) replayFuel 123 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 173] := by decide +kernel
#print axioms observed_5
theorem observed_6 : «observe_conversion$fuel» (m:=Option) replayFuel 122 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 172] := by decide +kernel
#print axioms observed_6
theorem observed_7 : «observe_conversion$fuel» (m:=Option) replayFuel 121 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 173] := by decide +kernel
#print axioms observed_7
theorem observed_8 : «observe_conversion$fuel» (m:=Option) replayFuel 120 false 0 #[] = some #[126, 32, 0, 0, 0, 0] := by decide +kernel
#print axioms observed_8
theorem observed_9 : «observe_conversion$fuel» (m:=Option) replayFuel 119 false 0 #[] = some #[126, 32, 0, 0, 0, 0] := by decide +kernel
#print axioms observed_9
theorem observed_10 : «observe_conversion$fuel» (m:=Option) replayFuel 118 false 0 #[] = some #[125, 32, 2, 2, 167, 190, 2, 2, 188, 173] := by decide +kernel
#print axioms observed_10
theorem observed_11 : «observe_conversion$fuel» (m:=Option) replayFuel 117 false 0 #[] = some #[124, 32, 1, 1, 191, 1, 1, 189] := by decide +kernel
#print axioms observed_11
theorem observed_12 : «observe_conversion$fuel» (m:=Option) replayFuel 1 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 173] := by decide +kernel
#print axioms observed_12
theorem observed_13 : «observe_conversion$fuel» (m:=Option) replayFuel 255 false 0 #[] = some #[127, 32, 1, 1, 167, 1, 1, 173] := by decide +kernel
#print axioms observed_13
theorem observed_14 : «observe_conversion$fuel» (m:=Option) replayFuel 118 true 19 #[1, 2, 255] = some #[125, 34, 21, 5, 1, 2, 255, 167, 190, 21, 5, 1, 2, 255, 188, 173] := by decide +kernel
#print axioms observed_14
theorem observed_15 : «observe_conversion$fuel» (m:=Option) replayFuel 117 true 21 #[66, 0] = some #[124, 34, 22, 3, 66, 0, 191, 22, 3, 66, 0, 189] := by decide +kernel
#print axioms observed_15
theorem observed_16 : «observe_conversion$fuel» (m:=Option) replayFuel 119 true 42 #[5] = some #[126, 34, 42, 1, 5, 42, 1, 5] := by decide +kernel
#print axioms observed_16
theorem observed_17 : «observe_conversion$fuel» (m:=Option) replayFuel 0 true 7 #[17, 255] = some #[127, 34, 8, 3, 17, 255, 167, 8, 4, 17, 255, 66, 0] := by decide +kernel
#print axioms observed_17
theorem observed_18 : «observe_conversion$fuel» (m:=Option) replayFuel 122 false 18446744073709551615 #[8] = some #[127, 32, 0, 2, 8, 167, 0, 2, 8, 172] := by decide +kernel
#print axioms observed_18
theorem observed_19 : «observe_conversion$fuel» (m:=Option) replayFuel 118 false 18446744073709551615 #[17, 0] = some #[125, 32, 1, 4, 17, 0, 167, 190, 1, 4, 17, 0, 188, 173] := by decide +kernel
#print axioms observed_19
theorem observed_20 : «observe_conversion$fuel» (m:=Option) replayFuel 117 true 18446744073709551615 #[127] = some #[124, 34, 0, 2, 127, 191, 0, 2, 127, 189] := by decide +kernel
#print axioms observed_20
theorem observed_21 : «observe_conversion$fuel» (m:=Option) replayFuel 119 false 18446744073709551615 #[12] = some #[126, 32, 18446744073709551615, 1, 12, 18446744073709551615, 1, 12] := by decide +kernel
#print axioms observed_21
theorem observed_22 : «observe_chain$fuel» (m:=Option) replayFuel false 1 #[65, 0] #[0, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117] = some #[32, 23, 25, 65, 0, 167, 66, 0, 167, 173, 167, 172, 167, 173, 167, 172, 167, 173, 167, 172, 167, 173, 167, 190, 188, 173, 191, 189] := by decide +kernel
#print axioms observed_22
theorem observed_23 : «observe_chain$fuel» (m:=Option) replayFuel true 12 #[0, 255] #[121, 118, 117, 119, 120, 126] = some #[34, 22, 12, 0, 255, 167, 173, 167, 190, 188, 173, 191, 189, 167, 172] := by decide +kernel
#print axioms observed_23
theorem observed_24 : «observe_chain$fuel» (m:=Option) replayFuel true 18446744073709551615 #[34, 0] #[] = some #[34, 18446744073709551615, 2, 34, 0] := by decide +kernel
#print axioms observed_24
theorem observed_25 : «observe_chain$fuel» (m:=Option) replayFuel false 18446744073709551615 #[1] #[0, 0, 118, 118] = some #[32, 11, 15, 1, 167, 66, 0, 167, 66, 0, 167, 190, 188, 173, 167, 190, 188, 173] := by decide +kernel
#print axioms observed_25
theorem observed_26 : «observe_chain$fuel» (m:=Option) replayFuel true 5 #[99] #[117, 118, 117, 118] = some #[34, 17, 13, 99, 191, 189, 167, 190, 188, 173, 191, 189, 167, 190, 188, 173] := by decide +kernel
#print axioms observed_26
theorem observed_27 : «observe_chain$fuel» (m:=Option) replayFuel false 0 #[] #[1, 255, 120, 119, 0] = some #[32, 6, 7, 167, 173, 167, 173, 167, 66, 0] := by decide +kernel
#print axioms observed_27
