import Full
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem observed_0 : «observe_fresh$fuel» (m := Option) replayFuel 0 0 4096 0 true false = some #[1,8,0,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_0
theorem observed_1 : «observe_fresh$fuel» (m := Option) replayFuel 1 0 4096 0 true false = some #[0,1,0,1,1,2,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_1
theorem observed_2 : «observe_fresh$fuel» (m := Option) replayFuel 2 0 100 7 true true = some #[1,16,2,23,18,100,102,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_2
theorem observed_3 : «observe_fresh$fuel» (m := Option) replayFuel 3 0 4096 0 true false = some #[2,8,0,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_3
theorem observed_4 : «observe_fresh$fuel» (m := Option) replayFuel 4 0 4096 0 true false = some #[7,2,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_4
theorem observed_5 : «observe_fresh$fuel» (m := Option) replayFuel 5 0 4096 0 true false = some #[7,2,2,25,25,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,4,1,8,0,1,16,8,7,2,0,0,1,24,4,101,102,201,202,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_5
theorem observed_6 : «observe_fresh$fuel» (m := Option) replayFuel 6 0 4096 0 true false = some #[7,2,0,9,9,2,4,6,8,10,12,14,16,18,2,0,1,0,2,8,1,2,4294967295,4294967295,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_6
theorem observed_7 : «observe_fresh$fuel» (m := Option) replayFuel 7 0 4096 0 true false = some #[7,2,4,33,33,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,6,1,8,0,1,16,8,0,1,24,2,8,25,7,2,0,7,2,2,6,101,102,4294967295,4294967295,4294967295,4294967295,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_7
theorem observed_8 : «observe_fresh$fuel» (m := Option) replayFuel 8 0 4096 0 true false = some #[7,2,4,48,48,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,6,1,8,0,1,16,8,1,8,24,1,16,32,7,2,0,7,2,2,6,101,102,101,102,4294967295,4294967295,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_8
theorem observed_9 : «observe_fresh$fuel» (m := Option) replayFuel 9 0 4096 0 true false = some #[7,3,0,17,17,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,3,1,8,0,0,1,8,2,8,9,3,4294967295,4294967295,4294967295,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_9
theorem observed_10 : «observe_fresh$fuel» (m := Option) replayFuel 10 0 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_10
theorem observed_11 : «observe_fresh$fuel» (m := Option) replayFuel 11 0 4096 0 true false = some #[5,0,0,6,6,2,4,6,8,10,12,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_11
theorem observed_12 : «observe_fresh$fuel» (m := Option) replayFuel 12 0 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_12
theorem observed_13 : «observe_fresh$fuel» (m := Option) replayFuel 13 0 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_13
theorem observed_14 : «observe_fresh$fuel» (m := Option) replayFuel 14 0 4096 0 true false = some #[8,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_14
theorem observed_15 : «observe_fresh$fuel» (m := Option) replayFuel 22 0 4096 0 true false = some #[7,2,2,25,25,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,4,1,8,0,1,16,8,7,2,0,0,1,24,4,101,102,201,202,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_15
theorem observed_16 : «observe_fresh$fuel» (m := Option) replayFuel 23 0 4096 0 true false = some #[1,8,0,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_16
theorem observed_17 : «observe_fresh$fuel» (m := Option) replayFuel 19 0 128 0 true false = some #[1,128,0,128,128,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_17
theorem observed_18 : «observe_fresh$fuel» (m := Option) replayFuel 20 0 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_18
theorem observed_19 : «observe_fresh$fuel» (m := Option) replayFuel 21 0 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_19
theorem observed_20 : «observe_fresh$fuel» (m := Option) replayFuel 4 0 24 0 true false = some #[7,2,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_20
theorem observed_21 : «observe_fresh$fuel» (m := Option) replayFuel 4 0 23 0 true false = some #[5,0,0,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_21
theorem observed_22 : «observe_fresh$fuel» (m := Option) replayFuel 5 0 24 0 true false = some #[5,0,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_22
theorem observed_23 : «observe_fresh$fuel» (m := Option) replayFuel 0 0 18446744073709551615 18446744073709551612 true false = some #[5,0,0,18446744073709551612,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_23
theorem observed_24 : «observe_fresh$fuel» (m := Option) replayFuel 4 6 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_24
theorem observed_25 : «observe_fresh$fuel» (m := Option) replayFuel 4 5 4096 0 true false = some #[7,2,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_25
theorem observed_26 : «observe_fresh$fuel» (m := Option) replayFuel 5 5 4096 0 true false = some #[5,0,0,0,0,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms observed_26
theorem observed_27 : «observe_fresh$fuel» (m := Option) replayFuel 4 0 4096 0 false false = some #[7,2,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,0,0] := by decide +kernel
#print axioms observed_27
theorem observed_28 : «observe_entry$fuel» (m := Option) replayFuel #[] 4096 0 false true false = some #[1,2,0,0,0,0,1,0,1,90,1,90,0,0,3,0,0] := by decide +kernel
#print axioms observed_28
theorem observed_29 : «observe_entry$fuel» (m := Option) replayFuel #[4,0,10,5,1,20,6,2,30] 4096 0 false true false = some #[1,2,58,58,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,8,1,8,0,1,16,8,1,8,24,1,16,32,7,2,2,0,1,48,0,1,49,2,8,50,8,101,102,101,102,201,202,4294967295,4294967295,1,0,1,90,1,90,3,10,7,2,0,20,7,2,4,30,7,2,6,3,10,7,2,0,20,7,2,4,30,7,2,6,3,0,0] := by decide +kernel
#print axioms observed_29
theorem observed_30 : «observe_entry$fuel» (m := Option) replayFuel #[16,3,10,4,1,20] 4096 0 false true false = some #[1,2,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90,2,10,4,0,0,20,7,2,0,2,10,4,0,0,20,7,2,0,3,0,0] := by decide +kernel
#print axioms observed_30
theorem observed_31 : «observe_entry$fuel» (m := Option) replayFuel #[0,0,10,17,1,20] 4096 0 false true false = some #[0,2,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90,1,10,1,8,0,1,10,1,8,0,3,0,0] := by decide +kernel
#print axioms observed_31
theorem observed_32 : «observe_entry$fuel» (m := Option) replayFuel #[4,0,10,0,3,20] 4096 0 false true false = some #[0,2,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90,1,10,7,2,0,1,10,7,2,0,3,0,0] := by decide +kernel
#print axioms observed_32
theorem observed_33 : «observe_entry$fuel» (m := Option) replayFuel #[0,4,10] 4096 0 false true false = some #[0,2,0,0,0,0,1,0,1,90,1,90,0,0,3,0,0] := by decide +kernel
#print axioms observed_33
theorem observed_34 : «observe_entry$fuel» (m := Option) replayFuel #[18,0,10] 4096 0 false true false = some #[0,2,0,0,0,0,1,0,1,90,1,90,0,0,3,0,0] := by decide +kernel
#print axioms observed_34
theorem observed_35 : «observe_entry$fuel» (m := Option) replayFuel #[999,0,10] 4096 0 false true false = some #[0,2,0,0,0,0,1,0,1,90,1,90,0,0,3,0,0] := by decide +kernel
#print axioms observed_35
theorem observed_36 : «observe_entry$fuel» (m := Option) replayFuel #[15,1,10] 4096 0 false true false = some #[1,2,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90,1,10,7,2,0,1,10,7,2,0,3,0,0] := by decide +kernel
#print axioms observed_36
theorem observed_37 : «observe_entry$fuel» (m := Option) replayFuel #[22,0,10,23,2,20] 4096 0 false true false = some #[1,2,33,33,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,4,1,8,0,1,16,8,7,2,0,0,1,24,4,101,102,201,202,1,0,1,90,1,90,2,10,7,2,2,20,1,8,25,2,10,7,2,2,20,1,8,25,3,0,0] := by decide +kernel
#print axioms observed_37
theorem observed_38 : «observe_entry$fuel» (m := Option) replayFuel #[0,0,10,4,1,10] 4096 0 false true false = some #[1,2,32,32,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,2,1,8,8,1,16,16,2,101,102,1,0,1,90,1,90,2,10,1,8,0,10,7,2,0,2,10,1,8,0,10,7,2,0,3,0,0] := by decide +kernel
#print axioms observed_38
theorem observed_39 : «observe_entry$fuel» (m := Option) replayFuel #[4,1,10,5,0,20] 25 0 false true false = some #[0,2,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90,1,10,7,2,0,1,10,7,2,0,3,0,0] := by decide +kernel
#print axioms observed_39
theorem observed_40 : «observe_entry$fuel» (m := Option) replayFuel #[4,0,10,5,1,20,6,2,30] 4096 0 true true false = some #[1,1,58,58,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,8,1,8,0,1,16,8,1,8,24,1,16,32,7,2,2,0,1,48,0,1,49,2,8,50,8,101,102,101,102,201,202,4294967295,4294967295,1,0,1,90,1,90,3,10,7,2,0,20,7,2,4,30,7,2,6,3,10,7,2,0,20,7,2,4,30,7,2,6,3,0,0] := by decide +kernel
#print axioms observed_40
theorem observed_41 : «observe_entry$fuel» (m := Option) replayFuel #[26,1,10,0,0,20] 4096 0 true true false = some #[1,1,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,0,0,1,0,1,90,1,90,2,10,1,8,0,20,1,8,8,2,10,1,8,0,20,1,8,8,3,1,10,0,1,25,4,10,1,8,0,20,1,8,8,10,1,8,0,20,1,8,8] := by decide +kernel
#print axioms observed_41
theorem observed_42 : «observe_entry$fuel» (m := Option) replayFuel #[27,0,10,0,1,20] 4096 0 true true false = some #[1,0,16,16,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,0,0,1,0,1,90,1,90,2,10,1,8,0,20,1,8,8,2,10,1,8,0,20,1,8,8,3,0,2,10,1,8,0,20,1,8,8] := by decide +kernel
#print axioms observed_42
theorem observed_43 : «observe_entry$fuel» (m := Option) replayFuel #[29,1,10,0,0,20] 4096 0 true true false = some #[1,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,0,0,1,0,1,90,1,90,2,10,1,8,0,20,1,8,8,2,10,1,8,0,20,1,8,8,3,0,4,10,1,8,0,20,1,8,8,10,1,8,0,20,1,8,8] := by decide +kernel
#print axioms observed_43
theorem observed_44 : «observe_entry$fuel» (m := Option) replayFuel #[30,0,10] 4096 0 true true false = some #[1,0,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90,1,10,1,8,0,1,10,1,8,0,3,0,0] := by decide +kernel
#print axioms observed_44
theorem observed_45 : «observe_entry$fuel» (m := Option) replayFuel #[16,0,10,4,1,20] 4096 0 true true false = some #[1,1,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90,2,10,4,0,0,20,7,2,0,2,10,4,0,0,20,7,2,0,3,0,0] := by decide +kernel
#print axioms observed_45
theorem observed_46 : «observe_entry$fuel» (m := Option) replayFuel #[26,1,10,0,0,20] 16 0 true true false = some #[1,0,16,16,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,0,0,1,0,1,90,1,90,2,10,1,8,0,20,1,8,8,2,10,1,8,0,20,1,8,8,3,0,2,10,1,8,0,20,1,8,8] := by decide +kernel
#print axioms observed_46
theorem observed_47 : «observe_entry$fuel» (m := Option) replayFuel #[8,0,10,8,1,20] 4096 0 true true false = some #[1,1,96,96,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,12,1,8,0,1,16,8,1,8,24,1,16,32,7,2,0,7,2,2,1,8,48,1,16,56,1,8,72,1,16,80,7,2,6,7,2,8,12,101,102,101,102,4294967295,4294967295,101,102,101,102,4294967295,4294967295,1,0,1,90,1,90,2,10,7,2,4,20,7,2,10,2,10,7,2,4,20,7,2,10,3,0,0] := by decide +kernel
#print axioms observed_47
end Vesper
