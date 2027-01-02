import BoxFlowExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 1500

-- empty
theorem observation_0 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,0,0,0,0,0,1,17,0,0,7,0,0,0,3,5,0,0,4,5,0,0,6,0,0,0] = some #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0] := by decide +kernel
#print axioms observation_0

-- single owned transfer
theorem observation_1 : «observe$fuel» (m := Option) replayFuel #[0,0,1,1,0,0,4,0,0,0,4,0,0,0,3,0,0,0,3,0,0,0,7,0,0,0] = some #[1,0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1] := by decide +kernel
#print axioms observation_1

-- distinct bits
theorem observation_2 : «observe$fuel» (m := Option) replayFuel #[0,0,3,1,2,4,0,0,4,0,0,0,4,1,0,0,4,2,0,0,3,1,0,0,3,0,0,0,3,2,0,0] = some #[1,0,1,0,0,1,0,3,0,0,1,0,7,0,0,1,0,5,0,0,1,0,4,0,0,1,0,0,0,0,1,2,4] := by decide +kernel
#print axioms observation_2

-- value high
theorem observation_3 : «observe$fuel» (m := Option) replayFuel #[0,0,1,9223372036854775808,0,0,4,0,0,0,3,0,0,0] = some #[1,0,9223372036854775808,0,0,1,0,0,0,0,9223372036854775808] := by decide +kernel
#print axioms observation_3

-- nonzero initial
theorem observation_4 : «observe$fuel» (m := Option) replayFuel #[0,3,3,1,2,4,0,0,3,1,0,0,4,1,0,0,4,2,0,0,3,0,0,0] = some #[1,0,1,0,0,1,0,3,0,0,1,0,7,0,0,1,0,6,0,0,1,2,4] := by decide +kernel
#print axioms observation_4

-- zero slot registered
theorem observation_5 : «observe$fuel» (m := Option) replayFuel #[0,7,1,0,0,0,3,0,0,0,4,0,0,0] = some #[1,0,7,0,0,1,0,7,0,0,0] := by decide +kernel
#print axioms observation_5

-- raw multi-bit
theorem observation_6 : «observe$fuel» (m := Option) replayFuel #[0,1,1,3,0,0,3,0,0,0,4,0,0,0,3,0,0,0] = some #[1,0,2,0,0,0,0,2,0,0,1,0,1,0,0,3] := by decide +kernel
#print axioms observation_6

-- local new first-hit
theorem observation_7 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,0,1,10,0,0,2,10,0,0,1,10,0,0,2,10,0,0,5,10,0,0,5,10,0,0,7,0,0,0] = some #[0,0,0,0,0,1,0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1,0,0,1,0,1,0,10] := by decide +kernel
#print axioms observation_7

-- local preseed shadow
theorem observation_8 : «observe$fuel» (m := Option) replayFuel #[0,0,0,3,7,5,7,0,1,7,0,0,2,7,0,0,5,7,0,0,5,5,0,0,1,5,0,0] = some #[1,0,0,3,0,1,0,0,3,0,1,1,0,3,0,1,3,0,3,0,2,3,0,3,0,7,5,7] := by decide +kernel
#print axioms observation_8

-- local raw existing mask
theorem observation_9 : «observe$fuel» (m := Option) replayFuel #[4,0,0,3,1,2,3,0,5,3,0,0,5,2,0,0,5,1,0,0] = some #[0,4,0,3,0,1,6,0,3,0,1,7,0,3,0,1,2,3] := by decide +kernel
#print axioms observation_9

-- local cap boundary
theorem observation_10 : «observe$fuel» (m := Option) replayFuel #[0,0,0,63,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,0,2,99,0,0,2,100,0,0,1,99,0,0,5,99,0,0,5,100,0,0,2,0,0,0] = some #[9223372036854775808,0,0,64,0,0,0,0,64,0,9223372036854775808,0,0,64,0,1,9223372036854775808,0,64,0,0,9223372036854775808,0,64,0,1,9223372036854775808,0,64,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,99] := by decide +kernel
#print axioms observation_10

-- local full existing
theorem observation_11 : «observe$fuel» (m := Option) replayFuel #[0,0,0,64,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,0,5,163,0,0,5,164,0,0,2,100,0,0] = some #[1,9223372036854775808,0,64,0,0,9223372036854775808,0,64,0,1,9223372036854775808,0,64,0,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163] := by decide +kernel
#print axioms observation_11

-- local cap bind first
theorem observation_12 : «observe$fuel» (m := Option) replayFuel #[0,0,0,63,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,0,5,99,0,0,5,99,0,0,1,99,0,0,1,100,0,0,5,100,0,0] = some #[1,9223372036854775808,0,64,0,0,9223372036854775808,0,64,0,9223372036854775808,9223372036854775808,0,64,0,0,9223372036854775808,0,64,0,0,9223372036854775808,0,64,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,99] := by decide +kernel
#print axioms observation_12

-- mask edges
theorem observation_13 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,0,8,0,0,0,8,1,0,0,8,2,0,0,8,31,0,0,8,32,0,0,8,63,0,0,8,64,0,0,8,65,0,0] = some #[0,0,0,0,0,1,0,0,0,0,3,0,0,0,0,2147483647,0,0,0,0,4294967295,0,0,0,0,9223372036854775807,0,0,0,0,18446744073709551615,0,0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms observation_13

-- entries fresh
theorem observation_14 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,3,0,0,0,0,0,0,0,0,0,6,2,8,9,6,0,0,0,6,1,14,15,6,2,8,9,6,0,0,0] = some #[1,0,0,0,1,1,0,0,0,2,1,0,0,0,3,1,0,0,0,3,1,0,0,0,3,1,0,0,1,14,15,1,8,9,2,0,1] := by decide +kernel
#print axioms observation_14

-- entry compare local
theorem observation_15 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,1,1,7,8,6,0,7,8,6,0,6,8,6,0,7,9,6,0,8,7] = some #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,7,8] := by decide +kernel
#print axioms observation_15

-- entry missing and bounds
theorem observation_16 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,1,0,0,0,6,1,0,0,6,0,0,0,6,0,1,0,6,0,0,1,6,0,0,0] = some #[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,0,0] := by decide +kernel
#print axioms observation_16

-- entry raw high
theorem observation_17 : «observe$fuel» (m := Option) replayFuel #[3,7,1,2,0,2,0,0,0,1,18446744073709551615,18446744073709551615,6,1,18446744073709551615,18446744073709551615,6,0,18446744073709551615,0,6,1,0,18446744073709551615,6,0,18446744073709551615,0] = some #[1,3,7,0,0,1,3,7,0,1,0,3,7,0,1,1,3,7,0,1,2,1,18446744073709551615,0,1,18446744073709551615,18446744073709551615,0] := by decide +kernel
#print axioms observation_17

-- whole state
theorem observation_18 : «observe$fuel» (m := Option) replayFuel #[0,0,3,0,2,4,1,55,2,0,0,0,0,0,0,5,55,0,0,4,1,0,0,6,0,1,2,3,1,0,0,4,2,0,0,6,0,1,4,6,1,1,4,7,0,0,0] = some #[1,1,0,1,0,1,1,2,1,0,1,1,2,1,1,1,1,0,1,1,1,1,4,1,1,0,1,4,1,1,1,1,4,1,2,0,1,4,1,2,55,0,2,4,1,1,2,1,1,4,0,1] := by decide +kernel
#print axioms observation_18

-- empty local nonempty
theorem observation_19 : «observe$fuel» (m := Option) replayFuel #[1,0,0,0,0,7,0,0,0] = some #[0,1,0,0,0] := by decide +kernel
#print axioms observation_19

-- empty value nonempty
theorem observation_20 : «observe$fuel» (m := Option) replayFuel #[0,1,0,0,0,7,0,0,0] = some #[0,0,1,0,0] := by decide +kernel
#print axioms observation_20

-- owner mask bit 0
theorem observation_21 : «observe$fuel» (m := Option) replayFuel #[1,0,1,1,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[1,1,0,1,0,1,1,1,1,0,1,1,0,1,0,0,1,0,1,0,0,1,0,1,0,9,1] := by decide +kernel
#print axioms observation_21

-- owner mask bit 1
theorem observation_22 : «observe$fuel» (m := Option) replayFuel #[512,0,1,512,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[512,512,0,1,0,1,512,512,1,0,1,512,0,1,0,1,513,0,1,0,0,513,0,1,0,9,512] := by decide +kernel
#print axioms observation_22

-- owner mask bit 2
theorem observation_23 : «observe$fuel» (m := Option) replayFuel #[262144,0,1,262144,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[262144,262144,0,1,0,1,262144,262144,1,0,1,262144,0,1,0,1,262145,0,1,0,0,262145,0,1,0,9,262144] := by decide +kernel
#print axioms observation_23

-- owner mask bit 3
theorem observation_24 : «observe$fuel» (m := Option) replayFuel #[134217728,0,1,134217728,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[134217728,134217728,0,1,0,1,134217728,134217728,1,0,1,134217728,0,1,0,1,134217729,0,1,0,0,134217729,0,1,0,9,134217728] := by decide +kernel
#print axioms observation_24

-- owner mask bit 4
theorem observation_25 : «observe$fuel» (m := Option) replayFuel #[68719476736,0,1,68719476736,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[68719476736,68719476736,0,1,0,1,68719476736,68719476736,1,0,1,68719476736,0,1,0,1,68719476737,0,1,0,0,68719476737,0,1,0,9,68719476736] := by decide +kernel
#print axioms observation_25

-- owner mask bit 5
theorem observation_26 : «observe$fuel» (m := Option) replayFuel #[35184372088832,0,1,35184372088832,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[35184372088832,35184372088832,0,1,0,1,35184372088832,35184372088832,1,0,1,35184372088832,0,1,0,1,35184372088833,0,1,0,0,35184372088833,0,1,0,9,35184372088832] := by decide +kernel
#print axioms observation_26

-- owner mask bit 6
theorem observation_27 : «observe$fuel» (m := Option) replayFuel #[18014398509481984,0,1,18014398509481984,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[18014398509481984,18014398509481984,0,1,0,1,18014398509481984,18014398509481984,1,0,1,18014398509481984,0,1,0,1,18014398509481985,0,1,0,0,18014398509481985,0,1,0,9,18014398509481984] := by decide +kernel
#print axioms observation_27

-- owner mask bit 7
theorem observation_28 : «observe$fuel» (m := Option) replayFuel #[9223372036854775808,0,1,9223372036854775808,1,9,0,0,0,0,0,4,0,0,0,3,0,0,0,5,9,0,0,7,0,0,0] = some #[9223372036854775808,9223372036854775808,0,1,0,1,9223372036854775808,9223372036854775808,1,0,1,9223372036854775808,0,1,0,1,9223372036854775809,0,1,0,0,9223372036854775809,0,1,0,9,9223372036854775808] := by decide +kernel
#print axioms observation_28
