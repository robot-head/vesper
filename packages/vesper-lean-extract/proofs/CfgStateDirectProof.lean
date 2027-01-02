import CfgExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 1500

-- empty header and missing Fns entry
theorem observation_0 : «observe_header$fuel» (m:=Option) replayFuel #[0,9,10,0,0,0,0] 3 0 #[] #[0,3] #[0,1] #[0] #[0] = some #[3,0,7,0,0,0,0,4294967295,9,10,0,0,0,0,0,2,0,0,4294967295,0,0,4294967295,2,0,0,4294967295,0,0,4294967295,1,0,0,0,0,0,1,0] := by decide +kernel

-- single parameter and typed value/local ranks
theorem observation_1 : «observe_header$fuel» (m:=Option) replayFuel #[1,7,1,0,12,0,0,9,10,0,0,1,5,13,1,7,12] 3 0 #[0,0,0,4] #[7,9] #[5,6] #[0,1] #[0,1,2] = some #[3,0,17,0,0,0,0,3,9,10,2,1,1,7,1,4,0,12,1,5,13,1,7,12,2,1,0,12,0,0,4294967295,2,1,1,13,0,0,4294967295,2,7,1,4,0,12,0,0,0,0,0,3,12,13,0] := by decide +kernel

-- projected argument count shifts subsequent rows
theorem observation_2 : «observe_header$fuel» (m:=Option) replayFuel #[99,99,99,2,7,1,2,4,9,12,20,30,8,2,1,5,14,40,50,9,10,2,1,2,3,4,3,7,8,9,2,2,22,9,23,2,7,12,8,14] 3 3 #[0,0,0,1] #[8,7] #[2,9,3] #[0,1,2] #[0,1,2,3,4] = some #[3,3,37,0,0,0,0,0,9,10,4,1,2,7,1,7,2,12,8,2,15,1,14,2,2,22,9,23,2,7,12,8,14,2,1,1,14,1,0,12,3,1,2,22,1,3,23,0,0,4294967295,3,7,1,7,2,12,8,2,15,1,14,0,0,0,0,0,5,12,14,22,23,0] := by decide +kernel

-- first and last values and absent between
theorem observation_3 : «observe_header$fuel» (m:=Option) replayFuel #[0,9,10,0,0,5,0,100,4,101,9,102,15,103,21,104,2,3,12,4,13] 3 0 #[] #[3,4,8] #[0,1,4,8,9,15,21,22] #[] #[0,1,2,6,7] = some #[3,0,21,0,0,0,0,4294967295,9,10,7,1,0,5,0,100,4,101,9,102,15,103,21,104,2,3,12,4,13,3,1,0,12,1,1,13,0,0,4294967295,8,1,2,100,0,0,4294967295,1,3,101,0,0,4294967295,1,4,102,1,5,103,1,6,104,0,0,4294967295,0,5,12,13,100,104,0] := by decide +kernel

-- duplicate slot lookup returns first row
theorem observation_4 : «observe_header$fuel» (m:=Option) replayFuel #[0,9,10,0,0,1,2,9,3,3,11,3,12,4,13] 3 0 #[] #[3,4] #[2] #[] #[0,1] = some #[3,0,15,0,0,0,0,4294967295,9,10,4,1,0,1,2,9,3,3,11,3,12,4,13,2,1,0,11,1,2,13,1,1,3,9,0,2,11,12] := by decide +kernel

-- duplicate ordered value lookup returns first row
theorem observation_5 : «observe_header$fuel» (m:=Option) replayFuel #[0,9,10,0,0,3,2,9,2,10,3,11,0] 3 0 #[] #[] #[2,3,4] #[] #[0,1,2] = some #[3,0,13,0,0,0,0,4294967295,9,10,3,1,0,3,2,9,2,10,3,11,0,0,3,1,0,9,1,2,11,0,0,4294967295,0,3,9,10,11] := by decide +kernel

-- register bits exact 64 words
theorem observation_6 : «observe_header$fuel» (m:=Option) replayFuel #[0,9,10,0,0,0,64,1,100,2,101,3,102,4,103,5,104,6,105,7,106,8,107,9,108,10,109,11,110,12,111,13,112,14,113,15,114,16,115,17,116,18,117,19,118,20,119,21,120,22,121,23,122,24,123,25,124,26,125,27,126,28,127,29,128,30,129,31,130,32,131,33,132,34,133,35,134,36,135,37,136,38,137,39,138,40,139,41,140,42,141,43,142,44,143,45,144,46,145,47,146,48,147,49,148,50,149,51,150,52,151,53,152,54,153,55,154,56,155,57,156,58,157,59,158,60,159,61,160,62,161,63,162,64,163] 3 0 #[] #[1,64,65] #[0] #[] #[0,63,64] = some #[3,0,135,0,0,0,0,4294967295,9,10,64,1,0,0,64,1,100,2,101,3,102,4,103,5,104,6,105,7,106,8,107,9,108,10,109,11,110,12,111,13,112,14,113,15,114,16,115,17,116,18,117,19,118,20,119,21,120,22,121,23,122,24,123,25,124,26,125,27,126,28,127,29,128,30,129,31,130,32,131,33,132,34,133,35,134,36,135,37,136,38,137,39,138,40,139,41,140,42,141,43,142,44,143,45,144,46,145,47,146,48,147,49,148,50,149,51,150,52,151,53,152,54,153,55,154,56,155,57,156,58,157,59,158,60,159,61,160,62,161,63,162,64,163,3,1,0,100,1,63,163,0,0,4294967295,1,0,0,4294967295,0,3,100,163,0] := by decide +kernel

-- 65 bits allocate second word
theorem observation_7 : «observe_header$fuel» (m:=Option) replayFuel #[0,9,10,0,0,2,1,20,7,21,63,1,100,2,101,3,102,4,103,5,104,6,105,7,106,8,107,9,108,10,109,11,110,12,111,13,112,14,113,15,114,16,115,17,116,18,117,19,118,20,119,21,120,22,121,23,122,24,123,25,124,26,125,27,126,28,127,29,128,30,129,31,130,32,131,33,132,34,133,35,134,36,135,37,136,38,137,39,138,40,139,41,140,42,141,43,142,44,143,45,144,46,145,47,146,48,147,49,148,50,149,51,150,52,151,53,152,54,153,55,154,56,155,57,156,58,157,59,158,60,159,61,160,62,161,63,162] 3 0 #[] #[63] #[1,7] #[] #[62,63,64,65] = some #[3,0,137,0,0,0,0,4294967295,9,10,65,2,0,2,1,20,7,21,63,1,100,2,101,3,102,4,103,5,104,6,105,7,106,8,107,9,108,10,109,11,110,12,111,13,112,14,113,15,114,16,115,17,116,18,117,19,118,20,119,21,120,22,121,23,122,24,123,25,124,26,125,27,126,28,127,29,128,30,129,31,130,32,131,33,132,34,133,35,134,36,135,37,136,38,137,39,138,40,139,41,140,42,141,43,142,44,143,45,144,46,145,47,146,48,147,49,148,50,149,51,150,52,151,53,152,54,153,55,154,56,155,57,156,58,157,59,158,60,159,61,160,62,161,63,162,1,1,62,162,2,1,63,20,1,64,21,0,4,162,20,21,0] := by decide +kernel

-- full-width value IDs preserved and symbol narrows
theorem observation_8 : «observe_header$fuel» (m:=Option) replayFuel #[1,4294967297,3,0,4294967298,0,0,4294967299,4294967300,0,0,2,0,1,18446744073709551615,4294967297,1,4294967297,4294967298] 3 0 #[] #[1] #[0,18446744073709551615,4294967295] #[0] #[0,2] = some #[3,0,19,0,0,0,0,4294967295,3,4,3,1,1,1,3,4,0,2,2,0,1,18446744073709551615,1,1,1,2,1,1,0,2,3,1,1,1,1,2,1,0,0,4294967295,1,1,3,4,0,2,2,2,1] := by decide +kernel

-- wild pattern head only
theorem observation_9 : «observe_pattern$fuel» (m:=Option) replayFuel #[0,11,22] #[3] #[16] 0 = some #[3,1,16] := by decide +kernel

-- bind local symbol
theorem observation_10 : «observe_pattern$fuel» (m:=Option) replayFuel #[1,11,22,7] #[7,8] #[0] 0 = some #[4,1,1] := by decide +kernel

-- bind missing symbol ignored
theorem observation_11 : «observe_pattern$fuel» (m:=Option) replayFuel #[1,11,22,99] #[7,8] #[16] 0 = some #[4,1,16] := by decide +kernel

-- literal body words
theorem observation_12 : «observe_pattern$fuel» (m:=Option) replayFuel #[0,0,2,11,22,0,42,0] #[3] #[2] 2 = some #[8,1,2] := by decide +kernel

-- range body two literal patterns
theorem observation_13 : «observe_pattern$fuel» (m:=Option) replayFuel #[5,11,22,1,2,11,22,0,42,0,2,11,22,0,42,0] #[3] #[2] 0 = some #[16,1,2] := by decide +kernel

-- empty tuple pattern
theorem observation_14 : «observe_pattern$fuel» (m:=Option) replayFuel #[3,11,22,0] #[1] #[0] 0 = some #[4,1,0] := by decide +kernel

-- tuple with bind and wild
theorem observation_15 : «observe_pattern$fuel» (m:=Option) replayFuel #[3,11,22,3,1,11,22,7,0,11,22,1,11,22,8] #[7,8,9] #[0] 0 = some #[15,1,3] := by decide +kernel

-- nested tuple binding order
theorem observation_16 : «observe_pattern$fuel» (m:=Option) replayFuel #[3,11,22,3,3,11,22,2,1,11,22,8,2,11,22,0,42,0,1,11,22,7,3,11,22,0] #[7,8,9] #[4] 0 = some #[26,1,7] := by decide +kernel

-- constructor named field skip
theorem observation_17 : «observe_pattern$fuel» (m:=Option) replayFuel #[0,0,4,11,22,99,3,3,200,1,11,22,7,201,1,11,22,9,202,0,11,22] #[7,8,9] #[2] 2 = some #[22,1,7] := by decide +kernel

-- nested constructor in tuple
theorem observation_18 : «observe_pattern$fuel» (m:=Option) replayFuel #[3,11,22,3,4,11,22,99,3,2,200,1,11,22,8,201,3,11,22,2,1,11,22,9,0,11,22,5,11,22,1,2,11,22,0,42,0,2,11,22,0,42,0,1,11,22,7] #[7,8,9] #[0] 0 = some #[47,1,7] := by decide +kernel

-- duplicate binding names set once
theorem observation_19 : «observe_pattern$fuel» (m:=Option) replayFuel #[4,11,22,99,3,2,200,1,11,22,7,201,1,11,22,7] #[7,8] #[16] 0 = some #[16,1,17] := by decide +kernel

-- unknown raw pattern kind head only
theorem observation_20 : «observe_pattern$fuel» (m:=Option) replayFuel #[99,11,22] #[7] #[1] 0 = some #[3,1,1] := by decide +kernel

-- second word bits and boundary
theorem observation_21 : «observe_pattern$fuel» (m:=Option) replayFuel #[3,11,22,3,1,11,22,64,1,11,22,65,1,11,22,70] #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70] #[0,0] 0 = some #[16,2,9223372036854775808,33] := by decide +kernel

-- truncated destination bitset ignores out-of-range slot
theorem observation_22 : «observe_pattern$fuel» (m:=Option) replayFuel #[1,11,22,65] #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] #[0] 0 = some #[4,1,0] := by decide +kernel

-- raw absent bind payload defaults zero
theorem observation_23 : «observe_pattern$fuel» (m:=Option) replayFuel #[1,0,0] #[0,9] #[0] 0 = some #[4,1,1] := by decide +kernel

-- empty function block count
theorem observation_24 : «observe_graph$fuel» (m:=Option) replayFuel #[] #[] #[] 7 0 0 = some #[0,0] := by decide +kernel

-- single return
theorem observation_25 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,1] #[0,4,0,0,0,4,1] #[] 7 0 1 = some #[1,0,4,0,0,0,4,1,3,1,18446744073709551615] := by decide +kernel

-- single self cycle
theorem observation_26 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,0,0] #[0,4,0,0,1,4,2] #[] 7 0 1 = some #[1,0,4,0,0,1,4,2,3,1,18446744073709551615] := by decide +kernel

-- jump chain and unreachable tail
theorem observation_27 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0] #[0,4,0,0,1,4,2,6,4,0,0,1,10,2,12,4,0,0,0,16,1,17,4,0,0,1,21,2] #[] 7 0 4 = some #[4,0,4,0,0,1,4,2,3,6,4,0,0,1,10,2,9,12,4,0,0,0,16,1,15,17,4,0,0,1,21,2,20,4,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615] := by decide +kernel

-- branch diamond shared successor
theorem observation_28 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,10,1,2,0,0,0,0,3,0,0,0,0,0,3,0,0,0,0,0,1,0,0,0,0] #[0,4,0,0,2,4,3,7,4,0,0,1,11,2,13,4,0,0,1,17,2,19,4,0,0,0,23,1,24,4,0,0,4,28,0] #[] 7 0 5 = some #[5,0,4,0,0,2,4,3,3,7,4,0,0,1,11,2,10,13,4,0,0,1,17,2,16,19,4,0,0,0,23,1,22,24,4,0,0,4,28,0,27,5,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615] := by decide +kernel

-- branch duplicate edge
theorem observation_29 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,10,1,1,0,0,0,0,1] #[0,4,0,0,2,4,3,7,4,0,0,0,11,1] #[] 7 0 2 = some #[2,0,4,0,0,2,4,3,3,7,4,0,0,0,11,1,10,2,18446744073709551615,18446744073709551615] := by decide +kernel

-- back edge cycle
theorem observation_30 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,1,0,0,0,0,0,10,2,0,0,0,0,0,1,0,0,0,0,0,1] #[0,4,0,0,1,4,2,6,4,0,0,2,10,3,13,4,0,0,1,17,2,19,4,0,0,0,23,1] #[] 7 0 4 = some #[4,0,4,0,0,1,4,2,3,6,4,0,0,2,10,3,9,13,4,0,0,1,17,2,16,19,4,0,0,0,23,1,22,4,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615] := by decide +kernel

-- out of range raw targets
theorem observation_31 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,10,9,1,0,0,0,0,1] #[0,4,0,0,2,4,3,7,4,0,0,0,11,1] #[] 7 0 2 = some #[2,0,4,0,0,2,4,3,3,7,4,0,0,0,11,1,10,2,18446744073709551615,18446744073709551615] := by decide +kernel

-- match nested pattern targets
theorem observation_32 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,5,2,3,0,0,2,1,0,0,3,4,0,0,8,1,1,100,1,0,0,4,1,0,0,0,2,0,0,0,0,5,1,0,0,3,0,0,0,0,0,1,0,0,0,0,1] #[0,4,0,0,3,4,26,30,4,0,2,0,39,1,40,4,2,0,0,44,1,45,4,2,0,0,49,1] #[0,1,0,0,0,0,0,0,3,34,5,1,1,0,0,0,0,0,0,1,39,0] 7 0 4 = some #[4,0,4,0,0,3,4,26,3,30,4,0,2,0,39,1,33,40,4,2,0,0,44,1,43,45,4,2,0,0,49,1,48,4,18446744073709551615,35,18446744073709551615,18446744073709551615] := by decide +kernel

-- unreachable match still records arm bind
theorem observation_33 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,1,0,0,0,0,5,1,0,0,0,2,0,0,0,0,5,1,0,0,3,0] #[0,4,0,0,0,4,1,5,4,0,0,3,9,6,15,4,0,1,0,24,1] #[0,1,0,0,0,0,0,0,3,19,5] 7 0 3 = some #[3,0,4,0,0,0,4,1,3,5,4,0,0,3,9,6,8,15,4,0,1,0,24,1,18,3,18446744073709551615,18446744073709551615,20] := by decide +kernel

-- duplicate match arm targets
theorem observation_34 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,5,2,0,0,0,1,4,0,0,8,1,1,100,1,0,0,3,1,0,0,0,0,5,1,0,0,3,0,0,0,0,0,1] #[0,4,0,0,3,4,18,22,4,0,1,0,31,1,32,4,1,0,0,36,1] #[0,1,0,0,0,0,0,0,3,26,5] 7 0 3 = some #[3,0,4,0,0,3,4,18,3,22,4,0,1,0,31,1,25,32,4,1,0,0,36,1,35,3,18446744073709551615,27,18446744073709551615] := by decide +kernel

-- arm target first nonbind remains absent
theorem observation_35 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,5,1,0,0,0,1,0,0,0,0,5,1,0,0,3,0] #[0,4,0,0,3,4,6,10,4,0,2,0,19,1] #[0,1,0,0,0,0,0,0,1,14,0,1,1,0,0,0,0,0,0,3,14,5] 7 0 2 = some #[2,0,4,0,0,3,4,6,3,10,4,0,2,0,19,1,13,2,18446744073709551615,18446744073709551615] := by decide +kernel

-- local exit converts unreachable to return
theorem observation_36 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,42,7] #[0,4,0,2,4,6,0] #[0,1,0,0,0,0,0,0,1,4,0,1,1,0,0,0,0,0,0,21,4,2] 7 0 1 = some #[1,0,4,0,1,0,4,1,3,1,18446744073709551615] := by decide +kernel

-- foreign exit remains unreachable
theorem observation_37 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,42,8] #[0,4,0,2,4,6,0] #[0,1,0,0,0,0,0,0,1,4,0,1,1,0,0,0,0,0,0,21,4,2] 7 0 1 = some #[1,0,4,0,2,4,6,0,3,1,18446744073709551615] := by decide +kernel

-- nonterminal exit remains unreachable when last instruction differs
theorem observation_38 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,42,7] #[0,4,0,2,4,6,0] #[0,1,0,0,0,0,0,0,21,4,2,1,1,0,0,0,0,0,0,1,6,0] 7 0 1 = some #[1,0,4,0,2,4,6,0,3,1,18446744073709551615] := by decide +kernel

-- ordinary return not rewritten
theorem observation_39 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,42,7,0] #[0,4,0,1,0,6,1] #[0,1,0,0,0,0,0,0,21,4,2] 7 0 1 = some #[1,0,4,0,1,0,6,1,3,1,18446744073709551615] := by decide +kernel

-- local exit arm with bind retained
theorem observation_40 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,5,1,0,0,0,1,0,0,0,0,5,1,0,0,3,42,7,0,0,0,0,1] #[0,4,0,0,3,4,6,10,4,0,2,4,21,0,21,4,2,0,0,25,1] #[0,1,0,0,0,0,0,0,3,14,5,1,1,0,0,0,0,0,0,21,19,2] 7 0 3 = some #[3,0,4,0,0,3,4,6,3,10,4,0,1,0,19,1,13,21,4,2,0,0,25,1,24,3,18446744073709551615,15,18446744073709551615] := by decide +kernel

-- block base offset and relative targets
theorem observation_41 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,10,1,2,0,0,0,0,1,0,0,0,0,1,0] #[0,0,0,0,4,0,0,0,0,0,0,4,0,0,0,4,0,0,2,4,3,7,4,0,0,0,11,1,12,4,0,0,1,16,2] #[] 7 2 3 = some #[3,0,4,0,0,2,4,3,3,7,4,0,0,0,11,1,10,12,4,0,0,1,16,2,15,3,18446744073709551615,18446744073709551615,18446744073709551615] := by decide +kernel

-- header incoming pairs and parameters
theorem observation_42 : «observe_graph$fuel» (m:=Option) replayFuel #[0,2,0,1,9,2,10,2,5,6,0] #[0,10,0,0,0,10,1] #[] 7 0 1 = some #[1,0,10,0,0,0,10,1,7,1,18446744073709551615] := by decide +kernel

-- raw missing block row defaults unreachable
theorem observation_43 : «observe_graph$fuel» (m:=Option) replayFuel #[0,0,0,0,1,0] #[0,4,0,0,1,4,2] #[] 7 0 2 = some #[2,0,4,0,0,1,4,2,3,0,0,0,0,4,0,0,3,2,18446744073709551615,18446744073709551615] := by decide +kernel

-- empty arguments and value list
theorem observation_44 : «observe_args$fuel» (m:=Option) replayFuel #[0,0] #[3] #[1] #[0] #[0] 0 1 = some #[1,1,0,1,0,1,0] := by decide +kernel

-- copy argument uses value only
theorem observation_45 : «observe_args$fuel» (m:=Option) replayFuel #[1,0,1,4,0,0] #[3,4] #[1,2] #[0] #[0] 0 5 = some #[5,1,4,1,0,1,4] := by decide +kernel

-- inout place-root marks use and def
theorem observation_46 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,2,4,0,0] #[3,4] #[1,2] #[0] #[0] 0 5 = some #[5,1,9,1,1,1,9] := by decide +kernel

-- inout missing root is not a place
theorem observation_47 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,1,0,0,0] #[3,4] #[1,2] #[0] #[0] 0 5 = some #[5,1,4,1,0,1,4] := by decide +kernel

-- sink and out raw pass do not mark roots
theorem observation_48 : «observe_args$fuel» (m:=Option) replayFuel #[2,2,1,4,0,3,2,5,0,0] #[3,4] #[1,2] #[0] #[0] 0 9 = some #[9,1,12,1,0,1,12] := by decide +kernel

-- argument root symbol+one and missing value independent
theorem observation_49 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,99,5,7,0] #[3,4] #[1,2] #[0] #[0] 0 5 = some #[5,1,2,1,2,1,2] := by decide +kernel

-- unknown root ignored but argument value preserved
theorem observation_50 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,2,99,7,0] #[3,4] #[1,2] #[0] #[0] 0 5 = some #[5,1,8,1,0,1,8] := by decide +kernel

-- argument rows + value list union over existing state
theorem observation_51 : «observe_args$fuel» (m:=Option) replayFuel #[99,99,99,3,1,2,5,10,1,7,4,0,0,1,6,0,3,2,7,9] #[3,4,5] #[1,2,7] #[1] #[4] 3 16 = some #[16,1,59,1,7,1,59] := by decide +kernel

-- duplicate roots idempotent and zero count
theorem observation_52 : «observe_args$fuel» (m:=Option) replayFuel #[2,1,1,4,0,1,2,4,9,2,1,1] #[3,4] #[1,2] #[0] #[0] 0 9 = some #[9,1,13,1,1,1,13] := by decide +kernel

-- root narrow from raw wide word
theorem observation_53 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,1,4294967298,0,0] #[1] #[1] #[0] #[0] 0 5 = some #[5,1,3,1,1,1,3] := by decide +kernel

-- cross word argument and slot boundary
theorem observation_54 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,2,65,0,1,1] #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64] #[1,2] #[0,0] #[0,0] 0 5 = some #[5,2,9223372036854775808,2,2,9223372036854775808,0,2,9223372036854775808,3] := by decide +kernel

-- truncated uses bitset ignore second word
theorem observation_55 : «observe_args$fuel» (m:=Option) replayFuel #[1,1,1,65,0,0] #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64] #[1] #[0] #[0] 0 5 = some #[5,1,9223372036854775808,1,9223372036854775808,1,9223372036854775808] := by decide +kernel

-- empty set accepts no writes
theorem observation_56 : «observe_sets$fuel» (m:=Option) replayFuel 0 #[] #[0,1,1,1] #[] 0 0 #[0,0] = some #[1,0,0,0,1,0] := by decide +kernel

-- one bit added, removed exactly once
theorem observation_57 : «observe_sets$fuel» (m:=Option) replayFuel 1 #[0] #[0,0,1,0,1,0] #[] 0 1 #[] = some #[2,1,0,1,0,1,0,0] := by decide +kernel

-- bit63 and bit64 different words
theorem observation_58 : «observe_sets$fuel» (m:=Option) replayFuel 2 #[0,0] #[0,63,0,64,1,63] #[] 0 2 #[] = some #[1,1,2,0,1,2,0,1,0] := by decide +kernel

-- None membership leaves state
theorem observation_59 : «observe_sets$fuel» (m:=Option) replayFuel 1 #[5] #[0,18446744073709551615,1,18446744073709551615] #[] 0 1 #[] = some #[1,0,1,5,1,5,0] := by decide +kernel

-- out of range add/removal leave state
theorem observation_60 : «observe_sets$fuel» (m:=Option) replayFuel 1 #[5] #[0,64,1,64] #[] 0 1 #[] = some #[1,0,1,5,1,5,0] := by decide +kernel

-- block union exact words and preserves existing bits
theorem observation_61 : «observe_sets$fuel» (m:=Option) replayFuel 2 #[1,2] #[] #[16,32,4,8] 1 2 #[0,4,0,5,1,2,1,67,1,68] = some #[0,2,1,2,2,5,10,5,1,0,1,1,0] := by decide +kernel

-- raw out of block member reaches following word
theorem observation_62 : «observe_sets$fuel» (m:=Option) replayFuel 1 #[0] #[] #[0,1] 0 1 #[0,64,1,0,0,0] = some #[0,1,0,1,0,3,1,1,0] := by decide +kernel

-- raw missing block union defaults zero
theorem observation_63 : «observe_sets$fuel» (m:=Option) replayFuel 2 #[1,2] #[] #[4] 3 2 #[3,0] = some #[0,2,1,2,2,1,2,1,0] := by decide +kernel

-- sentinel block membership never claimed
theorem observation_64 : «observe_sets$fuel» (m:=Option) replayFuel 1 #[0] #[] #[18446744073709551615] 0 1 #[0,18446744073709551615,0,63] = some #[0,1,0,1,18446744073709551615,2,0,1] := by decide +kernel

-- truncated union destination ignores extra words
theorem observation_65 : «observe_sets$fuel» (m:=Option) replayFuel 1 #[1] #[] #[2,4] 0 2 #[0,65] = some #[0,1,1,1,3,1,0] := by decide +kernel

-- set constructor clears every initially unfilled word
theorem observation_66 : «observe_sets$fuel» (m:=Option) replayFuel 2 #[] #[] #[] 0 0 #[] = some #[0,2,0,0,2,0,0,0] := by decide +kernel

-- standalone value list uses its first value not count
theorem observation_67 : «observe_args$fuel» (m:=Option) replayFuel #[0,1,7] #[] #[1,7] #[0] #[0] 0 1 = some #[1,1,0,1,0,1,2] := by decide +kernel
