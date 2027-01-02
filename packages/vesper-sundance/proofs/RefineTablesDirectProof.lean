import RefineTablesExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 1800

-- empty list and empty function registry
theorem observation_0 : «observe_tables$fuel» (m:=Option) replayFuel #[] 0 #[] #[] #[] #[] false = some #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

-- one boolean placeholder roundtrip
theorem observation_1 : «observe_tables$fuel» (m:=Option) replayFuel #[0,3,1,2] 0 #[0,1] #[0,1,1,8] #[] #[] false = some #[1,1,0,1,1,1,3,1,0,1,2,1,0,3,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,1,1,2,1,1,2,0,1,2,0,0,2,1,1,2,0,1,2,1,8,0,0,0,0,0,0,0,0] := by decide +kernel

-- multiple terms preserve definedness and ordered wires
theorem observation_2 : «observe_tables$fuel» (m:=Option) replayFuel #[1,18,2,2,4,2,17,3,6,8,10,0,19,1,12] 0 #[2,0,1,99] #[2,4,0,1] #[2,4,6,8,10,12] #[0,0,6,2,2,3,3,3,3] false = some #[3,3,1,2,0,3,2,3,1,3,18,17,19,3,0,2,5,6,2,4,6,8,10,12,1,0,19,1,12,1,1,18,2,2,4,1,2,17,3,6,8,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,3,1,0,3,1,2,0,3,2,3,1,1,2,1,4,0,0,0,0,0,0,0,0,1,1,2,3,3,2,0,3,6,1,2,0,1,2,0,6,2,3,1,2,3,1,2,2,0,2,4,1,0,0,0,0,0,0,0,0,1,1,1] := by decide +kernel

-- empty zero-width term raw roundtrip but declaration rejects
theorem observation_3 : «observe_tables$fuel» (m:=Option) replayFuel #[1,7,0] 0 #[0] #[1,1] #[] #[] false = some #[1,1,1,1,0,1,7,1,0,0,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

-- empty arguments admit zero arity
theorem observation_4 : «observe_tables$fuel» (m:=Option) replayFuel #[] 0 #[] #[1,1,0,1,2,128] #[] #[] true = some #[0,0,0,0,0,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,1,2,0,0,2,0,0,0,0,2,1,1,2,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,2,3,0,0,0,3,0,0,0,0,0,3,1,1,0,3,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,3,4,0,0,0,0,4,0,0,0,0,0,0,4,1,1,0,2,4,1,1,1,128,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- invalid result width zero and too large preserve registry
theorem observation_5 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,1,2] 0 #[] #[1,0,1,129,1,1] #[] #[] true = some #[1,1,1,1,1,1,3,1,0,1,2,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,1,2,0,1,2,0,0,1,1,1,1,2,1,1,2,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- invalid result Boolean width rejects
theorem observation_6 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,1,2] 0 #[] #[0,2,0,1] #[] #[] false = some #[1,1,1,1,1,1,3,1,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1,0,1,1,0,0,0,0,0,0,0,0] := by decide +kernel

-- invalid argument Boolean width rejects
theorem observation_7 : «observe_tables$fuel» (m:=Option) replayFuel #[0,3,2,2,4] 0 #[0] #[1,1] #[] #[] true = some #[1,1,0,1,2,1,3,1,0,2,2,4,1,0,3,2,2,4,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- argument width beyond 128 rejects
theorem observation_8 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,129,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258] 0 #[0] #[1,1] #[] #[] false = some #[1,1,1,1,129,1,3,1,0,129,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,1,1,3,129,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

-- arity exactly eight accepted
theorem observation_9 : «observe_tables$fuel» (m:=Option) replayFuel #[0,3,1,2,1,4,1,4,2,5,1,6,0,6,1,8,1,7,1,10,2,8,1,12,0,9,1,14,1,10,1,16] 0 #[0,7] #[1,8] #[] #[] false = some #[8,8,0,1,2,0,1,2,0,1,8,1,1,1,1,1,1,1,1,8,3,4,5,6,7,8,9,10,8,0,1,2,3,4,5,6,7,8,2,4,6,8,10,12,14,16,1,0,3,1,2,1,1,10,1,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,8,1,0,8,0,1,2,0,1,2,0,1,8,1,1,1,1,1,1,1,1,1,1,1,8,0,0,0,0,0,0,0,0] := by decide +kernel

-- arity nine refuses transactionally
theorem observation_10 : «observe_tables$fuel» (m:=Option) replayFuel #[0,3,1,2,0,4,1,4,0,5,1,6,0,6,1,8,0,7,1,10,0,8,1,12,0,9,1,14,0,10,1,16,0,11,1,18] 0 #[] #[1,8] #[] #[] true = some #[9,9,0,0,0,0,0,0,0,0,0,9,1,1,1,1,1,1,1,1,1,9,3,4,5,6,7,8,9,10,11,9,0,1,2,3,4,5,6,7,8,9,2,4,6,8,10,12,14,16,18,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- unknown non-Boolean sort tags raw admit; not logic validity
theorem observation_11 : «observe_tables$fuel» (m:=Option) replayFuel #[77,99,1,2] 0 #[0] #[99,3] #[] #[] true = some #[1,1,77,1,1,1,99,1,0,1,2,1,77,99,1,2,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,1,2,0,1,2,0,0,1,77,1,1,2,1,99,2,1,3,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- missing final width is absent and declares default zero refusal
theorem observation_12 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,1,2,2,5,1,4] 1 #[0,1] #[1,1] #[] #[] true = some #[2,2,1,2,1,1,2,3,5,2,0,1,2,2,4,1,1,3,1,2,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- missing definedness prevents read but not sort-only declaration
theorem observation_13 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,1,2,2,5,1,4] 2 #[0,1] #[1,1] #[] #[] false = some #[2,2,1,2,2,1,1,1,3,2,0,1,2,2,4,1,1,3,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,2,1,0,2,1,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0] := by decide +kernel

-- missing start prevents read but not sort-only declaration
theorem observation_14 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,1,2,2,5,1,4] 3 #[0,1] #[1,1] #[] #[] false = some #[2,2,1,2,2,1,1,2,3,5,1,0,2,2,4,1,1,3,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,2,1,0,2,1,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0] := by decide +kernel

-- short wire array defaults missing bits to zero
theorem observation_15 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,3,2,4,6] 4 #[0] #[1,1] #[2,4,0] #[0,0,3] false = some #[1,1,1,1,3,1,3,1,0,2,2,4,1,1,3,3,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1,3,1,1,1,1,0,0,0,0,0,0,0,0,1] := by decide +kernel

-- missing kind hides term from length and index, trailing fields retained
theorem observation_16 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,1,2,2,5,1,4] 5 #[0,1] #[1,1] #[] #[] false = some #[1,1,1,2,1,1,2,3,5,2,0,1,2,2,4,1,1,3,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0] := by decide +kernel

-- raw start wraps on copy range; not valid packed offset
theorem observation_17 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,2,2,4] 6 #[0] #[1,1] #[2] #[18446744073709551615,0,2] false = some #[1,1,1,1,2,1,3,1,18446744073709551615,2,2,4,1,1,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1,2,1,1,1,1,0,0,0,0,0,0,0,0,0] := by decide +kernel

-- wire equality zero length vacuous even extreme starts
theorem observation_18 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,2,2,4] 0 #[] #[] #[8,9] #[18446744073709551615,18446744073709551615,0,0,0,0] false = some #[1,1,1,1,2,1,3,1,0,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1] := by decide +kernel

-- wire equality offsets distinguish equal and unequal slices
theorem observation_19 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,3,2,4,6,2,5,2,4,6] 0 #[] #[] #[8,4,6,4] #[1,1,2,3,1,2,0,0,2,2,2,2] false = some #[2,2,1,2,2,3,2,2,3,5,2,0,3,5,2,4,6,4,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by decide +kernel

-- both missing wire defaults differ
theorem observation_20 : «observe_tables$fuel» (m:=Option) replayFuel #[] 0 #[] #[] #[] #[0,0,1,18446744073709551615,18446744073709551615,1] false = some #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

-- missing left zero can equal present zero; right missing one can equal present one
theorem observation_21 : «observe_tables$fuel» (m:=Option) replayFuel #[1,3,2,1,0] 0 #[] #[] #[0,1] #[2,0,1,0,2,1,2,1,1,1,2,1] false = some #[1,1,1,1,2,1,3,1,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0] := by decide +kernel

-- declaration result order and cumulative argument offsets
theorem observation_22 : «observe_tables$fuel» (m:=Option) replayFuel #[1,31,2,2,4,0,33,1,6] 0 #[] #[1,16,0,1,2,32,1,0,1,1] #[] #[] true = some #[2,2,1,0,2,2,1,2,31,33,2,0,2,3,2,4,6,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,1,2,0,2,2,0,0,2,1,0,2,2,1,2,1,1,2,1,16,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,2,3,0,2,2,3,0,0,2,4,1,0,1,0,4,2,1,2,1,3,1,1,0,3,1,16,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,3,4,0,2,2,2,4,0,0,2,4,6,1,0,1,0,1,0,6,2,1,2,1,2,1,4,1,1,0,2,4,1,16,1,32,1,1,7,1,0,1,1,1,0,1,33,1,44,1,0,0,4,0,2,2,2,4,0,0,2,4,6,1,0,1,0,1,0,6,2,1,2,1,2,1,4,1,1,0,2,4,1,16,1,32,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,4,5,0,2,2,2,2,5,0,0,2,4,6,8,1,0,1,0,1,0,1,0,8,2,1,2,1,2,1,2,1,5,1,1,0,2,1,5,1,16,1,32,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- 128-bit argument exact boundary
theorem observation_23 : «observe_tables$fuel» (m:=Option) replayFuel #[2,3,128,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256] 0 #[0] #[1,128,0,1] #[] #[] true = some #[1,1,2,1,128,1,3,1,0,128,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,1,2,3,128,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,1,2,0,1,2,0,0,1,2,1,128,2,1,1,2,1,128,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,2,3,0,1,1,3,0,0,1,2,2,2,2,128,128,3,1,1,0,3,1,128,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- large symbol identity and definedness raw preserved
theorem observation_24 : «observe_tables$fuel» (m:=Option) replayFuel #[18446744073709551615,18446744073709551615,2,18446744073709551615,0] 0 #[0] #[18446744073709551615,1] #[18446744073709551615,0] #[0,0,2] false = some #[1,1,18446744073709551615,1,2,1,18446744073709551615,1,0,2,18446744073709551615,0,1,18446744073709551615,18446744073709551615,2,18446744073709551615,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,18446744073709551615,1,2,1,18446744073709551615,1,1,0,0,0,0,0,0,0,0,1] := by decide +kernel

-- function declaration ignores packed wire payload and definedness by design
theorem observation_25 : «observe_tables$fuel» (m:=Option) replayFuel #[0,0,1,0,1,18446744073709551615,2,18446744073709551615,18446744073709551615] 0 #[0,1] #[0,1] #[] #[] true = some #[2,2,0,1,2,1,2,2,0,18446744073709551615,2,0,1,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,1,1,18446744073709551615,2,18446744073709551615,18446744073709551615,1,0,1,0,0,0,1,1,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1,1,1,2,0,2,2,0,0,2,0,1,2,1,2,2,1,0,2,1,1,1,1,7,1,0,1,1,1,0,1,33,1,44,1] := by decide +kernel

-- empty request leaves exact context
theorem observation_26 : «observe_fresh$fuel» (m:=Option) replayFuel 8 0 18 99 false #[] = some #[1,0,18,99,0,8,1,2,1,3,0] := by decide +kernel

-- one bool and one unsigned fresh result
theorem observation_27 : «observe_fresh$fuel» (m:=Option) replayFuel 8 0 18 99 false #[0,1,1,3] = some #[1,0,18,99,0,8,1,2,1,3,0,1,0,19,1,2,1,18,99,0,8,1,2,1,3,0,1,1,19,3,4,6,8,4,18,99,0,8,1,2,1,3,0] := by decide +kernel

-- signed fresh result consumes width
theorem observation_28 : «observe_fresh$fuel» (m:=Option) replayFuel 8 2 18 99 false #[2,3] = some #[1,2,18,99,0,8,1,2,1,3,0,1,2,19,3,6,8,10,5,18,99,0,8,1,2,1,3,0] := by decide +kernel

-- exact input budget then refusal
theorem observation_29 : «observe_fresh$fuel» (m:=Option) replayFuel 4 0 10 99 true #[1,4,0,1] = some #[1,0,10,99,1,4,1,2,1,3,0,1,1,11,4,2,4,6,8,4,10,99,1,4,1,2,1,3,0,0,4,10,99,1,4,1,2,1,3,0] := by decide +kernel

-- insufficient wires refuses without next change
theorem observation_30 : «observe_fresh$fuel» (m:=Option) replayFuel 4 3 10 99 true #[1,2,0,1] = some #[1,3,10,99,1,4,1,2,1,3,0,0,3,10,99,1,4,1,2,1,3,0,1,0,11,1,8,4,10,99,1,4,1,2,1,3,0] := by decide +kernel

-- zero width non-Boolean refusal
theorem observation_31 : «observe_fresh$fuel» (m:=Option) replayFuel 8 1 18 99 false #[1,0,1,1] = some #[1,1,18,99,0,8,1,2,1,3,0,0,1,18,99,0,8,1,2,1,3,0,1,1,19,1,4,2,18,99,0,8,1,2,1,3,0] := by decide +kernel

-- invalid Boolean width refusal
theorem observation_32 : «observe_fresh$fuel» (m:=Option) replayFuel 8 0 18 99 false #[0,0,0,2,0,1] = some #[1,0,18,99,0,8,1,2,1,3,0,0,0,18,99,0,8,1,2,1,3,0,0,0,18,99,0,8,1,2,1,3,0,1,0,19,1,2,1,18,99,0,8,1,2,1,3,0] := by decide +kernel

-- 128 width accepted, 129 refused
theorem observation_33 : «observe_fresh$fuel» (m:=Option) replayFuel 200 0 402 99 true #[1,129,2,128,1,1] = some #[1,0,402,99,1,200,1,2,1,3,0,0,0,402,99,1,200,1,2,1,3,0,1,2,403,128,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,128,402,99,1,200,1,2,1,3,0,1,1,403,1,258,129,402,99,1,200,1,2,1,3,0] := by decide +kernel

-- overflowed next raw refusal
theorem observation_34 : «observe_fresh$fuel» (m:=Option) replayFuel 16 18446744073709551615 34 99 false #[1,2,0,1] = some #[1,18446744073709551615,34,99,0,16,1,2,1,3,0,0,18446744073709551615,34,99,0,16,1,2,1,3,0,0,18446744073709551615,34,99,0,16,1,2,1,3,0] := by decide +kernel

-- next exact beyond input refusal
theorem observation_35 : «observe_fresh$fuel» (m:=Option) replayFuel 4 5 10 99 false #[1,1,0,1] = some #[1,5,10,99,0,4,1,2,1,3,0,0,5,10,99,0,4,1,2,1,3,0,0,5,10,99,0,4,1,2,1,3,0] := by decide +kernel

-- zero builder inputs raw; usable context constructor premise
theorem observation_36 : «observe_fresh$fuel» (m:=Option) replayFuel 0 0 0 99 false #[0,1,1,1] = some #[1,0,0,99,0,0,0,0,0,0,0,0,99,0,0,0,0,0,0,0,0,99,0,0,0,0,0] := by decide +kernel

-- maximum input count builder admitted
theorem observation_37 : «observe_fresh$fuel» (m:=Option) replayFuel 1048576 1048575 2097154 99 false #[0,1,0,1] = some #[1,1048575,2097154,99,0,1048576,1,2,1,3,0,1,0,2097155,1,2097152,1048576,2097154,99,0,1048576,1,2,1,3,0,0,1048576,2097154,99,0,1048576,1,2,1,3,0] := by decide +kernel

-- maximum input count plus one refused
theorem observation_38 : «observe_fresh$fuel» (m:=Option) replayFuel 1048577 0 2097156 99 false #[0,1] = some #[0] := by decide +kernel

-- raw unknown kind accepts valid width; kind validation caller premise
theorem observation_39 : «observe_fresh$fuel» (m:=Option) replayFuel 8 0 18 77 false #[99,2,18446744073709551615,1] = some #[1,0,18,77,0,8,1,2,1,3,0,1,99,19,2,2,4,2,18,77,0,8,1,2,1,3,0,1,18446744073709551615,19,1,6,3,18,77,0,8,1,2,1,3,0] := by decide +kernel

-- falsity polarity and assumed state preserved
theorem observation_40 : «observe_fresh$fuel» (m:=Option) replayFuel 12 1 27 55 true #[0,1,1,2] = some #[1,1,27,55,1,12,1,2,1,3,0,1,0,26,1,4,2,27,55,1,12,1,2,1,3,0,1,1,26,2,6,8,4,27,55,1,12,1,2,1,3,0] := by decide +kernel

-- fresh starts at next rather than existing graph gates
theorem observation_41 : «observe_fresh$fuel» (m:=Option) replayFuel 8 4 18 19 false #[1,1,2,2] = some #[1,4,18,19,0,8,1,2,1,3,0,1,1,19,1,10,5,18,19,0,8,1,2,1,3,0,1,2,19,2,12,14,7,18,19,0,8,1,2,1,3,0] := by decide +kernel

-- only valid is accepted; why does not grant authority
theorem observation_42 : «observe_admits$fuel» (m:=Option) replayFuel #[0,1,2,3,18446744073709551615] = some #[65536,1048576,32,64,65,1,1,0,0,0,0,0,0,0,0] := by decide +kernel

-- empty verdict stream exposes default limits
theorem observation_43 : «observe_admits$fuel» (m:=Option) replayFuel #[] = some #[65536,1048576,32,64,65] := by decide +kernel
