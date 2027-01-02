import RecoveryExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 600

-- ordinary function
theorem observation_0 : «observe_prefix$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,33,7,0,34,8,0,35,9,0,70,10,0] #[102,110,32,102,111,111,40,41,123,125] 0 = some #[1,0,1,2,1,0,0,0] := by decide +kernel

-- missing function name
theorem observation_1 : «observe_prefix$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,32,3,0,70,4,0] #[102,110,32,40] 0 = some #[1,0,0,0,0,0,0,0] := by decide +kernel

-- function self keyword
theorem observation_2 : «observe_prefix$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,22,3,0,32,7,0,33,8,0,70,9,0] #[102,110,32,115,101,108,102,40,41] 0 = some #[1,0,1,2,1,0,0,0] := by decide +kernel

-- copy struct
theorem observation_3 : «observe_prefix$fuel» (m:=Option) replayFuel #[14,0,0,0,4,0,8,5,0,0,11,0,3,12,0,39,15,0,70,16,0] #[99,111,112,121,32,115,116,114,117,99,116,32,70,111,111,59] 0 = some #[1,1,1,4,1,0,0,0] := by decide +kernel

-- public affine enum
theorem observation_4 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,50331648,0,3,0,15,4,0,0,10,0,9,11,0,0,15,0,3,16,0,70,19,0] #[112,117,98,32,97,102,102,105,110,101,32,101,110,117,109,32,70,111,111] 0 = some #[1,2,1,6,1,0,0,0] := by decide +kernel

-- mode before public fn
theorem observation_5 : «observe_prefix$fuel» (m:=Option) replayFuel #[16,0,0,0,6,0,4,7,50331648,0,10,0,12,11,0,0,13,0,4,14,0,70,17,0] #[108,105,110,101,97,114,32,112,117,98,32,102,110,32,102,111,111] 0 = some #[1,0,1,6,1,0,0,0] := by decide +kernel

-- public mode fn refused
theorem observation_6 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,50331648,0,3,0,14,4,0,0,8,0,12,9,0,0,11,0,4,12,0,70,15,0] #[112,117,98,32,99,111,112,121,32,102,110,32,102,111,111] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- effect alias
theorem observation_7 : «observe_prefix$fuel» (m:=Option) replayFuel #[10,0,0,0,6,0,4,7,771751936,0,12,0,3,13,0,70,17,0] #[101,102,102,101,99,116,32,97,108,105,97,115,32,72,111,115,116] 0 = some #[1,3,1,4,1,0,0,0] := by decide +kernel

-- impl unnamed is anchor
theorem observation_8 : «observe_prefix$fuel» (m:=Option) replayFuel #[11,0,0,0,4,0,3,5,0,70,10,0] #[105,109,112,108,32,84,104,105,110,103] 0 = some #[1,5,0,0,1,0,0,0] := by decide +kernel

-- trait names
theorem observation_9 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,83886080,0,5,0,3,6,0,70,13,0] #[116,114,97,105,116,32,77,121,84,114,97,105,116] 0 = some #[1,4,1,2,1,0,0,0] := by decide +kernel

-- model names
theorem observation_10 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,33554432,0,5,0,3,6,0,70,13,0] #[109,111,100,101,108,32,77,121,77,111,100,101,108] 0 = some #[1,6,1,2,1,0,0,0] := by decide +kernel

-- model use anchor
theorem observation_11 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,16777216,0,3,0,4,4,33554432,0,9,0,3,10,0,70,17,0] #[117,115,101,32,109,111,100,101,108,32,77,121,77,111,100,101,108] 0 = some #[1,7,0,0,1,0,0,0] := by decide +kernel

-- plain use not anchor
theorem observation_12 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,16777216,0,3,0,3,4,0,70,9,0] #[117,115,101,32,84,104,105,110,103] 0 = some #[1,7,0,0,0,0,0,0] := by decide +kernel

-- public use declined
theorem observation_13 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,50331648,0,3,0,4,4,16777216,0,7,0,3,8,0,70,13,0] #[112,117,98,32,117,115,101,32,84,104,105,110,103] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- fip function
theorem observation_14 : «observe_prefix$fuel» (m:=Option) replayFuel #[44,0,0,4,1,67108864,0,4,0,12,5,0,0,7,0,4,8,0,70,11,0] #[64,102,105,112,32,102,110,32,102,111,111] 0 = some #[1,0,1,5,1,0,0,0] := by decide +kernel

-- fip struct refused
theorem observation_15 : «observe_prefix$fuel» (m:=Option) replayFuel #[44,0,0,4,1,67108864,0,4,0,8,5,0,0,11,0,3,12,0,70,15,0] #[64,102,105,112,32,115,116,114,117,99,116,32,70,111,111] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- public fip function
theorem observation_16 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,50331648,0,3,0,44,4,0,4,5,67108864,0,8,0,12,9,0,0,11,0,4,12,0,70,15,0] #[112,117,98,32,64,102,105,112,32,102,110,32,102,111,111] 0 = some #[1,0,1,7,1,0,0,0] := by decide +kernel

-- tiled qualifier
theorem observation_17 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,100663296,32,5,0,6,6,0,33,7,0,0,8,0,12,9,0,0,11,0,4,12,0,70,15,0] #[116,105,108,101,100,40,52,41,32,102,110,32,102,111,111] 0 = some #[1,0,1,7,1,0,0,5] := by decide +kernel

-- unclosed tiled
theorem observation_18 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,100663296,32,5,0,6,6,0,0,7,0,12,8,0,0,10,0,4,11,0,70,14,0] #[116,105,108,101,100,40,52,32,102,110,32,102,111,111] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- pub tiled
theorem observation_19 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,50331648,0,3,0,4,4,100663296,32,9,0,6,10,0,33,11,0,0,12,0,12,13,0,0,15,0,4,16,0,70,19,0] #[112,117,98,32,116,105,108,101,100,40,52,41,32,102,110,32,102,111,111] 0 = some #[1,0,1,9,1,0,0,0] := by decide +kernel

-- named macro token
theorem observation_20 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,0,67,4,0,32,5,0,6,6,0,33,7,0,70,8,0] #[109,97,107,101,33,40,49,41] 0 = some #[0,0,0,0,0,1,2,0] := by decide +kernel

-- uppercase macro token
theorem observation_21 : «observe_prefix$fuel» (m:=Option) replayFuel #[3,0,0,67,4,0,36,5,0,6,6,0,37,7,0,70,8,0] #[77,97,107,101,33,91,49,93] 0 = some #[0,0,0,0,0,1,2,0] := by decide +kernel

-- non-delimiter macro after bang
theorem observation_22 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,0,67,4,0,6,5,0,70,6,0] #[109,97,107,101,33,49] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- quote brace
theorem observation_23 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,0,0,5,0,34,6,0,35,7,0,70,8,0] #[113,117,111,116,101,32,123,125] 0 = some #[0,0,0,0,0,1,2,0] := by decide +kernel

-- quasiquote brace
theorem observation_24 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,0,34,10,0,35,11,0,70,12,0] #[113,117,97,115,105,113,117,111,116,101,123,125] 0 = some #[0,0,0,0,0,1,1,0] := by decide +kernel

-- syntax_quote brace
theorem observation_25 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,0,34,12,0,35,13,0,70,14,0] #[115,121,110,116,97,120,95,113,117,111,116,101,123,125] 0 = some #[0,0,0,0,0,1,1,0] := by decide +kernel

-- ordinary name brace not quote
theorem observation_26 : «observe_prefix$fuel» (m:=Option) replayFuel #[4,0,0,34,9,0,35,10,0,70,11,0] #[115,111,109,101,116,104,105,110,103,123,125] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- case-sensitive quote does not match
theorem observation_27 : «observe_prefix$fuel» (m:=Option) replayFuel #[3,0,0,34,5,0,35,6,0,70,7,0] #[81,117,111,116,101,123,125] 0 = some #[0,0,0,0,0,0,0,0] := by decide +kernel

-- explicit starting token after trivia
theorem observation_28 : «observe_prefix$fuel» (m:=Option) replayFuel #[0,0,0,12,1,0,0,3,0,4,4,0,70,7,0] #[32,102,110,32,102,111,111] 1 = some #[1,0,1,3,1,0,0,1] := by decide +kernel

-- single pair
theorem observation_29 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,33,1,0,70,2,0] 0 2 10 4 = some #[0,1,2,9,0] := by decide +kernel

-- nested mixed pairs
theorem observation_30 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,36,1,0,34,2,0,35,3,0,37,4,0,33,5,0,70,6,0] 0 6 10 4 = some #[0,1,6,5,0] := by decide +kernel

-- first wrong closer pops expectation
theorem observation_31 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,37,1,0,70,2,0] 0 2 10 4 = some #[0,0,0,9,0] := by decide +kernel

-- nested wrong closer leaves outer stack
theorem observation_32 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,36,1,0,35,2,0,33,3,0,70,4,0] 0 4 10 4 = some #[0,0,0,8,1,33] := by decide +kernel

-- truncated nested macro
theorem observation_33 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,36,1,0,70,2,0] 0 2 10 4 = some #[0,0,0,9,2,33,37] := by decide +kernel

-- limit excludes matching closer
theorem observation_34 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,4,1,0,33,2,0,70,3,0] 0 2 10 4 = some #[0,0,0,9,1,33] := by decide +kernel

-- exact work closes
theorem observation_35 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,4,1,0,33,2,0,70,3,0] 0 3 2 4 = some #[0,1,3,0,0] := by decide +kernel

-- zero work refuses before closer
theorem observation_36 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,33,1,0,70,2,0] 0 2 0 4 = some #[17,0,0,0,1,33] := by decide +kernel

-- one work then refusal
theorem observation_37 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,4,1,0,33,2,0,70,3,0] 0 3 1 4 = some #[17,0,0,0,1,33] := by decide +kernel

-- depth refuses nested open after charge
theorem observation_38 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,36,1,0,37,2,0,33,3,0,70,4,0] 0 4 8 1 = some #[13,0,0,7,1,33] := by decide +kernel

-- depth exact accepts nested
theorem observation_39 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,36,1,0,37,2,0,33,3,0,70,4,0] 0 4 8 2 = some #[0,1,4,5,0] := by decide +kernel

-- zero depth still seeds initial opener
theorem observation_40 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,33,1,0,70,2,0] 0 2 3 0 = some #[0,1,2,2,0] := by decide +kernel

-- raw non opener seeds missing
theorem observation_41 : «observe_macro$fuel» (m:=Option) replayFuel #[4,0,0,33,1,0,70,2,0] 0 2 3 2 = some #[0,0,0,2,0] := by decide +kernel

-- close after trivia counts each token
theorem observation_42 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,0,1,0,2,2,0,33,7,0,70,8,0] 0 4 5 2 = some #[0,1,4,2,0] := by decide +kernel

-- nonzero open offset
theorem observation_43 : «observe_macro$fuel» (m:=Option) replayFuel #[4,0,0,67,4,0,36,5,0,4,6,0,37,7,0,39,8,0,70,9,0] 2 6 6 2 = some #[0,1,5,4,0] := by decide +kernel

-- open at final token no scan
theorem observation_44 : «observe_macro$fuel» (m:=Option) replayFuel #[32,0,0,70,1,0] 0 1 6 2 = some #[0,0,0,6,1,33] := by decide +kernel

-- complete function body
theorem observation_45 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,33,7,0,34,8,0,35,9,0,70,10,0] #[102,110,32,102,111,111,40,41,123,125] 0 0 10 30 6 4 = some #[0,7,1,8,1,10,0,24,0,0,1,98] := by decide +kernel

-- declaration semicolon extent
theorem observation_46 : «observe_extent$fuel» (m:=Option) replayFuel #[8,0,0,0,6,0,3,7,0,39,10,0,0,11,0,12,12,0,0,14,0,4,15,0,70,20,0] #[115,116,114,117,99,116,32,70,111,111,59,32,102,110,32,111,116,104,101,114] 0 1 20 30 6 4 = some #[0,4,0,0,0,0,0,27,0,0,1,98] := by decide +kernel

-- missing function body interrupted at next declaration
theorem observation_47 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,33,7,0,0,8,0,12,9,0,0,11,0,4,12,0,34,16,0,35,17,0,70,18,0] #[102,110,32,102,111,111,40,41,32,102,110,32,110,101,120,116,123,125] 0 0 18 30 6 4 = some #[0,6,0,0,0,0,1,24,0,0,1,98] := by decide +kernel

-- missing function closing brace interrupted
theorem observation_48 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,33,7,0,34,8,0,0,9,0,12,10,0,0,12,0,4,13,0,34,17,0,35,18,0,70,19,0] #[102,110,32,102,111,111,40,41,123,32,102,110,32,110,101,120,116,123,125] 0 0 19 30 6 4 = some #[0,7,1,8,1,10,1,23,0,1,35,1,98] := by decide +kernel

-- unclosed body at EOF is uncertain
theorem observation_49 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,33,7,0,34,8,0,4,9,0,70,10,0] #[102,110,32,102,111,111,40,41,123,120] 0 0 10 30 6 4 = some #[0,7,1,8,1,10,1,24,0,1,35,1,98] := by decide +kernel

-- unexpected close before body marks uncertain
theorem observation_50 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,37,6,0,34,7,0,35,8,0,70,9,0] #[102,110,32,102,111,111,93,123,125] 0 0 9 30 6 4 = some #[0,6,1,7,1,9,1,25,0,0,1,98] := by decide +kernel

-- dot projected braces not body
theorem observation_51 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,42,6,0,34,7,0,4,8,0,35,9,0,34,10,0,35,11,0,70,12,0] #[102,110,32,102,111,111,46,123,120,125,123,125] 0 0 12 30 6 4 = some #[0,9,1,10,1,12,0,22,0,0,1,98] := by decide +kernel

-- body open discards unclosed parameter stack
theorem observation_52 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,34,7,0,35,8,0,70,9,0] #[102,110,32,102,111,111,40,123,125] 0 0 9 30 6 4 = some #[0,6,1,7,1,9,1,25,0,0,1,98] := by decide +kernel

-- opaque suffix stops before body open
theorem observation_53 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,32,6,0,33,7,0,34,8,0,35,9,0,70,10,0] #[102,110,32,102,111,111,40,41,123,125] 0 0 8 30 6 4 = some #[0,7,0,0,0,0,1,25,0,0,1,98] := by decide +kernel

-- opaque suffix stops within body
theorem observation_54 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,35,8,0,70,9,0] #[102,110,32,102,111,111,123,120,125] 0 0 7 30 6 4 = some #[0,6,1,6,1,9,1,26,0,1,35,1,98] := by decide +kernel

-- work exhaustion before matching body closer
theorem observation_55 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,35,7,0,70,8,0] #[102,110,32,102,111,111,123,125] 0 0 8 3 6 4 = some #[17,0,0,0,0,0,0,0,0,1,35,1,98] := by decide +kernel

-- depth refusal for nested delimiter
theorem observation_56 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,32,7,0,35,8,0,33,9,0,70,10,0] #[102,110,32,102,111,111,123,40,125,41] 0 0 10 30 1 4 = some #[13,0,0,0,0,0,0,26,0,1,35,1,98] := by decide +kernel

-- other item semicolon begins at start
theorem observation_57 : «observe_extent$fuel» (m:=Option) replayFuel #[4,0,0,39,1,0,0,2,0,12,3,0,0,5,0,4,6,0,70,9,0] #[120,59,32,102,110,32,102,111,111] 0 8 9 30 6 4 = some #[0,2,0,0,0,0,0,28,0,0,1,98] := by decide +kernel

-- macro inside body complete and span recorded
theorem observation_58 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,67,8,0,32,9,0,4,10,0,33,11,0,35,12,0,70,13,0] #[102,110,32,102,111,111,123,109,33,40,120,41,125] 0 0 13 30 6 4 = some #[0,10,1,6,1,13,0,23,2,7,12,0,0] := by decide +kernel

-- nested quote macro in body
theorem observation_59 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,34,12,0,36,13,0,37,14,0,35,15,0,35,16,0,70,17,0] #[102,110,32,102,111,111,123,113,117,111,116,101,123,91,93,125,125] 0 0 17 30 6 4 = some #[0,10,1,6,1,17,0,22,2,7,16,0,0] := by decide +kernel

-- macro no closing delimiter becomes uncertain
theorem observation_60 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,67,8,0,32,9,0,4,10,0,70,11,0] #[102,110,32,102,111,111,123,109,33,40,120] 0 0 11 30 6 4 = some #[0,8,1,6,1,11,1,25,2,7,11,1,35,1,33] := by decide +kernel

-- site limit prevents publishing macro span
theorem observation_61 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,67,8,0,32,9,0,33,10,0,35,11,0,70,12,0] #[102,110,32,102,111,111,123,109,33,40,41,125] 0 0 12 30 6 0 = some #[14,0,0,0,0,0,0,25,0,1,35,0] := by decide +kernel

-- macro work refusal preserves partial delimiter stacks
theorem observation_62 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,67,8,0,32,9,0,4,10,0,33,11,0,35,12,0,70,13,0] #[102,110,32,102,111,111,123,109,33,40,120,41,125] 0 0 13 5 6 4 = some #[17,0,0,0,0,0,0,0,0,1,35,1,33] := by decide +kernel

-- macro mismatched closer with later text stops extent at EOF
theorem observation_63 : «observe_extent$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,34,6,0,4,7,0,67,8,0,32,9,0,37,10,0,4,11,0,35,12,0,70,13,0] #[102,110,32,102,111,111,123,109,33,40,93,120,125] 0 0 13 30 6 4 = some #[0,10,1,6,1,13,1,25,2,7,13,1,35,0] := by decide +kernel

-- default packed limits
theorem observation_64 : «observe_limits$fuel» (m:=Option) replayFuel 0 0 100 100 99 = some #[131072,16384,64,48,256,256,16777216,256,0,1,1] := by decide +kernel

-- default source budget boundary
theorem observation_65 : «observe_limits$fuel» (m:=Option) replayFuel 0 0 131073 200000 200001 = some #[131072,16384,64,48,256,256,16777216,256,10,0,200000] := by decide +kernel

-- work budget below source
theorem observation_66 : «observe_limits$fuel» (m:=Option) replayFuel 0 0 100 99 0 = some #[131072,16384,64,48,256,256,16777216,256,17,1,99] := by decide +kernel

-- explicit packed fields
theorem observation_67 : «observe_limits$fuel» (m:=Option) replayFuel 2533287675560453 51539607569 7 17 17 = some #[131072,12,5,2,4,3,17,9,0,1,0] := by decide +kernel

-- invalid extra diagnostic count precedes overrun
theorem observation_68 : «observe_limits$fuel» (m:=Option) replayFuel 129 0 999999 1 1 = some #[131072,16384,129,48,256,256,16777216,256,1,1,0] := by decide +kernel

-- invalid explicit depth
theorem observation_69 : «observe_limits$fuel» (m:=Option) replayFuel 33024 0 0 0 1 = some #[131072,16384,64,129,256,256,16777216,256,1,0,0] := by decide +kernel

-- invalid site limit
theorem observation_70 : «observe_limits$fuel» (m:=Option) replayFuel 268500992 0 0 0 0 = some #[131072,16384,64,48,4097,256,16777216,256,1,1,0] := by decide +kernel

-- invalid declaration limit
theorem observation_71 : «observe_limits$fuel» (m:=Option) replayFuel 17596481011712 0 0 0 0 = some #[131072,16384,64,48,256,4097,16777216,256,1,1,0] := by decide +kernel

-- invalid identifier budget
theorem observation_72 : «observe_limits$fuel» (m:=Option) replayFuel 288511851128422400 0 0 0 0 = some #[131072,16384,64,48,256,256,16777216,1025,1,1,0] := by decide +kernel

-- invalid token budget
theorem observation_73 : «observe_limits$fuel» (m:=Option) replayFuel 0 281479271677952 0 0 0 = some #[131072,65537,64,48,256,256,16777216,256,1,1,0] := by decide +kernel

-- hard work bound
theorem observation_74 : «observe_limits$fuel» (m:=Option) replayFuel 0 0 0 134217729 134217729 = some #[131072,16384,64,48,256,256,16777216,256,1,1,0] := by decide +kernel

-- all hard maxima admitted with same-source work
theorem observation_75 : «observe_limits$fuel» (m:=Option) replayFuel 288247968606224512 281475110928384 131072 134217728 134217727 = some #[131072,65536,128,128,4096,4096,134217728,1024,0,1,1] := by decide +kernel

-- preserve selected kind/start/context words
theorem observation_76 : «observe_range$fuel» (m:=Option) replayFuel #[4,0,50331648,0,3,0,12,4,0,0,6,0,4,7,0,32,10,0,33,11,0,70,12,0] 0 5 22 = some #[6,4,0,50331648,0,3,0,12,4,0,0,6,0,4,7,0,70,22,0] := by decide +kernel

-- empty range
theorem observation_77 : «observe_range$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,70,6,0] 1 1 4 = some #[1,70,4,0] := by decide +kernel

-- reversed range
theorem observation_78 : «observe_range$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,70,6,0] 4 1 9 = some #[1,70,9,0] := by decide +kernel

-- range including existing EOF appends explicit EOF
theorem observation_79 : «observe_range$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,70,6,0] 2 4 99 = some #[3,4,3,0,70,6,0,70,99,0] := by decide +kernel

-- EOF word narrows raw byte offset
theorem observation_80 : «observe_range$fuel» (m:=Option) replayFuel #[12,0,0,0,2,0,4,3,0,70,6,0] 0 0 4294967297 = some #[1,70,1,0] := by decide +kernel

-- zero site cap rejects before any field
theorem observation_81 : «observe_sites$fuel» (m:=Option) replayFuel 0 #[1,2,3,4,5] 4 = some #[0,0,0] := by decide +kernel

-- exact single row retained before later refusal
theorem observation_82 : «observe_sites$fuel» (m:=Option) replayFuel 1 #[1,2,3,4,5,6,7,8,9,10] 4 = some #[1,0,1,5,1,2,3,4,5] := by decide +kernel

-- two sites last owner replaced
theorem observation_83 : «observe_sites$fuel» (m:=Option) replayFuel 2 #[1,2,3,4,5,6,7,8,9,10] 4 = some #[1,1,0,10,1,2,3,4,5,6,7,8,9,10] := by decide +kernel

-- two sites current owner matches
theorem observation_84 : «observe_sites$fuel» (m:=Option) replayFuel 2 #[1,2,3,4,5,6,7,8,9,10] 9 = some #[1,1,1,10,1,2,3,4,5,6,7,8,9,10] := by decide +kernel
