import NexusExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 600

-- equal scalar
theorem observation_0 : «observe_pair$fuel» (m:=Option) replayFuel 127 127 0 0 #[] = some #[1,1] := by decide +kernel

-- unequal scalar
theorem observation_1 : «observe_pair$fuel» (m:=Option) replayFuel 127 126 0 0 #[] = some #[0,0] := by decide +kernel

-- scalar versus typed
theorem observation_2 : «observe_pair$fuel» (m:=Option) replayFuel 127 128 0 0 #[] = some #[0,0] := by decide +kernel

-- typed same local index
theorem observation_3 : «observe_pair$fuel» (m:=Option) replayFuel 129 129 0 0 #[] = some #[1,1] := by decide +kernel

-- relative recursive binder shifts
theorem observation_4 : «observe_pair$fuel» (m:=Option) replayFuel 129 133 0 4 #[] = some #[1,0] := by decide +kernel

-- different binder distance
theorem observation_5 : «observe_pair$fuel» (m:=Option) replayFuel 129 134 0 4 #[] = some #[0,0] := by decide +kernel

-- one external one internal
theorem observation_6 : «observe_pair$fuel» (m:=Option) replayFuel 128 132 1 4 #[] = some #[0,0] := by decide +kernel

-- same external index without map
theorem observation_7 : «observe_pair$fuel» (m:=Option) replayFuel 129 129 2 4 #[] = some #[1,1] := by decide +kernel

-- unequal external without map
theorem observation_8 : «observe_pair$fuel» (m:=Option) replayFuel 129 130 2 4 #[] = some #[0,0] := by decide +kernel

-- external canonical map translates
theorem observation_9 : «observe_pair$fuel» (m:=Option) replayFuel 129 132 2 5 #[0,4] = some #[1,0] := by decide +kernel

-- external map disagree
theorem observation_10 : «observe_pair$fuel» (m:=Option) replayFuel 129 133 2 6 #[0,4] = some #[0,0] := by decide +kernel

-- external explicit missing map
theorem observation_11 : «observe_pair$fuel» (m:=Option) replayFuel 129 132 2 5 #[0,18446744073709551615] = some #[0,0] := by decide +kernel

-- external truncated map
theorem observation_12 : «observe_pair$fuel» (m:=Option) replayFuel 129 132 2 5 #[0] = some #[0,0] := by decide +kernel

-- relative binder ignores supplied map
theorem observation_13 : «observe_pair$fuel» (m:=Option) replayFuel 129 133 0 4 #[9,9] = some #[1,0] := by decide +kernel

-- same reference nullability required
theorem observation_14 : «observe_pair$fuel» (m:=Option) replayFuel 129 193 0 0 #[] = some #[0,0] := by decide +kernel

-- nonnull to nullable subtype but no structural match
theorem observation_15 : «observe_pair$fuel» (m:=Option) replayFuel 193 129 0 0 #[] = some #[0,1] := by decide +kernel

-- nullable function supertype
theorem observation_16 : «observe_pair$fuel» (m:=Option) replayFuel 129 112 0 0 #[] = some #[0,1] := by decide +kernel

-- nonnull typed function to abstract nullable function
theorem observation_17 : «observe_pair$fuel» (m:=Option) replayFuel 193 112 0 0 #[] = some #[0,1] := by decide +kernel

-- null function to typed nullable
theorem observation_18 : «observe_pair$fuel» (m:=Option) replayFuel 115 129 0 0 #[] = some #[0,1] := by decide +kernel

-- null function to typed nonnull
theorem observation_19 : «observe_pair$fuel» (m:=Option) replayFuel 115 193 0 0 #[] = some #[0,0] := by decide +kernel

-- struct shifted binder
theorem observation_20 : «observe_pair$fuel» (m:=Option) replayFuel 81 85 0 4 #[] = some #[1,0] := by decide +kernel

-- nonnull struct shifted binder
theorem observation_21 : «observe_pair$fuel» (m:=Option) replayFuel 17 21 0 4 #[] = some #[1,0] := by decide +kernel

-- array shifted binder
theorem observation_22 : «observe_pair$fuel» (m:=Option) replayFuel 97 101 0 4 #[] = some #[1,0] := by decide +kernel

-- nonnull array shifted binder
theorem observation_23 : «observe_pair$fuel» (m:=Option) replayFuel 33 37 0 4 #[] = some #[1,0] := by decide +kernel

-- struct vs array raw binder same index
theorem observation_24 : «observe_pair$fuel» (m:=Option) replayFuel 81 97 0 0 #[] = some #[1,0] := by decide +kernel

-- typed vs struct raw binder same index
theorem observation_25 : «observe_pair$fuel» (m:=Option) replayFuel 129 81 0 0 #[] = some #[1,0] := by decide +kernel

-- struct vs nullable abstract struct
theorem observation_26 : «observe_pair$fuel» (m:=Option) replayFuel 81 107 0 0 #[] = some #[0,1] := by decide +kernel

-- array vs abstract array
theorem observation_27 : «observe_pair$fuel» (m:=Option) replayFuel 97 106 0 0 #[] = some #[0,1] := by decide +kernel

-- struct vs eqref
theorem observation_28 : «observe_pair$fuel» (m:=Option) replayFuel 81 109 0 0 #[] = some #[0,1] := by decide +kernel

-- array vs anyref
theorem observation_29 : «observe_pair$fuel» (m:=Option) replayFuel 97 110 0 0 #[] = some #[0,1] := by decide +kernel

-- eqref vs anyref
theorem observation_30 : «observe_pair$fuel» (m:=Option) replayFuel 109 110 0 0 #[] = some #[0,1] := by decide +kernel

-- nullref vs struct nullable
theorem observation_31 : «observe_pair$fuel» (m:=Option) replayFuel 113 81 0 0 #[] = some #[0,1] := by decide +kernel

-- nullref vs nonnull struct
theorem observation_32 : «observe_pair$fuel» (m:=Option) replayFuel 113 17 0 0 #[] = some #[0,0] := by decide +kernel

-- extern null subtype
theorem observation_33 : «observe_pair$fuel» (m:=Option) replayFuel 114 111 0 0 #[] = some #[0,1] := by decide +kernel

-- exception null subtype
theorem observation_34 : «observe_pair$fuel» (m:=Option) replayFuel 116 105 0 0 #[] = some #[0,1] := by decide +kernel

-- bottom ref subtype typed nonnull
theorem observation_35 : «observe_pair$fuel» (m:=Option) replayFuel 10 193 0 0 #[] = some #[0,1] := by decide +kernel

-- bottom ref cannot be scalar
theorem observation_36 : «observe_pair$fuel» (m:=Option) replayFuel 10 127 0 0 #[] = some #[0,0] := by decide +kernel

-- continuation widening
theorem observation_37 : «observe_pair$fuel» (m:=Option) replayFuel 1 2 0 0 #[] = some #[0,1] := by decide +kernel

-- continuation reverse
theorem observation_38 : «observe_pair$fuel» (m:=Option) replayFuel 2 1 0 0 #[] = some #[0,0] := by decide +kernel

-- external mapped to zero
theorem observation_39 : «observe_pair$fuel» (m:=Option) replayFuel 131 128 4 1 #[18446744073709551615,18446744073709551615,18446744073709551615,0] = some #[1,0] := by decide +kernel

-- raw same unknown scalar tags
theorem observation_40 : «observe_pair$fuel» (m:=Option) replayFuel 7 7 0 0 #[] = some #[1,1] := by decide +kernel

-- raw reference tag 127
theorem observation_41 : observe_kind 127 = #[0,127,0,0] := by decide +kernel

-- raw reference tag 64
theorem observation_42 : observe_kind 64 = #[0,64,0,0] := by decide +kernel

-- raw reference tag 112
theorem observation_43 : observe_kind 112 = #[1,48,0,0] := by decide +kernel

-- raw reference tag 111
theorem observation_44 : observe_kind 111 = #[1,47,0,0] := by decide +kernel

-- raw reference tag 106
theorem observation_45 : observe_kind 106 = #[1,42,0,0] := by decide +kernel

-- raw reference tag 109
theorem observation_46 : observe_kind 109 = #[1,45,0,0] := by decide +kernel

-- raw reference tag 107
theorem observation_47 : observe_kind 107 = #[1,43,0,0] := by decide +kernel

-- raw reference tag 108
theorem observation_48 : observe_kind 108 = #[1,44,0,0] := by decide +kernel

-- raw reference tag 110
theorem observation_49 : observe_kind 110 = #[1,46,0,0] := by decide +kernel

-- raw reference tag 105
theorem observation_50 : observe_kind 105 = #[1,41,0,0] := by decide +kernel

-- raw reference tag 113
theorem observation_51 : observe_kind 113 = #[1,49,0,0] := by decide +kernel

-- raw reference tag 114
theorem observation_52 : observe_kind 114 = #[1,50,0,0] := by decide +kernel

-- raw reference tag 115
theorem observation_53 : observe_kind 115 = #[1,51,0,0] := by decide +kernel

-- raw reference tag 116
theorem observation_54 : observe_kind 116 = #[1,52,0,0] := by decide +kernel

-- raw reference tag 10
theorem observation_55 : observe_kind 10 = #[1,10,0,0] := by decide +kernel

-- raw reference tag 128
theorem observation_56 : observe_kind 128 = #[1,192,1,0] := by decide +kernel

-- raw reference tag 191
theorem observation_57 : observe_kind 191 = #[1,255,1,63] := by decide +kernel

-- raw reference tag 192
theorem observation_58 : observe_kind 192 = #[1,192,1,0] := by decide +kernel

-- raw reference tag 255
theorem observation_59 : observe_kind 255 = #[1,255,1,63] := by decide +kernel

-- raw reference tag 80
theorem observation_60 : observe_kind 80 = #[1,16,1,0] := by decide +kernel

-- raw reference tag 95
theorem observation_61 : observe_kind 95 = #[1,31,1,15] := by decide +kernel

-- raw reference tag 16
theorem observation_62 : observe_kind 16 = #[1,16,1,0] := by decide +kernel

-- raw reference tag 31
theorem observation_63 : observe_kind 31 = #[1,31,1,15] := by decide +kernel

-- raw reference tag 96
theorem observation_64 : observe_kind 96 = #[1,32,1,0] := by decide +kernel

-- raw reference tag 103
theorem observation_65 : observe_kind 103 = #[1,39,1,7] := by decide +kernel

-- raw reference tag 32
theorem observation_66 : observe_kind 32 = #[1,32,1,0] := by decide +kernel

-- raw reference tag 39
theorem observation_67 : observe_kind 39 = #[1,39,1,7] := by decide +kernel

-- raw reference tag 104
theorem observation_68 : observe_kind 104 = #[0,104,0,0] := by decide +kernel

-- function canonical index zero
theorem observation_69 : observe_sig 0 127 10 12 2 15 17 0 = #[2,1] := by decide +kernel

-- function canonical last encodable
theorem observation_70 : observe_sig 63 127 10 12 2 15 17 1 = #[3,1] := by decide +kernel

-- canonical beyond reference mask falls back
theorem observation_71 : observe_sig 64 127 10 12 2 15 17 2 = #[5,1] := by decide +kernel

-- missing canonical falls back
theorem observation_72 : observe_sig 18446744073709551615 64 10 12 2 15 17 3 = #[6,1] := by decide +kernel

-- continuation excluded
theorem observation_73 : observe_sig 0 5 0 3 1 5 6 1 = #[5,0] := by decide +kernel

-- yield result excluded
theorem observation_74 : observe_sig 3 4 0 2 0 7 9 1 = #[8,0] := by decide +kernel

-- aggregate comparable
theorem observation_75 : observe_sig 4 8 5 9 4 20 20 3 = #[7,1] := by decide +kernel

-- raw wrapped value position
theorem observation_76 : observe_sig 2 7 20 6 1 5 7 0 = #[18446744073709551602,1] := by decide +kernel

-- raw wrapped offset must not compare external to internal binder
theorem observation_77 : «observe_pair$fuel» (m:=Option) replayFuel 128 129 18446744073709551615 0 #[] = some #[0,0] := by decide +kernel

-- raw nonnull abstract function reference
theorem observation_78 : observe_kind 48 = #[1,48,0,0] := by decide +kernel
