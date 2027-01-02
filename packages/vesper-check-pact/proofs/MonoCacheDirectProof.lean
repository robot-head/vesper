import MonoCacheExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 2000

-- empty lookup
theorem observation_0 : «observe$fuel» (m := Option) replayFuel #[1,0,0,0,0,1,7,0,1,1,1,2,2,0,0,0,0] = some #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
#print axioms observation_0

-- first row zero id
theorem observation_1 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,0,1,0,0,0,0,2,0,0,0,0] = some #[0,1,1,1,0,1,1,0,1,1,1,1,1,0,1,1,1,1,1,0,1,0,1,0,0,1,0,1,0,0] := by decide +kernel
#print axioms observation_1

-- first instance typed evidence
theorem observation_2 : «observe$fuel» (m := Option) replayFuel #[0,1,4,2,3,5,2,7,9,1,1,0,2,3,5,2,7,9,1,1,0,2,3,5,2,7,8,1,0,0,2,3,5,2,7,9] = some #[0,1,1,1,4,1,1,0,0,1,1,0,0,1,1,2,0,1,1,0,2,0,1,5,0,0,0,0,1,1,4,1,0,1,2,2,3,5,1,0,1,2,2,7,9] := by decide +kernel
#print axioms observation_2

-- same types different evidence
theorem observation_3 : «observe$fuel» (m := Option) replayFuel #[0,2,6,1,1,1,5,0,2,7,1,1,1,6,1,2,0,1,1,1,5,1,2,0,1,1,1,6,1,2,0,1,1,1,7] = some #[0,1,1,0,2,2,1,6,2,2,1,7,2,2,0,0,2,2,3,0,0,2,2,0,1,3,0,0,2,8,0,0,0,0,0,0,1,2,2,6,7,2,0,1,2,1,1,2,1,1,2,0,1,2,1,1,2,5,6] := by decide +kernel
#print axioms observation_3

-- same evidence different type
theorem observation_4 : «observe$fuel» (m := Option) replayFuel #[0,2,1,1,9,1,10,0,2,3,1,8,1,10,1,2,0,1,9,1,10,1,2,0,1,8,1,10,1,2,0,1,7,1,10] = some #[0,1,1,0,2,2,1,1,2,2,1,3,2,2,0,0,2,2,3,0,0,2,2,0,1,3,0,0,2,4,0,1,0,2,2,1,3,2,0,1,2,1,1,2,9,8,2,0,1,2,1,1,2,10,10] := by decide +kernel
#print axioms observation_4

-- same origin duplicate newest
theorem observation_5 : «observe$fuel» (m := Option) replayFuel #[0,1,2,1,4,1,8,0,1,3,1,4,1,8,1,1,0,1,4,1,8] = some #[0,1,1,0,2,2,1,3,2,2,2,0,2,2,0,1,2,0,2,4,0,0,1,2,2,2,3,2,0,1,2,1,1,2,4,4,2,0,1,2,1,1,2,8,8] := by decide +kernel
#print axioms observation_5

-- different origins same keys
theorem observation_6 : «observe$fuel» (m := Option) replayFuel #[0,0,1,1,4,1,8,0,3,2,1,4,1,8,0,0,3,1,5,1,9,1,0,0,1,4,1,8,1,3,0,1,4,1,8,1,0,0,1,5,1,9] = some #[0,1,1,0,2,2,0,3,3,1,1,3,3,1,2,3,3,1,3,3,3,4,3,0,0,2,3,0,0,1,4,2,0,0,1,4,0,1,2,3,3,1,2,3,3,0,1,2,3,1,1,1,3,4,4,5,3,0,1,2,3,1,1,1,3,8,8,9] := by decide +kernel
#print axioms observation_6

-- type lengths differ
theorem observation_7 : «observe$fuel» (m := Option) replayFuel #[0,1,2,1,1,1,3,0,1,3,2,1,0,1,3,1,1,0,1,1,1,3,1,1,0,2,1,0,1,3,1,1,0,0,1,3] = some #[0,1,1,0,2,2,1,2,2,2,1,3,2,2,0,0,2,2,2,0,2,2,0,1,2,0,2,4,0,0,1,2,2,2,3,2,0,1,2,1,2,3,1,1,0,2,0,1,2,1,1,2,3,3] := by decide +kernel
#print axioms observation_7

-- evidence lengths differ
theorem observation_8 : «observe$fuel» (m := Option) replayFuel #[0,1,2,1,1,1,3,0,1,3,1,1,2,3,0,1,1,0,1,1,1,3,1,1,0,1,1,2,3,0,1,1,0,1,1,0] = some #[0,1,1,0,2,2,1,2,2,2,1,3,2,2,0,0,2,2,2,0,2,2,0,1,2,0,2,4,0,0,1,2,2,2,3,2,0,1,2,1,1,2,1,1,2,0,1,2,1,2,3,3,3,0] := by decide +kernel
#print axioms observation_8

-- types ordered
theorem observation_9 : «observe$fuel» (m := Option) replayFuel #[0,0,2,2,1,2,2,4,5,0,0,3,2,2,1,2,4,5,1,0,0,2,1,2,2,4,5,1,0,0,2,2,1,2,4,5] = some #[0,1,1,0,2,2,1,2,2,2,1,3,2,2,1,2,2,0,1,1,2,4,0,0,1,2,2,2,3,2,0,2,2,2,2,4,1,2,2,1,2,0,2,2,2,2,4,4,5,4,5] := by decide +kernel
#print axioms observation_9

-- evidence ordered
theorem observation_10 : «observe$fuel» (m := Option) replayFuel #[0,0,2,2,1,2,2,4,5,0,0,3,2,1,2,2,5,4,1,0,0,2,1,2,2,4,5,1,0,0,2,1,2,2,5,4] = some #[0,1,1,0,2,2,1,2,2,2,1,3,2,2,1,2,2,0,1,1,2,4,0,0,1,2,2,2,3,2,0,2,2,2,2,4,1,2,1,2,2,0,2,2,2,2,4,4,5,5,4] := by decide +kernel
#print axioms observation_10

-- raw maximum evidence
theorem observation_11 : «observe$fuel» (m := Option) replayFuel #[0,0,2,1,4294967295,1,18446744073709551615,1,0,0,1,4294967295,1,18446744073709551615,1,0,0,1,4294967295,1,18446744073709551614] = some #[0,1,1,1,2,1,1,0,0,1,1,1,1,1,0,1,1,3,0,0,1,1,2,1,0,1,1,1,4294967295,1,0,1,1,1,18446744073709551615] := by decide +kernel
#print axioms observation_11

-- symbol gaps
theorem observation_12 : «observe$fuel» (m := Option) replayFuel #[0,8,9,1,1,1,2,0,2,3,1,3,1,4,1,7,0,1,1,1,2,1,8,0,1,1,1,2,1,2,0,1,3,1,4] = some #[0,1,1,0,2,2,0,0,2,2,1,9,2,2,1,3,2,2,9,0,0,2,0,0,0,0,0,1,2,0,0,9,0,0,1,0,0,0,0,0,1,10,0,0,0,2,0,0,0,0,0,1,2,9,3,2,0,1,2,1,1,2,1,3,2,0,1,2,1,1,2,2,4] := by decide +kernel
#print axioms observation_12

-- public one-based chains
theorem observation_13 : «observe$fuel» (m := Option) replayFuel #[0,2,1,1,1,0,0,3,2,1,2,0,0,2,3,1,3,0,0,2,4,1,4,0,1,2,0,1,1,0,1,3,0,1,2,0] = some #[0,1,1,0,2,2,0,3,3,0,4,4,1,1,4,4,1,2,4,4,4,0,0,4,2,4,0,0,1,3,4,0,0,3,1,5,0,1,2,3,4,4,1,2,3,4,4,0,1,2,3,4,1,1,1,1,4,1,2,3,4,4,0,0,0,0,4,0,0,0,0,0] := by decide +kernel
#print axioms observation_13

-- name duplicate overwrites by_name
theorem observation_14 : «observe$fuel» (m := Option) replayFuel #[0,1,5,1,1,1,3,0,2,5,1,3,1,4,1,1,0,1,1,1,3,1,2,0,1,3,1,4] = some #[0,1,1,0,2,2,1,5,2,2,1,5,2,2,3,0,1,2,2,0,0,3,0,1,1,6,0,0,0,0,0,2,2,5,5,2,0,1,2,1,1,2,1,3,2,0,1,2,1,1,2,3,4] := by decide +kernel
#print axioms observation_14

-- empty vectors and mixed
theorem observation_15 : «observe$fuel» (m := Option) replayFuel #[0,4,2,0,1,8,0,4,3,1,8,0,0,4,4,0,0,1,4,0,0,0,1,4,0,0,1,8,1,4,0,1,8,0] = some #[0,1,1,0,2,2,0,3,3,1,4,3,3,1,2,3,3,1,3,3,3,5,0,0,0,0,3,3,0,1,2,5,0,0,0,0,3,5,0,0,1,2,3,3,2,3,4,3,0,0,1,3,0,1,0,1,8,3,0,1,1,3,1,0,0,1,8] := by decide +kernel
#print axioms observation_15

-- budget isolated
theorem observation_16 : «observe$fuel» (m := Option) replayFuel #[3,1,4095,0,0,2,1,0,0,0,2,2,0,0,0,0,1,4,0,0,2,1,0,0,0,2,2,0,0,0,0,2,5,0,0,2,2,0,0,0] = some #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,1,1,0,2,2,0,2,2,3,0,1,2,2,0,0,3,0,4096,1,6,0,0,0,0,1,2,2,4,5,2,0,0,2,0,0,0,2,0,0,2,0,0,0] := by decide +kernel
#print axioms observation_16

-- budget already full hit
theorem observation_17 : «observe$fuel» (m := Option) replayFuel #[3,1,4096,0,0,2,1,0,0,0,0,1,7,1,1,1,2,1,1,0,1,1,1,2,2,1,0,0,0] = some #[0,0,0,1,0,0,0,1,1,1,7,1,1,1,1,1,2,0,1,1,0,2,0,4097,8,0,0,0,0,0,0,0,1,1,7,1,0,1,1,1,1,1,0,1,1,1,2] := by decide +kernel
#print axioms observation_17

-- budget raw wrap
theorem observation_18 : «observe$fuel» (m := Option) replayFuel #[3,2,4294967295,0,0,2,2,0,0,0,0,2,1,0,0,2,2,0,0,0] = some #[0,0,0,1,0,0,0,1,1,0,1,1,3,0,0,1,1,0,3,0,0,0,2,0,1,1,1,1,0,1,0,0,1,0,1,0,0] := by decide +kernel
#print axioms observation_18

-- raw next missing
theorem observation_19 : «observe$fuel» (m := Option) replayFuel #[10,2,99,0,0,1,2,0,0,0,1,2,0,1,1,1,3] = some #[0,0,0,1,0,0,0,0,0,0,0,3,0,0,99,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
#print axioms observation_19

-- raw index only
theorem observation_20 : «observe$fuel» (m := Option) replayFuel #[4,2,5,0,0,1,2,0,0,0,1,2,0,1,1,0] = some #[0,1,0,1,0,1,0,0,0,1,0,3,0,0,1,1,0,3,0,0,1,6,0,0,0,0,0,1,0,0,0,0,0,0,0] := by decide +kernel
#print axioms observation_20

-- raw row missing name
theorem observation_21 : «observe$fuel» (m := Option) replayFuel #[0,1,9,1,2,1,3,11,0,0,0,0,1,1,0,1,2,1,3] = some #[0,1,1,0,1,0,1,0,1,0,2,0,1,1,0,2,0,1,10,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,2,1,0,1,1,1,3] := by decide +kernel
#print axioms observation_21

-- raw type start out of range
theorem observation_22 : «observe$fuel» (m := Option) replayFuel #[0,1,9,1,2,1,3,5,0,99,0,0,1,1,0,1,0,1,3,1,1,0,1,2,1,3] = some #[0,1,1,0,1,1,1,9,1,1,0,0,1,1,2,0,1,1,0,2,0,1,10,0,0,0,0,0,0,0,0,0,1,1,9,1,99,1,1,1,2,1,0,1,1,1,3] := by decide +kernel
#print axioms observation_22

-- raw evidence start out of range
theorem observation_23 : «observe$fuel» (m := Option) replayFuel #[0,1,9,1,2,1,3,6,0,99,0,0,1,1,0,1,2,1,0,1,1,0,1,2,1,3] = some #[0,1,1,0,1,1,1,9,1,1,0,0,1,1,2,0,1,1,0,2,0,1,10,0,0,0,0,0,0,0,0,0,1,1,9,1,0,1,1,1,2,1,99,1,1,1,3] := by decide +kernel
#print axioms observation_23

-- raw type count
theorem observation_24 : «observe$fuel» (m := Option) replayFuel #[0,1,9,1,2,1,3,7,0,0,0,0,1,1,0,0,1,3,1,1,0,1,2,1,3] = some #[0,1,1,0,1,1,1,9,1,1,0,0,1,1,2,0,1,1,0,2,0,1,10,0,0,0,0,0,0,0,0,0,1,1,9,1,0,1,0,1,2,1,0,1,1,1,3] := by decide +kernel
#print axioms observation_24

-- raw evidence count
theorem observation_25 : «observe$fuel» (m := Option) replayFuel #[0,1,9,1,2,1,3,8,0,0,0,0,1,1,0,1,2,0,1,1,0,1,2,1,3] = some #[0,1,1,0,1,1,1,9,1,1,0,0,1,1,2,0,1,1,0,2,0,1,10,0,0,0,0,0,0,0,0,0,1,1,9,1,0,1,1,1,2,1,0,1,0,1,3] := by decide +kernel
#print axioms observation_25

-- raw no back link
theorem observation_26 : «observe$fuel» (m := Option) replayFuel #[0,1,2,1,1,1,2,0,1,3,1,2,1,3,9,1,0,0,0,1,1,0,1,1,1,2,1,1,0,1,2,1,3] = some #[0,1,1,0,2,2,0,2,2,0,0,2,2,1,3,2,2,2,0,2,2,0,0,2,0,2,4,0,0,1,2,2,2,3,2,0,1,2,1,1,2,1,2,2,0,1,2,1,1,2,2,3] := by decide +kernel
#print axioms observation_26

-- raw head override
theorem observation_27 : «observe$fuel» (m := Option) replayFuel #[0,1,2,1,1,1,2,0,1,3,1,2,1,3,10,1,1,0,0,1,1,0,1,1,1,2,1,1,0,1,2,1,3] = some #[0,1,1,0,2,2,0,2,2,1,2,2,2,0,0,2,2,2,0,1,2,0,1,2,0,2,4,0,0,1,2,2,2,3,2,0,1,2,1,1,2,1,2,2,0,1,2,1,1,2,2,3] := by decide +kernel
#print axioms observation_27

-- raw cleared payload
theorem observation_28 : «observe$fuel» (m := Option) replayFuel #[0,1,2,1,1,1,2,12,0,0,0,0,1,1,0,1,0,1,0,1,1,0,1,1,1,2] = some #[0,1,1,0,1,1,1,2,1,1,0,0,1,1,2,0,1,1,0,2,0,1,3,0,0,1,1,2,1,0,1,1,0,1,0,1,1,0] := by decide +kernel
#print axioms observation_28

-- interleaved key 0
theorem observation_29 : «observe$fuel» (m := Option) replayFuel #[0,0,1,2,1,0,1,1,0,1,2,2,1,0,1,1,0,0,3,2,1,0,1,2,1,0,0,2,1,0,1,1,1,0,0,2,1,0,1,2,1,1,0,2,1,0,1,1] = some #[0,1,1,0,2,2,0,3,3,1,1,3,3,1,3,3,3,1,2,3,3,2,3,2,3,0,0,1,2,2,1,4,0,1,2,3,3,1,2,3,3,0,2,4,3,2,2,2,6,1,0,1,0,1,0,3,0,1,2,3,1,1,1,3,1,1,2] := by decide +kernel
#print axioms observation_29

-- interleaved key 1
theorem observation_30 : «observe$fuel» (m := Option) replayFuel #[0,1,2,2,2,1,1,10000000001,0,2,3,2,2,1,1,10000000001,0,1,4,2,2,1,1,10000000002,1,1,0,2,2,1,1,10000000001,1,1,0,2,2,1,1,10000000002,1,2,0,2,2,1,1,10000000001] = some #[0,1,1,0,2,2,0,3,3,1,2,3,3,1,4,3,3,1,3,3,3,3,0,3,2,3,0,0,1,3,0,2,1,5,0,0,1,2,3,3,2,3,4,3,0,2,4,3,2,2,2,6,2,1,2,1,2,1,3,0,1,2,3,1,1,1,3,10000000001,10000000001,10000000002] := by decide +kernel
#print axioms observation_30

-- interleaved key 2
theorem observation_31 : «observe$fuel» (m := Option) replayFuel #[0,2,3,2,3,0,1,20000000001,0,0,4,2,3,0,1,20000000001,0,2,5,2,3,0,1,20000000002,1,2,0,2,3,0,1,20000000001,1,2,0,2,3,0,1,20000000002,1,0,0,2,3,0,1,20000000001] = some #[0,1,1,0,2,2,0,3,3,1,3,3,3,1,5,3,3,1,4,3,3,3,2,0,3,3,0,0,1,3,1,0,2,6,0,0,0,1,2,3,3,3,4,5,3,0,2,4,3,2,2,2,6,3,0,3,0,3,0,3,0,1,2,3,1,1,1,3,20000000001,20000000001,20000000002] := by decide +kernel
#print axioms observation_31

-- interleaved key 3
theorem observation_32 : «observe$fuel» (m := Option) replayFuel #[0,0,4,2,4,1,1,30000000001,0,1,5,2,4,1,1,30000000001,0,0,6,2,4,1,1,30000000002,1,0,0,2,4,1,1,30000000001,1,0,0,2,4,1,1,30000000002,1,1,0,2,4,1,1,30000000001] = some #[0,1,1,0,2,2,0,3,3,1,4,3,3,1,6,3,3,1,5,3,3,2,3,2,3,0,0,1,2,2,1,7,0,0,0,0,1,2,3,3,4,5,6,3,0,2,4,3,2,2,2,6,4,1,4,1,4,1,3,0,1,2,3,1,1,1,3,30000000001,30000000001,30000000002] := by decide +kernel
#print axioms observation_32

-- interleaved key 4
theorem observation_33 : «observe$fuel» (m := Option) replayFuel #[0,1,5,2,5,0,1,40000000001,0,2,6,2,5,0,1,40000000001,0,1,7,2,5,0,1,40000000002,1,1,0,2,5,0,1,40000000001,1,1,0,2,5,0,1,40000000002,1,2,0,2,5,0,1,40000000001] = some #[0,1,1,0,2,2,0,3,3,1,5,3,3,1,7,3,3,1,6,3,3,3,0,3,2,3,0,0,1,3,0,2,1,8,0,0,0,0,0,1,2,3,3,5,6,7,3,0,2,4,3,2,2,2,6,5,0,5,0,5,0,3,0,1,2,3,1,1,1,3,40000000001,40000000001,40000000002] := by decide +kernel
#print axioms observation_33

-- interleaved key 5
theorem observation_34 : «observe$fuel» (m := Option) replayFuel #[0,2,6,2,6,1,1,50000000001,0,0,7,2,6,1,1,50000000001,0,2,8,2,6,1,1,50000000002,1,2,0,2,6,1,1,50000000001,1,2,0,2,6,1,1,50000000002,1,0,0,2,6,1,1,50000000001] = some #[0,1,1,0,2,2,0,3,3,1,6,3,3,1,8,3,3,1,7,3,3,3,2,0,3,3,0,0,1,3,1,0,2,9,0,0,0,0,0,0,1,2,3,3,6,7,8,3,0,2,4,3,2,2,2,6,6,1,6,1,6,1,3,0,1,2,3,1,1,1,3,50000000001,50000000001,50000000002] := by decide +kernel
#print axioms observation_34

-- interleaved key 6
theorem observation_35 : «observe$fuel» (m := Option) replayFuel #[0,0,7,2,7,0,1,60000000001,0,1,8,2,7,0,1,60000000001,0,0,9,2,7,0,1,60000000002,1,0,0,2,7,0,1,60000000001,1,0,0,2,7,0,1,60000000002,1,1,0,2,7,0,1,60000000001] = some #[0,1,1,0,2,2,0,3,3,1,7,3,3,1,9,3,3,1,8,3,3,2,3,2,3,0,0,1,2,2,1,10,0,0,0,0,0,0,0,1,2,3,3,7,8,9,3,0,2,4,3,2,2,2,6,7,0,7,0,7,0,3,0,1,2,3,1,1,1,3,60000000001,60000000001,60000000002] := by decide +kernel
#print axioms observation_35

-- interleaved key 7
theorem observation_36 : «observe$fuel» (m := Option) replayFuel #[0,1,8,2,8,1,1,70000000001,0,2,9,2,8,1,1,70000000001,0,1,10,2,8,1,1,70000000002,1,1,0,2,8,1,1,70000000001,1,1,0,2,8,1,1,70000000002,1,2,0,2,8,1,1,70000000001] = some #[0,1,1,0,2,2,0,3,3,1,8,3,3,1,10,3,3,1,9,3,3,3,0,3,2,3,0,0,1,3,0,2,1,11,0,0,0,0,0,0,0,0,1,2,3,3,8,9,10,3,0,2,4,3,2,2,2,6,8,1,8,1,8,1,3,0,1,2,3,1,1,1,3,70000000001,70000000001,70000000002] := by decide +kernel
#print axioms observation_36

-- interleaved key 8
theorem observation_37 : «observe$fuel» (m := Option) replayFuel #[0,2,9,2,9,0,1,80000000001,0,0,10,2,9,0,1,80000000001,0,2,11,2,9,0,1,80000000002,1,2,0,2,9,0,1,80000000001,1,2,0,2,9,0,1,80000000002,1,0,0,2,9,0,1,80000000001] = some #[0,1,1,0,2,2,0,3,3,1,9,3,3,1,11,3,3,1,10,3,3,3,2,0,3,3,0,0,1,3,1,0,2,12,0,0,0,0,0,0,0,0,0,1,2,3,3,9,10,11,3,0,2,4,3,2,2,2,6,9,0,9,0,9,0,3,0,1,2,3,1,1,1,3,80000000001,80000000001,80000000002] := by decide +kernel
#print axioms observation_37

-- interleaved key 9
theorem observation_38 : «observe$fuel» (m := Option) replayFuel #[0,0,10,2,10,1,1,90000000001,0,1,11,2,10,1,1,90000000001,0,0,12,2,10,1,1,90000000002,1,0,0,2,10,1,1,90000000001,1,0,0,2,10,1,1,90000000002,1,1,0,2,10,1,1,90000000001] = some #[0,1,1,0,2,2,0,3,3,1,10,3,3,1,12,3,3,1,11,3,3,2,3,2,3,0,0,1,2,2,1,13,0,0,0,0,0,0,0,0,0,0,1,2,3,3,10,11,12,3,0,2,4,3,2,2,2,6,10,1,10,1,10,1,3,0,1,2,3,1,1,1,3,90000000001,90000000001,90000000002] := by decide +kernel
#print axioms observation_38

-- interleaved key 10
theorem observation_39 : «observe$fuel» (m := Option) replayFuel #[0,1,11,2,11,0,1,100000000001,0,2,12,2,11,0,1,100000000001,0,1,13,2,11,0,1,100000000002,1,1,0,2,11,0,1,100000000001,1,1,0,2,11,0,1,100000000002,1,2,0,2,11,0,1,100000000001] = some #[0,1,1,0,2,2,0,3,3,1,11,3,3,1,13,3,3,1,12,3,3,3,0,3,2,3,0,0,1,3,0,2,1,14,0,0,0,0,0,0,0,0,0,0,0,1,2,3,3,11,12,13,3,0,2,4,3,2,2,2,6,11,0,11,0,11,0,3,0,1,2,3,1,1,1,3,100000000001,100000000001,100000000002] := by decide +kernel
#print axioms observation_39

-- interleaved key 11
theorem observation_40 : «observe$fuel» (m := Option) replayFuel #[0,2,12,2,12,1,1,110000000001,0,0,13,2,12,1,1,110000000001,0,2,14,2,12,1,1,110000000002,1,2,0,2,12,1,1,110000000001,1,2,0,2,12,1,1,110000000002,1,0,0,2,12,1,1,110000000001] = some #[0,1,1,0,2,2,0,3,3,1,12,3,3,1,14,3,3,1,13,3,3,3,2,0,3,3,0,0,1,3,1,0,2,15,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,3,12,13,14,3,0,2,4,3,2,2,2,6,12,1,12,1,12,1,3,0,1,2,3,1,1,1,3,110000000001,110000000001,110000000002] := by decide +kernel
#print axioms observation_40
