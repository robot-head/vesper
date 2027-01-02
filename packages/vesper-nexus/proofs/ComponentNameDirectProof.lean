import ComponentNameExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
private def replayFuel : Nat := 500

-- exact [constructor]blob
theorem observation_0 : «named$fuel» (m := Option) replayFuel #[91,99,111,110,115,116,114,117,99,116,111,114,93,98,108,111,98] ⟨0,17⟩ "[constructor]blob" = some true := by decide +kernel
#print axioms observation_0

-- prefix false [constructor]blob
theorem observation_1 : «named$fuel» (m := Option) replayFuel #[91,99,111,110,115,116,114,117,99,116,111,114,93,98,108,111,98,33] ⟨0,18⟩ "[constructor]blob" = some false := by decide +kernel
#print axioms observation_1

-- mutated byte [constructor]blob
theorem observation_2 : «named$fuel» (m := Option) replayFuel #[91,99,111,110,115,116,114,117,98,116,111,114,93,98,108,111,98] ⟨0,17⟩ "[constructor]blob" = some false := by decide +kernel
#print axioms observation_2

-- offset [constructor]blob
theorem observation_3 : «named$fuel» (m := Option) replayFuel #[99,91,99,111,110,115,116,114,117,99,116,111,114,93,98,108,111,98,100] ⟨1,18⟩ "[constructor]blob" = some true := by decide +kernel
#print axioms observation_3

-- exact [method]blob.tag
theorem observation_4 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,98,108,111,98,46,116,97,103] ⟨0,16⟩ "[method]blob.tag" = some true := by decide +kernel
#print axioms observation_4

-- prefix false [method]blob.tag
theorem observation_5 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,98,108,111,98,46,116,97,103,33] ⟨0,17⟩ "[method]blob.tag" = some false := by decide +kernel
#print axioms observation_5

-- mutated byte [method]blob.tag
theorem observation_6 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,99,108,111,98,46,116,97,103] ⟨0,16⟩ "[method]blob.tag" = some false := by decide +kernel
#print axioms observation_6

-- offset [method]blob.tag
theorem observation_7 : «named$fuel» (m := Option) replayFuel #[99,91,109,101,116,104,111,100,93,98,108,111,98,46,116,97,103,100] ⟨1,17⟩ "[method]blob.tag" = some true := by decide +kernel
#print axioms observation_7

-- exact [method]blob.lend
theorem observation_8 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,98,108,111,98,46,108,101,110,100] ⟨0,17⟩ "[method]blob.lend" = some true := by decide +kernel
#print axioms observation_8

-- prefix false [method]blob.lend
theorem observation_9 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,98,108,111,98,46,108,101,110,100,33] ⟨0,18⟩ "[method]blob.lend" = some false := by decide +kernel
#print axioms observation_9

-- mutated byte [method]blob.lend
theorem observation_10 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,99,108,111,98,46,108,101,110,100] ⟨0,17⟩ "[method]blob.lend" = some false := by decide +kernel
#print axioms observation_10

-- offset [method]blob.lend
theorem observation_11 : «named$fuel» (m := Option) replayFuel #[99,91,109,101,116,104,111,100,93,98,108,111,98,46,108,101,110,100,100] ⟨1,18⟩ "[method]blob.lend" = some true := by decide +kernel
#print axioms observation_11

-- exact [method]blob.raw
theorem observation_12 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,98,108,111,98,46,114,97,119] ⟨0,16⟩ "[method]blob.raw" = some true := by decide +kernel
#print axioms observation_12

-- prefix false [method]blob.raw
theorem observation_13 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,98,108,111,98,46,114,97,119,33] ⟨0,17⟩ "[method]blob.raw" = some false := by decide +kernel
#print axioms observation_13

-- mutated byte [method]blob.raw
theorem observation_14 : «named$fuel» (m := Option) replayFuel #[91,109,101,116,104,111,100,93,99,108,111,98,46,114,97,119] ⟨0,16⟩ "[method]blob.raw" = some false := by decide +kernel
#print axioms observation_14

-- offset [method]blob.raw
theorem observation_15 : «named$fuel» (m := Option) replayFuel #[99,91,109,101,116,104,111,100,93,98,108,111,98,46,114,97,119,100] ⟨1,17⟩ "[method]blob.raw" = some true := by decide +kernel
#print axioms observation_15

-- exact unlend
theorem observation_16 : «named$fuel» (m := Option) replayFuel #[117,110,108,101,110,100] ⟨0,6⟩ "unlend" = some true := by decide +kernel
#print axioms observation_16

-- prefix false unlend
theorem observation_17 : «named$fuel» (m := Option) replayFuel #[117,110,108,101,110,100,33] ⟨0,7⟩ "unlend" = some false := by decide +kernel
#print axioms observation_17

-- mutated byte unlend
theorem observation_18 : «named$fuel» (m := Option) replayFuel #[117,110,108,100,110,100] ⟨0,6⟩ "unlend" = some false := by decide +kernel
#print axioms observation_18

-- offset unlend
theorem observation_19 : «named$fuel» (m := Option) replayFuel #[99,117,110,108,101,110,100,100] ⟨1,7⟩ "unlend" = some true := by decide +kernel
#print axioms observation_19

-- exact consume
theorem observation_20 : «named$fuel» (m := Option) replayFuel #[99,111,110,115,117,109,101] ⟨0,7⟩ "consume" = some true := by decide +kernel
#print axioms observation_20

-- prefix false consume
theorem observation_21 : «named$fuel» (m := Option) replayFuel #[99,111,110,115,117,109,101,33] ⟨0,8⟩ "consume" = some false := by decide +kernel
#print axioms observation_21

-- mutated byte consume
theorem observation_22 : «named$fuel» (m := Option) replayFuel #[99,111,110,114,117,109,101] ⟨0,7⟩ "consume" = some false := by decide +kernel
#print axioms observation_22

-- offset consume
theorem observation_23 : «named$fuel» (m := Option) replayFuel #[99,99,111,110,115,117,109,101,100] ⟨1,8⟩ "consume" = some true := by decide +kernel
#print axioms observation_23

-- exact peek-raw
theorem observation_24 : «named$fuel» (m := Option) replayFuel #[112,101,101,107,45,114,97,119] ⟨0,8⟩ "peek-raw" = some true := by decide +kernel
#print axioms observation_24

-- prefix false peek-raw
theorem observation_25 : «named$fuel» (m := Option) replayFuel #[112,101,101,107,45,114,97,119,33] ⟨0,9⟩ "peek-raw" = some false := by decide +kernel
#print axioms observation_25

-- mutated byte peek-raw
theorem observation_26 : «named$fuel» (m := Option) replayFuel #[112,101,101,107,44,114,97,119] ⟨0,8⟩ "peek-raw" = some false := by decide +kernel
#print axioms observation_26

-- offset peek-raw
theorem observation_27 : «named$fuel» (m := Option) replayFuel #[99,112,101,101,107,45,114,97,119,100] ⟨1,9⟩ "peek-raw" = some true := by decide +kernel
#print axioms observation_27

-- truncated backing
theorem observation_28 : «named$fuel» (m := Option) replayFuel #[97] ⟨0,2⟩ "ab" = some false := by decide +kernel
#print axioms observation_28

-- empty range
theorem observation_29 : «named$fuel» (m := Option) replayFuel #[] ⟨0,0⟩ "" = some true := by decide +kernel
#print axioms observation_29

-- empty out-of-range
theorem observation_30 : «named$fuel» (m := Option) replayFuel #[] ⟨20,20⟩ "" = some true := by decide +kernel
#print axioms observation_30

-- UTF8 byte identity
theorem observation_31 : «named$fuel» (m := Option) replayFuel #[195,169] ⟨0,2⟩ "é" = some true := by decide +kernel
#print axioms observation_31

-- empty
theorem observation_32 : «contains$fuel» (m := Option) replayFuel #[] 0 = some false := by decide +kernel
#print axioms observation_32

-- single
theorem observation_33 : «contains$fuel» (m := Option) replayFuel #[0] 0 = some true := by decide +kernel
#print axioms observation_33

-- missing
theorem observation_34 : «contains$fuel» (m := Option) replayFuel #[1,2,3] 4 = some false := by decide +kernel
#print axioms observation_34

-- first
theorem observation_35 : «contains$fuel» (m := Option) replayFuel #[1,2,3] 1 = some true := by decide +kernel
#print axioms observation_35

-- last
theorem observation_36 : «contains$fuel» (m := Option) replayFuel #[1,2,3] 3 = some true := by decide +kernel
#print axioms observation_36

-- duplicates
theorem observation_37 : «contains$fuel» (m := Option) replayFuel #[4,5,4] 4 = some true := by decide +kernel
#print axioms observation_37

-- max
theorem observation_38 : «contains$fuel» (m := Option) replayFuel #[18446744073709551615] 18446744073709551615 = some true := by decide +kernel
#print axioms observation_38

-- exact signature 1
theorem observation_39 : «conforms» 1 («Type».mk 64 121 105) = true := by decide +kernel
#print axioms observation_39

-- kind signature 1
theorem observation_40 : «conforms» 1 («Type».mk 3 121 105) = false := by decide +kernel
#print axioms observation_40

-- input signature 1
theorem observation_41 : «conforms» 1 («Type».mk 64 0 105) = false := by decide +kernel
#print axioms observation_41

-- output signature 1
theorem observation_42 : «conforms» 1 («Type».mk 64 121 0) = false := by decide +kernel
#print axioms observation_42

-- exact signature 2
theorem observation_43 : «conforms» 2 («Type».mk 64 104 121) = true := by decide +kernel
#print axioms observation_43

-- kind signature 2
theorem observation_44 : «conforms» 2 («Type».mk 3 104 121) = false := by decide +kernel
#print axioms observation_44

-- input signature 2
theorem observation_45 : «conforms» 2 («Type».mk 64 0 121) = false := by decide +kernel
#print axioms observation_45

-- output signature 2
theorem observation_46 : «conforms» 2 («Type».mk 64 104 0) = false := by decide +kernel
#print axioms observation_46

-- exact signature 3
theorem observation_47 : «conforms» 3 («Type».mk 64 104 119) = true := by decide +kernel
#print axioms observation_47

-- kind signature 3
theorem observation_48 : «conforms» 3 («Type».mk 3 104 119) = false := by decide +kernel
#print axioms observation_48

-- input signature 3
theorem observation_49 : «conforms» 3 («Type».mk 64 0 119) = false := by decide +kernel
#print axioms observation_49

-- output signature 3
theorem observation_50 : «conforms» 3 («Type».mk 64 104 0) = false := by decide +kernel
#print axioms observation_50

-- exact signature 4
theorem observation_51 : «conforms» 4 («Type».mk 64 104 119) = true := by decide +kernel
#print axioms observation_51

-- kind signature 4
theorem observation_52 : «conforms» 4 («Type».mk 3 104 119) = false := by decide +kernel
#print axioms observation_52

-- input signature 4
theorem observation_53 : «conforms» 4 («Type».mk 64 0 119) = false := by decide +kernel
#print axioms observation_53

-- output signature 4
theorem observation_54 : «conforms» 4 («Type».mk 64 104 0) = false := by decide +kernel
#print axioms observation_54

-- exact signature 5
theorem observation_55 : «conforms» 5 («Type».mk 64 119 127) = true := by decide +kernel
#print axioms observation_55

-- kind signature 5
theorem observation_56 : «conforms» 5 («Type».mk 3 119 127) = false := by decide +kernel
#print axioms observation_56

-- input signature 5
theorem observation_57 : «conforms» 5 («Type».mk 64 0 127) = false := by decide +kernel
#print axioms observation_57

-- output signature 5
theorem observation_58 : «conforms» 5 («Type».mk 64 119 0) = false := by decide +kernel
#print axioms observation_58

-- exact signature 6
theorem observation_59 : «conforms» 6 («Type».mk 64 105 121) = true := by decide +kernel
#print axioms observation_59

-- kind signature 6
theorem observation_60 : «conforms» 6 («Type».mk 3 105 121) = false := by decide +kernel
#print axioms observation_60

-- input signature 6
theorem observation_61 : «conforms» 6 («Type».mk 64 0 121) = false := by decide +kernel
#print axioms observation_61

-- output signature 6
theorem observation_62 : «conforms» 6 («Type».mk 64 105 0) = false := by decide +kernel
#print axioms observation_62

-- exact signature 7
theorem observation_63 : «conforms» 7 («Type».mk 64 119 122) = true := by decide +kernel
#print axioms observation_63

-- kind signature 7
theorem observation_64 : «conforms» 7 («Type».mk 3 119 122) = false := by decide +kernel
#print axioms observation_64

-- input signature 7
theorem observation_65 : «conforms» 7 («Type».mk 64 0 122) = false := by decide +kernel
#print axioms observation_65

-- output signature 7
theorem observation_66 : «conforms» 7 («Type».mk 64 119 0) = false := by decide +kernel
#print axioms observation_66

-- drop no signature
theorem observation_67 : «conforms» 8 («Type».mk 64 119 122) = false := by decide +kernel
#print axioms observation_67

-- unknown no signature
theorem observation_68 : «conforms» 99 («Type».mk 64 119 122) = false := by decide +kernel
#print axioms observation_68
