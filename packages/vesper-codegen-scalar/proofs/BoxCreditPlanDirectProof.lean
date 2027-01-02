import Extract
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Vesper.BoxCreditPlan

-- Fuel allowance for these bounded label and trailer fixtures.
def replayFuel : Nat := 1800

theorem state_0 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,48,44,32,115,108,111,116,95,105,110,100,101,120,58,32,48,44,32,115,105,122,101,58,32,48,32,125] = some #[1,0,0,1,22,1,23,0] := by decide +kernel
#print axioms state_0

theorem state_1 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[1,1,2,1,22,1,23,1] := by decide +kernel
#print axioms state_1

theorem state_2 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,44,32,115,105,122,101,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,32,125] = some #[1,18446744073709551615,18446744073709551615,1,22,1,42,18446744073709551615] := by decide +kernel
#print axioms state_2

theorem state_3 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,48,44,32,115,105,122,101,58,32,56,32,125] = some #[1,18446744073709551615,0,1,22,1,42,18446744073709551615] := by decide +kernel
#print axioms state_3

theorem state_4 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,48,44,32,115,108,111,116,95,105,110,100,101,120,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,44,32,115,105,122,101,58,32,49,32,125] = some #[1,0,18446744073709551615,1,22,1,23,0] := by decide +kernel
#print axioms state_4

theorem state_5 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,48,44,32,115,108,111,116,95,105,110,100,101,120,58,32,48,44,32,115,105,122,101,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,32,125] = some #[1,0,0,1,22,1,23,0] := by decide +kernel
#print axioms state_5

theorem state_6 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,48,48,48,52,50,44,32,115,108,111,116,95,105,110,100,101,120,58,32,48,48,48,55,44,32,115,105,122,101,58,32,48,48,48,32,125] = some #[1,42,7,1,22,1,27,42] := by decide +kernel
#print axioms state_6

theorem state_7 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,48,44,32,115,108,111,116,95,105,110,100,101,120,58,32,57,44,32,115,105,122,101,58,32,50,48,32,125] = some #[1,10,9,1,22,1,24,10] := by decide +kernel
#print axioms state_7

theorem state_8 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[1,1,2,1,22,1,61,1] := by decide +kernel
#print axioms state_8

theorem state_9 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54,44,32,115,108,111,116,95,105,110,100,101,120,58,32,48,44,32,115,105,122,101,58,32,48,32,125] = some #[0,0,0,1,22,0,41,1844674407370955161] := by decide +kernel
#print axioms state_9

theorem state_10 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54,44,32,115,105,122,101,58,32,48,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_10

theorem state_11 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_11

theorem state_12 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,44,32,115,108,111,116,95,105,110,100,101,120,58,32,48,44,32,115,105,122,101,58,32,49,32,125] = some #[0,0,0,1,22,0,41,9999999999999999999] := by decide +kernel
#print axioms state_12

theorem state_13 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,0,22,0] := by decide +kernel
#print axioms state_13

theorem state_14 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_14

theorem state_15 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_15

theorem state_16 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,45,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,0,22,0] := by decide +kernel
#print axioms state_16

theorem state_17 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,43,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,0,22,0] := by decide +kernel
#print axioms state_17

theorem state_18 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,120,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_18

theorem state_19 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,32,32,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_19

theorem state_20 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,239,188,153,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,0,22,0] := by decide +kernel
#print axioms state_20

theorem state_21 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,194,178,44,32,115,105,122,101,58,32,51,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_21

theorem state_22 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,120,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_22

theorem state_23 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125,120] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_23

theorem state_24 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125,32] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_24

theorem state_25 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125,10] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_25

theorem state_26 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125,0] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_26

theorem state_27 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32] = some #[0,0,0,1,22,0,22,0] := by decide +kernel
#print axioms state_27

theorem state_28 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,48] = some #[0,0,0,1,22,1,23,0] := by decide +kernel
#print axioms state_28

theorem state_29 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54] = some #[0,0,0,1,22,0,41,1844674407370955161] := by decide +kernel
#print axioms state_29

theorem state_30 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101] = some #[0,0,0,0,8,0,8,0] := by decide +kernel
#print axioms state_30

theorem state_31 : «observe_label$fuel» (m := Option) replayFuel #[] = some #[0,0,0,0,0,0,0,0] := by decide +kernel
#print axioms state_31

theorem state_32 : «observe_label$fuel» (m := Option) replayFuel #[48] = some #[0,0,0,0,0,1,1,0] := by decide +kernel
#print axioms state_32

theorem state_33 : «observe_label$fuel» (m := Option) replayFuel #[49,50,51,120] = some #[0,0,0,0,0,1,3,123] := by decide +kernel
#print axioms state_33

theorem state_34 : «observe_label$fuel» (m := Option) replayFuel #[49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53] = some #[0,0,0,0,0,1,20,18446744073709551615] := by decide +kernel
#print axioms state_34

theorem state_35 : «observe_label$fuel» (m := Option) replayFuel #[49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54] = some #[0,0,0,0,0,0,19,1844674407370955161] := by decide +kernel
#print axioms state_35

theorem state_36 : «observe_label$fuel» (m := Option) replayFuel #[49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,48] = some #[0,0,0,0,0,0,20,18446744073709551615] := by decide +kernel
#print axioms state_36

theorem state_37 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_37

theorem state_38 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_38

theorem state_39 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125,10,111,116,104,101,114] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_39

theorem state_40 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_40

theorem state_41 : «observe_label$fuel» (m := Option) replayFuel #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,83,73,90,69,58,32,51,32,125] = some #[0,0,0,1,22,1,23,1] := by decide +kernel
#print axioms state_41

theorem state_42 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,7,0,0] = some #[0,0,0,2,2,18446744073709551613,0,0] := by decide +kernel
#print axioms state_42

theorem state_43 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,8,0,0] = some #[0,0,0,2,2,18446744073709551613,0,0] := by decide +kernel
#print axioms state_43

theorem state_44 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,0,0,0] = some #[0,0,0,2,2,18446744073709551613,0,0] := by decide +kernel
#print axioms state_44

theorem state_45 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,99,0,0] = some #[0,0,0,2,2,18446744073709551613,0,0] := by decide +kernel
#print axioms state_45

theorem state_46 : «observe_plan$fuel» (m := Option) replayFuel #[2,7,3,7,991,992,1,7,0,45,3,0,0] = some #[1,0,0,9,9,18446744073709551614,0,0] := by decide +kernel
#print axioms state_46

theorem state_47 : «observe_plan$fuel» (m := Option) replayFuel #[2,7,3,8,991,992,1,7,0,45,3,0,0] = some #[0,0,0,9,9,18446744073709551613,0,0] := by decide +kernel
#print axioms state_47

theorem state_48 : «observe_plan$fuel» (m := Option) replayFuel #[2,7,3,0,991,992,1,7,0,45,3,0,0] = some #[0,0,0,9,9,18446744073709551613,0,0] := by decide +kernel
#print axioms state_48

theorem state_49 : «observe_plan$fuel» (m := Option) replayFuel #[2,7,3,99,991,992,1,7,0,45,3,0,0] = some #[0,0,0,9,9,18446744073709551613,0,0] := by decide +kernel
#print axioms state_49

theorem state_50 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,7,1,7,1,45,3,0,0] = some #[2,45,3,7,7,0,1,45,3,0] := by decide +kernel
#print axioms state_50

theorem state_51 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,8,1,7,1,45,3,0,0] = some #[0,0,0,7,7,18446744073709551613,1,45,3,0] := by decide +kernel
#print axioms state_51

theorem state_52 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,0,1,7,1,45,3,0,0] = some #[0,0,0,7,7,18446744073709551613,1,45,3,0] := by decide +kernel
#print axioms state_52

theorem state_53 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,99,1,7,1,45,3,0,0] = some #[0,0,0,7,7,18446744073709551613,1,45,3,0] := by decide +kernel
#print axioms state_53

theorem state_54 : «observe_plan$fuel» (m := Option) replayFuel #[2,17,3,7,991,992,3,7,1,45,3,0,8,1,45,3,0,7,0,99,2,0,0] = some #[2,45,3,19,19,0,1,45,3,0] := by decide +kernel
#print axioms state_54

theorem state_55 : «observe_plan$fuel» (m := Option) replayFuel #[2,17,3,8,991,992,3,7,1,45,3,0,8,1,45,3,0,7,0,99,2,0,0] = some #[2,45,3,19,19,0,1,45,3,0] := by decide +kernel
#print axioms state_55

theorem state_56 : «observe_plan$fuel» (m := Option) replayFuel #[2,17,3,0,991,992,3,7,1,45,3,0,8,1,45,3,0,7,0,99,2,0,0] = some #[0,0,0,19,19,18446744073709551613,1,45,3,0] := by decide +kernel
#print axioms state_56

theorem state_57 : «observe_plan$fuel» (m := Option) replayFuel #[2,17,3,99,991,992,3,7,1,45,3,0,8,1,45,3,0,7,0,99,2,0,0] = some #[0,0,0,19,19,18446744073709551613,1,45,3,0] := by decide +kernel
#print axioms state_57

theorem state_58 : «observe_plan$fuel» (m := Option) replayFuel #[0,12,3,7,2,7,0,45,3,0,7,1,99,2,0,0] = some #[1,0,0,12,12,18446744073709551614,1,99,2,0] := by decide +kernel
#print axioms state_58

theorem state_59 : «observe_plan$fuel» (m := Option) replayFuel #[0,12,3,8,2,7,0,45,3,0,7,1,99,2,0,0] = some #[0,0,0,12,12,18446744073709551613,1,99,2,0] := by decide +kernel
#print axioms state_59

theorem state_60 : «observe_plan$fuel» (m := Option) replayFuel #[0,12,3,0,2,7,0,45,3,0,7,1,99,2,0,0] = some #[0,0,0,12,12,18446744073709551613,1,99,2,0] := by decide +kernel
#print axioms state_60

theorem state_61 : «observe_plan$fuel» (m := Option) replayFuel #[0,12,3,99,2,7,0,45,3,0,7,1,99,2,0,0] = some #[0,0,0,12,12,18446744073709551613,1,99,2,0] := by decide +kernel
#print axioms state_61

theorem state_62 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,7,991,992,3,7,1,45,3,0,8,1,45,4,0,9,1,46,3,0,1,1,1,45,3,2,0,46,3,2,45,4] = some #[2,45,3,30,30,0,3,45,3,45,4,46,3,2,0,2,0,2,1,0] := by decide +kernel
#print axioms state_62

theorem state_63 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,8,991,992,3,7,1,45,3,0,8,1,45,4,0,9,1,46,3,0,1,1,1,45,3,2,0,46,3,2,45,4] = some #[2,45,4,30,30,1,3,45,3,45,4,46,3,2,0,2,0,2,1,0] := by decide +kernel
#print axioms state_63

theorem state_64 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,0,991,992,3,7,1,45,3,0,8,1,45,4,0,9,1,46,3,0,1,1,1,45,3,2,0,46,3,2,45,4] = some #[0,0,0,30,30,18446744073709551613,3,45,3,45,4,46,3,2,0,2,0,2,1,0] := by decide +kernel
#print axioms state_64

theorem state_65 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,99,991,992,3,7,1,45,3,0,8,1,45,4,0,9,1,46,3,0,1,1,1,45,3,2,0,46,3,2,45,4] = some #[0,0,0,30,30,18446744073709551613,3,45,3,45,4,46,3,2,0,2,0,2,1,0] := by decide +kernel
#print axioms state_65

theorem state_66 : «observe_plan$fuel» (m := Option) replayFuel #[0,23,3,7,1,7,1,18446744073709551615,18446744073709551615,0,1,2,1,18446744073709551615,18446744073709551615,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,0,99,88] = some #[2,18446744073709551615,18446744073709551615,21,21,0,2,18446744073709551615,18446744073709551615,0,0,3,0,0,0,1,1,0,1,1,0] := by decide +kernel
#print axioms state_66

theorem state_67 : «observe_plan$fuel» (m := Option) replayFuel #[0,23,3,8,1,7,1,18446744073709551615,18446744073709551615,0,1,2,1,18446744073709551615,18446744073709551615,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,0,99,88] = some #[0,0,0,21,21,18446744073709551613,2,18446744073709551615,18446744073709551615,0,0,3,0,0,0,1,1,0,1,1,0] := by decide +kernel
#print axioms state_67

theorem state_68 : «observe_plan$fuel» (m := Option) replayFuel #[0,23,3,0,1,7,1,18446744073709551615,18446744073709551615,0,1,2,1,18446744073709551615,18446744073709551615,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,0,99,88] = some #[0,0,0,21,21,18446744073709551613,2,18446744073709551615,18446744073709551615,0,0,3,0,0,0,1,1,0,1,1,0] := by decide +kernel
#print axioms state_68

theorem state_69 : «observe_plan$fuel» (m := Option) replayFuel #[0,23,3,99,1,7,1,18446744073709551615,18446744073709551615,0,1,2,1,18446744073709551615,18446744073709551615,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,0,99,88] = some #[0,0,0,21,21,18446744073709551613,2,18446744073709551615,18446744073709551615,0,0,3,0,0,0,1,1,0,1,1,0] := by decide +kernel
#print axioms state_69

theorem state_70 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,7,991,992,0,2,0,2,12,1,2,0,10,1,1,11,1,12,2,1,2,12,1,2,1,13,3,1,1,12,2,123] = some #[0,0,0,29,29,18446744073709551613,5,10,1,12,1,11,1,12,2,13,3,4,0,0,1,1,2,1,2,1,3,1,3,4] := by decide +kernel
#print axioms state_70

theorem state_71 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,8,991,992,0,2,0,2,12,1,2,0,10,1,1,11,1,12,2,1,2,12,1,2,1,13,3,1,1,12,2,123] = some #[0,0,0,29,29,18446744073709551613,5,10,1,12,1,11,1,12,2,13,3,4,0,0,1,1,2,1,2,1,3,1,3,4] := by decide +kernel
#print axioms state_71

theorem state_72 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,0,991,992,0,2,0,2,12,1,2,0,10,1,1,11,1,12,2,1,2,12,1,2,1,13,3,1,1,12,2,123] = some #[0,0,0,29,29,18446744073709551613,5,10,1,12,1,11,1,12,2,13,3,4,0,0,1,1,2,1,2,1,3,1,3,4] := by decide +kernel
#print axioms state_72

theorem state_73 : «observe_plan$fuel» (m := Option) replayFuel #[2,28,3,99,991,992,0,2,0,2,12,1,2,0,10,1,1,11,1,12,2,1,2,12,1,2,1,13,3,1,1,12,2,123] = some #[0,0,0,29,29,18446744073709551613,5,10,1,12,1,11,1,12,2,13,3,4,0,0,1,1,2,1,2,1,3,1,3,4] := by decide +kernel
#print axioms state_73

theorem state_74 : «observe_plan$fuel» (m := Option) replayFuel #[0,9,3,7,1,0,1,0,0,0,1,1,0] = some #[0,0,0,9,9,18446744073709551613,1,0,0,0] := by decide +kernel
#print axioms state_74

theorem state_75 : «observe_plan$fuel» (m := Option) replayFuel #[0,9,3,8,1,0,1,0,0,0,1,1,0] = some #[0,0,0,9,9,18446744073709551613,1,0,0,0] := by decide +kernel
#print axioms state_75

theorem state_76 : «observe_plan$fuel» (m := Option) replayFuel #[0,9,3,0,1,0,1,0,0,0,1,1,0] = some #[2,0,0,9,9,0,1,0,0,0] := by decide +kernel
#print axioms state_76

theorem state_77 : «observe_plan$fuel» (m := Option) replayFuel #[0,9,3,99,1,0,1,0,0,0,1,1,0] = some #[0,0,0,9,9,18446744073709551613,1,0,0,0] := by decide +kernel
#print axioms state_77

theorem state_78 : «observe_plan$fuel» (m := Option) replayFuel #[2,15,3,7,991,992,1,7,1,45,3,0,1,1,1,45,3,1,0,45,3] = some #[2,45,3,17,17,0,1,45,3,1,0,0,0] := by decide +kernel
#print axioms state_78

theorem state_79 : «observe_plan$fuel» (m := Option) replayFuel #[2,15,3,8,991,992,1,7,1,45,3,0,1,1,1,45,3,1,0,45,3] = some #[0,0,0,17,17,18446744073709551613,1,45,3,1,0,0,0] := by decide +kernel
#print axioms state_79

theorem state_80 : «observe_plan$fuel» (m := Option) replayFuel #[2,15,3,0,991,992,1,7,1,45,3,0,1,1,1,45,3,1,0,45,3] = some #[0,0,0,17,17,18446744073709551613,1,45,3,1,0,0,0] := by decide +kernel
#print axioms state_80

theorem state_81 : «observe_plan$fuel» (m := Option) replayFuel #[2,15,3,99,991,992,1,7,1,45,3,0,1,1,1,45,3,1,0,45,3] = some #[0,0,0,17,17,18446744073709551613,1,45,3,1,0,0,0] := by decide +kernel
#print axioms state_81

theorem state_82 : «observe_plan$fuel» (m := Option) replayFuel #[0,0,3,7] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_82

theorem state_83 : «observe_plan$fuel» (m := Option) replayFuel #[1,0,3,7,99] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_83

theorem state_84 : «observe_plan$fuel» (m := Option) replayFuel #[0,1,3,7,0] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_84

theorem state_85 : «observe_plan$fuel» (m := Option) replayFuel #[1,1,3,7,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_85

theorem state_86 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,7,1,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_86

theorem state_87 : «observe_plan$fuel» (m := Option) replayFuel #[0,8,3,7,1,7,1,45,3,0,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_87

theorem state_88 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,7,1,7,2,45,3,0,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_88

theorem state_89 : «observe_plan$fuel» (m := Option) replayFuel #[0,12,3,7,2,7,1,45,3,0,8,7,99,2,0,0] = some #[2,45,3,18446744073709551615,18446744073709551615,0,1,45,3,0] := by decide +kernel
#print axioms state_89

theorem state_90 : «observe_plan$fuel» (m := Option) replayFuel #[0,6,3,7,1,7,1,45,3,0] = some #[2,45,3,18446744073709551615,18446744073709551615,0,1,45,3,0] := by decide +kernel
#print axioms state_90

theorem state_91 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,7,0,18446744073709551615] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_91

theorem state_92 : «observe_plan$fuel» (m := Option) replayFuel #[0,3,3,7,0,1,1] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_92

theorem state_93 : «observe_plan$fuel» (m := Option) replayFuel #[0,4,3,7,0,1,3,0] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_93

theorem state_94 : «observe_plan$fuel» (m := Option) replayFuel #[0,5,3,7,0,1,1,1,99] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_94

theorem state_95 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,7,0,1,1,1,45,3,0] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_95

theorem state_96 : «observe_plan$fuel» (m := Option) replayFuel #[0,7,3,7,0,1,1,1,45,3,1] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_96

theorem state_97 : «observe_plan$fuel» (m := Option) replayFuel #[0,10,3,7,0,1,1,1,45,3,1,3,11,2] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,0,0] := by decide +kernel
#print axioms state_97

theorem state_98 : «observe_plan$fuel» (m := Option) replayFuel #[0,13,3,7,0,1,1,1,45,3,2,0,11,2,3,12,2] = some #[0,0,0,18446744073709551615,18446744073709551615,18446744073709551613,2,11,2,45,3,1,0,0,1] := by decide +kernel
#print axioms state_98

theorem state_99 : «observe_plan$fuel» (m := Option) replayFuel #[18446744073709551615,2,3,7,0,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_99

theorem state_100 : «observe_plan$fuel» (m := Option) replayFuel #[1,18446744073709551615,3,7,0,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_100

theorem state_101 : «observe_plan$fuel» (m := Option) replayFuel #[0,2,3,7,18446744073709551615,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_101

theorem state_102 : «observe_plan$fuel» (m := Option) replayFuel #[0,12,3,8,2,7,2,1,2,0,8,1,3,4,0,0] = some #[2,3,4,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_102

theorem state_103 : «observe_plan$fuel» (m := Option) replayFuel #[0,13,3,7,1,7,1,1,2,0,1,0,1,5,6,0] = some #[3,0,0,18446744073709551615,18446744073709551615,18446744073709551615,0,0] := by decide +kernel
#print axioms state_103

theorem state_104 : «observe_prepare$fuel» (m := Option) replayFuel #[0,0,1,7] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,51,44,32,115,105,122,101,58,32,56,32,125] 19 = some #[1,18446744073709551613,1,45,3,0] := by decide +kernel
#print axioms state_104

theorem state_105 : «observe_prepare$fuel» (m := Option) replayFuel #[0,0,1,7] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,51,44,32,115,105,122,101,58,32,56,32,125] 0 = some #[1,18446744073709551613,0,0] := by decide +kernel
#print axioms state_105

theorem state_106 : «observe_prepare$fuel» (m := Option) replayFuel #[0,0,0,7] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,51,44,32,115,105,122,101,58,32,56,32,125] 19 = some #[1,18446744073709551613,0,0] := by decide +kernel
#print axioms state_106

theorem state_107 : «observe_prepare$fuel» (m := Option) replayFuel #[0,0,1,7] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,98,97,100] 19 = some #[0,18446744073709551613,0,0] := by decide +kernel
#print axioms state_107

theorem state_108 : «observe_prepare$fuel» (m := Option) replayFuel #[0,0,1,7] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,98,97,100] 0 = some #[1,18446744073709551613,0,0] := by decide +kernel
#print axioms state_108

theorem state_109 : «observe_prepare$fuel» (m := Option) replayFuel #[0,0,1,7] #[66,111,120,82,101,117,115,101,32,123] 19 = some #[1,18446744073709551613,0,0] := by decide +kernel
#print axioms state_109

theorem state_110 : «observe_prepare$fuel» (m := Option) replayFuel #[0,7,3,7,1,7,1,45,3,0,0] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,51,44,32,115,105,122,101,58,32,56,32,125] 19 = some #[1,0,1,45,3,0] := by decide +kernel
#print axioms state_110

theorem state_111 : «observe_prepare$fuel» (m := Option) replayFuel #[0,7,3,7,1,7,1,45,3,0,0] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,52,44,32,115,105,122,101,58,32,56,32,125] 19 = some #[1,0,2,45,3,45,4,0] := by decide +kernel
#print axioms state_111

theorem state_112 : «observe_prepare$fuel» (m := Option) replayFuel #[0,7,3,7,1,7,1,45,3,0,0] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,51,44,32,115,105,122,101,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,54,32,125] 19 = some #[0,0,1,45,3,0] := by decide +kernel
#print axioms state_112

theorem state_113 : «observe_prepare$fuel» (m := Option) replayFuel #[0,17,3,7,3,7,1,45,3,0,8,1,45,3,0,7,0,99,2,0,0] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,57,57,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,56,32,125] 19 = some #[1,0,2,45,3,99,2,0] := by decide +kernel
#print axioms state_113

theorem state_114 : «observe_prepare$fuel» (m := Option) replayFuel #[0,23,3,7,1,7,1,18446744073709551615,18446744073709551615,0,1,2,1,18446744073709551615,18446744073709551615,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,0,99,88] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,44,32,115,108,111,116,95,105,110,100,101,120,58,32,49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53,44,32,115,105,122,101,58,32,48,32,125] 19 = some #[1,0,2,18446744073709551615,18446744073709551615,0,0,3,0,0,0,1,1,0,1,1,0] := by decide +kernel
#print axioms state_114

theorem state_115 : «observe_prepare$fuel» (m := Option) replayFuel #[0,23,3,7,1,7,1,18446744073709551615,18446744073709551615,0,1,2,1,18446744073709551615,18446744073709551615,3,0,18446744073709551615,18446744073709551615,1,0,0,1,0,0,99,88] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] 19 = some #[1,0,3,18446744073709551615,18446744073709551615,0,0,1,2,3,0,0,0,1,1,0,1,1,0] := by decide +kernel
#print axioms state_115

theorem state_116 : «observe_prepare$fuel» (m := Option) replayFuel #[0,7,3,7,1,7,7,0,0,0,0] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] 19 = some #[0,18446744073709551615,0,0] := by decide +kernel
#print axioms state_116

theorem state_117 : «observe_prepare$fuel» (m := Option) replayFuel #[0,12,3,7,2,7,1,45,3,0,8,7,0,0,0,0] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,49,44,32,115,108,111,116,95,105,110,100,101,120,58,32,50,44,32,115,105,122,101,58,32,51,32,125] 19 = some #[0,0,1,45,3,0] := by decide +kernel
#print axioms state_117

theorem state_118 : «observe_prepare$fuel» (m := Option) replayFuel #[0,28,3,7,3,7,1,45,3,0,8,1,45,4,0,9,1,46,3,0,1,1,1,45,3,2,0,46,3,2,45,4] #[66,111,120,82,101,117,115,101,32,123,32,98,105,110,100,95,100,101,115,116,58,32,52,54,44,32,115,108,111,116,95,105,110,100,101,120,58,32,51,44,32,115,105,122,101,58,32,48,32,125] 19 = some #[1,0,3,45,3,45,4,46,3,2,0,2,0,2,1,0] := by decide +kernel
#print axioms state_118

end Vesper.BoxCreditPlan
