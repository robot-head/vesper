import Extract
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Vesper.LinearCfg

-- A finite allowance for these supplied bounded graph replays.
def replayFuel : Nat := 1800

theorem state_0 : «observe$fuel» (m := Option) replayFuel #[0,0,0,0,0,0,2,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_0

theorem state_1 : «observe$fuel» (m := Option) replayFuel #[0,1,0,0,0,0,2,0,0,0,0,1,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_1

theorem state_2 : «observe$fuel» (m := Option) replayFuel #[1,1,0,2,1,1,2,0,2,0,0,1,1,0,4,0,0,0,987,654] = some #[0,0,0,1,1,0,0,0] := by decide +kernel
#print axioms state_2

theorem state_3 : «observe$fuel» (m := Option) replayFuel #[1,1,0,3,1,0,2,0,3,0,0,1,2,0,3,0,4,0,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_3

theorem state_4 : «observe$fuel» (m := Option) replayFuel #[1,1,0,5,0,0,2,0,5,0,0,1,0,0,1,0,2,0,3,0,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_4

theorem state_5 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,0,0,2,0,1,0,0,1,1,0,987,654] = some #[1,0,0,2,987,654,1,0,0] := by decide +kernel
#print axioms state_5

theorem state_6 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,0,0,2,0,1,0,0,1,2,0,987,654] = some #[1,0,0,2,987,654,1,0,0] := by decide +kernel
#print axioms state_6

theorem state_7 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,0,0,2,0,1,0,0,1,3,0,987,654] = some #[3,0,0,2,987,654,3,0,0] := by decide +kernel
#print axioms state_7

theorem state_8 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,1,0,2,0,1,0,0,1,3,0,0,987,654] = some #[3,0,0,2,987,654,3,0,0] := by decide +kernel
#print axioms state_8

theorem state_9 : «observe$fuel» (m := Option) replayFuel #[1,1,0,2,1,0,2,0,2,0,0,1,2,0,2,0,0,987,654] = some #[2,0,0,2,987,654,2,0,0] := by decide +kernel
#print axioms state_9

theorem state_10 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,1,1,2,0,1,0,0,1,0,0,0,0,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_10

theorem state_11 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,0,0,2,0,1,0,0,1,0,0,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_11

theorem state_12 : «observe$fuel» (m := Option) replayFuel #[1,1,0,0,0,1,2,0,0,0,0,1,0,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_12

theorem state_13 : «observe$fuel» (m := Option) replayFuel #[1,1,0,3,1,1,2,0,3,0,0,1,2,0,1,0,4,0,0,0,987,654] = some #[0,0,0,1,1,0,0,0] := by decide +kernel
#print axioms state_13

theorem state_14 : «observe$fuel» (m := Option) replayFuel #[1,1,0,4,1,1,2,0,4,0,0,1,2,0,3,0,0,0,4,0,0,0,987,654] = some #[0,0,0,1,1,0,0,0] := by decide +kernel
#print axioms state_14

theorem state_15 : «observe$fuel» (m := Option) replayFuel #[2,1,0,4,2,1,2,0,4,0,0,1,2,1,3,1,4,0,1,0,0,1,0,987,654] = some #[0,0,0,1,1,0,0,0] := by decide +kernel
#print axioms state_15

theorem state_16 : «observe$fuel» (m := Option) replayFuel #[2,1,0,1,3,3,2,0,1,0,0,1,4,0,0,0,1,1,1,0,987,654] = some #[0,0,0,1,3,0,0,0] := by decide +kernel
#print axioms state_16

theorem state_17 : «observe$fuel» (m := Option) replayFuel #[3,1,0,5,1,3,2,0,5,0,0,1,4,0,0,1,4,0,0,2,4,0,0,0,1,2,987,654] = some #[0,0,0,1,7,0,0,0] := by decide +kernel
#print axioms state_17

theorem state_18 : «observe$fuel» (m := Option) replayFuel #[3,1,0,4,1,2,2,0,4,0,0,1,4,0,0,1,4,0,3,1,0,0,1,987,654] = some #[3,0,1,1,3,3,0,1] := by decide +kernel
#print axioms state_18

theorem state_19 : «observe$fuel» (m := Option) replayFuel #[129,1,0,7,4,3,2,0,7,0,0,1,4,0,2,63,3,63,2,64,3,64,0,65,4,0,0,63,64,128,0,65,128,987,654] = some #[0,0,0,3,1,2,1,0,0,0] := by decide +kernel
#print axioms state_19

theorem state_20 : «observe$fuel» (m := Option) replayFuel #[64,1,0,2,1,1,2,0,2,0,0,1,1,63,4,0,63,63,987,654] = some #[0,0,0,1,9223372036854775808,0,0,0] := by decide +kernel
#print axioms state_20

theorem state_21 : «observe$fuel» (m := Option) replayFuel #[128,1,0,2,2,3,2,0,2,0,0,1,0,127,4,0,0,64,0,64,127,987,654] = some #[0,0,0,2,1,9223372036854775809,0,0,0] := by decide +kernel
#print axioms state_21

theorem state_22 : «observe$fuel» (m := Option) replayFuel #[0,1,0,1,0,0,2,0,1,0,0,1,4,0,987,654] = some #[0,0,0,0,0,0,0] := by decide +kernel
#print axioms state_22

theorem state_23 : «observe$fuel» (m := Option) replayFuel #[2,2,1,4,1,0,2,0,1,0,1,0,1,3,1,0,1,1,4,0,2,0,3,0,4,0,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_23

theorem state_24 : «observe$fuel» (m := Option) replayFuel #[1,2,1,2,1,0,2,0,1,0,1,0,1,1,1,0,1,1,2,0,3,0,0,987,654] = some #[3,1,0,2,987,654,3,1,0] := by decide +kernel
#print axioms state_24

theorem state_25 : «observe$fuel» (m := Option) replayFuel #[1,2,1,3,1,0,2,0,1,0,1,0,1,2,1,0,1,1,2,0,2,0,3,0,0,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_25

theorem state_26 : «observe$fuel» (m := Option) replayFuel #[2,4,4,5,0,0,2,0,0,0,2,0,0,1,2,1,0,1,1,3,1,0,2,3,4,0,1,1,2,3,3,0,0,0,0,2,0,3,0,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_26

theorem state_27 : «observe$fuel» (m := Option) replayFuel #[2,4,4,1,0,0,2,0,0,0,2,0,0,1,2,1,0,1,0,3,1,0,1,0,4,0,1,1,2,3,3,0,0,987,654] = some #[5,3,0,2,987,654,5,3,0] := by decide +kernel
#print axioms state_27

theorem state_28 : «observe$fuel» (m := Option) replayFuel #[2,3,2,2,0,0,2,0,0,0,2,0,0,1,2,0,1,1,1,2,0,1,1,2,0,0,1,1,987,654] = some #[6,1,0,2,987,654,6,1,0] := by decide +kernel
#print axioms state_28

theorem state_29 : «observe$fuel» (m := Option) replayFuel #[2,3,2,2,0,0,2,0,0,0,2,0,0,1,2,0,1,1,1,2,0,1,2,1,0,0,1,1,987,654] = some #[1,2,1,2,987,654,1,2,1] := by decide +kernel
#print axioms state_29

theorem state_30 : «observe$fuel» (m := Option) replayFuel #[2,2,2,4,0,0,2,0,1,0,2,0,1,3,2,0,1,1,1,0,1,4,0,2,1,3,1,987,654] = some #[0,0,0,1,2,0,0,0] := by decide +kernel
#print axioms state_30

theorem state_31 : «observe$fuel» (m := Option) replayFuel #[2,1,1,2,1,1,2,0,2,0,1,0,0,1,1,4,0,1,1,987,654] = some #[0,0,0,1,2,0,0,0] := by decide +kernel
#print axioms state_31

theorem state_32 : «observe$fuel» (m := Option) replayFuel #[2,1,1,1,0,0,2,0,1,0,1,0,0,0,1,987,654] = some #[5,0,0,2,987,654,5,0,0] := by decide +kernel
#print axioms state_32

theorem state_33 : «observe$fuel» (m := Option) replayFuel #[2,2,2,4,0,0,2,0,1,0,1,0,1,3,1,1,0,1,0,0,1,2,1,3,1,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_33

theorem state_34 : «observe$fuel» (m := Option) replayFuel #[2,2,2,2,0,0,2,0,1,0,1,0,1,1,1,1,0,1,0,0,1,4,0,987,654] = some #[5,0,0,1,2,5,0,0] := by decide +kernel
#print axioms state_34

theorem state_35 : «observe$fuel» (m := Option) replayFuel #[2,2,0,1,0,0,2,0,0,0,0,1,0,1,0,0,1,3,1,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_35

theorem state_36 : «observe$fuel» (m := Option) replayFuel #[2,2,2,1,0,0,2,0,1,0,2,0,1,0,2,0,1,5,1,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_36

theorem state_37 : «observe$fuel» (m := Option) replayFuel #[2,1,0,1,0,0,2,0,1,0,2,0,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_37

theorem state_38 : «observe$fuel» (m := Option) replayFuel #[2,1,0,1,0,0,2,0,4,0,0,1,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_38

theorem state_39 : «observe$fuel» (m := Option) replayFuel #[2,1,1,1,0,0,2,0,1,0,1,1,0,0,0,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_39

theorem state_40 : «observe$fuel» (m := Option) replayFuel #[129,4,4,1,0,0,2,0,0,0,2,0,0,1,2,1,0,1,0,3,1,0,1,0,4,0,1,1,2,3,3,0,128,987,654] = some #[5,3,0,2,987,654,5,3,0] := by decide +kernel
#print axioms state_40

theorem state_41 : «observe$fuel» (m := Option) replayFuel #[129,4,4,7,0,1,2,0,0,0,2,0,0,2,2,1,0,2,2,3,1,0,4,3,4,0,1,1,2,3,3,0,128,0,64,0,64,0,128,4,0,2,64,3,64,128,987,654] = some #[0,0,0,3,0,1,1,0,0,0] := by decide +kernel
#print axioms state_41

theorem state_42 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,0,0,2,0,1,0,0,0,0,0,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_42

theorem state_43 : «observe$fuel» (m := Option) replayFuel #[1,1,0,6,1,0,2,0,6,0,0,1,2,0,3,0,0,0,2,0,3,0,4,0,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_43

theorem state_44 : «observe$fuel» (m := Option) replayFuel #[1,1,0,2,0,1,2,0,2,0,0,1,0,63,4,0,63,987,654] = some #[0,0,0,1,9223372036854775808,0,0,0] := by decide +kernel
#print axioms state_44

theorem state_45 : «observe$fuel» (m := Option) replayFuel #[1,1,0,2,0,0,2,0,2,0,0,1,0,64,4,0,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_45

theorem state_46 : «observe$fuel» (m := Option) replayFuel #[1,1,0,1,0,0,2,0,1,0,0,1,1,64,987,654] = some #[1,0,64,2,987,654,1,0,64] := by decide +kernel
#print axioms state_46

theorem state_47 : «observe$fuel» (m := Option) replayFuel #[0,1,0,2,0,0,2,0,2,0,0,1,0,0,2,0,987,654] = some #[1,0,0,2,987,654,1,0,0] := by decide +kernel
#print axioms state_47

theorem state_48 : «observe$fuel» (m := Option) replayFuel #[2,1,0,0,0,0,3,0,0,0,0,1,123,456,789] = some #[0,0,0,3,123,456,789,0,0,0] := by decide +kernel
#print axioms state_48

theorem state_49 : «observe$fuel» (m := Option) replayFuel #[2,1,0,0,0,0,0,0,0,0,0,1] = some #[0,0,0,0,0,0,0] := by decide +kernel
#print axioms state_49

theorem state_50 : «observe$fuel» (m := Option) replayFuel #[2,1,0,1,1,1,3,0,1,0,0,1,4,0,1,1,1,2,3] = some #[0,0,0,1,2,0,0,0] := by decide +kernel
#print axioms state_50

theorem state_51 : «observe$fuel» (m := Option) replayFuel #[1,2,2,0,1,0,2,0,0,0,0,0,0,0,0,2,1,1,3,0,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_51

theorem state_52 : «observe$fuel» (m := Option) replayFuel #[2,2,4,6,0,3,2,0,3,0,2,0,3,3,2,2,0,3,3,3,1,4,1,4,1,4,1,1,1,1,0,2,1,1,1,1,987,654] = some #[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms state_52

theorem state_53 : «observe$fuel» (m := Option) replayFuel #[3,4,5,8,1,1,2,0,0,0,3,0,0,2,3,1,0,2,4,4,0,1,6,2,4,1,0,5,5,4,5,4,0,1,4,2,1,0,1,0,1,0,1,2,0,0,1,2,2,0,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_53

theorem state_54 : «observe$fuel» (m := Option) replayFuel #[65,3,7,10,1,4,2,0,2,0,1,1,2,4,1,3,0,6,4,4,3,0,1,3,2,2,2,0,1,2,64,2,63,3,63,0,1,0,0,0,64,3,63,2,64,0,64,4,63,0,0,1,63,64,987,654] = some #[1,0,64,2,987,654,1,0,64] := by decide +kernel
#print axioms state_54

theorem state_55 : «observe$fuel» (m := Option) replayFuel #[129,1,2,4,1,1,2,0,4,0,2,0,1,1,4,63,1,64,0,128,0,128,1,64,987,654] = some #[1,0,64,3,2,0,0,1,0,64] := by decide +kernel
#print axioms state_55

theorem state_56 : «observe$fuel» (m := Option) replayFuel #[1,5,5,9,1,3,2,0,2,0,1,1,2,0,1,1,0,2,4,2,0,0,6,1,2,3,1,7,2,5,0,0,5,2,2,1,1,2,0,0,0,1,0,1,0,2,0,0,0,0,0,3,0,3,0,0,0,0,0,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_56

theorem state_57 : «observe$fuel» (m := Option) replayFuel #[2,1,0,4,1,1,2,0,4,0,0,1,0,0,4,0,1,1,1,1,0,1,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_57

theorem state_58 : «observe$fuel» (m := Option) replayFuel #[3,2,0,1,2,2,2,0,0,0,0,0,0,1,0,0,0,0,1,2,2,2,2,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_58

theorem state_59 : «observe$fuel» (m := Option) replayFuel #[65,4,5,9,1,2,2,0,2,0,3,0,2,1,3,0,0,3,3,3,2,0,6,3,5,0,0,3,4,3,4,5,1,0,2,0,2,1,1,1,3,1,1,64,0,63,3,0,1,63,0,0,1,987,654] = some #[3,3,0,2,987,654,3,3,0] := by decide +kernel
#print axioms state_59

theorem state_60 : «observe$fuel» (m := Option) replayFuel #[129,5,4,11,0,2,2,0,3,0,0,1,3,1,0,0,1,4,4,0,3,1,8,0,3,1,0,8,3,4,0,1,2,4,3,4,2,1,1,0,0,0,4,63,1,63,0,63,4,64,0,64,4,0,4,64,2,64,63,64,987,654] = some #[1,0,1,2,987,654,1,0,1] := by decide +kernel
#print axioms state_60

theorem state_61 : «observe$fuel» (m := Option) replayFuel #[1,2,2,4,1,1,2,0,1,0,1,0,1,3,1,1,1,2,2,0,0,4,0,0,0,3,0,0,0,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_61

theorem state_62 : «observe$fuel» (m := Option) replayFuel #[2,1,3,4,4,1,2,0,4,0,3,1,1,1,1,2,1,1,0,1,1,0,1,1,1,1,1,1,987,654] = some #[1,0,0,2,987,654,1,0,0] := by decide +kernel
#print axioms state_62

theorem state_63 : «observe$fuel» (m := Option) replayFuel #[3,1,2,0,2,3,2,0,0,0,2,0,0,2,0,2,2,2,2,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_63

theorem state_64 : «observe$fuel» (m := Option) replayFuel #[65,1,3,1,2,2,2,0,1,0,3,1,0,0,0,1,64,0,64,1,64,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_64

theorem state_65 : «observe$fuel» (m := Option) replayFuel #[129,4,4,4,2,3,2,0,2,0,1,1,2,1,1,0,1,3,0,1,1,0,3,1,2,2,1,4,2,4,2,4,64,4,63,1,0,3,1,1,63,0,1,64,987,654] = some #[6,0,0,3,9223372036854775810,0,0,6,0,0] := by decide +kernel
#print axioms state_65

theorem state_66 : «observe$fuel» (m := Option) replayFuel #[1,5,13,9,3,0,2,0,3,0,3,1,3,0,3,2,1,3,3,5,3,0,6,1,8,3,1,7,2,11,2,0,2,4,1,6,2,6,6,0,3,0,3,2,1,0,0,0,0,0,0,1,0,0,0,1,0,1,0,3,0,1,0,0,0,0,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_66

theorem state_67 : «observe$fuel» (m := Option) replayFuel #[2,1,0,4,2,3,2,0,4,0,0,0,2,1,4,0,3,1,1,1,1,1,1,1,1,987,654] = some #[1,0,1,1,2,1,0,1] := by decide +kernel
#print axioms state_67

theorem state_68 : «observe$fuel» (m := Option) replayFuel #[3,1,2,2,3,2,2,0,2,0,2,0,1,2,0,2,3,0,0,1,2,0,2,987,654] = some #[4,0,2,2,987,654,4,0,2] := by decide +kernel
#print axioms state_68

theorem state_69 : «observe$fuel» (m := Option) replayFuel #[65,2,4,7,0,4,2,0,3,0,3,0,3,4,3,1,1,1,1,2,3,0,0,0,64,2,64,2,63,3,64,4,0,1,64,1,63,64,64,987,654] = some #[1,1,63,2,987,654,1,1,63] := by decide +kernel
#print axioms state_69

theorem state_70 : «observe$fuel» (m := Option) replayFuel #[129,4,6,14,3,1,2,0,3,0,1,1,3,3,1,1,0,6,4,2,1,0,10,4,3,3,0,2,2,5,2,1,3,3,63,3,128,3,0,2,64,1,0,4,128,2,128,0,1,2,64,0,0,2,0,1,1,4,1,2,1,0,63,128,128,987,654] = some #[3,0,63,2,987,654,3,0,63] := by decide +kernel
#print axioms state_70

theorem state_71 : «observe$fuel» (m := Option) replayFuel #[1,5,6,9,2,2,2,0,1,0,3,1,1,0,3,1,1,1,3,4,1,1,4,4,5,0,0,8,1,5,1,0,1,3,1,6,1,4,2,0,2,0,0,0,0,0,3,0,0,0,4,0,1,0,2,0,0,0,0,0,987,654] = some #[3,3,0,2,987,654,3,3,0] := by decide +kernel
#print axioms state_71

theorem state_72 : «observe$fuel» (m := Option) replayFuel #[2,2,3,1,3,2,2,0,1,0,0,1,1,0,0,3,0,3,2,3,2,0,0,1,1,1,1,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_72

theorem state_73 : «observe$fuel» (m := Option) replayFuel #[3,2,1,6,2,2,2,0,4,0,0,0,4,2,0,1,0,2,0,0,2,0,3,2,4,1,4,0,2,2,0,2,2,2,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_73

theorem state_74 : «observe$fuel» (m := Option) replayFuel #[65,5,11,11,2,1,2,0,4,0,1,0,4,2,1,3,0,6,0,4,3,1,6,2,7,1,0,8,3,8,3,0,6,4,6,1,5,3,1,3,5,5,0,3,0,3,64,1,64,0,64,1,63,2,0,0,63,3,64,3,63,4,64,1,1,0,63,64,987,654] = some #[3,0,0,2,987,654,3,0,0] := by decide +kernel
#print axioms state_74

theorem state_75 : «observe$fuel» (m := Option) replayFuel #[129,3,5,5,2,2,2,0,3,0,1,1,3,1,1,1,0,4,1,2,3,1,3,1,1,3,2,2,128,4,63,4,128,3,1,4,128,63,64,1,128,987,654] = some #[1,0,128,2,987,654,1,0,128] := by decide +kernel
#print axioms state_75

theorem state_76 : «observe$fuel» (m := Option) replayFuel #[1,5,10,9,2,2,2,0,3,0,2,0,3,2,2,2,0,5,0,4,3,1,5,3,7,3,1,8,1,10,0,1,3,5,6,1,3,5,4,4,5,6,1,0,2,0,3,0,4,0,3,0,4,0,1,0,2,0,1,0,0,0,0,0,987,654] = some #[1,3,0,1,0,1,3,0] := by decide +kernel
#print axioms state_76

theorem state_77 : «observe$fuel» (m := Option) replayFuel #[2,5,7,6,2,2,2,0,1,0,2,1,1,1,2,1,0,2,0,3,0,1,2,2,3,3,1,4,2,6,1,1,3,0,4,2,3,1,2,2,1,2,1,4,0,4,1,2,1,2,1,0,1,1,1,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_77

theorem state_78 : «observe$fuel» (m := Option) replayFuel #[3,5,6,8,2,1,2,0,2,0,0,0,2,2,0,0,1,4,3,0,2,1,7,0,2,2,0,7,1,4,2,0,1,0,4,5,1,3,3,0,0,1,1,2,0,1,3,2,4,0,2,0,0,1,0,2,2,987,654] = some #[3,0,0,2,987,654,3,0,0] := by decide +kernel
#print axioms state_78

theorem state_79 : «observe$fuel» (m := Option) replayFuel #[65,2,4,6,0,2,2,0,4,0,3,0,4,2,3,1,0,2,0,2,1,3,1,2,64,1,0,4,0,0,0,2,64,1,63,987,654] = some #[3,0,1,2,987,654,3,0,1] := by decide +kernel
#print axioms state_79

theorem state_80 : «observe$fuel» (m := Option) replayFuel #[129,2,6,0,1,2,2,0,0,0,3,0,0,0,3,3,0,2,1,1,1,2,2,64,1,128,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_80

theorem state_81 : «observe$fuel» (m := Option) replayFuel #[1,3,6,4,4,3,2,0,1,0,2,1,1,3,2,1,1,4,0,3,3,1,1,2,1,3,1,4,3,0,0,0,4,0,1,0,0,0,0,0,0,0,0,987,654] = some #[3,0,0,2,987,654,3,0,0] := by decide +kernel
#print axioms state_81

theorem state_82 : «observe$fuel» (m := Option) replayFuel #[2,2,0,4,2,1,2,0,0,0,0,0,0,4,0,0,0,4,1,2,1,4,0,2,1,0,1,1,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_82

theorem state_83 : «observe$fuel» (m := Option) replayFuel #[3,5,5,10,1,3,2,0,1,0,2,1,1,4,2,0,0,5,2,2,1,0,7,1,3,0,1,8,2,3,2,0,6,0,1,0,6,1,2,0,2,4,2,3,2,1,1,4,0,3,2,3,1,0,2,2,2,2,1,2,2,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_83

theorem state_84 : «observe$fuel» (m := Option) replayFuel #[65,5,11,3,1,2,2,0,1,0,3,1,1,0,3,3,1,1,2,6,3,0,3,0,9,0,1,3,0,9,2,0,0,5,5,4,2,3,3,4,6,0,5,1,64,3,63,4,63,64,1,63,987,654] = some #[6,0,0,2,987,654,6,0,0] := by decide +kernel
#print axioms state_84

theorem state_85 : «observe$fuel» (m := Option) replayFuel #[129,2,1,0,2,2,2,0,0,0,0,0,0,0,0,1,1,3,1,128,0,1,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_85

theorem state_86 : «observe$fuel» (m := Option) replayFuel #[1,1,3,1,2,2,2,0,1,0,3,1,0,0,0,0,0,0,0,0,0,987,654] = some #[4,0,0,2,987,654,4,0,0] := by decide +kernel
#print axioms state_86

theorem state_87 : «observe$fuel» (m := Option) replayFuel #[2,1,1,0,1,1,2,0,0,0,1,0,2,1,0,987,654] = some #[0,0,0,2,987,654,0,0,0] := by decide +kernel
#print axioms state_87

theorem state_88 : «observe$fuel» (m := Option) replayFuel #[3,1,3,1,3,1,2,0,1,0,3,0,2,2,2,4,2,0,1,2,2,987,654] = some #[0,0,0,1,7,0,0,0] := by decide +kernel
#print axioms state_88

theorem state_89 : «observe$fuel» (m := Option) replayFuel #[65,5,10,13,1,3,2,0,2,0,2,1,2,1,2,1,0,3,2,3,3,1,5,4,6,1,1,9,4,7,3,0,4,4,2,3,3,4,4,1,5,5,4,0,4,64,3,1,1,0,4,0,2,0,0,63,4,63,4,0,1,1,1,64,3,1,0,0,1,63,64,64,987,654] = some #[6,0,0,2,2,0,6,0,0] := by decide +kernel
#print axioms state_89

theorem state_90 : «observe$fuel» (m := Option) replayFuel #[129,5,7,7,3,2,2,0,2,0,3,0,2,0,3,0,0,2,3,3,2,1,5,1,5,0,0,6,1,5,2,1,0,3,0,1,3,1,3,1,64,0,1,3,63,3,0,0,0,0,0,4,1,1,63,64,1,128,987,654] = some #[4,0,1,2,987,654,4,0,1] := by decide +kernel
#print axioms state_90

theorem state_91 : «observe$fuel» (m := Option) replayFuel #[2,2,1,2,0,0,1,0,0,0,1,0,0,2,1,1,0,1,0,1,4,0,777] = some #[0,0,0,1,2,0,0,0] := by decide +kernel
#print axioms state_91

theorem state_92 : «observe$fuel» (m := Option) replayFuel #[129,2,1,2,0,0,2,0,0,0,1,0,0,2,1,1,0,1,0,128,4,0,555,444] = some #[0,0,0,3,0,0,1,0,0,0] := by decide +kernel
#print axioms state_92

end Vesper.LinearCfg
