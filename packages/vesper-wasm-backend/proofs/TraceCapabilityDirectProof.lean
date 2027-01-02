import TraceCapabilityExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private def replayFuel : Nat := 2200
private def rawBase : Array UInt64 := #[0, 4294967295, 1, 0, 0, 1, 1, 0, 0, 0, 6, 1, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 1, 0, 7, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 0, 1, 0, 6, 0, 1, 0, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 1, 0, 29, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 4, 0, 0, 0, 2, 4, 1, 0, 0, 1, 2, 3, 2, 0, 4, 1, 3, 4, 4, 1, 18, 8, 0, 0, 19, 8, 1, 0, 20, 9, 1, 0, 21, 10, 0, 0, 10, 5, 0, 0, 11, 5, 0, 0, 12, 5, 0, 0, 13, 8, 0, 0, 14, 1, 0, 0, 15, 5, 0, 0, 16, 5, 0, 0, 17, 4, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 22, 0, 23, 1, 24, 2, 25, 3, 26, 4, 27, 5, 0, 0, 0, 0, 1, 0, 0, 4294967295, 0, 0, 0, 2, 2, 0, 0, 4294967295, 0, 0, 2, 3, 2, 0, 0, 4294967295, 0, 0, 5, 2, 7, 0, 0, 4294967295, 0, 0, 7, 3, 7, 0, 0, 4294967295, 0, 0, 10, 2, 7, 0, 0, 4294967295, 0, 0, 4, 0, 0, 6, 0, 0, 1, 0, 0, 4, 0, 0, 6, 0, 2, 2, 0, 0, 5, 0, 2, 2, 0, 0, 4, 0, 0, 6, 0, 2, 2, 0, 0, 3]
private def r64 (a : Array UInt64) (i : Nat) : UInt64 := a[i]?.getD 0
private def r32 (a : Array UInt64) (i : Nat) : UInt32 := (r64 a i).toUInt32
private def r8 (a : Array UInt64) (i : Nat) : UInt8 := (r64 a i).toUInt8
private def rb (a : Array UInt64) (i : Nat) : Bool := r64 a i != 0
private def patchRows (es : List (Nat × UInt64)) : Array UInt64 := es.foldl (fun a e => a.setIfInBounds e.1 e.2) rawBase
private def inputCtx (a : Array UInt64) : Cx := {
 names := { text := #[84, 114, 97, 99, 101, 83, 112, 97, 110, 67, 111, 110, 116, 101, 120, 116, 65, 99, 116, 105, 118, 101, 83, 112, 97, 110, 84, 101, 108, 101, 109, 101, 116, 114, 121, 65, 116, 116, 114, 117, 51, 50, 117, 54, 52, 83, 116, 114, 105, 110, 103, 85, 110, 105, 116, 117, 56, 116, 114, 97, 99, 101, 95, 105, 100, 95, 104, 105, 116, 114, 97, 99, 101, 95, 105, 100, 95, 108, 111, 115, 112, 97, 110, 95, 105, 100, 102, 108, 97, 103, 115, 99, 116, 120, 112, 97, 114, 101, 110, 116, 95, 115, 112, 97, 110, 95, 105, 100, 115, 116, 97, 114, 116, 95, 109, 111, 110, 111, 95, 110, 115, 115, 99, 104, 101, 109, 97, 95, 105, 100, 78, 111, 65, 116, 116, 114, 67, 111, 117, 110, 116, 66, 121, 116, 101, 115, 82, 101, 100, 97, 99, 116, 101, 100, 99, 117, 114, 114, 101, 110, 116, 95, 99, 116, 120, 115, 116, 97, 114, 116, 95, 115, 112, 97, 110, 115, 116, 97, 114, 116, 95, 99, 104, 105, 108, 100, 101, 109, 105, 116, 95, 111, 107, 101, 109, 105, 116, 95, 101, 114, 114, 101, 109, 105, 116, 95, 97, 116, 116, 114, 119, 114, 111, 110, 103, 111, 116, 104, 101, 114], starts := #[0, 0, 5, 16, 26, 39, 42, 45, 51, 55, 57, 68, 79, 86, 91, 94, 108, 121, 130, 136, 141, 146, 154, 165, 175, 186, 193, 201, 210, 215, 220], hashes := #[], slots := #[], mask := 0 },
 types := { unit := 7, nodes := #[{ kind := r8 a 12, mode := r8 a 13, name := r32 a 14, a := r32 a 15, n := r32 a 16, r := r32 a 17, r2 := r32 a 18, lit := 0 },
 { kind := r8 a 20, mode := r8 a 21, name := r32 a 22, a := r32 a 23, n := r32 a 24, r := r32 a 25, r2 := r32 a 26, lit := 0 },
 { kind := r8 a 28, mode := r8 a 29, name := r32 a 30, a := r32 a 31, n := r32 a 32, r := r32 a 33, r2 := r32 a 34, lit := 0 },
 { kind := r8 a 36, mode := r8 a 37, name := r32 a 38, a := r32 a 39, n := r32 a 40, r := r32 a 41, r2 := r32 a 42, lit := 0 },
 { kind := r8 a 44, mode := r8 a 45, name := r32 a 46, a := r32 a 47, n := r32 a 48, r := r32 a 49, r2 := r32 a 50, lit := 0 },
 { kind := r8 a 52, mode := r8 a 53, name := r32 a 54, a := r32 a 55, n := r32 a 56, r := r32 a 57, r2 := r32 a 58, lit := 0 },
 { kind := r8 a 60, mode := r8 a 61, name := r32 a 62, a := r32 a 63, n := r32 a 64, r := r32 a 65, r2 := r32 a 66, lit := 0 },
 { kind := r8 a 68, mode := r8 a 69, name := r32 a 70, a := r32 a 71, n := r32 a 72, r := r32 a 73, r2 := r32 a 74, lit := 0 },
 { kind := r8 a 76, mode := r8 a 77, name := r32 a 78, a := r32 a 79, n := r32 a 80, r := r32 a 81, r2 := r32 a 82, lit := 0 },
 { kind := r8 a 84, mode := r8 a 85, name := r32 a 86, a := r32 a 87, n := r32 a 88, r := r32 a 89, r2 := r32 a 90, lit := 0 },
 { kind := r8 a 92, mode := r8 a 93, name := r32 a 94, a := r32 a 95, n := r32 a 96, r := r32 a 97, r2 := r32 a 98, lit := 0 },
 { kind := r8 a 100, mode := r8 a 101, name := r32 a 102, a := r32 a 103, n := r32 a 104, r := r32 a 105, r2 := r32 a 106, lit := 0 },
 { kind := r8 a 108, mode := r8 a 109, name := r32 a 110, a := r32 a 111, n := r32 a 112, r := r32 a 113, r2 := r32 a 114, lit := 0 }] },
 world := { 
    adts := #[{ name := r32 a 116, mode := r8 a 117, ga := r32 a 118, gn := r32 a 119, va := r32 a 120, vn := r32 a 121, is_enum := rb a 122, tile := r32 a 123, span_zero := rb a 124 },
 { name := r32 a 125, mode := r8 a 126, ga := r32 a 127, gn := r32 a 128, va := r32 a 129, vn := r32 a 130, is_enum := rb a 131, tile := r32 a 132, span_zero := rb a 133 },
 { name := r32 a 134, mode := r8 a 135, ga := r32 a 136, gn := r32 a 137, va := r32 a 138, vn := r32 a 139, is_enum := rb a 140, tile := r32 a 141, span_zero := rb a 142 }],
    variants := #[{ name := r32 a 146, fa := r32 a 147, fc := r32 a 148, named := rb a 149 },
 { name := r32 a 150, fa := r32 a 151, fc := r32 a 152, named := rb a 153 },
 { name := r32 a 154, fa := r32 a 155, fc := r32 a 156, named := rb a 157 },
 { name := r32 a 158, fa := r32 a 159, fc := r32 a 160, named := rb a 161 },
 { name := r32 a 162, fa := r32 a 163, fc := r32 a 164, named := rb a 165 },
 { name := r32 a 166, fa := r32 a 167, fc := r32 a 168, named := rb a 169 }],
    fields := #[{ name := r32 a 170, ty := r32 a 171, modality := r8 a 172, temperature := r8 a 173 },
 { name := r32 a 174, ty := r32 a 175, modality := r8 a 176, temperature := r8 a 177 },
 { name := r32 a 178, ty := r32 a 179, modality := r8 a 180, temperature := r8 a 181 },
 { name := r32 a 182, ty := r32 a 183, modality := r8 a 184, temperature := r8 a 185 },
 { name := r32 a 186, ty := r32 a 187, modality := r8 a 188, temperature := r8 a 189 },
 { name := r32 a 190, ty := r32 a 191, modality := r8 a 192, temperature := r8 a 193 },
 { name := r32 a 194, ty := r32 a 195, modality := r8 a 196, temperature := r8 a 197 },
 { name := r32 a 198, ty := r32 a 199, modality := r8 a 200, temperature := r8 a 201 },
 { name := r32 a 202, ty := r32 a 203, modality := r8 a 204, temperature := r8 a 205 },
 { name := r32 a 206, ty := r32 a 207, modality := r8 a 208, temperature := r8 a 209 }],
    by_name := #[0,0,r32 a 143,r32 a 144,r32 a 145] },
 facts := { 
    trace_active := if r64 a 0 == 0 then none else some (r64 a 0 == 2),
    sigs := #[{ gen_start := r64 a 222, gen_count := r64 a 223, p0 := r64 a 224, pn := r64 a 225, result := r32 a 226, eff_start := r64 a 227, eff_count := r64 a 228, tail := r32 a 229 },
 { gen_start := r64 a 230, gen_count := r64 a 231, p0 := r64 a 232, pn := r64 a 233, result := r32 a 234, eff_start := r64 a 235, eff_count := r64 a 236, tail := r32 a 237 },
 { gen_start := r64 a 238, gen_count := r64 a 239, p0 := r64 a 240, pn := r64 a 241, result := r32 a 242, eff_start := r64 a 243, eff_count := r64 a 244, tail := r32 a 245 },
 { gen_start := r64 a 246, gen_count := r64 a 247, p0 := r64 a 248, pn := r64 a 249, result := r32 a 250, eff_start := r64 a 251, eff_count := r64 a 252, tail := r32 a 253 },
 { gen_start := r64 a 254, gen_count := r64 a 255, p0 := r64 a 256, pn := r64 a 257, result := r32 a 258, eff_start := r64 a 259, eff_count := r64 a 260, tail := r32 a 261 },
 { gen_start := r64 a 262, gen_count := r64 a 263, p0 := r64 a 264, pn := r64 a 265, result := r32 a 266, eff_start := r64 a 267, eff_count := r64 a 268, tail := r32 a 269 }],
    params := #[{ name := r32 a 270, pass := r8 a 271, ty := r32 a 272 },
 { name := r32 a 273, pass := r8 a 274, ty := r32 a 275 },
 { name := r32 a 276, pass := r8 a 277, ty := r32 a 278 },
 { name := r32 a 279, pass := r8 a 280, ty := r32 a 281 },
 { name := r32 a 282, pass := r8 a 283, ty := r32 a 284 },
 { name := r32 a 285, pass := r8 a 286, ty := r32 a 287 },
 { name := r32 a 288, pass := r8 a 289, ty := r32 a 290 },
 { name := r32 a 291, pass := r8 a 292, ty := r32 a 293 },
 { name := r32 a 294, pass := r8 a 295, ty := r32 a 296 },
 { name := r32 a 297, pass := r8 a 298, ty := r32 a 299 },
 { name := r32 a 300, pass := r8 a 301, ty := r32 a 302 },
 { name := r32 a 303, pass := r8 a 304, ty := r32 a 305 }],
    decls := #[{ name := r32 a 5, linear := rb a 6, gen_start := r64 a 7, gen_count := r64 a 8, op_start := r64 a 9, op_count := r64 a 10 }],
    ops := #[{ name := r32 a 210, sig := r64 a 211 },
 { name := r32 a 212, sig := r64 a 213 },
 { name := r32 a 214, sig := r64 a 215 },
 { name := r32 a 216, sig := r64 a 217 },
 { name := r32 a 218, sig := r64 a 219 },
 { name := r32 a 220, sig := r64 a 221 }], eff_by_sym := #[0,r32 a 11] },
 known := {u32_:=5,u64_:=6,string:=7,unit:=8}, syms := {active_span:=3,span_context:=2,telemetry_attr:=4,u8_:=9} }
private def inputEffect (a : Array UInt64) : EffInst := { label := r32 a 1, name := r32 a 2, arg_start := r64 a 3, arg_count := r64 a 4 }
private def bit (b : Bool) : UInt64 := if b then 1 else 0
private def observe (es : List (Nat × UInt64)) : Option (Array UInt64) := do
 let a := patchRows es
 let ctx := inputCtx a
 let recordOk ← «trace_records$fuel» (m:=Option) replayFuel ctx
 let capOk ← «trace_capability$fuel» (m:=Option) replayFuel ctx (inputEffect a)
 let op0 ← «trace_op$fuel» (m:=Option) replayFuel ctx 0 "current_ctx" 0 2 (0,0,0)
 let op1 ← «trace_op$fuel» (m:=Option) replayFuel ctx 1 "start_span" 2 3 (5,7,0)
 let op2 ← «trace_op$fuel» (m:=Option) replayFuel ctx 2 "start_child" 3 3 (2,5,7)
 let op3 ← «trace_op$fuel» (m:=Option) replayFuel ctx 3 "emit_ok" 2 8 (3,6,0)
 let op4 ← «trace_op$fuel» (m:=Option) replayFuel ctx 4 "emit_err" 3 8 (3,5,7)
 let op5 ← «trace_op$fuel» (m:=Option) replayFuel ctx 5 "emit_attr" 2 8 (3,4,0)
 pure #[bit recordOk,bit capOk,bit op0,bit op1,bit op2,bit op3,bit op4,bit op5]
theorem observed_0 : observe [] = some #[1,1,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_0

theorem observed_1 : observe [(0,2),(143,0)] = some #[0,1,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_1

theorem observed_2 : observe [(0,1)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_2

theorem observed_3 : observe [(143,0)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_3

theorem observed_4 : observe [(117,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_4

theorem observed_5 : observe [(119,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_5

theorem observed_6 : observe [(122,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_6

theorem observed_7 : observe [(121,2)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_7

theorem observed_8 : observe [(149,0)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_8

theorem observed_9 : observe [(148,3)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_9

theorem observed_10 : observe [(170,28)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_10

theorem observed_11 : observe [(171,4)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_11

theorem observed_12 : observe [(172,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_12

theorem observed_13 : observe [(171,10)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_13

theorem observed_14 : observe [(126,0)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_14

theorem observed_15 : observe [(199,5)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_15

theorem observed_16 : observe [(140,0)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_16

theorem observed_17 : observe [(135,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_17

theorem observed_18 : observe [(137,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_18

theorem observed_19 : observe [(139,3)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_19

theorem observed_20 : observe [(154,28)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_20

theorem observed_21 : observe [(156,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_21

theorem observed_22 : observe [(161,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_22

theorem observed_23 : observe [(160,0)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_23

theorem observed_24 : observe [(208,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_24

theorem observed_25 : observe [(207,4)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_25

theorem observed_26 : observe [(207,10)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_26

theorem observed_27 : observe [(11,0)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_27

theorem observed_28 : observe [(1,28)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_28

theorem observed_29 : observe [(4,1)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_29

theorem observed_30 : observe [(6,0)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_30

theorem observed_31 : observe [(8,1)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_31

theorem observed_32 : observe [(10,5)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_32

theorem observed_33 : observe [(9,1)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_33

theorem observed_34 : observe [(210,28)] = some #[1,0,0,1,1,1,1,1] := by decide +kernel
#print axioms observed_34

theorem observed_35 : observe [(231,1)] = some #[1,0,1,0,1,1,1,1] := by decide +kernel
#print axioms observed_35

theorem observed_36 : observe [(244,1)] = some #[1,0,1,1,0,1,1,1] := by decide +kernel
#print axioms observed_36

theorem observed_37 : observe [(249,1)] = some #[1,0,1,1,1,0,1,1] := by decide +kernel
#print axioms observed_37

theorem observed_38 : observe [(258,5)] = some #[1,0,1,1,1,1,0,1] := by decide +kernel
#print axioms observed_38

theorem observed_39 : observe [(301,0)] = some #[1,0,1,1,1,1,1,0] := by decide +kernel
#print axioms observed_39

theorem observed_40 : observe [(296,5)] = some #[1,0,1,1,1,1,0,1] := by decide +kernel
#print axioms observed_40

theorem observed_41 : observe [(271,2)] = some #[1,0,1,0,1,1,1,1] := by decide +kernel
#print axioms observed_41

theorem observed_42 : observe [(287,11)] = some #[1,0,1,1,1,0,1,1] := by decide +kernel
#print axioms observed_42

theorem observed_43 : observe [(284,4)] = some #[1,0,1,1,0,1,1,1] := by decide +kernel
#print axioms observed_43

theorem observed_44 : observe [(305,6)] = some #[1,0,1,1,1,1,1,0] := by decide +kernel
#print axioms observed_44

theorem observed_45 : observe [(250,9)] = some #[1,1,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_45

theorem observed_46 : observe [(229,28)] = some #[1,1,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_46

theorem observed_47 : observe [(173,1)] = some #[1,1,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_47

theorem observed_48 : observe [(0,2),(210,28)] = some #[1,0,0,1,1,1,1,1] := by decide +kernel
#print axioms observed_48

theorem observed_49 : observe [(0,2),(6,0)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_49

theorem observed_50 : observe [(2,28)] = some #[1,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_50

theorem observed_51 : observe [(213,99)] = some #[1,0,1,0,1,1,1,1] := by decide +kernel
#print axioms observed_51

theorem observed_52 : observe [(175,99)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_52

theorem observed_53 : observe [(274,3)] = some #[1,0,1,0,1,1,1,1] := by decide +kernel
#print axioms observed_53

theorem observed_54 : observe [(0,1),(117,1)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_54

theorem observed_55 : observe [(145,99)] = some #[0,0,1,1,1,1,1,1] := by decide +kernel
#print axioms observed_55

theorem observed_56 : observe [(210,0)] = some #[1,0,0,1,1,1,1,1] := by decide +kernel
#print axioms observed_56
