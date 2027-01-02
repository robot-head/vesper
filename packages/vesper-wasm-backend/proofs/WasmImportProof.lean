import WasmImportPureExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def conversionFuel : Nat := 64

theorem op_appends (code : Code) (op : UInt8) :
    «Code::op» code op = ((), { code with bytes := code.bytes.push op, count := code.count + 1 }) := by
  rfl

theorem core_s64 : core_type 120 = 126 := by decide +kernel
theorem core_u64 : core_type 119 = 126 := by decide +kernel
theorem core_f64 : core_type 117 = 124 := by decide +kernel
theorem core_f32 : core_type 118 = 125 := by decide +kernel
theorem core_other (k : UInt8) (h120 : k ≠ 120) (h119 : k ≠ 119) (h117 : k ≠ 117) (h118 : k ≠ 118) :
    core_type k = 127 := by
  simp [core_type, h120, h119, h117, h118]

theorem arg_s64 (code : Code) : argument code 120 = ((), code) := by rfl
theorem arg_u64 (code : Code) : argument code 119 = ((), code) := by rfl
theorem arg_f64 (code : Code) :
    argument code 117 = ((), {code with bytes := code.bytes.push 191, count := code.count+1}) := by rfl
theorem arg_f32 (code : Code) :
    argument code 118 = ((), {code with bytes := (code.bytes.push 167).push 190, count := code.count+1+1}) := by rfl
theorem arg_other (code : Code) (k : UInt8) (h120 : k ≠ 120) (h119 : k ≠ 119) (h117 : k ≠ 117) (h118 : k ≠ 118) :
    argument code k = ((), {code with bytes := code.bytes.push 167, count := code.count+1}) := by
  simp [argument, h120, h119, h117, h118, op_appends]

theorem result_none (code : Code) :
    «result_word$fuel» (m:=Option) conversionFuel code 0 =
      some ((), {code with bytes := (code.bytes.push 66).push 0, count := code.count+1}) := by rfl
theorem result_s64 (code : Code) : «result_word$fuel» (m:=Option) conversionFuel code 120 = some ((),code) := by rfl
theorem result_u64 (code : Code) : «result_word$fuel» (m:=Option) conversionFuel code 119 = some ((),code) := by rfl
theorem result_s32 (code : Code) : «result_word$fuel» (m:=Option) conversionFuel code 122 =
    some ((), {code with bytes := code.bytes.push 172, count := code.count+1}) := by rfl
theorem result_s16 (code : Code) : «result_word$fuel» (m:=Option) conversionFuel code 124 =
    some ((), {code with bytes := code.bytes.push 172, count := code.count+1}) := by rfl
theorem result_s8 (code : Code) : «result_word$fuel» (m:=Option) conversionFuel code 126 =
    some ((), {code with bytes := code.bytes.push 172, count := code.count+1}) := by rfl
theorem result_f64 (code : Code) :
    «result_word$fuel» (m:=Option) conversionFuel code 117 = some ((),{code with bytes := code.bytes.push 189, count := code.count+1}) := by rfl
theorem result_f32 (code : Code) :
    «result_word$fuel» (m:=Option) conversionFuel code 118 = some ((),{code with bytes := (code.bytes.push 188).push 173,count := code.count+1+1}) := by rfl
theorem result_other (code : Code) (k : UInt8) (h0 : k ≠ 0) (h122 : k ≠ 122) (h124 : k ≠ 124)
    (h126 : k ≠ 126) (h117 : k ≠ 117) (h118 : k ≠ 118) (h120 : k ≠ 120) (h119 : k ≠ 119) :
    «result_word$fuel» (m:=Option) conversionFuel code k =
      some ((),{code with bytes := code.bytes.push 173,count := code.count+1}) := by
  simp [«result_word$fuel», conversionFuel, h0, h122,h124,h126,h117,h118,h120,h119,op_appends]
#print axioms op_appends
#print axioms core_s64
#print axioms core_u64
#print axioms core_f64
#print axioms core_f32
#print axioms core_other
#print axioms arg_s64
#print axioms arg_u64
#print axioms arg_f64
#print axioms arg_f32
#print axioms arg_other
#print axioms result_none
#print axioms result_s64
#print axioms result_u64
#print axioms result_s32
#print axioms result_s16
#print axioms result_s8
#print axioms result_f64
#print axioms result_f32
#print axioms result_other
