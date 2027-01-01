import CoffDecoderExtract
open Vesper
namespace CoffDirectProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
def replayFuel : Nat := 1800

def sampleBytes : Array UInt8 := #[100,134,2,0,0,0,0,0,160,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,136,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,111,111,0,0,0,0,0,2,0,0,0,1,0,32,0,2,0,112,114,105,118,0,0,0,0,8,0,0,0,1,0,32,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,15,0,0,0,1,0,32,0,2,0,114,101,99,111,114,100,0,0,1,0,0,0,2,0,0,0,3,0,0,0,0,0,18,0,0,0,5,0,0,0,2,0,0,0,2,0,119,114,111,110,103,0,0,0,2,0,0,0,2,0,32,0,2,0,117,110,100,101,102,0,0,0,1,0,0,0,0,0,32,0,2,0,98,97,100,0,0,0,0,0,2,0,0,0,3,0,32,0,2,0,110,111,116,102,110,0,0,0,18,0,0,0,1,0,0,0,2,0,60,0,0,0,108,111,110,103,95,102,117,110,99,116,105,111,110,0,108,111,110,103,95,100,97,116,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def patchBytes (bytes : Array UInt8) (patches : List (Nat × UInt8)) : Array UInt8 :=
    patches.foldl (fun b (i,v) => b.setIfInBounds i v) bytes

def header_bytes_0 : Array UInt8 := sampleBytes
def header_bytes_1 : Array UInt8 := patchBytes sampleBytes [(1,170)]
def header_bytes_2 : Array UInt8 := patchBytes sampleBytes [(0,0),(1,0)]
def header_bytes_3 : Array UInt8 := sampleBytes.extract 0 19
def header_bytes_4 : Array UInt8 := patchBytes sampleBytes [(16,144),(17,1)]
def header_bytes_5 : Array UInt8 := patchBytes sampleBytes [(2,10)]
def header_bytes_6 : Array UInt8 := patchBytes sampleBytes [(8,145),(9,1)]
def header_bytes_7 : Array UInt8 := patchBytes sampleBytes [(12,14)]
def header_bytes_8 : Array UInt8 := patchBytes sampleBytes [(12,0)]
def header_bytes_9 : Array UInt8 := patchBytes sampleBytes [(2,0)]
def header_bytes_10 : Array UInt8 := patchBytes sampleBytes [(12,1)]
def header_bytes_11 : Array UInt8 := sampleBytes.extract 0 2
def rows_bytes_0 : Array UInt8 := sampleBytes
def rows_bytes_1 : Array UInt8 := sampleBytes
def rows_bytes_2 : Array UInt8 := sampleBytes
def rows_bytes_3 : Array UInt8 := patchBytes sampleBytes [(176,3)]
def rows_bytes_4 : Array UInt8 := patchBytes sampleBytes [(172,0)]
def rows_bytes_5 : Array UInt8 := patchBytes sampleBytes [(172,3)]
def rows_bytes_6 : Array UInt8 := patchBytes sampleBytes [(174,0)]
def rows_bytes_7 : Array UInt8 := patchBytes sampleBytes [(56,0)]
def rows_bytes_8 : Array UInt8 := patchBytes sampleBytes [(168,21)]
def rows_bytes_9 : Array UInt8 := patchBytes sampleBytes [(168,20)]
def rows_bytes_10 : Array UInt8 := patchBytes sampleBytes [(40,145),(41,1)]
def rows_bytes_11 : Array UInt8 := patchBytes sampleBytes [(36,33),(37,1)]
def rows_bytes_12 : Array UInt8 := patchBytes sampleBytes [(196,103),(197,104),(198,111),(199,115),(200,116),(204,6),(208,1),(210,32),(212,2)]
def rows_bytes_13 : Array UInt8 := patchBytes sampleBytes [(196,103),(197,104),(198,111),(199,115),(200,116),(204,6),(208,1),(210,32),(212,2)]
def rows_bytes_14 : Array UInt8 := patchBytes sampleBytes [(177,10)]
def rows_bytes_15 : Array UInt8 := patchBytes sampleBytes [(186,2)]
def rows_bytes_16 : Array UInt8 := patchBytes sampleBytes [(190,2)]
def rows_bytes_17 : Array UInt8 := patchBytes sampleBytes [(36,32),(37,1)]
def names_bytes_0 : Array UInt8 := patchBytes sampleBytes [(163,65),(164,66),(165,67),(166,68),(167,69)]
def names_bytes_1 : Array UInt8 := patchBytes sampleBytes [(161,0)]
def names_bytes_2 : Array UInt8 := patchBytes sampleBytes [(218,61)]
def names_bytes_3 : Array UInt8 := patchBytes sampleBytes [(218,60)]
def names_bytes_4 : Array UInt8 := patchBytes sampleBytes [(218,59),(399,90)]
def names_bytes_5 : Array UInt8 := patchBytes sampleBytes [(218,0)]
def names_bytes_6 : Array UInt8 := patchBytes sampleBytes [(163,65),(164,66),(165,67),(166,68)]

theorem header_rows_0 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_0 Symbols.ObjectFunctions = some #[0,160,163,114,120,0,178,182,120,127,0,344,357,127,130] := by decide +kernel
theorem header_rows_1 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_1 Symbols.ObjectFunctions = some #[1,160,163,114,120,1,178,182,120,127,1,344,357,127,130] := by decide +kernel
theorem header_rows_2 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_2 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_3 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_3 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_4 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_4 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_5 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_5 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_6 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_6 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_7 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_7 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_8 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_8 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_9 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_9 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_10 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_10 Symbols.ObjectFunctions = some #[0,160,163,114,132] := by decide +kernel
theorem header_rows_11 : «decode_coff$fuel» (m := Option) replayFuel header_bytes_11 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem rows_rows_0 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_0 Symbols.ObjectExportedCode = some #[0,160,163,114,132,0,344,357,127,132] := by decide +kernel
theorem rows_rows_1 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_1 Symbols.ObjectExportedData = some #[0,358,367,141,148] := by decide +kernel
theorem rows_rows_2 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_2 Symbols.ObjectLocalData = some #[0,232,238,137,148] := by decide +kernel
theorem rows_rows_3 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_3 Symbols.ObjectExportedCode = some #[0,344,357,127,132] := by decide +kernel
theorem rows_rows_4 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_4 Symbols.ObjectFunctions = some #[0,178,182,120,127,0,344,357,127,130] := by decide +kernel
theorem rows_rows_5 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_5 Symbols.ObjectFunctions = some #[0,178,182,120,127,0,344,357,127,130] := by decide +kernel
theorem rows_rows_6 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_6 Symbols.ObjectFunctions = some #[0,178,182,120,127,0,344,357,127,130] := by decide +kernel
theorem rows_rows_7 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_7 Symbols.ObjectExportedCode = some #[] := by decide +kernel
theorem rows_rows_8 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_8 Symbols.ObjectExportedCode = some #[0,344,357,127,132] := by decide +kernel
theorem rows_rows_9 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_9 Symbols.ObjectExportedCode = some #[0,160,163,132,132,0,344,357,127,132] := by decide +kernel
theorem rows_rows_10 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_10 Symbols.ObjectExportedCode = some #[] := by decide +kernel
theorem rows_rows_11 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_11 Symbols.ObjectExportedCode = some #[] := by decide +kernel
theorem rows_rows_12 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_12 Symbols.ObjectExportedCode = some #[0,160,163,114,132,0,344,357,127,132] := by decide +kernel
theorem rows_rows_13 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_13 Symbols.ObjectFunctions = some #[0,160,163,114,118,0,178,182,120,127,0,344,357,127,130] := by decide +kernel
theorem rows_rows_14 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_14 Symbols.ObjectExportedCode = some #[0,160,163,114,132] := by decide +kernel
theorem rows_rows_15 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_15 Symbols.ObjectFunctions = some #[0,160,163,114,127,0,178,182,114,127,0,344,357,127,130] := by decide +kernel
theorem rows_rows_16 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_16 Symbols.ObjectFunctions = some #[0,160,163,114,127,0,344,357,127,130] := by decide +kernel
theorem rows_rows_17 : «decode_coff$fuel» (m := Option) replayFuel rows_bytes_17 Symbols.ObjectExportedCode = some #[0,160,163,114,400,0,344,357,127,400] := by decide +kernel
theorem names_rows_0 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_0 Symbols.ObjectExportedCode = some #[0,160,168,114,132,0,344,357,127,132] := by decide +kernel
theorem names_rows_1 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_1 Symbols.ObjectExportedCode = some #[0,160,161,114,132,0,344,357,127,132] := by decide +kernel
theorem names_rows_2 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_2 Symbols.ObjectExportedCode = some #[0,160,163,114,132] := by decide +kernel
theorem names_rows_3 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_3 Symbols.ObjectExportedCode = some #[0,160,163,114,132,0,400,400,127,132] := by decide +kernel
theorem names_rows_4 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_4 Symbols.ObjectExportedCode = some #[0,160,163,114,132,0,399,400,127,132] := by decide +kernel
theorem names_rows_5 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_5 Symbols.ObjectExportedCode = some #[0,160,163,114,132,0,340,341,127,132] := by decide +kernel
theorem names_rows_6 : «decode_coff$fuel» (m := Option) replayFuel names_bytes_6 Symbols.ObjectExportedCode = some #[0,160,167,114,132,0,344,357,127,132] := by decide +kernel

def actualBytes : Array UInt8 := #[100,134,1,0,0,0,0,0,88,0,0,0,2,0,0,0,0,0,0,0,46,116,101,120,116,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,80,96,72,15,175,201,72,137,200,195,0,0,0,0,0,0,0,0,72,15,175,201,72,131,193,7,72,137,200,195,0,0,0,0,4,0,0,0,0,0,0,0,1,0,32,0,3,0,0,0,0,0,29,0,0,0,16,0,0,0,1,0,32,0,2,0,55,0,0,0,118,101,115,112,101,114,95,102,117,110,99,116,105,111,110,95,48,95,115,113,117,97,114,101,0,118,101,115,112,101,114,95,99,104,97,112,116,101,114,95,99,111,102,102,95,116,111,116,97,108,0]
theorem actual_rows_0 : «coff_symbols$fuel» (m := Option) replayFuel actualBytes Symbols.ObjectFunctions = some #[0,128,152,60,76,0,153,178,76,88] := by decide +kernel
theorem actual_rows_1 : «coff_symbols$fuel» (m := Option) replayFuel actualBytes Symbols.ObjectExportedCode = some #[0,153,178,76,88] := by decide +kernel
theorem actual_rows_2 : «coff_symbols$fuel» (m := Option) replayFuel actualBytes Symbols.ObjectExportedData = some #[] := by decide +kernel
theorem actual_rows_3 : «coff_symbols$fuel» (m := Option) replayFuel actualBytes Symbols.ObjectLocalData = some #[] := by decide +kernel

#print axioms header_rows_0
#print axioms header_rows_1
#print axioms header_rows_2
#print axioms header_rows_3
#print axioms header_rows_4
#print axioms header_rows_5
#print axioms header_rows_6
#print axioms header_rows_7
#print axioms header_rows_8
#print axioms header_rows_9
#print axioms header_rows_10
#print axioms header_rows_11
#print axioms rows_rows_0
#print axioms rows_rows_1
#print axioms rows_rows_2
#print axioms rows_rows_3
#print axioms rows_rows_4
#print axioms rows_rows_5
#print axioms rows_rows_6
#print axioms rows_rows_7
#print axioms rows_rows_8
#print axioms rows_rows_9
#print axioms rows_rows_10
#print axioms rows_rows_11
#print axioms rows_rows_12
#print axioms rows_rows_13
#print axioms rows_rows_14
#print axioms rows_rows_15
#print axioms rows_rows_16
#print axioms rows_rows_17
#print axioms names_rows_0
#print axioms names_rows_1
#print axioms names_rows_2
#print axioms names_rows_3
#print axioms names_rows_4
#print axioms names_rows_5
#print axioms names_rows_6
#print axioms actual_rows_0
#print axioms actual_rows_1
#print axioms actual_rows_2
#print axioms actual_rows_3
end CoffDirectProof
