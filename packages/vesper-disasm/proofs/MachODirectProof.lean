import MachODecoderExtract
open Vesper
namespace MachODirectProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
def replayFuel : Nat := 1800

def sampleBytes : Array UInt8 := #[207,250,237,254,7,0,0,1,0,0,0,0,1,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,25,0,0,0,232,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,24,0,0,0,0,0,0,0,64,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,16,0,0,0,0,0,0,0,96,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,24,0,0,0,128,1,0,0,9,0,0,0,32,2,0,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,15,1,0,0,2,16,0,0,0,0,0,0,8,0,0,0,14,1,0,0,8,16,0,0,0,0,0,0,16,0,0,0,15,1,0,0,16,16,0,0,0,0,0,0,24,0,0,0,14,2,0,0,1,32,0,0,0,0,0,0,32,0,0,0,15,2,0,0,6,32,0,0,0,0,0,0,40,0,0,0,239,1,0,0,20,16,0,0,0,0,0,0,48,0,0,0,1,0,0,0,1,16,0,0,0,0,0,0,56,0,0,0,15,3,0,0,3,16,0,0,0,0,0,0,64,0,0,0,1,1,0,0,23,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,102,111,111,0,0,0,95,112,114,105,118,0,0,0,95,108,111,110,103,0,0,0,95,108,111,99,97,108,0,0,95,100,97,116,97,0,0,0,95,115,116,97,98,0,0,0,95,117,110,100,101,102,0,0,95,98,97,100,0,0,0,0,95,111,116,104,101,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def patchBytes (bytes : Array UInt8) (patches : List (Nat × UInt8)) : Array UInt8 :=
    patches.foldl (fun b (i,v) => b.setIfInBounds i v) bytes

def header_bytes_0 : Array UInt8 := sampleBytes
-- exact code rows
theorem header_0 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_0 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def header_bytes_1 : Array UInt8 := patchBytes sampleBytes [(4,12)]
-- ARM64 rows
theorem header_1 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_1 Symbols.ObjectFunctions = some #[1,545,549,322,328,1,552,557,328,336,1,560,565,336,340] := by decide +kernel

def header_bytes_2 : Array UInt8 := patchBytes sampleBytes [(0,0),(1,0),(2,0),(3,0)]
-- bad magic
theorem header_2 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_2 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_3 : Array UInt8 := patchBytes sampleBytes [(7,0)]
-- unknown CPU
theorem header_3 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_3 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_4 : Array UInt8 := sampleBytes.extract 0 31
-- short header
theorem header_4 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_4 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_5 : Array UInt8 := patchBytes sampleBytes [(16,0)]
-- command count zero
theorem header_5 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_5 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_6 : Array UInt8 := patchBytes sampleBytes [(36,7)]
-- segment command below header
theorem header_6 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_6 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_7 : Array UInt8 := patchBytes sampleBytes [(36,231),(37,3)]
-- segment command exceeds file
theorem header_7 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_7 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_8 : Array UInt8 := patchBytes sampleBytes [(96,100)]
-- section count limited by command
theorem header_8 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_8 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def header_bytes_9 : Array UInt8 := patchBytes sampleBytes [(96,1)]
-- one declared section
theorem header_9 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_9 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def header_bytes_10 : Array UInt8 := patchBytes sampleBytes [(96,1)]
-- one section no data
theorem header_10 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_10 Symbols.ObjectExportedData = some #[] := by decide +kernel

def header_bytes_11 : Array UInt8 := patchBytes sampleBytes [(268,23)]
-- short symtab command
theorem header_11 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_11 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_12 : Array UInt8 := patchBytes sampleBytes [(264,3)]
-- unknown symtab command
theorem header_12 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_12 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_13 : Array UInt8 := patchBytes sampleBytes [(276,100)]
-- symbol table exceeds object
theorem header_13 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_13 Symbols.ObjectFunctions = some #[] := by decide +kernel

def header_bytes_14 : Array UInt8 := patchBytes sampleBytes [(16,3),(288,9),(292,7)]
-- malformed third command preserves prior tables
theorem header_14 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_14 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def header_bytes_15 : Array UInt8 := patchBytes sampleBytes [(16,3),(288,2),(292,24),(296,128),(297,1),(300,1),(304,32),(305,2)]
-- later symtab wins
theorem header_15 : «decode_macho$fuel» (m := Option) replayFuel header_bytes_15 Symbols.ObjectFunctions = some #[0,545,549,322,344] := by decide +kernel

def rows_bytes_0 : Array UInt8 := sampleBytes
-- exported code clips section end
theorem rows_0 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_0 Symbols.ObjectExportedCode = some #[0,545,549,322,344,0,560,565,336,344] := by decide +kernel

def rows_bytes_1 : Array UInt8 := sampleBytes
-- exported data
theorem rows_1 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_1 Symbols.ObjectExportedData = some #[0,576,581,358,368] := by decide +kernel

def rows_bytes_2 : Array UInt8 := sampleBytes
-- local data
theorem rows_2 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_2 Symbols.ObjectLocalData = some #[0,568,574,353,368] := by decide +kernel

def rows_bytes_3 : Array UInt8 := patchBytes sampleBytes [(468,15)]
-- STAB not published but bounds listing
theorem rows_3 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_3 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340,0,584,589,340,343] := by decide +kernel

def rows_bytes_4 : Array UInt8 := patchBytes sampleBytes [(469,2)]
-- raw STAB another section no longer bounds
theorem rows_4 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_4 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,343] := by decide +kernel

def rows_bytes_5 : Array UInt8 := patchBytes sampleBytes [(472,25)]
-- raw nonsection may bound
theorem rows_5 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_5 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,343] := by decide +kernel

def rows_bytes_6 : Array UInt8 := patchBytes sampleBytes [(472,16)]
-- equal next value ignored
theorem rows_6 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_6 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,343] := by decide +kernel

def rows_bytes_7 : Array UInt8 := patchBytes sampleBytes [(392,255),(393,15)]
-- before address rejected
theorem rows_7 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_7 Symbols.ObjectFunctions = some #[0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def rows_bytes_8 : Array UInt8 := patchBytes sampleBytes [(424,25)]
-- past section end rejected
theorem rows_8 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_8 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,340] := by decide +kernel

def rows_bytes_9 : Array UInt8 := patchBytes sampleBytes [(424,24)]
-- section end exact empty row
theorem rows_9 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_9 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,340,0,560,565,344,344] := by decide +kernel

def rows_bytes_10 : Array UInt8 := patchBytes sampleBytes [(389,0)]
-- zero section index refuses
theorem rows_10 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_10 Symbols.ObjectFunctions = some #[0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def rows_bytes_11 : Array UInt8 := patchBytes sampleBytes [(389,3)]
-- out-of-range section index refuses
theorem rows_11 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_11 Symbols.ObjectFunctions = some #[0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def rows_bytes_12 : Array UInt8 := patchBytes sampleBytes [(388,1)]
-- unknown type not published
theorem rows_12 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_12 Symbols.ObjectFunctions = some #[0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def rows_bytes_13 : Array UInt8 := patchBytes sampleBytes [(169,0),(171,0)]
-- section flags mark data not code
theorem rows_13 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_13 Symbols.ObjectFunctions = some #[] := by decide +kernel

def rows_bytes_14 : Array UInt8 := patchBytes sampleBytes [(171,0)]
-- alternate instruction flag accepted
theorem rows_14 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_14 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def rows_bytes_15 : Array UInt8 := patchBytes sampleBytes [(136,240),(137,255),(138,255),(139,255),(140,255),(141,255),(142,255),(143,255)]
-- section address overflow refuses
theorem rows_15 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_15 Symbols.ObjectFunctions = some #[] := by decide +kernel

def rows_bytes_16 : Array UInt8 := patchBytes sampleBytes [(152,129),(153,2)]
-- section file offset beyond object
theorem rows_16 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_16 Symbols.ObjectFunctions = some #[] := by decide +kernel

def rows_bytes_17 : Array UInt8 := patchBytes sampleBytes [(152,123),(153,2)]
-- section relative bound on object
theorem rows_17 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_17 Symbols.ObjectFunctions = some #[] := by decide +kernel

def rows_bytes_18 : Array UInt8 := patchBytes sampleBytes [(152,104),(153,2)]
-- section range exact file end for exported
theorem rows_18 : «decode_macho$fuel» (m := Option) replayFuel rows_bytes_18 Symbols.ObjectExportedCode = some #[0,545,549,618,640,0,560,565,632,640] := by decide +kernel

def names_bytes_0 : Array UInt8 := patchBytes sampleBytes [(384,96)]
-- name offset object-end equality refuses
theorem names_0 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_0 Symbols.ObjectFunctions = some #[0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def names_bytes_1 : Array UInt8 := patchBytes sampleBytes [(384,97)]
-- name offset beyond object refuses
theorem names_1 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_1 Symbols.ObjectFunctions = some #[0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def names_bytes_2 : Array UInt8 := patchBytes sampleBytes [(280,129)]
-- string start exceeds object
theorem names_2 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_2 Symbols.ObjectFunctions = some #[] := by decide +kernel

def names_bytes_3 : Array UInt8 := patchBytes sampleBytes [(384,0)]
-- zero string offset admits empty name
theorem names_3 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_3 Symbols.ObjectFunctions = some #[0,544,544,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def names_bytes_4 : Array UInt8 := patchBytes sampleBytes [(384,93),(637,65),(638,66),(639,67)]
-- unterminated name stops at object end
theorem names_4 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_4 Symbols.ObjectFunctions = some #[0,637,640,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def names_bytes_5 : Array UInt8 := patchBytes sampleBytes [(284,1)]
-- declared string size not checked
theorem names_5 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_5 Symbols.ObjectFunctions = some #[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340] := by decide +kernel

def names_bytes_6 : Array UInt8 := sampleBytes.extract 0 547
-- name truncated at actual object
theorem names_6 : «decode_macho$fuel» (m := Option) replayFuel names_bytes_6 Symbols.ObjectFunctions = some #[0,545,547,322,328] := by decide +kernel

def actualBytes_0 : Array UInt8 := #[207,250,237,254,7,0,0,1,3,0,0,0,1,0,0,0,3,0,0,0,0,1,0,0,0,32,0,0,0,0,0,0,25,0,0,0,152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,32,1,0,0,0,0,0,0,28,0,0,0,0,0,0,0,7,0,0,0,7,0,0,0,1,0,0,0,0,0,0,0,95,95,116,101,120,116,0,0,0,0,0,0,0,0,0,0,95,95,84,69,88,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,32,1,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,4,0,128,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,24,0,0,0,64,1,0,0,2,0,0,0,96,1,0,0,56,0,0,0,11,0,0,0,80,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,15,175,255,72,137,248,195,0,0,0,0,0,0,0,0,72,15,175,255,72,131,199,7,72,137,248,195,0,0,0,0,1,0,0,0,14,1,0,0,0,0,0,0,0,0,0,0,27,0,0,0,15,1,0,0,16,0,0,0,0,0,0,0,0,95,118,101,115,112,101,114,95,102,117,110,99,116,105,111,110,95,48,95,115,113,117,97,114,101,0,95,118,101,115,112,101,114,95,99,104,97,112,116,101,114,95,109,97,99,104,111,95,116,111,116,97,108,0,0]
theorem actual_0_ObjectFunctions : «decode_macho$fuel» (m := Option) replayFuel actualBytes_0 Symbols.ObjectFunctions = some #[0,353,378,288,304,0,379,406,304,316] := by decide +kernel
theorem actual_0_ObjectExportedCode : «decode_macho$fuel» (m := Option) replayFuel actualBytes_0 Symbols.ObjectExportedCode = some #[0,379,406,304,316] := by decide +kernel
theorem actual_0_ObjectExportedData : «decode_macho$fuel» (m := Option) replayFuel actualBytes_0 Symbols.ObjectExportedData = some #[] := by decide +kernel
theorem actual_0_ObjectLocalData : «decode_macho$fuel» (m := Option) replayFuel actualBytes_0 Symbols.ObjectLocalData = some #[] := by decide +kernel

def actualBytes_1 : Array UInt8 := #[207,250,237,254,12,0,0,1,0,0,0,0,1,0,0,0,3,0,0,0,0,1,0,0,0,32,0,0,0,0,0,0,25,0,0,0,152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,32,1,0,0,0,0,0,0,20,0,0,0,0,0,0,0,7,0,0,0,7,0,0,0,1,0,0,0,0,0,0,0,95,95,116,101,120,116,0,0,0,0,0,0,0,0,0,0,95,95,84,69,88,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,32,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,4,0,128,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,24,0,0,0,56,1,0,0,2,0,0,0,88,1,0,0,56,0,0,0,11,0,0,0,80,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,124,0,155,192,3,95,214,0,124,0,155,0,28,0,145,192,3,95,214,0,0,0,0,1,0,0,0,14,1,0,0,0,0,0,0,0,0,0,0,27,0,0,0,15,1,0,0,8,0,0,0,0,0,0,0,0,95,118,101,115,112,101,114,95,102,117,110,99,116,105,111,110,95,48,95,115,113,117,97,114,101,0,95,118,101,115,112,101,114,95,99,104,97,112,116,101,114,95,109,97,99,104,111,95,116,111,116,97,108,0,0]
theorem actual_1_ObjectFunctions : «decode_macho$fuel» (m := Option) replayFuel actualBytes_1 Symbols.ObjectFunctions = some #[1,345,370,288,296,1,371,398,296,308] := by decide +kernel
theorem actual_1_ObjectExportedCode : «decode_macho$fuel» (m := Option) replayFuel actualBytes_1 Symbols.ObjectExportedCode = some #[1,371,398,296,308] := by decide +kernel
theorem actual_1_ObjectExportedData : «decode_macho$fuel» (m := Option) replayFuel actualBytes_1 Symbols.ObjectExportedData = some #[] := by decide +kernel
theorem actual_1_ObjectLocalData : «decode_macho$fuel» (m := Option) replayFuel actualBytes_1 Symbols.ObjectLocalData = some #[] := by decide +kernel
#print axioms header_0
#print axioms header_1
#print axioms header_2
#print axioms header_3
#print axioms header_4
#print axioms header_5
#print axioms header_6
#print axioms header_7
#print axioms header_8
#print axioms header_9
#print axioms header_10
#print axioms header_11
#print axioms header_12
#print axioms header_13
#print axioms header_14
#print axioms header_15
#print axioms rows_0
#print axioms rows_1
#print axioms rows_2
#print axioms rows_3
#print axioms rows_4
#print axioms rows_5
#print axioms rows_6
#print axioms rows_7
#print axioms rows_8
#print axioms rows_9
#print axioms rows_10
#print axioms rows_11
#print axioms rows_12
#print axioms rows_13
#print axioms rows_14
#print axioms rows_15
#print axioms rows_16
#print axioms rows_17
#print axioms rows_18
#print axioms names_0
#print axioms names_1
#print axioms names_2
#print axioms names_3
#print axioms names_4
#print axioms names_5
#print axioms names_6
#print axioms actual_0_ObjectFunctions
#print axioms actual_0_ObjectExportedCode
#print axioms actual_0_ObjectExportedData
#print axioms actual_0_ObjectLocalData
#print axioms actual_1_ObjectFunctions
#print axioms actual_1_ObjectExportedCode
#print axioms actual_1_ObjectExportedData
#print axioms actual_1_ObjectLocalData
end MachODirectProof
