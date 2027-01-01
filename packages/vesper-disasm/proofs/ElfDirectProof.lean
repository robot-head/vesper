import ElfDecoderExtract
open Vesper
namespace ElfDirectProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
def replayFuel : Nat := 800

def sampleBytes : Array UInt8 := #[127,69,76,70,2,1,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,1,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,1,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,1,0,0,0,0,0,0,192,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,111,111,0,112,114,105,118,0,119,101,97,107,0,114,101,99,111,114,100,0,100,97,116,97,0,106,117,110,107,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,18,0,1,0,2,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,5,0,0,0,2,0,1,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,34,0,1,0,14,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,15,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,22,0,0,0,17,0,1,0,6,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,27,0,0,0,16,0,1,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,27,0,0,0,18,0,0,255,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]

def patchBytes (bytes : Array UInt8) (patches : List (Nat × UInt8)) : Array UInt8 :=
    patches.foldl (fun b (i,v) => b.setIfInBounds i v) bytes

def header_bytes_0 : Array UInt8 := sampleBytes
def header_bytes_1 : Array UInt8 := patchBytes sampleBytes [(18,183)]
def header_bytes_2 : Array UInt8 := patchBytes sampleBytes [(0,0),(1,0),(2,0),(3,0)]
def header_bytes_3 : Array UInt8 := patchBytes sampleBytes [(4,1)]
def header_bytes_4 : Array UInt8 := patchBytes sampleBytes [(5,2)]
def header_bytes_5 : Array UInt8 := patchBytes sampleBytes [(18,1)]
def header_bytes_6 : Array UInt8 := sampleBytes.extract 0 63
def header_bytes_7 : Array UInt8 := patchBytes sampleBytes [(58,63)]
def header_bytes_8 : Array UInt8 := patchBytes sampleBytes [(60,9)]
def header_bytes_9 : Array UInt8 := patchBytes sampleBytes [(40,255),(41,255),(42,255),(43,255),(44,255),(45,255),(46,255),(47,255)]
def header_bytes_10 : Array UInt8 := patchBytes sampleBytes [(60,0)]
def header_bytes_11 : Array UInt8 := patchBytes sampleBytes [(58,0)]
def header_bytes_12 : Array UInt8 := sampleBytes.extract 0 3
def table_bytes_0 : Array UInt8 := patchBytes sampleBytes [(260,1)]
def table_bytes_1 : Array UInt8 := patchBytes sampleBytes [(312,23)]
def table_bytes_2 : Array UInt8 := patchBytes sampleBytes [(288,193)]
def table_bytes_3 : Array UInt8 := patchBytes sampleBytes [(280,65),(281,2)]
def table_bytes_4 : Array UInt8 := patchBytes sampleBytes [(296,4)]
def table_bytes_5 : Array UInt8 := patchBytes sampleBytes [(216,65),(217,2)]
def table_bytes_6 : Array UInt8 := patchBytes sampleBytes [(224,241)]
def table_bytes_7 : Array UInt8 := patchBytes sampleBytes [(152,65),(153,2)]
def table_bytes_8 : Array UInt8 := patchBytes sampleBytes [(160,1),(161,1)]
def table_bytes_9 : Array UInt8 := patchBytes sampleBytes [(288,0)]
def table_bytes_10 : Array UInt8 := patchBytes sampleBytes [(312,0)]
def table_bytes_11 : Array UInt8 := patchBytes sampleBytes [(224,0)]
def table_bytes_12 : Array UInt8 := patchBytes sampleBytes [(288,47)]
def row_bytes_0 : Array UInt8 := sampleBytes
def row_bytes_1 : Array UInt8 := sampleBytes
def row_bytes_2 : Array UInt8 := sampleBytes
def row_bytes_3 : Array UInt8 := sampleBytes
def row_bytes_4 : Array UInt8 := patchBytes sampleBytes [(414,0),(416,0),(424,0)]
def row_bytes_5 : Array UInt8 := patchBytes sampleBytes [(414,4)]
def row_bytes_6 : Array UInt8 := patchBytes sampleBytes [(416,17)]
def row_bytes_7 : Array UInt8 := patchBytes sampleBytes [(408,32)]
def row_bytes_8 : Array UInt8 := patchBytes sampleBytes [(412,19)]
def row_bytes_9 : Array UInt8 := patchBytes sampleBytes [(416,16)]
def row_bytes_10 : Array UInt8 := patchBytes sampleBytes [(408,0)]
def row_bytes_11 : Array UInt8 := patchBytes sampleBytes [(224,3)]
def row_bytes_12 : Array UInt8 := patchBytes sampleBytes [(424,0)]
def row_bytes_13 : Array UInt8 := patchBytes sampleBytes [(424,15)]
def row_bytes_14 : Array UInt8 := patchBytes sampleBytes [(367,90),(408,31)]

theorem header_rows_0 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_0 Symbols.ObjectFunctions = some #[0,337,340,322,326,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem header_rows_1 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_1 Symbols.ObjectFunctions = some #[1,337,340,322,326,1,341,345,328,336,1,346,350,334,336] := by decide +kernel
theorem header_rows_2 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_2 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_3 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_3 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_4 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_4 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_5 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_5 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_6 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_6 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_7 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_7 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_8 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_8 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_9 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_9 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_10 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_10 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_11 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_11 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem header_rows_12 : «decode_elf$fuel» (m := Option) replayFuel header_bytes_12 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_0 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_0 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_1 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_1 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_2 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_2 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_3 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_3 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_4 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_4 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_5 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_5 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_6 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_6 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_7 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_7 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_8 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_8 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_9 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_9 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_10 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_10 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_11 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_11 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem table_rows_12 : «decode_elf$fuel» (m := Option) replayFuel table_bytes_12 Symbols.ObjectFunctions = some #[] := by decide +kernel
theorem row_rows_0 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_0 Symbols.ObjectFunctions = some #[0,337,340,322,326,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_1 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_1 Symbols.ObjectExportedCode = some #[0,337,340,322,326,0,346,350,334,336] := by decide +kernel
theorem row_rows_2 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_2 Symbols.ObjectExportedData = some #[0,358,362,326,328] := by decide +kernel
theorem row_rows_3 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_3 Symbols.ObjectLocalData = some #[0,351,357,320,322] := by decide +kernel
theorem row_rows_4 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_4 Symbols.ObjectFunctions = some #[0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_5 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_5 Symbols.ObjectFunctions = some #[0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_6 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_6 Symbols.ObjectFunctions = some #[0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_7 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_7 Symbols.ObjectFunctions = some #[0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_8 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_8 Symbols.ObjectFunctions = some #[0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_9 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_9 Symbols.ObjectFunctions = some #[0,337,340,336,336,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_10 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_10 Symbols.ObjectFunctions = some #[0,336,336,322,326,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_11 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_11 Symbols.ObjectFunctions = some #[0,337,339,322,326] := by decide +kernel
theorem row_rows_12 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_12 Symbols.ObjectFunctions = some #[0,337,340,322,336,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_13 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_13 Symbols.ObjectFunctions = some #[0,337,340,322,336,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
theorem row_rows_14 : «decode_elf$fuel» (m := Option) replayFuel row_bytes_14 Symbols.ObjectFunctions = some #[0,367,368,322,326,0,341,345,328,336,0,346,350,334,336] := by decide +kernel
def actualBytes0 : Array UInt8 := #[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,1,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,8,0,7,0,72,15,175,255,72,137,248,195,0,0,0,0,0,0,0,0,72,15,175,255,72,131,199,7,72,137,248,195,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,241,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,33,0,0,0,18,0,3,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,118,101,115,112,101,114,0,118,101,115,112,101,114,95,102,117,110,99,116,105,111,110,95,48,95,115,113,117,97,114,101,0,118,101,115,112,101,114,95,99,104,97,112,116,101,114,95,101,108,102,95,116,111,116,97,108,0,0,46,116,101,120,116,0,46,116,101,120,116,46,115,117,98,115,101,99,116,105,111,110,0,46,116,101,120,116,46,115,117,98,115,101,99,116,105,111,110,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,46,110,111,116,101,46,71,78,85,45,115,116,97,99,107,0,46,115,104,115,116,114,116,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,0,96,0,0,0,0,0,0,0,5,0,0,0,3,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,49,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,250,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,250,0,0,0,0,0,0,0,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem actual_rows_0 : «elf_symbols$fuel» (m := Option) replayFuel actualBytes0 Symbols.ObjectFunctions = some #[0,200,224,64,72,0,225,249,80,92] := by decide +kernel

def actualBytes1 : Array UInt8 := #[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,183,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,1,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,8,0,7,0,0,124,0,155,192,3,95,214,0,124,0,155,0,28,0,145,192,3,95,214,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,241,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,33,0,0,0,18,0,3,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,118,101,115,112,101,114,0,118,101,115,112,101,114,95,102,117,110,99,116,105,111,110,95,48,95,115,113,117,97,114,101,0,118,101,115,112,101,114,95,99,104,97,112,116,101,114,95,101,108,102,95,116,111,116,97,108,0,0,46,116,101,120,116,0,46,116,101,120,116,46,115,117,98,115,101,99,116,105,111,110,0,46,116,101,120,116,46,115,117,98,115,101,99,116,105,111,110,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,46,110,111,116,101,46,71,78,85,45,115,116,97,99,107,0,46,115,104,115,116,114,116,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,0,0,0,0,0,0,0,96,0,0,0,0,0,0,0,5,0,0,0,3,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,49,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,184,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,242,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,242,0,0,0,0,0,0,0,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem actual_rows_1 : «elf_symbols$fuel» (m := Option) replayFuel actualBytes1 Symbols.ObjectFunctions = some #[1,192,216,64,72,1,217,241,72,84] := by decide +kernel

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
#print axioms header_rows_12
#print axioms table_rows_0
#print axioms table_rows_1
#print axioms table_rows_2
#print axioms table_rows_3
#print axioms table_rows_4
#print axioms table_rows_5
#print axioms table_rows_6
#print axioms table_rows_7
#print axioms table_rows_8
#print axioms table_rows_9
#print axioms table_rows_10
#print axioms table_rows_11
#print axioms table_rows_12
#print axioms row_rows_0
#print axioms row_rows_1
#print axioms row_rows_2
#print axioms row_rows_3
#print axioms row_rows_4
#print axioms row_rows_5
#print axioms row_rows_6
#print axioms row_rows_7
#print axioms row_rows_8
#print axioms row_rows_9
#print axioms row_rows_10
#print axioms row_rows_11
#print axioms row_rows_12
#print axioms row_rows_13
#print axioms row_rows_14
#print axioms actual_rows_0
#print axioms actual_rows_1
end ElfDirectProof
