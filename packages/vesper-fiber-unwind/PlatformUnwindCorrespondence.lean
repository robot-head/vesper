import PlatformUnwindExtracted

/-!
Correspondence theorems for Win64 PE `.pdata`/`.xdata` encoding and decoding
(`vasm/src/unwind.ves`, `pe.ves`), Darwin arm64 compact unwind (`compact.ves`),
generated-before-host unwinder routing (`walk.ves`, `host.ves`, `table.ves`),
and parked-handle and continuation lifetime (`fibers.ves`, `continuations.ves`).
-/
namespace Vesper.PlatformUnwindCorrespondence

set_option autoImplicit false

open PlatformUnwind.Vesper

-- Shared ABI, format, unwind, and handle constants matching the extracted sources.
def abiAarch64 : UInt64 := 2
def abiWindowsX64 : UInt64 := 3
def wordBytes : UInt64 := 8
def armX29 : UInt64 := 29
def frameRecordBytes : UInt64 := 16

def formatElf : UInt64 := 1
def formatMachO : UInt64 := 2
def formatPe : UInt64 := 3

def errorCfi : UInt64 := 6
def errorUnsupported : UInt64 := 4

def compactModeDwarf : UInt64 := 0x03000000
def compactModeFrame : UInt64 := 0x04000000
def compactModeFrameless : UInt64 := 0x02000000

def phaseFree : UInt64 := 0
def phaseCreated : UInt64 := 1
def phaseParked : UInt64 := 2
def phaseExited : UInt64 := 3
def wordGeneration : UInt64 := 2
def fiberOk : UInt64 := 0
def fiberEinval : UInt64 := 22
def halfRange : UInt64 := 4294967296

def contOk : UInt64 := 0
def contUnknown : UInt64 := 1
def contStale : UInt64 := 2

def peImageBase : UInt64 := 0x400000
def peDataAddr : UInt64 := 0x402000
def peFnBegin : UInt64 := 0x1000
def peFnEnd : UInt64 := 0x1040
def peUnwindRva : UInt64 := 0x2000
def peCallPc : UInt64 := 0x401010
def peSavedSp : UInt64 := 0x10000
def peStackTop : UInt64 := 0x10100
def peDepth : UInt64 := 64
def peCallerPc : UInt64 := 0x409999
def peRbxVal : UInt64 := 0x1122334455667788
def peXmm6Lo : UInt64 := 0x0102030405060708
def peXmm6Hi : UInt64 := 0x1112131415161718
def peLargeDepth : UInt64 := 256
def peUnalignedDepth : UInt64 := 12

-- Little-endian byte encoders for concrete PE and compact-unwind test fixtures.
private def leBytes (v : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat ((v.toNat >>> (8 * i)) % 256)

private def le32 (v : UInt64) : List UInt8 := leBytes v 4
private def le16 (v : UInt64) : List UInt8 := leBytes v 2

private def writeLe64 (arr : Array UInt8) (off : Nat) (v : UInt64) : Array UInt8 :=
  (List.range 8).foldl
    (fun a i => a.setIfInBounds (off + i) (UInt8.ofNat ((v.toNat >>> (8 * i)) % 256))) arr

private def pePdata (beginRva endRva unwindRva : UInt64) : Section :=
  «section_new» peImageBase (le32 beginRva ++ le32 endRva ++ le32 unwindRva).toArray

private def peSampleSaves : Array Save :=
  #[Save.mk false 3 16, Save.mk true 6 32]

private def peSampleInfoBytes : Array UInt8 :=
  #[1, 0, 5, 0, 0, 0x34, 2, 0, 0, 0x68, 2, 0, 0, 0x72, 0, 0]

private def peLargeInfoBytes : Array UInt8 :=
  #[1, 0, 2, 0, 0, 0x01, 0x20, 0x00]

private def pePushAndFrameInfoBytes : Array UInt8 :=
  -- version=1, prolog_bytes=4, code_count=2, frame_reg=5 (rbp), frame_offset=1 (16 bytes)
  -- code 0: offset=1, SET_FPREG (op=3, info=0 -> 0x03)
  -- code 1: offset=2, PUSH_NONVOL rbx (op=0, info=3 -> 0x30)
  #[1, 4, 2, 0x15, 1, 0x03, 2, 0x30]

private def peSampleStack : Stack :=
  let base := Array.replicate 256 (0 : UInt8)
  let s1 := writeLe64 base 16 peRbxVal
  let s2 := writeLe64 s1 32 peXmm6Lo
  let s3 := writeLe64 s2 40 peXmm6Hi
  let s4 := writeLe64 s3 64 peCallerPc
  «stack_new» peSavedSp peStackTop s4

private def pePushFrameStack : Stack :=
  let base := Array.replicate 256 (0 : UInt8)
  -- rbp = sp + 48 -> frame_register_base = rbp - 16 = sp + 32
  -- PUSH_NONVOL rbx loads from sp + 32, then increments sp to sp + 40; caller pc at sp + 40.
  let s1 := writeLe64 base 32 peRbxVal
  let s2 := writeLe64 s1 40 peCallerPc
  «stack_new» peSavedSp peStackTop s2

-- ---------------------------------------------------------------------------
-- 1. Win64 PE `.pdata`/`.xdata` (`vasm/src/unwind.ves`, `pe.ves`)
-- ---------------------------------------------------------------------------

theorem pe_nonvolatile_columns :
    «nonvolatile» 3 = some (3 : UInt64) ∧
    «nonvolatile» 5 = some (6 : UInt64) ∧
    «nonvolatile» 6 = some (4 : UInt64) ∧
    «nonvolatile» 7 = some (5 : UInt64) ∧
    «nonvolatile» 12 = some (12 : UInt64) ∧
    «nonvolatile» 13 = some (13 : UInt64) ∧
    «nonvolatile» 14 = some (14 : UInt64) ∧
    «nonvolatile» 15 = some (15 : UInt64) ∧
    «nonvolatile» 0 = none ∧
    «nonvolatile» 1 = none ∧
    «nonvolatile» 2 = none ∧
    «nonvolatile» 4 = none ∧
    «nonvolatile» 8 = none ∧
    «nonvolatile» 9 = none ∧
    «nonvolatile» 10 = none ∧
    «nonvolatile» 11 = none ∧
    «register_index$fuel» (m := Option) 40 abiWindowsX64 3 = some (some (0 : UInt64)) ∧
    «register_index$fuel» (m := Option) 40 abiWindowsX64 6 = some (some (1 : UInt64)) ∧
    «register_index$fuel» (m := Option) 40 abiWindowsX64 4 = some (some (2 : UInt64)) ∧
    «register_index$fuel» (m := Option) 40 abiWindowsX64 5 = some (some (3 : UInt64)) := by
  decide +kernel

private noncomputable def peSelectionCheck : Option Bool := do
  let pdata := pePdata peFnBegin peFnEnd peUnwindRva
  let data := «section_new» peDataAddr peSampleInfoBytes
  let badVerData := «section_new» peDataAddr #[3, 0, 0, 0]
  let shortData := «section_new» peDataAddr #[1, 0, 5, 0]
  let regs ← «registers_new$fuel» (m := Option) 400 («register_count» abiWindowsX64)
  let cur := Cursor.mk abiWindowsX64 0 peSavedSp peCallPc regs
  let stack := peSampleStack
  let hit ← «record_of$fuel» (m := Option) 200 pdata peFnBegin
  let miss ← «record_of$fuel» (m := Option) 200 pdata peFnEnd
  let uncov ← «pe_step$fuel» (m := Option) 1200 peImageBase pdata data (peImageBase + peFnEnd) cur stack
  let belowBase ← «pe_step$fuel» (m := Option) 200 peImageBase pdata data (peImageBase - 4) cur stack
  let belowData ← «pe_step$fuel» (m := Option) 1200 peImageBase pdata
    («section_new» (peDataAddr + 0x100) peSampleInfoBytes) peCallPc cur stack
  let badVer ← «pe_step$fuel» (m := Option) 1200 peImageBase pdata badVerData peCallPc cur stack
  let short ← «pe_step$fuel» (m := Option) 1200 peImageBase pdata shortData peCallPc cur stack
  pure (
    hit == some 0 &&
    miss == none &&
    (match uncov with | Except.ok c => !c.found | Except.error _ => false) &&
    (match belowBase with | Except.error e => «error_kind» e == errorCfi | Except.ok _ => false) &&
    (match belowData with | Except.error e => «error_kind» e == errorCfi | Except.ok _ => false) &&
    (match badVer with | Except.error e => «error_kind» e == errorCfi | Except.ok _ => false) &&
    (match short with | Except.error e => «error_kind» e == errorCfi | Except.ok _ => false))

set_option maxRecDepth 16384 in
theorem pe_record_selection : peSelectionCheck = some true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem vasm_unwind_encoded :
    «unwind_info$fuel» (m := Option) 300 peDepth peSampleSaves = some peSampleInfoBytes ∧
    «unwind_info$fuel» (m := Option) 300 peLargeDepth #[] = some peLargeInfoBytes ∧
    «unwind_info$fuel» (m := Option) 150 peUnalignedDepth #[] = some #[] ∧
    «unwind_info$fuel» (m := Option) 150 0 #[] = some #[] := by
  decide +kernel

private noncomputable def peRoundtripCheck : Option Bool := do
  let encoded ← «unwind_info$fuel» (m := Option) 300 peDepth peSampleSaves
  let pdata := pePdata peFnBegin peFnEnd peUnwindRva
  let data := «section_new» peDataAddr encoded
  let regs ← «registers_new$fuel» (m := Option) 400 («register_count» abiWindowsX64)
  let cur := Cursor.mk abiWindowsX64 0 peSavedSp peCallPc regs
  let res ← «pe_step$fuel» (m := Option) 1800 peImageBase pdata data peCallPc cur peSampleStack
  let some rbxSlot ← «register_index$fuel» (m := Option) 80 abiWindowsX64 3 | pure false
  let some xmm6Slot ← «register_index$fuel» (m := Option) 150 abiWindowsX64 23 | pure false
  let ok1 := match res with
    | Except.ok c =>
      c.found &&
      c.start == peImageBase + peFnBegin &&
      c.pc == peCallerPc &&
      c.cfa == peSavedSp + peDepth + wordBytes &&
      «register_known» c.registers rbxSlot &&
      «register_low» c.registers rbxSlot == peRbxVal &&
      «register_known» c.registers xmm6Slot &&
      «register_low» c.registers xmm6Slot == peXmm6Lo &&
      «register_high» c.registers xmm6Slot == peXmm6Hi
    | Except.error _ => false
  -- Verify `SET_FPREG` (`frame_register_base$fuel`) and `PUSH_NONVOL`.
  let some rbpSlot ← «register_index$fuel» (m := Option) 80 abiWindowsX64 6 | pure false
  let (_, regsWithRbp) := «register_set» regs rbpSlot (peSavedSp + 48) 0
  let cur2 := Cursor.mk abiWindowsX64 0 peSavedSp peCallPc regsWithRbp
  let data2 := «section_new» peDataAddr pePushAndFrameInfoBytes
  let (baseRes, _) ← «frame_register_base$fuel» (m := Option) 200 data2 0 regsWithRbp 0 true
  let res2 ← «pe_step$fuel» (m := Option) 1800 peImageBase pdata data2 peCallPc cur2 pePushFrameStack
  let ok2 := match baseRes, res2 with
    | Except.ok b, Except.ok c =>
      b == peSavedSp + 32 &&
      c.found &&
      c.pc == peCallerPc &&
      c.cfa == peSavedSp + 48 &&
      «register_known» c.registers rbxSlot &&
      «register_low» c.registers rbxSlot == peRbxVal
    | _, _ => false
  pure (ok1 && ok2)

set_option maxRecDepth 16384 in
theorem pe_step_roundtrip : peRoundtripCheck = some true := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- 2. Darwin arm64 compact unwind (`compact.ves`)
-- ---------------------------------------------------------------------------

private def compactRegularTable : Array UInt8 :=
  (le32 1 ++ le32 28 ++ le32 1 ++ le32 0 ++ le32 0 ++ le32 32 ++ le32 2 ++
   le32 (compactModeFrame ||| 0x03) ++
   le32 0x1000 ++ le32 56 ++ le32 0 ++
   le32 0x2000 ++ le32 0 ++ le32 0 ++
   -- Regular second-level page at offset 56.
   le32 2 ++ le16 8 ++ le16 2 ++
   le32 0x1000 ++ le32 (compactModeFrame ||| 0x01) ++
   le32 0x1040 ++ le32 compactModeDwarf).toArray

private def compactCompressedTable : Array UInt8 :=
  (le32 1 ++ le32 28 ++ le32 1 ++ le32 0 ++ le32 0 ++ le32 32 ++ le32 2 ++
   -- Common encoding index 0: MODE_FRAME with x19/x20 pair (bit 0).
   le32 (compactModeFrame ||| 0x01) ++
   le32 0x1000 ++ le32 56 ++ le32 0 ++
   le32 0x2000 ++ le32 0 ++ le32 0 ++
   -- Compressed second-level page at offset 56.
   -- header: kind=3, entries_off=12, entry_count=3, encodings_off=24, encoding_count=1
   le32 3 ++ le16 12 ++ le16 3 ++ le16 24 ++ le16 1 ++
   -- entry 0: offset 0, code 0 (common table)
   le32 0x00000000 ++
   -- entry 1: offset 0x40, code 1 (page-local table: MODE_FRAME with d8/d9 pair, bit 8)
   le32 0x01000040 ++
   -- entry 2: offset 0x80, code 2 (out of bounds -> none)
   le32 0x02000080 ++
   -- page-local encoding 0 at offset 56 + 24 = 80
   le32 (compactModeFrame ||| 0x100)).toArray

private def compactFramelessTable : Array UInt8 :=
  (le32 1 ++ le32 28 ++ le32 0 ++ le32 0 ++ le32 0 ++ le32 28 ++ le32 2 ++
   le32 0x1000 ++ le32 52 ++ le32 0 ++
   le32 0x2000 ++ le32 0 ++ le32 0 ++
   le32 2 ++ le16 8 ++ le16 1 ++
   le32 0x1000 ++ le32 compactModeFrameless).toArray

private def compactFrameStack : Stack :=
  let sp : UInt64 := 0x20000
  let fpOff : Nat := 0x20
  let base := Array.replicate 128 (0 : UInt8)
  -- x19 at fp - 8 (off 24), x20 at fp - 16 (off 16), saved fp at fp (off 32), caller pc at fp + 8 (off 40)
  let s1 := writeLe64 base 24 0x1919191919191919
  let s2 := writeLe64 s1 16 0x2020202020202020
  let s3 := writeLe64 s2 fpOff 0x20080
  let s4 := writeLe64 s3 (fpOff + 8) 0x501234
  «stack_new» sp (sp + 128) s4

set_option maxRecDepth 16384 in
theorem compact_header_bounds :
    «compact_encoding$fuel» (m := Option) 400 (le32 2).toArray 0x1000 = some none ∧
    «compact_encoding$fuel» (m := Option) 400
      (le32 1 ++ le32 0 ++ le32 0 ++ le32 0 ++ le32 0 ++ le32 28 ++ le32 1).toArray 0x1000 =
        some none ∧
    «compact_encoding$fuel» (m := Option) 400
      (le32 1 ++ le32 0 ++ le32 0 ++ le32 0 ++ le32 0 ++ le32 28 ++ le32 2).toArray 0x1000 =
        some none ∧
    «compact_encoding$fuel» (m := Option) 600 compactRegularTable 0x2000 = some none ∧
    «compact_encoding$fuel» (m := Option) 600 compactRegularTable 0x0fff = some none := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_regular_lookup :
    «compact_encoding$fuel» (m := Option) 800 compactRegularTable 0x1010 =
      some (some (compactModeFrame ||| 0x01)) ∧
    «compact_encoding$fuel» (m := Option) 800 compactRegularTable 0x1040 =
      some (some compactModeDwarf) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem compact_compressed_lookup :
    «compact_encoding$fuel» (m := Option) 900 compactCompressedTable 0x1010 =
      some (some (compactModeFrame ||| 0x01)) ∧
    «compact_encoding$fuel» (m := Option) 900 compactCompressedTable 0x1050 =
      some (some (compactModeFrame ||| 0x100)) ∧
    «compact_encoding$fuel» (m := Option) 900 compactCompressedTable 0x1090 = some none := by
  decide +kernel

private noncomputable def compactFallbackCheck : Option Bool := do
  let regs ← «registers_new$fuel» (m := Option) 400 («register_count» abiAarch64)
  let cur := Cursor.mk abiAarch64 0 0x20000 0x1044 regs
  let dwarfRes ← «compact_step$fuel» (m := Option) 1800 compactRegularTable 0x1044 cur compactFrameStack
  let missRes ← «compact_step$fuel» (m := Option) 1800 compactRegularTable 0x3000 cur compactFrameStack
  let leafRes ← «compact_step$fuel» (m := Option) 1800 compactFramelessTable 0x1010 cur compactFrameStack
  pure (
    (match dwarfRes with | Except.ok c => !c.found | Except.error _ => false) &&
    (match missRes with | Except.ok c => !c.found | Except.error _ => false) &&
    (match leafRes with
      | Except.error e => «error_kind» e == errorUnsupported && «error_value» e == compactModeFrameless
      | Except.ok _ => false))

set_option maxRecDepth 16384 in
theorem compact_dwarf_fallback : compactFallbackCheck = some true := by
  decide +kernel

private noncomputable def compactFrameStepCheck : Option Bool := do
  let regs ← «registers_new$fuel» (m := Option) 400 («register_count» abiAarch64)
  let some x29Slot ← «register_index$fuel» (m := Option) 80 abiAarch64 armX29 | pure false
  let (_, regs2) := «register_set» regs x29Slot 0x20020 0
  let cur := Cursor.mk abiAarch64 0 0x20000 0x1010 regs2
  let res ← «compact_step$fuel» (m := Option) 2800 compactRegularTable 0x1010 cur compactFrameStack
  pure (match res with
    | Except.ok c =>
      c.found &&
      c.pc == 0x501234 &&
      c.cfa == 0x20020 + frameRecordBytes &&
      «register_known» c.registers x29Slot &&
      «register_low» c.registers x29Slot == 0x20080 &&
      «register_known» c.registers 0 &&
      «register_low» c.registers 0 == 0x1919191919191919 &&
      «register_known» c.registers 1 &&
      «register_low» c.registers 1 == 0x2020202020202020
    | Except.error _ => false)

set_option maxRecDepth 16384 in
theorem compact_frame_step : compactFrameStepCheck = some true := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- 3. Unwinder format routing (`walk.ves`, `host.ves`, `table.ves`)
-- ---------------------------------------------------------------------------

theorem generated_precedence (fns : Array Function) (host : RouteHost) (cur : Cursor)
    (stack : Stack) (hasHost : Bool) (k : Nat) (f : Function)
    (hfound : «function_at$fuel» (m := Option) (k + 4) fns (cur.pc - 1) = some (some f)) :
    «route_caller_of$fuel» (m := Option) (k + 6) fns host cur stack true hasHost =
      some (RouteResult.GeneratedEh (cur.pc - 1)) ∧
    «route_caller_of$fuel» (m := Option) (k + 6) fns host cur stack false hasHost =
      some (RouteResult.Failed («unwind_error» errorCfi cur.index (cur.pc - 1))) := by
  have hnotnone : «Option::is_none» (T := Function) (some f) = false := by
    simp [«Option::is_none»]
  constructor
  · change «$block_route_caller_of_0$fuel» (m := Option) (k + 5) cur fns true hasHost host stack = _
    rw [«$block_route_caller_of_0$fuel»]
    simp only [hfound, bind, Option.bind, hnotnone, Bool.false_eq_true, ite_false]
    rw [«$block_route_caller_of_2$fuel»]
    rw [«$block_route_caller_of_3$fuel»]
    simp only [ite_true]
    rw [«$block_route_caller_of_5$fuel»]
    simp only
    rw [«$block_route_caller_of_7$fuel»]
    rfl
  · change «$block_route_caller_of_0$fuel» (m := Option) (k + 5) cur fns false hasHost host stack = _
    rw [«$block_route_caller_of_0$fuel»]
    simp only [hfound, bind, Option.bind, hnotnone, Bool.false_eq_true, ite_false]
    rw [«$block_route_caller_of_2$fuel»]
    rw [«$block_route_caller_of_3$fuel»]
    simp only [Bool.false_eq_true, ite_false]
    rw [«$block_route_caller_of_6$fuel»]
    simp only [errorCfi, «unwind_error», «$block_unwind_error_0», Id.run, pure]
    rw [«$block_route_caller_of_7$fuel»]
    rfl

private noncomputable def routeDispatchCheck : Option Bool := do
  let emptySec := «section_new» 0 #[]
  let pdata := pePdata peFnBegin peFnEnd peUnwindRva
  let data := «section_new» peDataAddr peSampleInfoBytes
  let peHost := RouteHost.mk (some formatPe) peImageBase (peImageBase + 0x2000) peImageBase
    emptySec pdata data
  let machoHost := RouteHost.mk (some formatMachO) 0 0x2000 0
    («section_new» 0 compactRegularTable) emptySec emptySec
  let elfHost := RouteHost.mk (some formatElf) 0 0x2000 0 emptySec emptySec emptySec
  let regsW ← «registers_new$fuel» (m := Option) 400 («register_count» abiWindowsX64)
  let curW := Cursor.mk abiWindowsX64 0 peSavedSp (peCallPc + 1) regsW
  let peOut ← «route_host_step$fuel» (m := Option) 1800 peHost curW peSampleStack false
  let regsA ← «registers_new$fuel» (m := Option) 400 («register_count» abiAarch64)
  let some x29Slot ← «register_index$fuel» (m := Option) 80 abiAarch64 armX29 | pure false
  let (_, regsA2) := «register_set» regsA x29Slot 0x20020 0
  let curFrame := Cursor.mk abiAarch64 0 0x20000 0x1011 regsA2
  let curDwarf := Cursor.mk abiAarch64 0 0x20000 0x1045 regsA2
  let mFrame ← «route_host_step$fuel» (m := Option) 3000 machoHost curFrame compactFrameStack true
  let mDwarfEh ← «route_host_step$fuel» (m := Option) 1800 machoHost curDwarf compactFrameStack true
  let mDwarfNo ← «route_host_step$fuel» (m := Option) 1800 machoHost curDwarf compactFrameStack false
  let eEh ← «route_host_step$fuel» (m := Option) 200 elfHost curDwarf compactFrameStack true
  let eNo ← «route_host_step$fuel» (m := Option) 200 elfHost curDwarf compactFrameStack false
  pure (
    (match peOut with | RouteResult.Stepped c => c.found && c.pc == peCallerPc | _ => false) &&
    (match mFrame with | RouteResult.Stepped c => c.found && c.pc == 0x501234 | _ => false) &&
    (match mDwarfEh with | RouteResult.HostEh addr => addr == 0x1044 | _ => false) &&
    (match mDwarfNo with | RouteResult.NoCaller => true | _ => false) &&
    (match eEh with | RouteResult.HostEh addr => addr == 0x1044 | _ => false) &&
    (match eNo with | RouteResult.NoCaller => true | _ => false))

set_option maxRecDepth 16384 in
theorem macho_fallback_route :
    (∀ (fns : Array Function) (host : RouteHost) (cur : Cursor) (stack : Stack)
       (hasGen hasHost : Bool) (fuel : Nat),
      «function_at$fuel» (m := Option) (fuel + 1) fns (cur.pc - 1) = some none →
      «route_caller_of$fuel» (m := Option) (fuel + 3) fns host cur stack hasGen hasHost =
        «route_host_step$fuel» (m := Option) fuel host cur stack hasHost) ∧
    (∀ (host : RouteHost) (cur : Cursor) (stack : Stack) (hasEh : Bool) (fuel : Nat),
      host.format = none →
      «route_host_step$fuel» (m := Option) (fuel + 3) host cur stack hasEh =
        some RouteResult.NoCaller) ∧
    (∀ (host : RouteHost) (cur : Cursor) (stack : Stack) (hasEh : Bool) (fmt : UInt64) (fuel : Nat),
      host.format = some fmt →
      (cur.pc - 1 < host.text_low ∨ cur.pc - 1 ≥ host.text_high) →
      «route_host_step$fuel» (m := Option) (fuel + 7) host cur stack hasEh =
        some RouteResult.NoCaller) ∧
    routeDispatchCheck = some true := by
  refine ⟨?_, ?_, ?_, by decide +kernel⟩
  · intro fns host cur stack hasGen hasHost fuel hmiss
    have hisnone : «Option::is_none» (T := Function) none = true := by
      simp [«Option::is_none»]
    change «$block_route_caller_of_0$fuel» (m := Option) (fuel + 2) cur fns hasGen hasHost host stack = _
    rw [«$block_route_caller_of_0$fuel»]
    simp only [hmiss, bind, Option.bind, hisnone, ite_true]
    rw [«$block_route_caller_of_1$fuel»]
  · intro host cur stack hasEh fuel hnone
    change «$block_route_host_step_0$fuel» (m := Option) (fuel + 2) cur hasEh host stack = _
    rw [«$block_route_host_step_0$fuel»]
    simp only [hnone]
    rw [«$block_route_host_step_3$fuel»]
    rfl
  · intro host cur stack hasEh fmt fuel hfmt hbounds
    change «$block_route_host_step_0$fuel» (m := Option) (fuel + 6) cur hasEh host stack = _
    rw [«$block_route_host_step_0$fuel»]
    simp only [hfmt]
    rw [«$block_route_host_step_2$fuel»]
    simp only
    rw [«$block_route_host_step_1$fuel»]
    rcases hbounds with hlow | hhigh
    · simp only [decide_eq_true hlow, ite_true]
      rw [«$block_route_host_step_5$fuel»]
      simp only
      rw [«$block_route_host_step_7$fuel»]
      simp only [ite_true]
      rw [«$block_route_host_step_8$fuel»]
      rfl
    · by_cases hlow : cur.pc - 1 < host.text_low
      · simp only [decide_eq_true hlow, ite_true]
        rw [«$block_route_host_step_5$fuel»]
        simp only
        rw [«$block_route_host_step_7$fuel»]
        simp only [ite_true]
        rw [«$block_route_host_step_8$fuel»]
        rfl
      · simp only [decide_eq_false hlow, Bool.false_eq_true, ite_false]
        rw [«$block_route_host_step_6$fuel»]
        simp only [decide_eq_true hhigh]
        rw [«$block_route_host_step_7$fuel»]
        simp only [ite_true]
        rw [«$block_route_host_step_8$fuel»]
        rfl

-- ---------------------------------------------------------------------------
-- 4. Parked-handle and continuation lifetime (`fibers.ves`, `continuations.ves`)
-- ---------------------------------------------------------------------------

theorem null_or_unmatched_free (fibers : FiberRecords) :
    «fiber_record_of» fibers 0 = «free_record» ∧
    (∀ h : UInt64, fibers.records.size ≤ («index_of» h).toNat →
      «fiber_record_of» fibers h = «free_record») ∧
    (∀ h : UInt64, ∀ r : Record,
      fibers.records[(«index_of» h).toNat]? = some r → r.handle ≠ h →
      «fiber_record_of» fibers h = «free_record») := by
  refine ⟨?_, ?_, ?_⟩
  · unfold «fiber_record_of»
    simp only [«$block_fiber_record_of_0»]
    cases fibers.records[(«index_of» 0).toNat]? with
    | none => simp [Id.run, pure]
    | some r =>
      simp only [«$block_fiber_record_of_2»]
      by_cases heq : r.handle == (0 : UInt64)
      · have hr : r.handle = 0 := eq_of_beq heq
        simp [hr, «$block_fiber_record_of_4»,
              «$block_fiber_record_of_6», «$block_fiber_record_of_8»,
              «$block_fiber_record_of_9», «$block_fiber_record_of_1», Id.run, pure]
      · simp [heq, «$block_fiber_record_of_5»,
              «$block_fiber_record_of_6», «$block_fiber_record_of_8»,
              «$block_fiber_record_of_9», «$block_fiber_record_of_1», Id.run, pure]
  · intro h hge
    unfold «fiber_record_of»
    simp only [«$block_fiber_record_of_0», Array.getElem?_eq_none hge,
      «$block_fiber_record_of_3», «$block_fiber_record_of_1», Id.run, pure]
  · intro h r hget hne
    have hbeq : (r.handle == h) = false := beq_false_of_ne hne
    unfold «fiber_record_of»
    simp only [«$block_fiber_record_of_0», hget, «$block_fiber_record_of_2»,
      hbeq, Bool.false_eq_true, ite_false, «$block_fiber_record_of_5»,
      «$block_fiber_record_of_6», «$block_fiber_record_of_8»,
      «$block_fiber_record_of_9», «$block_fiber_record_of_1», Id.run, pure]

theorem serial_reuse_stale :
    (∀ fibers : FiberRecords,
      «next_serial» fibers = (fibers.serial + 1, { fibers with serial := fibers.serial + 1 })) ∧
    (∀ (fibers : FiberRecords) (hOld hNew : UInt64) (r : Record),
      «index_of» hOld = «index_of» hNew →
      fibers.records[(«index_of» hNew).toNat]? = some r →
      r.handle = hNew → hOld ≠ hNew →
      «fiber_record_of» fibers hOld = «free_record») ∧
    (let f0 : FiberRecords := FiberRecords.mk #[] #[] #[] 0
     let (h1, f1) := «allocate_record» f0 0x1000 0x2000 0x4000
     let (ret, f2) := «retire_record» f1 h1
     let (h2, f3) := «allocate_record» f2 0x3000 0x5000 0x4000
     ret == fiberOk &&
     «index_of» h1 == 0 && «index_of» h2 == 0 &&
     h1 == halfRange && h2 == halfRange * 2 &&
     («fiber_record_of» f3 h1).phase == phaseFree &&
     («fiber_record_of» f3 h2).handle == h2 &&
     («fiber_record_of» f3 h2).phase == phaseCreated) = true := by
  refine ⟨fun _ => rfl, ?_, by decide +kernel⟩
  intro fibers hOld hNew r hidx hget hrh hne
  have hgetOld : fibers.records[(«index_of» hOld).toNat]? = some r := by
    rw [hidx]; exact hget
  exact (null_or_unmatched_free fibers).2.2 hOld r hgetOld (by rw [hrh]; exact Ne.symm hne)

theorem parked_reads_gated (fibers : FiberRecords) (handle savedSp : UInt64) :
    ((«fiber_record_of» fibers handle).phase ≠ phaseParked →
      «fiber_phase_is_parked» fibers handle = false ∧
      «parked_stack_extent_checked» fibers handle savedSp = (0, 0) ∧
      «model_fiber_word» fibers handle wordGeneration = 0) ∧
    ((«fiber_record_of» fibers handle).phase = phaseParked →
      «fiber_phase_is_parked» fibers handle = true ∧
      «parked_stack_extent_checked» fibers handle savedSp =
        «saved_extent» («fiber_record_of» fibers handle).stack_base
          («fiber_record_of» fibers handle).stack_len savedSp) := by
  constructor
  · intro hne
    unfold phaseParked at hne
    have hbeq : ((«fiber_record_of» fibers handle).phase == (2 : UInt64)) = false :=
      beq_false_of_ne hne
    have hbne : ((«fiber_record_of» fibers handle).phase != (2 : UInt64)) = true := by
      simp [bne, hbeq]
    refine ⟨?_, ?_, ?_⟩
    · simp [«fiber_phase_is_parked», hbeq, Id.run, pure]
    · simp [«parked_stack_extent_checked», hbne, Id.run, pure]
    · unfold «model_fiber_word»
      simp only [«$block_model_fiber_word_0», wordGeneration]
      by_cases hfree : ((«fiber_record_of» fibers handle).phase == (0 : UInt64)) = true
      · simp [hfree, Id.run, pure]
      · simp [hfree, hbeq, «$block_model_fiber_word_2»,
              «$block_model_fiber_word_3», «$block_model_fiber_word_9»,
              «$block_model_fiber_word_18», «$block_model_fiber_word_21»,
              «$block_model_fiber_word_22», «$block_model_fiber_word_24»,
              «$block_model_fiber_word_25», Id.run, pure]
  · intro heq
    unfold phaseParked at heq
    have hbeq : ((«fiber_record_of» fibers handle).phase == (2 : UInt64)) = true :=
      beq_iff_eq.mpr heq
    have hbne : ((«fiber_record_of» fibers handle).phase != (2 : UInt64)) = false := by
      simp [bne, hbeq]
    refine ⟨?_, ?_⟩
    · simp [«fiber_phase_is_parked», hbeq, Id.run, pure]
    · simp [«parked_stack_extent_checked», hbne,
            «$block_parked_stack_extent_checked_2», «$block_parked_stack_extent_checked_3»,
            Id.run, pure]

private theorem record_of_set_other (fibers : FiberRecords) (h1 h2 : UInt64)
    (rec : Record) (gens : Array UInt64) (freeList : Array UInt64)
    (hdiff : («index_of» h1).toNat ≠ («index_of» h2).toNat) :
    «fiber_record_of»
      { fibers with
        records := fibers.records.setIfInBounds («index_of» h2).toNat rec
        generations := gens
        free := freeList } h1 =
    «fiber_record_of» fibers h1 := by
  have hget :
      (fibers.records.setIfInBounds («index_of» h2).toNat rec)[(«index_of» h1).toNat]? =
      fibers.records[(«index_of» h1).toNat]? := by
    simp [Array.getElem?_setIfInBounds_ne (Ne.symm hdiff)]
  unfold «fiber_record_of»
  simp only [«$block_fiber_record_of_0», hget]

theorem parked_handle_frame_invariant (fibers : FiberRecords) (h1 h2 phase gen sp : UInt64)
    (hdiff : («index_of» h1).toNat ≠ («index_of» h2).toNat) :
    «fiber_record_of» («set_record_phase» fibers h2 phase gen).2 h1 =
      «fiber_record_of» fibers h1 ∧
    «fiber_record_of» («retire_record» fibers h2).2 h1 =
      «fiber_record_of» fibers h1 ∧
    «parked_stack_extent_checked» («retire_record» fibers h2).2 h1 sp =
      «parked_stack_extent_checked» fibers h1 sp := by
  have hset : «fiber_record_of» («set_record_phase» fibers h2 phase gen).2 h1 =
      «fiber_record_of» fibers h1 := by
    unfold «set_record_phase»
    simp only [«$block_set_record_phase_0»]
    split
    · rfl
    · simp only [«$block_set_record_phase_2», «$block_set_record_phase_3», Id.run, pure]
      exact record_of_set_other fibers h1 h2 _ _ fibers.free hdiff
  have hret : «fiber_record_of» («retire_record» fibers h2).2 h1 =
      «fiber_record_of» fibers h1 := by
    unfold «retire_record»
    simp only [«$block_retire_record_0»]
    split
    · rfl
    · simp only [«$block_retire_record_2», «$block_retire_record_3», Id.run, pure]
      exact record_of_set_other fibers h1 h2 «free_record» _ _ hdiff
  refine ⟨hset, hret, ?_⟩
  simp only [«parked_stack_extent_checked», «$block_parked_stack_extent_checked_0», hret]

private noncomputable def continuationLifecycleCheck : Option Bool := do
  let f0 : FiberRecords := FiberRecords.mk #[] #[] #[] 0
  let (h, f1) := «allocate_record» f0 0x1000 0x2000 0x4000
  let t0 := «continuations_new»
  -- Created (not parked) fiber is rejected by continuation_insert.
  let (badTok, tBad) ← «continuation_insert$fuel» (m := Option) 120 t0 f1 h
  -- Park at generation 1, insert, check OK.
  let (p1, f2) := «set_record_phase» f1 h phaseParked 1
  let (tok, t1) ← «continuation_insert$fuel» (m := Option) 120 tBad f2 h
  let stOk ← «continuation_check$fuel» (m := Option) 120 t1 f2 tok
  -- Repark at generation 2: original token becomes STALE.
  let (p2, f3) := «set_record_phase» f2 h phaseParked 2
  let stStale ← «continuation_check$fuel» (m := Option) 120 t1 f3 tok
  -- Fresh token at generation 2 checks OK, then exit makes it UNKNOWN.
  let tok2 := Continuation.mk tok.fiber_id 2
  let stOk2 ← «continuation_check$fuel» (m := Option) 120 t1 f3 tok2
  let (p3, fExit) := «set_record_phase» f3 h phaseExited 2
  let stExited ← «continuation_check$fuel» (m := Option) 120 t1 fExit tok2
  -- Take consumes tok2 once; subsequent check is UNKNOWN and second take returns 0.
  let (taken1, t2) ← «continuation_take$fuel» (m := Option) 200 t1 f3 tok2
  let stAfterTake ← «continuation_check$fuel» (m := Option) 120 t2 f3 tok2
  let (taken2, _) ← «continuation_take$fuel» (m := Option) 200 t2 f3 tok2
  -- Retiring the handle also yields UNKNOWN.
  let (ret, fRet) := «retire_record» f3 h
  let stRetired ← «continuation_check$fuel» (m := Option) 120 t1 fRet tok2
  pure (
    p1 && p2 && p3 && ret == fiberOk &&
    badTok.fiber_id == 0 &&
    tok.fiber_id == 1 && tok.generation == 1 &&
    stOk == contOk &&
    stStale == contStale &&
    stOk2 == contOk &&
    stExited == contUnknown &&
    taken1 == h &&
    stAfterTake == contUnknown &&
    taken2 == 0 &&
    stRetired == contUnknown)

set_option maxRecDepth 16384 in
theorem continuation_generation_lifetime : continuationLifecycleCheck = some true := by
  decide +kernel

end Vesper.PlatformUnwindCorrespondence
