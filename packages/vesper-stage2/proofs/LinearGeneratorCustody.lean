import GeneratorIntake
import LinearExhaustionBridge
import OperationalGhostBridge
import LinearCorrespondence

/-!
Occurrence-tracking PlaceIR custody machine and generalized linear-exhaustion
theorems connecting compiled HIR/PlaceIR artifacts to
`Vesper.LinearExhaustionBridge.liveDebt_balance` and
`Vesper.LinearCorrespondence.elements_exhausted`.

Occurrence identity is derived from the compiler's own HIR `Linear` mode
metadata and a monotonic allocation counter inside the machine rather than
supplied as a trace premise.
-/

namespace Vesper.LinearGeneratorCustody

open Lean
open Vesper.Generator
open Vesper.LinearExhaustionBridge
open Vesper.LinearCorrespondence
open Vesper.Metatheory.Polymorphism (Act Mode EffSig Conf Steps IsVal)
open Vesper.OperationalGhostBridge

/-- First 1-based occurrence serial allocated to a linear value. -/
def firstOccurrenceSerial : Nat := 1

/-- Nesting depth bound for constructor patterns decoded from PlaceIR. -/
def custodyPatternDepth : Nat := 4

/-- Bit width of `u64` words in the PlaceIR custody machine. -/
def wordBits64 : Nat := 64

/-- Arity of the empty tuple representing unit. -/
def unitTupleArity : Nat := 0

/-- Arity of a binary pair tuple. -/
def pairTupleArity : Nat := 2

/-- Mode string carried by linear ADTs in `vesper emit --emit hir`. -/
def hirLinearMode : String := "Linear"

/-- Arity of serde's two-element `[tag, payload]` / `[key, value]` JSON array. -/
def jsonPairLength : Nat := 2

/-- Arity of `Seq { op: "Replace", args: [dest, value] }`. -/
def replaceArgsLength : Nat := 2

/-- Parameter and read passing modes in PlaceIR. -/
inductive Access where
  | sink
  | inArg
  | inoutArg
  deriving DecidableEq, BEq, ToExpr

/-- A local binding root with an optional sequence of field names. -/
abbrev Place := String × List String

/-- Pattern syntax decoded from PlaceIR `Bind` instructions and `Match` arms. -/
inductive Pat where
  | wild
  | bind (name : String)
  | ctor (tag : String) (fields : List (String × Pat))

/-- Call argument carrying passing mode, value register, and optional place. -/
structure CallArg where
  access : Access
  value : Nat
  place : Option Place
  deriving ToExpr

/-- Binary operations observed in compiled linear generator PlaceIR. -/
inductive BinOp where
  | lt
  | eq
  | ne
  | wrappingAdd
  | wrappingSub
  | wrappingMul
  deriving DecidableEq, ToExpr

/-- Instructions modeled by the occurrence-tracking PlaceIR custody machine. -/
inductive Instr where
  | unit
  | word (n : Nat)
  | flag (b : Bool)
  | binary (op : BinOp) (left right : Nat)
  | pair (first second : Nat)
  | data (tyName tag : String) (fields : List (String × Nat))
  | read (access : Access) (place : Place)
  | bind (pat : Pat) (value : Nat)
  | write (place : Place) (value : Nat)
  | replace (place : Place) (newVal : Nat)
  | call (callee : String) (args : List CallArg)

/-- Block terminators modeled by the custody machine. -/
inductive Exit where
  | ret (value : Nat)
  | jump (block : Nat) (args : List Nat)
  | branch (condition yes no : Nat)
  | dispatch (value : Nat) (arms : List (Pat × Nat))

/-- A single basic block of a compiled PlaceIR function. -/
structure Block where
  params : List Nat
  code : List (Nat × Instr)
  exit : Exit

/-- A compiled PlaceIR function with parameter passing modes and blocks. -/
structure Function where
  name : String
  params : List (String × Access)
  blocks : List Block

/-- A compiled program pairing HIR-derived linear ADT names with PlaceIR functions. -/
structure CustodyProgram where
  linearTypes : List String
  functions : List (String × Function)

/-! ### Part 3A: HIR + PlaceIR elaboration decoder -/

private abbrev R := Except String

private def need (ok : Bool) (msg : String) : R Unit :=
  if ok then .ok () else .error msg

private def objGet (j : Intake.J) (key : String) : R Intake.J := Intake.obj j key

private def objStr (j : Intake.J) (key : String) : R String := objGet j key >>= Intake.str

private def objNat (j : Intake.J) (key : String) : R Nat := objGet j key >>= Intake.nat

private def objArr (j : Intake.J) (key : String) : R (List Intake.J) := objGet j key >>= Intake.arr

private def enumTag (j : Intake.J) : R (String × Intake.J) := do
  match j with
  | .str s => pure (s, .null)
  | .object [(k, v)] => pure (k, v)
  | _ => throw "expected JSON string or singleton tagged object"

private def jsonPair (j : Intake.J) : R (Intake.J × Intake.J) := do
  let xs ← Intake.arr j
  match xs with
  | [a, b] => pure (a, b)
  | _ => throw s!"expected array of length {jsonPairLength}"

private def decodeAccess : String → R Access
  | "Sink" => pure .sink
  | "In" => pure .inArg
  | "Inout" => pure .inoutArg
  | other => throw s!"unsupported passing mode {other}"

private def decodePlace (j : Intake.J) : R Place := do
  match j with
  | .str root => pure (root, [])
  | .object _ =>
    let root ← objStr j "root"
    let path ← (← objArr j "path").mapM Intake.str
    pure (root, path)
  | _ => throw "expected place string or object"

private def decodeTyName (ty : Intake.J) : R String := do
  match ty with
  | .object [("Named", .array [.str name, _])] => pure name
  | _ => pure ""

private def decodePat (depth : Nat) : Intake.J → R Pat :=
  Nat.rec (motive := fun _ => Intake.J → R Pat)
    (fun _ => throw "pattern nesting exceeds custodyPatternDepth")
    (fun _ recur node => do
      let (tag, payload) ← enumTag (← objGet node "kind")
      match tag with
      | "Wild" => pure .wild
      | "Bind" => pure (.bind (← Intake.str payload))
      | "Constructor" =>
        let ctorName ← objStr payload "name"
        let fields ← (← objArr payload "fields").mapM fun entry => do
          let (fieldKey, subNode) ← jsonPair entry
          pure (← Intake.str fieldKey, ← recur subNode)
        pure (.ctor ctorName fields)
      | other => throw s!"unsupported pattern kind {other}")
    depth

private def decodeBinOp : String → R BinOp
  | "<" => pure .lt
  | "==" => pure .eq
  | "!=" => pure .ne
  | "wrapping_add" => pure .wrappingAdd
  | "wrapping_sub" => pure .wrappingSub
  | "wrapping_mul" => pure .wrappingMul
  | other => throw s!"unsupported binary operator {other}"

private def decodeArg (j : Intake.J) : R CallArg := do
  let access ← decodeAccess (← objStr j "pass")
  let value ← objNat j "value"
  let place ← match ← objGet j "place" with
    | .null => pure none
    | p => pure (some (← decodePlace p))
  pure ⟨access, value, place⟩

private def decodeInstr (depth : Nat) (row : Intake.J) : R (Nat × Instr) := do
  let dest ← objNat row "dest"
  let tyName ← decodeTyName (← objGet row "ty")
  let (tag, payload) ← enumTag (← objGet row "op")
  let instr ← match tag with
    | "Unit" | "Loop" => pure .unit
    | "Constant" =>
      let (ck, cv) ← enumTag payload
      match ck with
      | "Int" => pure (.word (← Intake.nat cv))
      | "Bool" =>
        match cv with
        | .bool b => pure (.flag b)
        | _ => throw "expected bool constant"
      | other => throw s!"unsupported constant {other}"
    | "Binary" =>
      match ← Intake.arr payload with
      | [opJ, lJ, rJ] =>
        pure (.binary (← decodeBinOp (← Intake.str opJ)) (← Intake.nat lJ) (← Intake.nat rJ))
      | _ => throw "expected binary operator triple"
    | "Tuple" =>
      match ← Intake.arr payload with
      | xs =>
        if xs.length == unitTupleArity then pure .unit
        else match xs with
          | [a, b] => pure (.pair (← Intake.nat a) (← Intake.nat b))
          | _ => throw s!"unsupported tuple arity {xs.length}"
    | "Data" =>
      let (ctorJ, fieldsJ) ← jsonPair payload
      let ctorTag ← Intake.str ctorJ
      let fields ← (← Intake.arr fieldsJ).mapM fun entry => do
        let (k, r) ← jsonPair entry
        pure (← Intake.str k, ← Intake.nat r)
      pure (.data tyName ctorTag fields)
    | "Read" =>
      let access ← decodeAccess (← objStr payload "pass")
      let root ← objStr payload "root"
      let path ← (← objArr payload "path").mapM Intake.str
      need (← objArr payload "projections").isEmpty "unsupported read projection"
      pure (.read access (root, path))
    | "Bind" =>
      pure (.bind (← decodePat depth (← objGet payload "pattern")) (← objNat payload "value"))
    | "Write" =>
      need ((← objStr payload "op") == "=") "unsupported write operator"
      pure (.write (← decodePlace (← objGet payload "place")) (← objNat payload "value"))
    | "Seq" =>
      let seqOp ← objStr payload "op"
      need (seqOp == "Replace") s!"unsupported Seq op {seqOp}"
      let args ← objArr payload "args"
      need (args.length == replaceArgsLength) "expected two arguments to Seq Replace"
      match args with
      | [dstJ, srcJ] =>
        let dst ← decodeArg dstJ
        let src ← decodeArg srcJ
        need (dst.access == .inoutArg) "Replace destination must be Inout"
        let some dstPlace := dst.place | throw "Replace destination missing place"
        pure (.replace dstPlace src.value)
      | _ => throw "expected two arguments to Seq Replace"
    | "Call" =>
      let callee ← objStr payload "callee"
      let args ← (← objArr payload "args").mapM decodeArg
      pure (.call callee args)
    | other => throw s!"unsupported PlaceIR instruction {other}"
  pure (dest, instr)

private def decodeExit (depth : Nat) (term : Intake.J) : R Exit := do
  let (tag, payload) ← enumTag term
  match tag with
  | "Return" => pure (.ret (← Intake.nat payload))
  | "Jump" =>
    let target ← objNat payload "block"
    let args ← (← objArr payload "args").mapM Intake.nat
    pure (.jump target args)
  | "Branch" =>
    pure (.branch (← objNat payload "condition") (← objNat payload "yes") (← objNat payload "no"))
  | "Match" =>
    let value ← objNat payload "value"
    let arms ← (← objArr payload "arms").mapM fun armJ => do
      let (pJ, bJ) ← jsonPair armJ
      pure (← decodePat depth pJ, ← Intake.nat bJ)
    pure (.dispatch value arms)
  | other => throw s!"unsupported terminator {other}"

private def decodeBlock (depth : Nat) (j : Intake.J) : R Block := do
  let params ← (← objArr j "params").mapM Intake.nat
  let code ← (← objArr j "instructions").mapM (decodeInstr depth)
  let exit ← decodeExit depth (← objGet j "terminator")
  pure ⟨params, code, exit⟩

private def decodeFunction (depth : Nat) (j : Intake.J) : R Function := do
  let eff ← objGet j "effects"
  need ((← objGet eff "tail") == .null) "unsupported open effect row"
  need (← objArr eff "instances").isEmpty "unsupported effect instance"
  let params ← (← objArr j "params").mapM fun p => do
    need (← objArr p "projections").isEmpty "unsupported parameter projection"
    pure (← objStr p "name", ← decodeAccess (← objStr p "pass"))
  let blocks ← (← objArr j "blocks").mapM (decodeBlock depth)
  pure ⟨← objStr j "name", params, blocks⟩

/-- Extract all ADT names declared `Linear` from unmodified `vesper emit --emit hir` JSON. -/
def decodeLinearTypes (hir : Intake.J) : R (List String) := do
  let items ← objArr hir "items"
  items.filterMapM fun item => do
    let (tag, payload) ← enumTag item
    if tag == "Adt" then
      let mode ← objStr payload "mode"
      if mode == hirLinearMode then pure (some (← objStr payload "name"))
      else pure none
    else pure none

/-- Decode `linearTypes` from HIR and selected functions from PlaceIR. -/
def decodeCustodyProgram (depth : Nat) (hir ir : Intake.J) (keep : List String) :
    R CustodyProgram := do
  let linearTypes ← decodeLinearTypes hir
  let fns ← objGet ir "functions"
  let functions ← keep.mapM fun name => do
    let body ← objGet fns name
    let actual ← objStr body "name"
    need (actual == name) s!"mismatched function name {actual}"
    pure (name, ← decodeFunction depth body)
  pure ⟨linearTypes, functions⟩

private def quotePairs (left right : Expr) (items : List (Expr × Expr)) : MetaM Expr := do
  let ty ← Meta.mkAppM ``Prod #[left, right]
  let quoted ← items.mapM fun (a, b) => Meta.mkAppM ``Prod.mk #[a, b]
  Meta.mkListLit ty quoted

private def quotePat (depth : Nat) : Pat → MetaM Expr :=
  Nat.rec (motive := fun _ => Pat → MetaM Expr)
    (fun _ => throwError "pattern exceeds custodyPatternDepth")
    (fun _ recur pat => do
      match pat with
      | .wild => pure (mkConst ``Pat.wild)
      | .bind name => pure (mkApp (mkConst ``Pat.bind) (toExpr name))
      | .ctor tag fields =>
        let pairs ← fields.mapM fun (k, p) => do pure (toExpr k, ← recur p)
        pure (mkApp2 (mkConst ``Pat.ctor) (toExpr tag)
          (← quotePairs (mkConst ``String) (mkConst ``Pat) pairs)))
    depth

private def quoteInstr (depth : Nat) : Instr → MetaM Expr
  | .unit => pure (mkConst ``Instr.unit)
  | .word n => pure (mkApp (mkConst ``Instr.word) (toExpr n))
  | .flag b => pure (mkApp (mkConst ``Instr.flag) (toExpr b))
  | .binary op l r => pure (mkApp3 (mkConst ``Instr.binary) (toExpr op) (toExpr l) (toExpr r))
  | .pair a b => pure (mkApp2 (mkConst ``Instr.pair) (toExpr a) (toExpr b))
  | .data tyName tag fields =>
    pure (mkApp3 (mkConst ``Instr.data) (toExpr tyName) (toExpr tag) (toExpr fields))
  | .read access place =>
    pure (mkApp2 (mkConst ``Instr.read) (toExpr access) (toExpr place))
  | .bind pat v => do pure (mkApp2 (mkConst ``Instr.bind) (← quotePat depth pat) (toExpr v))
  | .write place v => pure (mkApp2 (mkConst ``Instr.write) (toExpr place) (toExpr v))
  | .replace place v => pure (mkApp2 (mkConst ``Instr.replace) (toExpr place) (toExpr v))
  | .call callee args => pure (mkApp2 (mkConst ``Instr.call) (toExpr callee) (toExpr args))

private def quoteExit (depth : Nat) : Exit → MetaM Expr
  | .ret v => pure (mkApp (mkConst ``Exit.ret) (toExpr v))
  | .jump b args => pure (mkApp2 (mkConst ``Exit.jump) (toExpr b) (toExpr args))
  | .branch c y n => pure (mkApp3 (mkConst ``Exit.branch) (toExpr c) (toExpr y) (toExpr n))
  | .dispatch v arms => do
    let pairs ← arms.mapM fun (p, b) => do pure (← quotePat depth p, toExpr b)
    pure (mkApp2 (mkConst ``Exit.dispatch) (toExpr v)
      (← quotePairs (mkConst ``Pat) (mkConst ``Nat) pairs))

private def quoteBlock (depth : Nat) (b : Block) : MetaM Expr := do
  let code ← b.code.mapM fun (d, ins) => do pure (toExpr d, ← quoteInstr depth ins)
  pure (mkApp3 (mkConst ``Block.mk) (toExpr b.params)
    (← quotePairs (mkConst ``Nat) (mkConst ``Instr) code) (← quoteExit depth b.exit))

private def quoteProgram (depth : Nat) (prog : CustodyProgram) : MetaM Expr := do
  let entries ← prog.functions.mapM fun (name, fn) => do
    let blocks ← fn.blocks.mapM (quoteBlock depth)
    let quotedFn := mkApp3 (mkConst ``Function.mk) (toExpr fn.name) (toExpr fn.params)
      (← Meta.mkListLit (mkConst ``Block) blocks)
    pure (toExpr name, quotedFn)
  pure (mkApp2 (mkConst ``CustodyProgram.mk) (toExpr prog.linearTypes)
    (← quotePairs (mkConst ``String) (mkConst ``Function) entries))

open Elab Term in
elab "custodyProgram% " hirRaw:str irRaw:str "[" keep:str,* "]" : term => do
  let hir ← ofExcept (Intake.parseWire hirRaw.getString)
  let ir ← ofExcept (Intake.parseWire irRaw.getString)
  let names := keep.getElems.toList.map (·.getString)
  let prog ← ofExcept (decodeCustodyProgram custodyPatternDepth hir ir names)
  quoteProgram custodyPatternDepth prog

/-! ### Part 3A (cont.): Occurrence-tracking PlaceIR custody machine -/

/-- Runtime value carrying an optional linear occurrence serial on ADTs. -/
inductive CustodyValue where
  | word (n : UInt64)
  | flag (b : Bool)
  | unit
  | pair (first second : CustodyValue)
  | data (tyName tag : String) (serial : Option Nat) (fields : List (String × CustodyValue))

abbrev Locals := List (String × CustodyValue)
abbrev Regs := List (Nat × CustodyValue)

/-- Global custody ledger maintained across calls and blocks. -/
structure CustodyState where
  nextSerial : Nat
  live : List Nat
  trace : List FrameAction
  mintKinds : List (Nat × String)

/-- Initial empty custody state starting at `firstOccurrenceSerial`. -/
def initCustodyState : CustodyState :=
  { nextSerial := firstOccurrenceSerial, live := [], trace := [], mintKinds := [] }

/-- Execution outcome allowing a function to pause at a chosen block boundary. -/
structure PausedFrame where
  fnName : String
  blockIdx : Nat
  locals : Locals
  regs : Regs
  state : CustodyState

inductive RunOutcome where
  | returned (value : CustodyValue) (locals : Locals) (state : CustodyState)
  | paused (frame : PausedFrame)

def CustodyValue.serial? : CustodyValue → Option Nat
  | .data _ _ s _ => s
  | _ => none

def setLocal (locals : Locals) (name : String) (val : CustodyValue) : Locals :=
  (name, val) :: locals.filter (fun row => row.1 != name)

def eraseLocal (locals : Locals) (name : String) : Locals :=
  locals.filter (fun row => row.1 != name)

def setReg (regs : Regs) (reg : Nat) (val : CustodyValue) : Regs :=
  (reg, val) :: regs.filter (fun row => row.1 != reg)

def getField (val : CustodyValue) : List String → Option CustodyValue
  | [] => some val
  | k :: rest =>
    match val with
    | .data _ _ _ fields => fields.lookup k >>= fun child => getField child rest
    | _ => none

/-- Replace a nested field while preserving the serial of every enclosing `.data`. -/
def replaceFieldKeepSerial (val : CustodyValue) (path : List String)
    (replacement : CustodyValue) : Option (CustodyValue × CustodyValue) :=
  match path with
  | [] => some (replacement, val)
  | k :: rest =>
    match val with
    | .data tyName tag serial fields => do
      let oldChild ← fields.lookup k
      let (newChild, extracted) ← replaceFieldKeepSerial oldChild rest replacement
      let updated := .data tyName tag serial
        ((k, newChild) :: fields.filter (fun entry => entry.1 != k))
      pure (updated, extracted)
    | _ => none

def replacePlace (locals : Locals) (p : Place) (val : CustodyValue) :
    Option (Locals × CustodyValue) := do
  let rootVal ← locals.lookup p.1
  let (updatedRoot, extracted) ← replaceFieldKeepSerial rootVal p.2 val
  pure (setLocal locals p.1 updatedRoot, extracted)

def writePlace (locals : Locals) (p : Place) (val : CustodyValue) : Option Locals :=
  match p.2 with
  | [] => some (setLocal locals p.1 val)
  | _ => (replacePlace locals p val).map Prod.fst

/-- Mint a fresh serial if `tyName` is declared `Linear` in `prog`. -/
def mintIfLinear (prog : CustodyProgram) (st : CustodyState) (tyName : String) :
    Option Nat × CustodyState :=
  if prog.linearTypes.contains tyName then
    let id := st.nextSerial
    (some id, {
      nextSerial := id + 1
      live := id :: st.live
      trace := st.trace ++ [.mint id]
      mintKinds := st.mintKinds ++ [(id, tyName)]
    })
  else
    (none, st)

/-- Record a borrowed access without retiring the occurrence serial. -/
def recordBorrow (st : CustodyState) (optSerial : Option Nat) : Option CustodyState :=
  match optSerial with
  | none => some st
  | some id =>
    if id ∈ st.live then
      some { st with trace := st.trace ++ [.borrow id] }
    else
      none

/-- Retire a live occurrence serial on an owned constructor unpack. -/
def recordConsume (st : CustodyState) (optSerial : Option Nat) : Option CustodyState :=
  match optSerial with
  | none => some st
  | some id =>
    if id ∈ st.live then
      some { st with live := st.live.erase id, trace := st.trace ++ [.consume id] }
    else
      none

/-- Pure pattern predicate used by `Exit.dispatch` without consuming linear values. -/
def matchesPat (depth : Nat) : Pat → CustodyValue → Bool :=
  Nat.rec (motive := fun _ => Pat → CustodyValue → Bool)
    (fun _ _ => false)
    (fun _ recur pat val =>
      match pat with
      | .wild => true
      | .bind _ => true
      | .ctor tag fieldPats =>
        match val with
        | .data _ actualTag _ actualFields =>
          tag == actualTag && fieldPats.all fun (k, subPat) =>
            match actualFields.lookup k with
            | some child => recur subPat child
            | none => false
        | _ => false)
    depth

/-- Bind a pattern against a value, retiring any linear ADT occurrence unpacked by `.ctor`. -/
def bindPatCustody (depth : Nat) : Pat → CustodyValue → Locals → CustodyState →
    Option (Locals × CustodyState) :=
  Nat.rec (motive := fun _ => Pat → CustodyValue → Locals → CustodyState →
      Option (Locals × CustodyState))
    (fun _ _ _ _ => none)
    (fun _ recur pat val locals st =>
      match pat with
      | .wild => some (locals, st)
      | .bind name => some (setLocal locals name val, st)
      | .ctor tag fieldPats =>
        match val with
        | .data _ actualTag optSerial actualFields => do
          guard (tag == actualTag)
          let st1 ← recordConsume st optSerial
          fieldPats.foldlM (fun (accLoc, accSt) (k, subPat) => do
            let child ← actualFields.lookup k
            recur subPat child accLoc accSt) (locals, st1)
        | _ => none)
    depth

def evalBinary (op : BinOp) (lhs rhs : CustodyValue) : Option CustodyValue :=
  match op, lhs, rhs with
  | .lt, .word a, .word b => some (.flag (decide (a.toNat < b.toNat)))
  | .eq, .word a, .word b => some (.flag (a == b))
  | .ne, .word a, .word b => some (.flag (a != b))
  | .eq, .flag a, .flag b => some (.flag (a == b))
  | .ne, .flag a, .flag b => some (.flag (a != b))
  | .wrappingAdd, .word a, .word b => some (.word (a + b))
  | .wrappingSub, .word a, .word b => some (.word (a - b))
  | .wrappingMul, .word a, .word b => some (.word (a * b))
  | _, _, _ => none

def bindParams (params : List (String × Access)) (vals : List CustodyValue) : Option Locals :=
  if params.length == vals.length then
    some ((params.zip vals).map fun ((name, _), v) => (name, v))
  else
    none

def collectInoutWritebacks (params : List (String × Access)) (args : List CallArg)
    (calleeLocals : Locals) : Option (List (Place × CustodyValue)) :=
  match params, args with
  | [], [] => some []
  | (pName, pMode) :: ps, arg :: as => do
    let rest ← collectInoutWritebacks ps as calleeLocals
    if pMode == .inoutArg then
      let place ← arg.place
      let val ← calleeLocals.lookup pName
      pure ((place, val) :: rest)
    else
      pure rest
  | _, _ => none

def applyWritebacks (locals : Locals) (writes : List (Place × CustodyValue)) : Option Locals :=
  writes.foldlM (fun acc (place, val) => writePlace acc place val) locals

def firstMatchingArm (arms : List (Pat × Nat)) (val : CustodyValue) : Option Nat :=
  arms.findSome? fun (pat, target) =>
    if matchesPat custodyPatternDepth pat val then some target else none

/-- Execute instructions in a basic block with an explicit callee evaluator. -/
def evalInstrs (prog : CustodyProgram)
    (evalCall : String → List CustodyValue → CustodyState → Option (CustodyValue × Locals × CustodyState))
    (code : List (Nat × Instr)) (locals : Locals) (regs : Regs) (st : CustodyState) :
    Option (Locals × Regs × CustodyState) :=
  match code with
  | [] => some (locals, regs, st)
  | (dest, instr) :: rest =>
    match instr with
    | .unit => evalInstrs prog evalCall rest locals (setReg regs dest .unit) st
    | .word n => evalInstrs prog evalCall rest locals (setReg regs dest (.word (UInt64.ofNat n))) st
    | .flag b => evalInstrs prog evalCall rest locals (setReg regs dest (.flag b)) st
    | .binary op l r => do
      let lv ← regs.lookup l
      let rv ← regs.lookup r
      let out ← evalBinary op lv rv
      evalInstrs prog evalCall rest locals (setReg regs dest out) st
    | .pair a b => do
      let av ← regs.lookup a
      let bv ← regs.lookup b
      evalInstrs prog evalCall rest locals (setReg regs dest (.pair av bv)) st
    | .data tyName tag fields => do
      let fieldVals ← fields.mapM fun (k, r) => do pure (k, ← regs.lookup r)
      let (serial, st1) := mintIfLinear prog st tyName
      evalInstrs prog evalCall rest locals (setReg regs dest (.data tyName tag serial fieldVals)) st1
    | .read access (root, path) => do
      let rootVal ← locals.lookup root
      let subVal ← getField rootVal path
      if access == .sink then
        let locals1 := if path.isEmpty && subVal.serial?.isSome then eraseLocal locals root else locals
        evalInstrs prog evalCall rest locals1 (setReg regs dest subVal) st
      else
        let st1 ← recordBorrow st rootVal.serial?
        evalInstrs prog evalCall rest locals (setReg regs dest subVal) st1
    | .bind pat reg => do
      let v ← regs.lookup reg
      let (locals1, st1) ← bindPatCustody custodyPatternDepth pat v locals st
      evalInstrs prog evalCall rest locals1 (setReg regs dest .unit) st1
    | .write place reg => do
      let v ← regs.lookup reg
      let locals1 ← writePlace locals place v
      evalInstrs prog evalCall rest locals1 (setReg regs dest .unit) st
    | .replace place newReg => do
      let newVal ← regs.lookup newReg
      let (locals1, oldVal) ← replacePlace locals place newVal
      evalInstrs prog evalCall rest locals1 (setReg regs dest oldVal) st
    | .call callee args => do
      let calleeFn ← prog.functions.lookup callee
      let argVals ← args.mapM fun a => regs.lookup a.value
      let (retVal, calleeLocals, st1) ← evalCall callee argVals st
      let writes ← collectInoutWritebacks calleeFn.params args calleeLocals
      let locals1 ← applyWritebacks locals writes
      evalInstrs prog evalCall rest locals1 (setReg regs dest retVal) st1

/-- Bounded big-step PlaceIR executor with optional block-entry checkpointing. -/
def evalFrom (prog : CustodyProgram) (stopAt : Option (String × Nat)) :
    Nat → String → Nat → Locals → Regs → CustodyState → Option RunOutcome
  | 0, _, _, _, _, _ => none
  | fuel + 1, fnName, blockIdx, locals, regs, st => do
    let fn ← prog.functions.lookup fnName
    let blk ← fn.blocks[blockIdx]?
    let evalCall (callee : String) (args : List CustodyValue) (callSt : CustodyState) :
        Option (CustodyValue × Locals × CustodyState) := do
      let calleeFn ← prog.functions.lookup callee
      let cLocals ← bindParams calleeFn.params args
      match evalFrom prog none fuel callee 0 cLocals [] callSt with
      | some (.returned v outLocals outSt) => some (v, outLocals, outSt)
      | _ => none
    let (locals1, regs1, st1) ← evalInstrs prog evalCall blk.code locals regs st
    let jumpTo (target : Nat) (args : List Nat) : Option RunOutcome := do
      let nextBlk ← fn.blocks[target]?
      guard (nextBlk.params.length == args.length)
      let argVals ← args.mapM fun r => regs1.lookup r
      let regs2 := (nextBlk.params.zip argVals).foldl (fun acc (p, v) => setReg acc p v) regs1
      if stopAt == some (fnName, target) then
        some (.paused ⟨fnName, target, locals1, regs2, st1⟩)
      else
        evalFrom prog stopAt fuel fnName target locals1 regs2 st1
    match blk.exit with
    | .ret reg => do
      let v ← regs1.lookup reg
      some (.returned v locals1 st1)
    | .jump target args => jumpTo target args
    | .branch cond yes no => do
      let cv ← regs1.lookup cond
      match cv with
      | .flag true => jumpTo yes []
      | .flag false => jumpTo no []
      | _ => none
    | .dispatch reg arms => do
      let v ← regs1.lookup reg
      let target ← firstMatchingArm arms v
      jumpTo target []

/-- Run a function from initial empty custody state. -/
def evalEntry (prog : CustodyProgram) (fuel : Nat) (entry : String)
    (stopAt : Option (String × Nat) := none) : Option RunOutcome := do
  let fn ← prog.functions.lookup entry
  guard fn.params.isEmpty
  evalFrom prog stopAt fuel entry 0 [] [] initCustodyState

/-- Resume execution from a paused frame to completion. -/
def resumeFrame (prog : CustodyProgram) (fuel : Nat) (frame : PausedFrame) :
    Option (CustodyValue × Locals × CustodyState) :=
  match evalFrom prog none fuel frame.fnName frame.blockIdx frame.locals frame.regs frame.state with
  | some (.returned v l st) => some (v, l, st)
  | _ => none

/-! ### Symbolic soundness of the occurrence-tracking custody machine -/

/-- Well-formedness invariant on occurrence serials and live debt. -/
structure CustodyInv (st : CustodyState) : Prop where
  liveNodup : st.live.Nodup
  liveLtNext : ∀ id ∈ st.live, id < st.nextSerial
  mintsNodup : (st.mintKinds.map Prod.fst).Nodup
  mintsLtNext : ∀ id ∈ st.mintKinds.map Prod.fst, id < st.nextSerial

/-- Relation asserting `st'` extends `st` by a trace delta preserving
    uniqueness, monotonicity, fresh mint ranges, and `liveDebt`. -/
def CustodyExtends (st st' : CustodyState) : Prop :=
  CustodyInv st' ∧
  st.nextSerial ≤ st'.nextSerial ∧
  ∃ delta,
    st'.trace = st.trace ++ delta ∧
    liveDebt st.live delta = some st'.live ∧
    (∀ id ∈ st'.mintKinds.map Prod.fst,
      id ∈ st.mintKinds.map Prod.fst ∨ (st.nextSerial ≤ id ∧ id < st'.nextSerial)) ∧
    (∀ r, (frameToActs delta).count (.mint r) =
      (st'.mintKinds.map Prod.fst).count r - (st.mintKinds.map Prod.fst).count r) ∧
    (∀ p, p ∈ st.mintKinds → p ∈ st'.mintKinds)

theorem initCustodyState_inv : CustodyInv initCustodyState := by
  refine ⟨List.nodup_nil, ?_, List.nodup_nil, ?_⟩ <;> simp [initCustodyState]

theorem custodyExtends_refl (st : CustodyState) (inv : CustodyInv st) :
    CustodyExtends st st := by
  refine ⟨inv, Nat.le_refl _, [], by simp, by simp [liveDebt], ?_, ?_, fun _ h => h⟩
  · intro id h; exact .inl h
  · intro r; simp [frameToActs]

private theorem frameToActs_mint_count_append (xs ys : List FrameAction) (r : Nat) :
    (frameToActs (xs ++ ys)).count (.mint r) =
      (frameToActs xs).count (.mint r) + (frameToActs ys).count (.mint r) := by
  induction xs with
  | nil => simp [frameToActs]
  | cons a rest ih =>
    cases a with
    | containerMint ids =>
      simp only [List.cons_append, frameToActs, List.count_append] at ih ⊢
      omega
    | _ =>
      simp only [List.cons_append, frameToActs, List.count_cons] at ih ⊢
      omega

theorem custodyExtends_trans {a b c : CustodyState} (invA : CustodyInv a)
    (ab : CustodyExtends a b) (bc : CustodyExtends b c) :
    CustodyExtends a c := by
  obtain ⟨invB, leAB, d1, trAB, debtAB, rngAB, cntAB, subAB⟩ := ab
  obtain ⟨invC, leBC, d2, trBC, debtBC, rngBC, cntBC, subBC⟩ := bc
  refine ⟨invC, Nat.le_trans leAB leBC, d1 ++ d2, ?_, ?_, ?_, ?_, fun p hp => subBC p (subAB p hp)⟩
  · rw [trBC, trAB, List.append_assoc]
  · rw [liveDebt_append, debtAB, Option.bind_some, debtBC]
  · intro id hc
    rcases rngBC id hc with hb | ⟨lo, hi⟩
    · rcases rngAB id hb with ha | ⟨lo, hi⟩
      · exact .inl ha
      · exact .inr ⟨lo, Nat.lt_of_lt_of_le hi leBC⟩
    · exact .inr ⟨Nat.le_trans leAB lo, hi⟩
  · intro r
    have mono (x y : CustodyState) (invX : CustodyInv x)
        (subXY : ∀ p, p ∈ x.mintKinds → p ∈ y.mintKinds) :
        (x.mintKinds.map Prod.fst).count r ≤ (y.mintKinds.map Prod.fst).count r := by
      by_cases h : r ∈ x.mintKinds.map Prod.fst
      · obtain ⟨⟨k, t⟩, hm, hk⟩ := List.mem_map.mp h
        have hky : r ∈ y.mintKinds.map Prod.fst := List.mem_map.mpr ⟨(k, t), subXY _ hm, hk⟩
        rw [List.nodup_iff_count_of_mem.mp invX.mintsNodup r h]
        exact List.count_pos_iff.mpr hky
      · rw [List.count_eq_zero.mpr h]; exact Nat.zero_le _
    have h1 := mono a b invA subAB
    have h2 := mono b c invB subBC
    rw [frameToActs_mint_count_append, cntAB r, cntBC r]
    omega

theorem mintIfLinear_extends (prog : CustodyProgram) (st : CustodyState)
    (inv : CustodyInv st) (tyName : String) :
    CustodyExtends st (mintIfLinear prog st tyName).2 := by
  unfold mintIfLinear
  split
  · next _ =>
    dsimp only
    have notLive : st.nextSerial ∉ st.live := fun h =>
      Nat.lt_irrefl _ (inv.liveLtNext st.nextSerial h)
    have notMint : st.nextSerial ∉ st.mintKinds.map Prod.fst := fun h =>
      Nat.lt_irrefl _ (inv.mintsLtNext st.nextSerial h)
    refine ⟨?_, Nat.le_succ _, [.mint st.nextSerial], rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨List.nodup_cons.mpr ⟨notLive, inv.liveNodup⟩, ?_, ?_, ?_⟩
      · intro id hid
        rcases List.mem_cons.mp hid with rfl | old
        · exact Nat.lt_succ_self _
        · exact Nat.lt_trans (inv.liveLtNext id old) (Nat.lt_succ_self _)
      · rw [List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨inv.mintsNodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun x hx y hy => by simp at hy; subst y; intro eq; subst x; exact notMint hx⟩
      · intro id hid
        rw [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hid
        rcases hid with old | rfl
        · exact Nat.lt_trans (inv.mintsLtNext id old) (Nat.lt_succ_self _)
        · exact Nat.lt_succ_self _
    · simp [liveDebt, notLive]
    · intro id hid
      rw [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hid
      rcases hid with old | rfl
      · exact .inl old
      · exact .inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · intro r
      rw [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_singleton]
      by_cases eq : st.nextSerial = r <;> simp [frameToActs, eq]
    · intro p hp; exact List.mem_append_left _ hp
  · exact custodyExtends_refl st inv

theorem recordBorrow_extends (st : CustodyState) (inv : CustodyInv st)
    (optSerial : Option Nat) (st' : CustodyState)
    (h : recordBorrow st optSerial = some st') :
    CustodyExtends st st' := by
  cases optSerial with
  | none =>
    simp [recordBorrow] at h; subst h; exact custodyExtends_refl st inv
  | some id =>
    simp only [recordBorrow] at h
    by_cases mem : id ∈ st.live
    · rw [ite_eq_left mem] at h
      have hst : st' = { st with trace := st.trace ++ [.borrow id] } := (Option.some.inj h).symm
      rw [hst]
      refine ⟨⟨inv.liveNodup, inv.liveLtNext, inv.mintsNodup, inv.mintsLtNext⟩,
        Nat.le_refl _, [.borrow id], rfl, by simp [liveDebt, mem], ?_, ?_, fun _ h => h⟩
      · intro x hx; exact .inl hx
      · intro r; simp [frameToActs]
    · rw [ite_eq_right mem] at h; cases h

theorem recordConsume_extends (st : CustodyState) (inv : CustodyInv st)
    (optSerial : Option Nat) (st' : CustodyState)
    (h : recordConsume st optSerial = some st') :
    CustodyExtends st st' := by
  cases optSerial with
  | none =>
    simp [recordConsume] at h; subst h; exact custodyExtends_refl st inv
  | some id =>
    simp only [recordConsume] at h
    by_cases mem : id ∈ st.live
    · rw [ite_eq_left mem] at h
      have hst : st' = { st with live := st.live.erase id, trace := st.trace ++ [.consume id] } :=
        (Option.some.inj h).symm
      rw [hst]
      refine ⟨?_, Nat.le_refl _, [.consume id], rfl, by simp [liveDebt, mem], ?_, ?_, fun _ h => h⟩
      · refine ⟨inv.liveNodup.erase id, ?_, inv.mintsNodup, inv.mintsLtNext⟩
        intro x hx; exact inv.liveLtNext x (List.mem_of_mem_erase hx)
      · intro x hx; exact .inl hx
      · intro r; simp [frameToActs]
    · rw [ite_eq_right mem] at h; cases h

theorem bindPatCustody_extends (depth : Nat) (pat : Pat) (val : CustodyValue)
    (locals : Locals) (st : CustodyState) (inv : CustodyInv st)
    (locals' : Locals) (st' : CustodyState)
    (h : bindPatCustody depth pat val locals st = some (locals', st')) :
    CustodyExtends st st' := by
  induction depth generalizing pat val locals st locals' st' with
  | zero => simp [bindPatCustody] at h
  | succ d ih =>
    unfold bindPatCustody at h
    cases pat with
    | wild => simp at h; obtain ⟨_, rfl⟩ := h; exact custodyExtends_refl st inv
    | bind name => simp at h; obtain ⟨_, rfl⟩ := h; exact custodyExtends_refl st inv
    | ctor tag fieldPats =>
      cases val with
      | data tyName actualTag optSerial actualFields =>
        by_cases heq : (tag == actualTag) = true
        · simp only [heq, guard, ite_true, Pure.pure, Bind.bind, Option.bind_some,
            Option.bind_eq_some_iff] at h
          obtain ⟨st1, hCons, hFold⟩ := h
          have ext1 : CustodyExtends st st1 := recordConsume_extends st inv optSerial st1 hCons
          have foldExt : ∀ (ps : List (String × Pat)) (l0 : Locals) (s0 : CustodyState)
              (l1 : Locals) (s1 : CustodyState),
              CustodyInv s0 →
              ps.foldlM (m := Option) (fun acc entry =>
                match actualFields.lookup entry.1 with
                | none => none
                | some child => bindPatCustody d entry.2 child acc.1 acc.2) (l0, s0) =
                some (l1, s1) →
              CustodyExtends s0 s1 := by
            intro ps
            induction ps with
            | nil =>
              intro l0 s0 l1 s1 inv0 hf; simp at hf; obtain ⟨_, rfl⟩ := hf
              exact custodyExtends_refl s0 inv0
            | cons pair rest ihp =>
              intro l0 s0 l1 s1 inv0 hf
              rcases pair with ⟨k, subPat⟩
              simp only [List.foldlM_cons, Bind.bind, Option.bind_eq_some_iff] at hf
              obtain ⟨⟨lm, sm⟩, hstep, hrest⟩ := hf
              cases hlook : actualFields.lookup k with
              | none => simp [hlook] at hstep
              | some child =>
                rw [hlook] at hstep
                have eStep := ih subPat child l0 s0 inv0 lm sm hstep
                have eRest := ihp lm sm l1 s1 eStep.1 hrest
                exact custodyExtends_trans inv0 eStep eRest
          have hFold' : fieldPats.foldlM (m := Option) (fun acc entry =>
              match actualFields.lookup entry.1 with
              | none => none
              | some child => bindPatCustody d entry.2 child acc.1 acc.2) (locals, st1) =
              some (locals', st') := by
            have heqFn : (fun (acc : Locals × CustodyState) (entry : String × Pat) =>
                Option.bind (actualFields.lookup entry.1) fun child =>
                  bindPatCustody d entry.2 child acc.1 acc.2) =
              (fun acc entry => match actualFields.lookup entry.1 with
                | none => none
                | some child => bindPatCustody d entry.2 child acc.1 acc.2) := by
              funext acc entry; cases actualFields.lookup entry.1 <;> rfl
            rw [← heqFn]
            exact hFold
          exact custodyExtends_trans inv ext1 (foldExt fieldPats locals st1 locals' st' ext1.1 hFold')
        · simp only [heq, guard, Bool.false_eq_true, ite_false, Bind.bind] at h
          cases h
      | _ => simp at h

private theorem evalInstrs_extends (prog : CustodyProgram)
    (evalCall : String → List CustodyValue → CustodyState →
      Option (CustodyValue × Locals × CustodyState))
    (callSound : ∀ callee args s0 v l1 s1,
      CustodyInv s0 → evalCall callee args s0 = some (v, l1, s1) → CustodyExtends s0 s1)
    (code : List (Nat × Instr)) (locals : Locals) (regs : Regs) (st : CustodyState)
    (inv : CustodyInv st) (locals' : Locals) (regs' : Regs) (st' : CustodyState)
    (h : evalInstrs prog evalCall code locals regs st = some (locals', regs', st')) :
    CustodyExtends st st' := by
  induction code generalizing locals regs st locals' regs' st' with
  | nil => simp [evalInstrs] at h; obtain ⟨_, _, rfl⟩ := h; exact custodyExtends_refl st inv
  | cons pair rest ih =>
    rcases pair with ⟨dest, instr⟩
    unfold evalInstrs at h
    cases instr with
    | unit | word _ | flag _ => exact ih _ _ _ inv _ _ _ h
    | binary _ _ _ =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, hrest⟩ := h
      exact ih _ _ _ inv _ _ _ hrest
    | pair _ _ =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, hrest⟩ := h
      exact ih _ _ _ inv _ _ _ hrest
    | data tyName tag fields =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨fvals, _, hrest⟩ := h
      have ext1 := mintIfLinear_extends prog st inv tyName
      exact custodyExtends_trans inv ext1 (ih _ _ _ ext1.1 _ _ _ hrest)
    | read access place =>
      rcases place with ⟨root, path⟩
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨rv, _, sv, _, hrest⟩ := h
      split at hrest
      · exact ih _ _ _ inv _ _ _ hrest
      · simp only [Option.bind_eq_some_iff] at hrest
        obtain ⟨st1, hbor, hrest'⟩ := hrest
        have ext1 := recordBorrow_extends st inv rv.serial? st1 hbor
        exact custodyExtends_trans inv ext1 (ih _ _ _ ext1.1 _ _ _ hrest')
    | bind pat reg =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, ⟨l1, st1⟩, hb, hrest⟩ := h
      have ext1 := bindPatCustody_extends custodyPatternDepth pat v locals st inv l1 st1 hb
      exact custodyExtends_trans inv ext1 (ih _ _ _ ext1.1 _ _ _ hrest)
    | write _ _ =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, hrest⟩ := h
      exact ih _ _ _ inv _ _ _ hrest
    | replace _ _ =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨_, _⟩, _, hrest⟩ := h
      exact ih _ _ _ inv _ _ _ hrest
    | call callee args =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, ⟨rv, cl, st1⟩, hcall, _, _, _, _, hrest⟩ := h
      have ext1 := callSound callee _ st rv cl st1 inv hcall
      exact custodyExtends_trans inv ext1 (ih _ _ _ ext1.1 _ _ _ hrest)

/-- Extract the post-execution custody state from either outcome. -/
def RunOutcome.state : RunOutcome → CustodyState
  | .returned _ _ st => st
  | .paused f => f.state

/-- Symbolic soundness for any compiled `CustodyProgram`: every successful
    execution step from a valid state extends `liveDebt`, preserves `Nodup`
    live and minted serials, and only mints fresh serials in `[nextSerial, nextSerial')`. -/
theorem evalFrom_extends (prog : CustodyProgram) (stopAt : Option (String × Nat))
    (fuel : Nat) (fnName : String) (blockIdx : Nat)
    (locals : Locals) (regs : Regs) (st : CustodyState)
    (inv : CustodyInv st) (out : RunOutcome)
    (h : evalFrom prog stopAt fuel fnName blockIdx locals regs st = some out) :
    CustodyExtends st out.state := by
  induction fuel generalizing stopAt fnName blockIdx locals regs st out with
  | zero => simp [evalFrom] at h
  | succ f ih =>
    unfold evalFrom at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨fn, _, blk, _, ⟨l1, r1, st1⟩, hinstr, hterm⟩ := h
    have callSound : ∀ callee args s0 v lOut sOut,
        CustodyInv s0 →
        (do
          let calleeFn ← prog.functions.lookup callee
          let cLocals ← bindParams calleeFn.params args
          match evalFrom prog none f callee 0 cLocals [] s0 with
          | some (.returned rv outLocals outSt) => some (rv, outLocals, outSt)
          | _ => none) = some (v, lOut, sOut) →
        CustodyExtends s0 sOut := by
      intro callee args s0 v lOut sOut inv0 hc
      simp only [Bind.bind, Option.bind_eq_some_iff] at hc
      obtain ⟨calleeFn, _, cLocals, _, hrun⟩ := hc
      cases hr : evalFrom prog none f callee 0 cLocals [] s0 with
      | none => rw [hr] at hrun; cases hrun
      | some o =>
        cases o with
        | paused _ => rw [hr] at hrun; cases hrun
        | returned rv ol ost =>
          rw [hr] at hrun
          cases hrun
          exact ih none callee 0 cLocals [] s0 inv0 (.returned v lOut sOut) hr
    have ext1 := evalInstrs_extends prog _ callSound blk.code locals regs st inv l1 r1 st1 hinstr
    have jumpSound : ∀ (target : Nat) (args : List Nat),
        (do
          let nextBlk ← fn.blocks[target]?
          guard (nextBlk.params.length == args.length)
          let argVals ← args.mapM fun r => r1.lookup r
          let r2 := (nextBlk.params.zip argVals).foldl (fun acc (p, v) => setReg acc p v) r1
          if stopAt == some (fnName, target) then
            some (.paused ⟨fnName, target, l1, r2, st1⟩)
          else
            evalFrom prog stopAt f fnName target l1 r2 st1) = some out →
        CustodyExtends st out.state := by
      intro target args hj
      simp only [Bind.bind, Option.bind_eq_some_iff, guard] at hj
      obtain ⟨nextBlk, _, hguard⟩ := hj
      by_cases hlen : (nextBlk.params.length == args.length) = true
      · simp only [hlen, ite_true, Pure.pure] at hguard
        obtain ⟨_, _, argVals, _, hbranch⟩ := hguard
        split at hbranch
        · cases hbranch; exact ext1
        · exact custodyExtends_trans inv ext1 (ih stopAt fnName target l1 _ st1 ext1.1 out hbranch)
      · simp only [hlen, Bool.false_eq_true, ite_false] at hguard
        obtain ⟨_, hfail, _⟩ := hguard
        cases hfail
    cases hexit : blk.exit with
    | ret reg =>
      rw [hexit] at hterm
      simp only [Option.bind_eq_some_iff] at hterm
      obtain ⟨v, _, hret⟩ := hterm
      cases hret; exact ext1
    | jump target args => rw [hexit] at hterm; exact jumpSound target args hterm
    | branch cond yes no =>
      rw [hexit] at hterm
      simp only [Option.bind_eq_some_iff] at hterm
      obtain ⟨cv, _, hb⟩ := hterm
      cases cv with
      | flag b => cases b <;> exact jumpSound _ [] hb
      | _ => cases hb
    | dispatch reg arms =>
      rw [hexit] at hterm
      simp only [Option.bind_eq_some_iff] at hterm
      obtain ⟨v, _, target, _, hj⟩ := hterm
      exact jumpSound target [] (by simpa [Bind.bind, Option.bind_eq_some_iff] using hj)

/-- When an entry run finishes with empty live debt, its compiler-derived
    trace satisfies `FrameChecked`, every minted serial is pairwise distinct,
    and `Vesper.LinearExhaustionBridge.liveDebt_balance` + `frame_once`
    guarantee exact-once consumption for every derived occurrence serial. -/
theorem compiled_program_exhausted_once (prog : CustodyProgram) (fuel : Nat)
    (entry : String) (v : CustodyValue) (locals : Locals) (st : CustodyState)
    (ran : evalEntry prog fuel entry none = some (.returned v locals st))
    (empty : st.live = []) :
    FrameChecked st.trace ∧
    (st.mintKinds.map Prod.fst).Nodup ∧
    (∀ r, (frameToActs st.trace).count (.mint r) = (frameToActs st.trace).count (.consume r)) ∧
    (∀ id ∈ st.mintKinds.map Prod.fst,
      (frameToActs st.trace).count (.mint id) = 1 ∧
      (frameToActs st.trace).count (.consume id) = 1) := by
  unfold evalEntry at ran
  simp only [Bind.bind, Option.bind_eq_some_iff, guard] at ran
  obtain ⟨fn, _, hrun⟩ := ran
  by_cases hemp : fn.params.isEmpty = true
  · simp only [hemp, ite_true, Pure.pure] at hrun
    obtain ⟨_, _, hrun'⟩ := hrun
    obtain ⟨inv, _, delta, htr, hdebt, _, hcnt, _⟩ :=
      evalFrom_extends prog none fuel entry 0 [] [] initCustodyState initCustodyState_inv
        (.returned v locals st) hrun'
    change st.trace = [] ++ delta at htr
    change liveDebt [] delta = some st.live at hdebt
    rw [List.nil_append] at htr
    rw [empty] at hdebt
    rw [htr]
    have hchecked : FrameChecked delta := hdebt
    refine ⟨hchecked, inv.mintsNodup, fun r => frame_balance hchecked r, ?_⟩
    intro id hmem
    have hmint : (frameToActs delta).count (.mint id) = 1 := by
      have hc := hcnt id
      change (frameToActs delta).count (.mint id) =
        (st.mintKinds.map Prod.fst).count id - ([].map Prod.fst).count id at hc
      simp only [List.map_nil, List.count_nil, Nat.sub_zero] at hc
      rw [hc]
      exact List.nodup_iff_count_of_mem.mp inv.mintsNodup id hmem
    exact ⟨hmint, frame_once hchecked hmint⟩
  · simp only [hemp, Bool.false_eq_true, ite_false] at hrun
    obtain ⟨_, hfail, _⟩ := hrun
    cases hfail

/-- Bridge from `liveDebt` (on any registered post-mint custody schedule)
    to `Vesper.LinearCorrespondence.elements_exhausted` via `element_scan_exact`. -/
theorem post_mint_elements_exhausted_bridge {ids : List Nat} (distinct : ids.Nodup)
    (postTrace : List FrameAction) (known : ∀ a ∈ postTrace, registered ids a)
    (settled : liveDebt ids postTrace = some []) :
    FrameChecked (.containerMint ids :: postTrace) ∧
    (∀ i ∈ ids, (frameToActs postTrace).count (.consume i) = 1) ∧
    ∀ pre a post, postTrace = pre ++ a :: post →
      (a = .latentEffect true ∨ a = .abort ∨ a = .returnVal) →
      liveDebt ids pre = some [] := by
  have scanned : ∀ i ∈ ids, elementScan i liveWord postTrace = true := by
    have hall := (element_scan_exact (List.Subset.refl ids) distinct postTrace known).mpr settled
    intro i mem
    simpa [elementWord, mem] using hall i mem
  exact elements_exhausted distinct postTrace known scanned

/-! ### Part 3B: Generalization 1 — Finite `n`-yield streams across borrowed `break` + owned resumption -/

/-- Custody trace of polling a borrowed `inout` cursor for a list of yielded items. -/
def borrowedPrefixTrace (cursorId : Nat) : List Nat → List FrameAction
  | [] => []
  | item :: rest =>
    [.borrow cursorId, .mint item, .consume item] ++ borrowedPrefixTrace cursorId rest

/-- Custody trace of resuming an owned cursor through remaining items and retiring it via `$generator_exhaust`. -/
def ownedResumptionTrace (cursorId : Nat) : List Nat → List FrameAction
  | [] => [.borrow cursorId, .consume cursorId]
  | item :: rest =>
    [.borrow cursorId, .mint item, .consume item] ++ ownedResumptionTrace cursorId rest

/-- Post-mint registered schedule for a generator cursor and its yielded items. -/
def generatorRegisteredTrace (cursorId : Nat) (taken remaining : List Nat) : List FrameAction :=
  (taken ++ remaining).flatMap (fun item => [.borrow cursorId, .consume item]) ++
    [.borrow cursorId, .consume cursorId]

private theorem borrowedPrefixTrace_liveDebt (cursorId : Nat) (taken debt : List Nat)
    (cursorLive : cursorId ∈ debt) (disjoint : ∀ id ∈ taken, id ∉ debt)
    (unique : taken.Nodup) :
    liveDebt debt (borrowedPrefixTrace cursorId taken) = some debt := by
  induction taken generalizing debt with
  | nil => simp [borrowedPrefixTrace, liveDebt]
  | cons item rest ih =>
    have notDebt : item ∉ debt := disjoint item (by simp)
    have restDisjoint : ∀ id ∈ rest, id ∉ debt := fun id hm => disjoint id (by simp [hm])
    have restNodup : rest.Nodup := (List.nodup_cons.mp unique).2
    have eraseSelf : (item :: debt).erase item = debt := List.erase_cons_head item debt
    simp only [borrowedPrefixTrace, liveDebt_append, liveDebt, cursorLive, notDebt,
      ↓reduceIte, List.mem_cons_self, eraseSelf, Option.bind_some]
    exact ih debt cursorLive restDisjoint restNodup

private theorem ownedResumptionTrace_liveDebt (cursorId : Nat) (remaining debt : List Nat)
    (cursorLive : cursorId ∈ debt) (disjoint : ∀ id ∈ remaining, id ∉ debt)
    (unique : remaining.Nodup) :
    liveDebt debt (ownedResumptionTrace cursorId remaining) = some (debt.erase cursorId) := by
  induction remaining generalizing debt with
  | nil => simp [ownedResumptionTrace, liveDebt, cursorLive]
  | cons item rest ih =>
    have notDebt : item ∉ debt := disjoint item (by simp)
    have restDisjoint : ∀ id ∈ rest, id ∉ debt := fun id hm => disjoint id (by simp [hm])
    have restNodup : rest.Nodup := (List.nodup_cons.mp unique).2
    have eraseSelf : (item :: debt).erase item = debt := List.erase_cons_head item debt
    simp only [ownedResumptionTrace, liveDebt_append, liveDebt, cursorLive, notDebt,
      ↓reduceIte, List.mem_cons_self, eraseSelf, Option.bind_some]
    exact ih debt cursorLive restDisjoint restNodup

/-- Borrowed `break` after `k` items leaves `cursorId` and all pre-minted
    captures live in `liveDebt` while every yielded item in `itemIds.take k` is consumed once. -/
theorem borrowed_break_leaves_cursor_live (cursorId : Nat) (captures itemIds : List Nat)
    (k : Nat) (distinct : (cursorId :: (captures ++ itemIds)).Nodup) :
    let init := (.mint cursorId :: captures.map FrameAction.mint)
    let prefixTrace := init ++ borrowedPrefixTrace cursorId (itemIds.take k)
    liveDebt [] prefixTrace = some (captures.reverse ++ [cursorId]) := by
  intro init prefixTrace
  have hcurNotCap : cursorId ∉ captures := by
    intro h; exact (List.nodup_cons.mp distinct).1 (List.mem_append_left _ h)
  have hcapNodup : captures.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp distinct).2).1
  have hitemNodup : itemIds.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp distinct).2).2.1
  have hcapDisjItem : ∀ c ∈ captures, ∀ i ∈ itemIds, c ≠ i :=
    (List.nodup_append.mp (List.nodup_cons.mp distinct).2).2.2
  have hmintCaps : ∀ (cs : List Nat) (debt : List Nat), cs.Nodup → (∀ c ∈ cs, c ∉ debt) →
      liveDebt debt (cs.map FrameAction.mint) = some (cs.reverse ++ debt) := by
    intro cs
    induction cs with
    | nil => intro debt _ _; simp [liveDebt]
    | cons c rest ih =>
      intro debt hnd hdisj
      have hnot : c ∉ debt := hdisj c (by simp)
      have htail : ∀ x ∈ rest, x ∉ c :: debt := by
        intro x hx hm
        rcases List.mem_cons.mp hm with rfl | hd
        · exact (List.nodup_cons.mp hnd).1 hx
        · exact hdisj x (by simp [hx]) hd
      simp only [List.map_cons, liveDebt, hnot, ↓reduceIte,
        ih (c :: debt) (List.nodup_cons.mp hnd).2 htail, List.reverse_cons, List.append_assoc,
        List.singleton_append]
  have hinit : liveDebt [] init = some (captures.reverse ++ [cursorId]) := by
    simp only [init, liveDebt, List.not_mem_nil, ↓reduceIte]
    exact hmintCaps captures [cursorId] hcapNodup (fun c hc hm => by
      simp at hm; subst hm; exact hcurNotCap hc)
  have hdisjTake : ∀ id ∈ itemIds.take k, id ∉ captures.reverse ++ [cursorId] := by
    intro id hid hm
    have hidItem : id ∈ itemIds := List.mem_of_mem_take hid
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hm
    rcases hm with hcap | rfl
    · exact hcapDisjItem id hcap id hidItem rfl
    · exact (List.nodup_cons.mp distinct).1 (List.mem_append_right _ hidItem)
  rw [show prefixTrace = init ++ borrowedPrefixTrace cursorId (itemIds.take k) from rfl,
    liveDebt_append, hinit, Option.bind_some]
  exact borrowedPrefixTrace_liveDebt cursorId (itemIds.take k) (captures.reverse ++ [cursorId])
    (by simp) hdisjTake (hitemNodup.take)

/-- Owned resumption after borrowed `break` consumes all remaining `n - k` items,
    all captured obligations, and retires `cursorId`, satisfying `FrameChecked`,
    `liveDebt_balance`, and `elements_exhausted`. -/
theorem owned_resumption_retires_cursor_and_remaining (cursorId : Nat)
    (captures itemIds : List Nat) (k : Nat)
    (distinct : (cursorId :: (captures ++ itemIds)).Nodup) :
    let fullTrace :=
      (.mint cursorId :: captures.map FrameAction.mint) ++
      borrowedPrefixTrace cursorId (itemIds.take k) ++
      ownedResumptionTrace cursorId (itemIds.drop k) ++
      captures.map FrameAction.consume
    FrameChecked fullTrace ∧
    (∀ r, (frameToActs fullTrace).count (.mint r) = (frameToActs fullTrace).count (.consume r)) := by
  intro fullTrace
  have hprefix := borrowed_break_leaves_cursor_live cursorId captures itemIds k distinct
  have hitemNodup : itemIds.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp distinct).2).2.1
  have hcapNodup : captures.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp distinct).2).1
  have hcapDisjItem : ∀ c ∈ captures, ∀ i ∈ itemIds, c ≠ i :=
    (List.nodup_append.mp (List.nodup_cons.mp distinct).2).2.2
  have hcurNotCap : cursorId ∉ captures := fun h =>
    (List.nodup_cons.mp distinct).1 (List.mem_append_left _ h)
  have hdisjDrop : ∀ id ∈ itemIds.drop k, id ∉ captures.reverse ++ [cursorId] := by
    intro id hid hm
    have hidItem : id ∈ itemIds := List.mem_of_mem_drop hid
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hm
    rcases hm with hcap | rfl
    · exact hcapDisjItem id hcap id hidItem rfl
    · exact (List.nodup_cons.mp distinct).1 (List.mem_append_right _ hidItem)
  have hdrain : ∀ (cs : List Nat), cs.Nodup →
      liveDebt cs.reverse (cs.map FrameAction.consume) = some [] := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hnd
      have hnot : c ∉ rest := (List.nodup_cons.mp hnd).1
      have hmem : c ∈ rest.reverse ++ [c] := by simp
      have herase : (rest.reverse ++ [c]).erase c = rest.reverse := by
        have hnr : c ∉ rest.reverse := by simpa using hnot
        rw [List.erase_append_right (l₂ := [c]) hnr]
        simp
      simp only [List.reverse_cons, List.map_cons, liveDebt, hmem, ↓reduceIte, herase]
      exact ih (List.nodup_cons.mp hnd).2
  have hcurErase : (captures.reverse ++ [cursorId]).erase cursorId = captures.reverse := by
    have hnc : cursorId ∉ captures.reverse := by simpa using hcurNotCap
    rw [List.erase_append_right (l₂ := [cursorId]) hnc]
    simp
  have hown : liveDebt (captures.reverse ++ [cursorId])
      (ownedResumptionTrace cursorId (itemIds.drop k)) = some captures.reverse := by
    simpa [hcurErase] using
      ownedResumptionTrace_liveDebt cursorId (itemIds.drop k)
        (captures.reverse ++ [cursorId]) (by simp) hdisjDrop (hitemNodup.drop)
  have hchecked : FrameChecked fullTrace := by
    unfold FrameChecked fullTrace
    rw [liveDebt_append, liveDebt_append, hprefix, Option.bind_some, hown, Option.bind_some]
    exact hdrain captures hcapNodup
  exact ⟨hchecked, fun r => frame_balance hchecked r⟩

/-! ### Part 3C: Generalization 2 — Arbitrary finite delegation chains (`yield from`) -/

/-- One inner delegated generator stage: its frame serial and yielded item serials. -/
structure DelegationStage where
  frameId : Nat
  items : List Nat

def DelegationStage.ids (s : DelegationStage) : List Nat := s.frameId :: s.items

def stagesIds (stages : List DelegationStage) : List Nat :=
  stages.flatMap DelegationStage.ids

def stageTrace (outerId : Nat) (s : DelegationStage) : List FrameAction :=
  [.mint s.frameId] ++
    borrowedPrefixTrace outerId s.items ++
    [.borrow outerId, .consume s.frameId]

def delegationChainTrace (outerId : Nat) (stages : List DelegationStage) : List FrameAction :=
  .mint outerId :: stages.flatMap (stageTrace outerId) ++ [.borrow outerId, .consume outerId]

/-- Every finite delegation chain retires each exhausted inner frame via
    `$generator_exhaust` before advancing to the next stage and finally retiring `outerId`. -/
theorem delegation_chain_exhaust (outerId : Nat) (stages : List DelegationStage)
    (distinct : (outerId :: stagesIds stages).Nodup) :
    FrameChecked (delegationChainTrace outerId stages) ∧
    (∀ id ∈ outerId :: stagesIds stages,
      (frameToActs (delegationChainTrace outerId stages)).count (.mint id) = 1 ∧
      (frameToActs (delegationChainTrace outerId stages)).count (.consume id) = 1) := by
  have hstages : ∀ ss, (outerId :: stagesIds ss).Nodup →
      liveDebt [outerId] (ss.flatMap (stageTrace outerId)) = some [outerId] := by
    intro ss
    induction ss with
    | nil => intro _; simp [liveDebt]
    | cons s rest ih =>
      intro hnd
      simp only [stagesIds, List.flatMap_cons] at hnd ⊢
      have hOuterNot : outerId ∉ s.ids ++ stagesIds rest := (List.nodup_cons.mp hnd).1
      have hStageNodup : s.ids.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1
      have hRestNodup : (stagesIds rest).Nodup :=
        (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
      have hOuterNotRest : outerId ∉ stagesIds rest :=
        fun h => hOuterNot (List.mem_append_right _ h)
      have hFrameNotOuter : s.frameId ≠ outerId := by
        intro eq; subst eq; exact hOuterNot (List.mem_append_left _ (by simp [DelegationStage.ids]))
      have hItemsNodup : s.items.Nodup := (List.nodup_cons.mp hStageNodup).2
      have hItemsDisj : ∀ id ∈ s.items, id ∉ [s.frameId, outerId] := by
        intro id hid hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (List.nodup_cons.mp hStageNodup).1 hid
        · exact hOuterNot (List.mem_append_left _ (by simp [DelegationStage.ids, hid]))
      have hone : liveDebt [outerId] (stageTrace outerId s) = some [outerId] := by
        unfold stageTrace
        rw [liveDebt_append, liveDebt_append]
        have hm : liveDebt [outerId] [.mint s.frameId] = some [s.frameId, outerId] := by
          simp [liveDebt, hFrameNotOuter]
        rw [hm, Option.bind_some]
        rw [borrowedPrefixTrace_liveDebt outerId s.items [s.frameId, outerId]
          (by simp) hItemsDisj hItemsNodup, Option.bind_some]
        simp [liveDebt]
      rw [liveDebt_append, hone, Option.bind_some]
      exact ih (List.nodup_cons.mpr ⟨hOuterNotRest, hRestNodup⟩)
  have hchecked : FrameChecked (delegationChainTrace outerId stages) := by
    unfold FrameChecked delegationChainTrace
    simp only [List.cons_append, liveDebt, List.not_mem_nil, ↓reduceIte]
    rw [liveDebt_append, hstages stages distinct, Option.bind_some]
    simp [liveDebt]
  have hmintIds : ∀ ss (r : Nat),
      (frameToActs (ss.flatMap (stageTrace outerId))).count (.mint r) = (stagesIds ss).count r := by
    intro ss r
    have hbp : ∀ items, (frameToActs (borrowedPrefixTrace outerId items)).count (.mint r) =
        items.count r := by
      intro items
      induction items with
      | nil => simp [borrowedPrefixTrace, frameToActs]
      | cons i is ih =>
        simp only [borrowedPrefixTrace, frameToActs_mint_count_append, frameToActs,
          List.count_cons, List.count_nil, ih]
        by_cases heq : i = r <;> simp [heq] <;> omega
    induction ss with
    | nil => simp [stagesIds, frameToActs]
    | cons s rest ih =>
      simp only [List.flatMap_cons, stagesIds, stageTrace, DelegationStage.ids,
        frameToActs_mint_count_append, frameToActs, List.count_cons, List.count_append,
        List.count_nil, ih, hbp]
      by_cases heq : s.frameId = r <;> simp [heq] <;> omega
  refine ⟨hchecked, ?_⟩
  intro id hmem
  have hmint : (frameToActs (delegationChainTrace outerId stages)).count (.mint id) = 1 := by
    unfold delegationChainTrace
    simp only [List.cons_append, frameToActs, List.count_cons, List.count_nil,
      frameToActs_mint_count_append, hmintIds]
    have hcnt := List.nodup_iff_count_of_mem.mp distinct id hmem
    simp only [List.count_cons] at hcnt
    by_cases heq : outerId = id <;> simp [heq] at hcnt ⊢ <;> omega
  exact ⟨hmint, frame_once hchecked hmint⟩

/-! ### Part 3D: Generalization 3 — Checked container indexing & disjointness -/

/-- Executable checker ensuring an index schedule visits every index in `[0, bound)`
    without out-of-bounds, duplicate, or omitted indices. -/
def checkIndexScheduleAux (bound : Nat) : List Nat → List Nat → Bool
  | seen, [] => decide (seen.length = bound)
  | seen, idx :: rest =>
    if idx < bound && !(seen.contains idx) then
      checkIndexScheduleAux bound (idx :: seen) rest
    else
      false

def checkIndexSchedule (bound : Nat) (schedule : List Nat) : Bool :=
  checkIndexScheduleAux bound [] schedule

private theorem checkIndexScheduleAux_iff (bound : Nat) (seen schedule : List Nat) :
    checkIndexScheduleAux bound seen schedule = true ↔
      (∀ idx ∈ schedule, idx < bound ∧ idx ∉ seen) ∧
      schedule.Nodup ∧
      seen.length + schedule.length = bound := by
  induction schedule generalizing seen with
  | nil => simp [checkIndexScheduleAux]
  | cons idx rest ih =>
    unfold checkIndexScheduleAux
    by_cases ok : idx < bound ∧ idx ∉ seen
    · have hcond : (idx < bound && !(seen.contains idx)) = true := by
        simp [ok.1, ok.2]
      rw [hcond, ite_eq_left rfl, ih (idx :: seen)]
      constructor
      · rintro ⟨hrest, hnd, hlen⟩
        refine ⟨?_, ?_, by simp only [List.length_cons] at hlen ⊢; omega⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hr
          · exact ok
          · exact ⟨(hrest x hr).1, fun hs => (hrest x hr).2 (List.mem_cons_of_mem idx hs)⟩
        · exact List.nodup_cons.mpr ⟨fun hr => (hrest idx hr).2 (List.mem_cons_self ..), hnd⟩
      · rintro ⟨hall, hnd, hlen⟩
        refine ⟨?_, (List.nodup_cons.mp hnd).2, by simp only [List.length_cons] at hlen ⊢; omega⟩
        intro x hx
        refine ⟨(hall x (List.mem_cons_of_mem idx hx)).1, ?_⟩
        intro hs
        rcases List.mem_cons.mp hs with rfl | old
        · exact (List.nodup_cons.mp hnd).1 hx
        · exact (hall x (List.mem_cons_of_mem idx hx)).2 old
    · have hcond : (idx < bound && !(seen.contains idx)) = false := by
        by_cases hlt : idx < bound
        · have hmem : idx ∈ seen := Classical.not_not.mp fun hn => ok ⟨hlt, hn⟩
          simp [hlt, hmem]
        · simp [hlt]
      rw [hcond]
      constructor
      · intro hf; cases hf
      · rintro ⟨hall, _, _⟩; exact False.elim (ok (hall idx (List.mem_cons_self ..)))

/-- Exact specification of `checkIndexSchedule`: every index is in range,
    pairwise disjoint (`Nodup`), and the schedule covers the full length. -/
theorem checkIndexSchedule_iff (bound : Nat) (schedule : List Nat) :
    checkIndexSchedule bound schedule = true ↔
      (∀ idx ∈ schedule, idx < bound) ∧ schedule.Nodup ∧ schedule.length = bound := by
  simpa [checkIndexSchedule] using checkIndexScheduleAux_iff bound [] schedule

/-- Build the `containerConsume` trace produced by indexing `elems` via `schedule`. -/
def indexedConsumeTrace (elems : List Nat) (schedule : List Nat) : List FrameAction :=
  schedule.filterMap fun idx => elems[idx]?.map fun id => FrameAction.containerConsume id true

private theorem nodup_range_subset_perm {n : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x < n) (hlen : xs.length = n) :
    xs.Perm (List.range n) := by
  have hsub' : xs ⊆ List.range n := fun x hx => List.mem_range.mpr (hsub x hx)
  have hmem_all : ∀ k ∈ List.range n, k ∈ xs := by
    have hcard : ∀ (a b : List Nat), a.Nodup → b.Nodup → a ⊆ b → a.length = b.length →
        ∀ y ∈ b, y ∈ a := by
      intro a b ha hb hs hl
      induction a generalizing b with
      | nil =>
        intro y hy
        have : b = [] := List.eq_nil_of_length_eq_zero hl.symm
        simp [this] at hy
      | cons x rest ih =>
        have hxb : x ∈ b := hs (List.mem_cons_self ..)
        have hpermB : b.Perm (x :: b.erase x) := List.perm_cons_erase hxb
        have hrestSub : rest ⊆ b.erase x := by
          intro z hz
          have hzb : z ∈ b := hs (List.mem_cons_of_mem x hz)
          have hzx : z ≠ x := fun eq => (List.nodup_cons.mp ha).1 (eq ▸ hz)
          exact (List.mem_erase_of_ne hzx).mpr hzb
        have hlenErase : rest.length = (b.erase x).length := by
          have := hpermB.length_eq
          simp only [List.length_cons] at hl this
          omega
        intro y hy
        have hy' : y ∈ x :: b.erase x := hpermB.subset hy
        rcases List.mem_cons.mp hy' with rfl | hyE
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x
            (ih (b.erase x) (List.nodup_cons.mp ha).2 (hb.erase x) hrestSub hlenErase y hyE)
    exact hcard xs (List.range n) hnd List.nodup_range hsub' (by simpa using hlen)
  exact (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr
    fun k => ⟨fun hk => hsub' hk, fun hk => hmem_all k hk⟩

private theorem liveDebt_container_consume_perm {debt ids : List Nat}
    (hnd : ids.Nodup) (hperm : debt.Perm ids) :
    liveDebt debt (ids.map (fun id => FrameAction.containerConsume id true)) = some [] := by
  induction ids generalizing debt with
  | nil =>
    have : debt = [] := by
      cases debt with
      | nil => rfl
      | cons _ _ => have := hperm.length_eq; simp at this
    simp [this, liveDebt]
  | cons id rest ih =>
    have hmem : id ∈ debt := hperm.symm.subset (List.mem_cons_self ..)
    have hpermErase : (debt.erase id).Perm rest := by
      have h1 : (id :: debt.erase id).Perm (id :: rest) :=
        (List.perm_cons_erase hmem).symm.trans hperm
      exact List.Perm.cons_inv h1
    simp only [List.map_cons, liveDebt, Bool.true_and, decide_eq_true_eq, hmem, ↓reduceIte]
    exact ih (List.nodup_cons.mp hnd).2 hpermErase

private theorem filterMap_option_map {α β γ : Type} (f : α → Option β) (g : β → γ)
    (xs : List α) :
    xs.filterMap (fun a => (f a).map g) = (xs.filterMap f).map g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => simp [ih]
    | some b => simp [ih]

/-- Checked index schedule over a `Nodup` linear container discharges every element
    exactly once via `FrameChecked`, `liveDebt_balance`, and `elements_exhausted`. -/
theorem indexed_container_exhaustion (elems schedule : List Nat)
    (distinct : elems.Nodup) (valid : checkIndexSchedule elems.length schedule = true) :
    let trace := indexedConsumeTrace elems schedule
    FrameChecked (.containerMint elems :: trace) ∧
    (∀ id ∈ elems, (frameToActs trace).count (.consume id) = 1) ∧
    (∀ pre a post, trace = pre ++ a :: post →
      (a = .latentEffect true ∨ a = .abort ∨ a = .returnVal) →
      liveDebt elems pre = some []) := by
  intro trace
  obtain ⟨hbounds, hnd, hlen⟩ := (checkIndexSchedule_iff elems.length schedule).mp valid
  have hschedPerm : schedule.Perm (List.range elems.length) :=
    nodup_range_subset_perm hnd hbounds hlen
  let resolve : Nat → Option Nat := fun idx => elems[idx]?
  have hrangeIds : (List.range elems.length).filterMap resolve = elems := by
    apply List.ext_getElem
    · have hlenFm : ∀ (n : Nat) (f : Nat → Option Nat),
          (∀ k < n, (f k).isSome) → ((List.range n).filterMap f).length = n := by
        intro n f hs
        induction n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filterMap_append, List.length_append]
          have hm := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
          cases hfm : f m with
          | none => have := hs m (Nat.lt_succ_self m); simp [hfm] at this
          | some v => simp [hm, hfm]
      exact hlenFm elems.length _ fun k hk => by simp [resolve, List.getElem?_eq_getElem hk]
    · intro i hi1 hi2
      have hget : ∀ (n : Nat) (f : Nat → Option Nat) (hf : ∀ k < n, (f k).isSome)
          (j : Nat) (hj : j < n),
          ((List.range n).filterMap f)[j]? = f j := by
        intro n f hf
        induction n with
        | zero => intro j hj; omega
        | succ m ih =>
          intro j hj
          rw [List.range_succ, List.filterMap_append]
          have hlenM : ((List.range m).filterMap f).length = m := by
            clear ih hj j
            induction m with
            | zero => simp
            | succ t iht =>
              rw [List.range_succ, List.filterMap_append, List.length_append]
              have ht := iht (fun k hk => hf k (by omega))
              cases hft : f t with
              | none => have := hf t (by omega); simp [hft] at this
              | some v => simp [ht, hft]
          by_cases hlt : j < m
          · rw [List.getElem?_append_left (by omega)]
            exact ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)) j hlt
          · have heq : j = m := by omega
            subst heq
            rw [List.getElem?_append_right (by omega)]
            cases hfm : f j with
            | none => have := hf j (Nat.lt_succ_self j); simp [hfm] at this
            | some v => simp [hlenM, hfm]
      have h1 := hget elems.length resolve (fun k hk => by simp [resolve, List.getElem?_eq_getElem hk]) i hi2
      dsimp only [resolve] at h1
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1
      exact Option.some.inj h1
  let orderedIds : List Nat := schedule.filterMap resolve
  have hidsPerm : orderedIds.Perm elems := by
    have := hschedPerm.filterMap resolve
    simpa [orderedIds, hrangeIds] using this
  have hidsNodup : orderedIds.Nodup := hidsPerm.nodup_iff.mpr distinct
  have htraceEq : trace = orderedIds.map (fun id => FrameAction.containerConsume id true) :=
    filterMap_option_map resolve (fun id => FrameAction.containerConsume id true) schedule
  have hknown : ∀ a ∈ trace, registered elems a := by
    intro a ha
    rw [htraceEq] at ha
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp ha
    exact hidsPerm.subset hid
  have hsettled : liveDebt elems trace = some [] := by
    rw [htraceEq]
    exact liveDebt_container_consume_perm hidsNodup hidsPerm.symm
  exact post_mint_elements_exhausted_bridge distinct trace hknown hsettled

/-! ### Part 3E: Generalization 4 — Continuation capture, one-shot resume, and abort transitions -/

/-- Extended frame actions including linear continuation capture and one-shot resume. -/
inductive ExtFrameAction where
  | mint (id : Nat)
  | consume (id : Nat)
  | borrow (id : Nat)
  | fieldMove (owner fieldId : Nat)
  | containerMint (ids : List Nat)
  | containerConsume (id : Nat) (disjoint : Bool)
  | captureLinear (id : Nat)
  | resumeLinear (id : Nat)
  | latentEffect (mayAbort : Bool)
  | abort
  | returnVal
  deriving DecidableEq

def ofFrameAction : FrameAction → ExtFrameAction
  | .mint id => .mint id
  | .consume id => .consume id
  | .borrow id => .borrow id
  | .fieldMove owner fieldId => .fieldMove owner fieldId
  | .containerMint ids => .containerMint ids
  | .containerConsume id disjoint => .containerConsume id disjoint
  | .latentEffect mayAbort => .latentEffect mayAbort
  | .abort => .abort
  | .returnVal => .returnVal

/-- Live handle and linear-continuation debt across an extended trace. -/
def extLiveDebt : List Nat → List Nat → List ExtFrameAction → Option (List Nat × List Nat)
  | hdl, kont, [] => some (hdl, kont)
  | hdl, kont, .mint id :: rest =>
    if id ∈ hdl || id ∈ kont then none else extLiveDebt (id :: hdl) kont rest
  | hdl, kont, .consume id :: rest =>
    if id ∈ hdl then extLiveDebt (hdl.erase id) kont rest else none
  | hdl, kont, .borrow id :: rest =>
    if id ∈ hdl then extLiveDebt hdl kont rest else none
  | hdl, kont, .fieldMove _ fieldId :: rest =>
    if fieldId ∈ hdl then extLiveDebt (hdl.erase fieldId) kont rest else none
  | hdl, kont, .containerMint ids :: rest =>
    if ids.Nodup && ids.all (fun id => !(hdl.contains id) && !(kont.contains id)) then
      extLiveDebt (ids ++ hdl) kont rest
    else none
  | hdl, kont, .containerConsume id disjoint :: rest =>
    if disjoint && id ∈ hdl then extLiveDebt (hdl.erase id) kont rest else none
  | hdl, kont, .captureLinear id :: rest =>
    if id ∈ hdl || id ∈ kont then none else extLiveDebt hdl (id :: kont) rest
  | hdl, kont, .resumeLinear id :: rest =>
    if id ∈ kont then extLiveDebt hdl (kont.erase id) rest else none
  | hdl, kont, .latentEffect mayAbort :: rest =>
    if mayAbort && !(hdl.isEmpty && kont.isEmpty) then none else extLiveDebt hdl kont rest
  | hdl, kont, .abort :: rest =>
    if hdl.isEmpty && kont.isEmpty then extLiveDebt hdl kont rest else none
  | hdl, kont, .returnVal :: rest =>
    if hdl.isEmpty && kont.isEmpty then extLiveDebt hdl kont rest else none

def ExtFrameChecked (trace : List ExtFrameAction) : Prop :=
  extLiveDebt [] [] trace = some ([], [])

def extToActs : List ExtFrameAction → List Act
  | [] => []
  | .mint id :: rest => .mint id :: extToActs rest
  | .consume id :: rest => .consume id :: extToActs rest
  | .borrow _ :: rest => .silent :: extToActs rest
  | .fieldMove _ fieldId :: rest => .consume fieldId :: extToActs rest
  | .containerMint ids :: rest => ids.map Act.mint ++ extToActs rest
  | .containerConsume id _ :: rest => .consume id :: extToActs rest
  | .captureLinear id :: rest => .capture id .linear :: extToActs rest
  | .resumeLinear id :: rest => .resume id :: extToActs rest
  | .latentEffect _ :: rest => .silent :: extToActs rest
  | .abort :: rest => .silent :: extToActs rest
  | .returnVal :: rest => .silent :: extToActs rest

theorem ofFrameAction_acts_exact (trace : List FrameAction) :
    extToActs (trace.map ofFrameAction) = frameToActs trace := by
  induction trace with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [ofFrameAction, extToActs, frameToActs, ih]

theorem ofFrameAction_liveDebt_exact (debt : List Nat) (trace : List FrameAction) :
    extLiveDebt debt [] (trace.map ofFrameAction) =
      (liveDebt debt trace).map (fun d => (d, [])) := by
  induction trace generalizing debt with
  | nil => simp [extLiveDebt, liveDebt]
  | cons a rest ih =>
    cases a with
    | containerMint ids =>
      have hpred : (fun id => !debt.contains id && !([].contains id)) =
          (fun id => !debt.contains id) := by
        funext id; simp
      simp only [List.map_cons, ofFrameAction, extLiveDebt, liveDebt, hpred]
      split <;> simp [ih]
    | latentEffect mayAbort =>
      cases mayAbort <;> cases debt <;>
        simp [List.map_cons, ofFrameAction, extLiveDebt, liveDebt, ih]
    | _ =>
      simp only [List.map_cons, ofFrameAction, extLiveDebt, liveDebt]
      split <;> simp_all

theorem extLiveDebt_append (hdl kont : List Nat) (xs ys : List ExtFrameAction) :
    extLiveDebt hdl kont (xs ++ ys) =
      (extLiveDebt hdl kont xs).bind (fun p => extLiveDebt p.1 p.2 ys) := by
  induction xs generalizing hdl kont with
  | nil => simp [extLiveDebt]
  | cons a rest ih =>
    cases a <;> simp only [List.cons_append, extLiveDebt] <;> split <;> simp [ih]

private theorem map_mint_counts (ids : List Nat) (r : Nat) :
    (ids.map Act.mint).count (.mint r) = ids.count r ∧
    (ids.map Act.mint).count (.consume r) = 0 ∧
    (ids.map Act.mint).count (.capture r .linear) = 0 ∧
    (ids.map Act.mint).count (.resume r) = 0 := by
  induction ids with
  | nil => simp
  | cons i ids ih => simp [List.count_cons, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

/-- Exact conservation of both handles (`mint`/`consume`) and linear continuations
    (`capture`/`resume`) across any accepted extended trace. -/
theorem extLiveDebt_balance {hdl kont fHdl fKont : List Nat} {trace : List ExtFrameAction}
    (checked : extLiveDebt hdl kont trace = some (fHdl, fKont)) (r : Nat) :
    (hdl.count r + (extToActs trace).count (.mint r) =
      fHdl.count r + (extToActs trace).count (.consume r)) ∧
    (kont.count r + (extToActs trace).count (.capture r .linear) =
      fKont.count r + (extToActs trace).count (.resume r)) := by
  induction trace generalizing hdl kont with
  | nil =>
    simp [extLiveDebt] at checked
    simp [extToActs, checked.1, checked.2]
  | cons a rest ih =>
    cases a <;> simp only [extLiveDebt] at checked <;> split at checked <;> try contradiction
    case mint.isFalse i _ =>
      have next := ih checked
      by_cases same : i = r <;> simp [extToActs, same] at next ⊢ <;> omega
    case consume.isTrue i owed =>
      have next := ih checked
      by_cases same : i = r
      · subst i; have pos := List.count_pos_iff.mpr owed
        simp [extToActs] at next ⊢; omega
      · rw [List.count_erase_of_ne (Ne.symm same)] at next
        simpa [extToActs, List.count_cons, same] using next
    case fieldMove.isTrue _ i owed =>
      have next := ih checked
      by_cases same : i = r
      · subst i; have pos := List.count_pos_iff.mpr owed
        simp [extToActs] at next ⊢; omega
      · rw [List.count_erase_of_ne (Ne.symm same)] at next
        simpa [extToActs, List.count_cons, same] using next
    case containerMint.isTrue ids _ =>
      have next := ih checked
      have hm := map_mint_counts ids r
      simp [extToActs, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2] at next ⊢
      omega
    case containerConsume.isTrue i _ sep =>
      have owed : i ∈ hdl := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp sep).2
      have next := ih checked
      by_cases same : i = r
      · subst i; have pos := List.count_pos_iff.mpr owed
        simp [extToActs] at next ⊢; omega
      · rw [List.count_erase_of_ne (Ne.symm same)] at next
        simpa [extToActs, List.count_cons, same] using next
    case captureLinear.isFalse k _ =>
      have next := ih checked
      by_cases same : k = r <;> simp [extToActs, same] at next ⊢ <;> omega
    case resumeLinear.isTrue k owed =>
      have next := ih checked
      by_cases same : k = r
      · subst k; have pos := List.count_pos_iff.mpr owed
        simp [extToActs] at next ⊢; omega
      · rw [List.count_erase_of_ne (Ne.symm same)] at next
        simpa [extToActs, List.count_cons, same] using next
    all_goals simpa [extToActs] using ih checked

/-- Per-kind separation for checked extended traces with fresh IDs:
    handles satisfy `consume = 1 ∧ resume = 0`, linear continuations satisfy
    `resume = 1 ∧ consume = 0`. -/
theorem ext_per_kind_separation {trace : List ExtFrameAction}
    (checked : ExtFrameChecked trace) (r : Nat) :
    ((extToActs trace).count (.mint r) = 1 →
      (extToActs trace).count (.capture r .linear) = 0 →
      (extToActs trace).count (.consume r) = 1 ∧ (extToActs trace).count (.resume r) = 0) ∧
    ((extToActs trace).count (.capture r .linear) = 1 →
      (extToActs trace).count (.mint r) = 0 →
      (extToActs trace).count (.resume r) = 1 ∧ (extToActs trace).count (.consume r) = 0) := by
  have ⟨hHdl, hKont⟩ := extLiveDebt_balance checked r
  simp only [List.count_nil, Nat.zero_add] at hHdl hKont
  constructor <;> intro h1 h2 <;> omega

/-- Any abortable latent effect, explicit abort, or return boundary requires
    BOTH handle and linear-continuation debt to be empty; non-aborting
    latent effects (`latentEffect false`) preserve live handle debt. -/
theorem ext_boundary_empty {pre post : List ExtFrameAction} {a : ExtFrameAction}
    (boundary : a = .latentEffect true ∨ a = .abort ∨ a = .returnVal)
    (checked : ExtFrameChecked (pre ++ a :: post)) :
    extLiveDebt [] [] pre = some ([], []) ∧ ExtFrameChecked post := by
  unfold ExtFrameChecked at *
  rw [extLiveDebt_append] at checked
  cases splitAt : extLiveDebt [] [] pre with
  | none => simp [splitAt] at checked
  | some p =>
    obtain ⟨h, k⟩ := p
    cases h <;> cases k <;> rcases boundary with rfl | rfl | rfl <;>
      simp [splitAt, extLiveDebt] at checked ⊢ <;> exact checked

/-- A one-shot resumptive suspension (`captureLinear` then `resumeLinear`) and
    a non-aborting latent effect (`latentEffect false`) preserve live handle
    debt across the suspension point. -/
theorem ext_oneshot_suspension_preserves_handle (hdl kont : Nat) (distinct : hdl ≠ kont) :
    extLiveDebt [] [] [.mint hdl, .captureLinear kont, .latentEffect false, .resumeLinear kont, .consume hdl] =
      some ([], []) := by
  simp [extLiveDebt, Ne.symm distinct]

/-- Compose `BackendSimulation` with `CompiledProgramEvidence` so any backend
    simulating `Steps Sig` preserves terminal exhaustion and per-kind separation. -/
theorem ext_backend_simulation_exhaustion {Sig : Nat → EffSig} {BState : Type}
    (sim : BackendSimulation Sig BState) (ev : CompiledProgramEvidence Sig)
    {bBefore : BState} (rel : sim.R ev.before bBefore) :
    ∃ bAfter, sim.BSteps bBefore (frameToActs ev.trace) bAfter ∧ sim.R ev.after bAfter ∧
      (∀ id, (ev.before.live id = some .hdl ∨ Act.mint id ∈ frameToActs ev.trace) →
        (frameToActs ev.trace).count (.consume id) = 1 ∧
        (frameToActs ev.trace).count (.resume id) = 0) ∧
      (∀ id, (ev.before.live id = some (.kont .linear) ∨
          Act.capture id .linear ∈ frameToActs ev.trace) →
        (frameToActs ev.trace).count (.resume id) = 1 ∧
        (frameToActs ev.trace).count (.consume id) = 0) := by
  obtain ⟨bAfter, bSteps, relAfter⟩ := sim.forward rel ev.steps
  obtain ⟨_, _, hHdl, hKont⟩ := compiled_program_theorem2_bridge ev
  exact ⟨bAfter, bSteps, relAfter, hHdl, hKont⟩

end Vesper.LinearGeneratorCustody

#print axioms Vesper.LinearGeneratorCustody.initCustodyState_inv
#print axioms Vesper.LinearGeneratorCustody.custodyExtends_refl
#print axioms Vesper.LinearGeneratorCustody.custodyExtends_trans
#print axioms Vesper.LinearGeneratorCustody.mintIfLinear_extends
#print axioms Vesper.LinearGeneratorCustody.recordBorrow_extends
#print axioms Vesper.LinearGeneratorCustody.recordConsume_extends
#print axioms Vesper.LinearGeneratorCustody.bindPatCustody_extends
#print axioms Vesper.LinearGeneratorCustody.evalFrom_extends
#print axioms Vesper.LinearGeneratorCustody.compiled_program_exhausted_once
#print axioms Vesper.LinearGeneratorCustody.post_mint_elements_exhausted_bridge
#print axioms Vesper.LinearGeneratorCustody.borrowed_break_leaves_cursor_live
#print axioms Vesper.LinearGeneratorCustody.owned_resumption_retires_cursor_and_remaining
#print axioms Vesper.LinearGeneratorCustody.delegation_chain_exhaust
#print axioms Vesper.LinearGeneratorCustody.checkIndexSchedule_iff
#print axioms Vesper.LinearGeneratorCustody.indexed_container_exhaustion
#print axioms Vesper.LinearGeneratorCustody.ofFrameAction_acts_exact
#print axioms Vesper.LinearGeneratorCustody.ofFrameAction_liveDebt_exact
#print axioms Vesper.LinearGeneratorCustody.extLiveDebt_balance
#print axioms Vesper.LinearGeneratorCustody.ext_per_kind_separation
#print axioms Vesper.LinearGeneratorCustody.ext_boundary_empty
#print axioms Vesper.LinearGeneratorCustody.ext_oneshot_suspension_preserves_handle
#print axioms Vesper.LinearGeneratorCustody.ext_backend_simulation_exhaustion

