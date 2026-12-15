import GrammarCertificate

/-! Differential replay of the production, table and decision rows exported by
vesper-syntax. Symbols and tokens remain distinct even when spelled alike. -/

namespace Vesper.GrammarNonMalleability.LL.Certificate

private abbrev Index := Std.HashMap String (Words String)

@[match_pattern] private def headerTag : String := "grammar"
@[match_pattern] private def ruleTag : String := "rule"
@[match_pattern] private def firstTag : String := "first"
@[match_pattern] private def followTag : String := "follow"
@[match_pattern] private def pickTag : String := "pick"
@[match_pattern] private def traceTag : String := "trace"
@[match_pattern] private def exhaustedTag : String := "exhausted"
@[match_pattern] private def rejectedTag : String := "rejected"
@[match_pattern] private def separator : String := "\t"
@[match_pattern] private def indexSeparator : String := ","
@[match_pattern] private def terminalTag : Char := 't'
@[match_pattern] private def referenceTag : Char := 'n'

private def symbol (field : String) : Except String (Symbol String String) :=
  let value := (field.drop 1).toString
  match field.toList.head? with
  | some terminalTag => .ok (.terminal value)
  | some referenceTag => .ok (.ref value)
  | _ => .error s!"invalid grammar symbol {field}"

private def outcome : Except TraceError (Array Nat) → String
  | .error .exhausted => exhaustedTag
  | .error .rejected => rejectedTag
  | .ok trace => String.intercalate indexSeparator (trace.toList.map toString)

private def readNat (text : String) : IO Nat :=
  match text.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"invalid number {text}")

def replay (path : System.FilePath) : IO Unit := do
  let lines ← IO.FS.lines path
  let some header := lines[0]? | throw (IO.userError "empty grammar certificate")
  let [headerTag, depth, start, eof] := header.splitOn separator
    | throw (IO.userError "invalid grammar header")
  let k ← readNat depth
  let mut rows : Array (Row String String) := #[]
  let mut first : Index := {}
  let mut follow : Index := {}
  let mut decisions : Decisions String String := {}
  let mut count := 0
  let mut cases : Array (Nat × String × List String) := #[]
  for line in lines[1:] do
    match line.splitOn separator with
    | ruleTag :: name :: fields =>
      rows := rows.push (name, ← IO.ofExcept (fields.mapM symbol))
    | firstTag :: name :: word =>
      first := first.insert name (word :: first.getD name [])
    | followTag :: name :: word =>
      follow := follow.insert name (word :: follow.getD name [])
    | pickTag :: name :: index :: word =>
      let i ← readNat index
      if (choose decisions name word).isSome then throw (IO.userError "duplicate decision")
      decisions := decisions.alter name fun previous => some ((previous.getD {}).insert word i)
      count := count + 1
    | traceTag :: budget :: expected :: tokens =>
      cases := cases.push (← readNat budget, expected, tokens)
    | _ => throw (IO.userError s!"invalid certificate record {line}")
  if rows.isEmpty || decisions.isEmpty || cases.isEmpty then
    throw (IO.userError "incomplete grammar certificate")
  let rules := rows.toList
  let f := fun name => first.getD name []
  let h := fun name => follow.getD name []
  let pick := choose decisions
  unless certify start eof rules k f h decisions do
    throw (IO.userError "grammar certificate rejected")
  let g := fromRows start eof rules
  for (fuel, expected, tokens) in cases do
    let actual := outcome (execute g k pick fuel #[.ref start] tokens #[])
    unless actual == expected do
      throw (IO.userError s!"trace mismatch on {tokens} at {fuel}: {actual} vs {expected}")
  -- Independent negative checks for missing facts and wrong decision indices.
  if check start eof rules k (fun _ => []) h pick ||
      check start eof rules k f (fun _ => []) pick ||
      check start eof rules k f h (fun _ _ => none) ||
      check start eof rules k f h (fun name word => (pick name word).map Nat.succ) then
    throw (IO.userError "accepted an altered grammar certificate")
  let extra := decisions.insert start ((decisions.getD start {}).insert (List.replicate (k + 1) eof) 0)
  if exactKeys g k f h extra then throw (IO.userError "accepted an extra decision")
  IO.println s!"Checked {rows.size} rules, {count} decisions and {cases.size} traces"

end Vesper.GrammarNonMalleability.LL.Certificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a grammar certificate")
  Vesper.GrammarNonMalleability.LL.Certificate.replay path
