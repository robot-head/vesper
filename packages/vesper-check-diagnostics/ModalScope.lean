namespace Vesper.ModalCorrespondence.Access
noncomputable section

/-! ## Local names across a block

A binding here is a row supplied by pattern checking, including its
immutable alias. The scan uses the generated bind, alias, lookup, read
and local truncation operations. The usage and guard checks at block exit
are separate from restoring the names. -/

open _root_.Lookup.Vesper.InternerProof
open GraphRun

/-- Each row stands for one local installed at the end of the table.
An absent alias leaves the sentinel installed by the bind in place. -/
def enter (missing : UInt32) (s : ReadState) : List Local → ReadState
  | [] => s
  | x :: xs =>
    let next := (local_bind s missing x.name x.value x.ghost x.borrowed).2
    let fresh := record_alias next.locals s.locals.size.toUInt64 x.immutable_alias missing
    enter missing {next with locals := fresh.2} xs

variable (missing : UInt32)

theorem enter_shape (s : ReadState) (xs : List Local)
    (room : s.locals.size + xs.length < 2 ^ 64) :
    let inside := enter missing s xs
    inside.locals = s.locals ++ xs.toArray ∧
      inside.stack.size ≤ s.stack.size + xs.length ∧
      inside.usage.size ≤ s.usage.size + xs.length := by
  induction xs generalizing s with
  | nil => simp [enter]
  | cons x xs ih =>
    simp only [List.length_cons] at room
    let next := install missing s x.ghost x.name x.value x.borrowed
    have fit : s.locals.size < 2 ^ 64 := by omega
    have bound := binding_installed s.locals x.name missing x.value x.ghost x.borrowed
      x.immutable_alias fit
    rw [push_local_exact] at bound
    have actual : record_alias next.locals s.locals.size.toUInt64 x.immutable_alias missing =
        ((), s.locals.push x) := bound
    let extended := {next with locals := s.locals.push x}
    have size : extended.locals.size = s.locals.size + 1 := Array.size_push _
    have guards : extended.stack.size ≤ s.stack.size + 1 := by
      simp only [extended, next, install]
      split <;> simp
    have usage : extended.usage.size ≤ s.usage.size + 1 := by
      simp only [extended, next, install]
      split <;> simp
    have shape := ih extended (by omega)
    dsimp only at shape
    unfold next at actual
    simp only [enter, bind_exact, actual, List.length_cons]
    change (enter missing extended xs).locals = _ ∧
      (enter missing extended xs).stack.size ≤ _ ∧ (enter missing extended xs).usage.size ≤ _
    refine ⟨?_, by omega, by omega⟩
    rw [shape.1]
    change (s.locals.push x) ++ xs.toArray = _
    apply Array.toList_inj.mp
    simp

theorem leave_names (s : ReadState) (xs : List Local)
    (room : s.locals.size + xs.length < 2 ^ 64) :
    end_locals (enter missing s xs).locals s.locals.size.toUInt64 = ((), s.locals) := by
  rw [(enter_shape missing s xs room).1, scope_restored _ _ (by omega)]

/-- The body may change its debt or error state. Only the local table
is an input to name resolution on leaving the inner block. -/
theorem nested_names (s : ReadState) (outer inner : List Local)
    (room : s.locals.size + outer.length + inner.length < 2 ^ 64) :
    let active := enter missing s outer
    let nested := enter missing active inner
    let resumed := (end_locals nested.locals active.locals.size.toUInt64).2
    resumed = s.locals ++ outer.toArray ∧
      end_locals resumed s.locals.size.toUInt64 = ((), s.locals) := by
  have fits : s.locals.size + outer.length < 2 ^ 64 := by omega
  have rows := (enter_shape missing s outer fits).1
  have more : (enter missing s outer).locals.size + inner.length < 2 ^ 64 := by
    simpa [rows] using room
  dsimp only
  rw [leave_names missing _ _ more]
  exact ⟨rows, leave_names missing s outer fits⟩

/-- The name lookup, alias lookup and read all use the same slot.
The value and next state include the generated guard and usage scans. -/
def Reads (k : GuardResume) (rest : ConsumeResume) (order : Array UInt32)
    (items : Array ItemNode) (functions : Array FnNode) (key fallback : UInt32)
    (s : ReadState) (i : Fin s.locals.size) (e : ExprNode) (ghost : Bool) (pass : UInt8) : Prop :=
  let id := i.val.toUInt64
  let row := s.locals[i]
  let run := local_read (guardExec k) (consumeExec rest) missing s id e ghost pass
  name_target s.locals order items functions key missing = (id, missing) ∧
    binding_alias s.locals key fallback = row.immutable_alias ∧
    run = access holds spend s id e ghost pass row ∧
    ∀ a : Axis, has run.1.bits (restriction a) = has row.value.bits (restriction a)

variable (k : GuardResume) (rest : ConsumeResume) (order : Array UInt32)
  (items : Array ItemNode) (functions : Array FnNode)
  (key fallback : UInt32) (e : ExprNode) (ghost : Bool) (pass : UInt8)

theorem last_read (s : ReadState) (i : Fin s.locals.size)
    {t : TextTable} {word : String} (unique : t.unique) (query : t.spell key = some word)
    (fits : s.locals.size < 2 ^ 64) (sized : Sized s) :
    Reads missing k rest order items functions key fallback s i e ghost pass ↔
      t.spell s.locals[i].name = some word ∧
      ∀ j : Fin s.locals.size, i.val < j.val → t.spell s.locals[j].name ≠ some word := by
  have lift : i.val.toUInt64.toNat = i.val := Nat.mod_eq_of_lt (Nat.lt_trans i.isLt fits)
  have hit : s.locals[i.val.toUInt64.toNat]? = some s.locals[i] := by
    rw [lift, Array.getElem?_eq_getElem i.isLt]
    rfl
  rw [← target_local _ order items functions unique query missing fits i]
  refine ⟨fun h => h.1, fun selected => ⟨selected, ?_, ?_, ?_⟩⟩
  · have id := congrArg Prod.fst selected
    rw [name_target_exact] at id
    change lexicalIndex s.locals key = i.val.toUInt64 at id
    simp [binding_alias, Id.run, pure, ← show lexicalIndex s.locals key = local_row s.locals key from rfl,
      id, lift]
  · rw [local_access _ _ _ _ _ _ _ _ sized, hit]
  · exact restriction_read _ _ _ _ _ _ _ _ _ hit

/-- The interner may insert the queried spelling or return an existing
key. Every local selected by that spelling is read from its innermost
binding. On leaving the block the outer table is available again. -/
theorem registered_block {t u : Lookup.Vesper.Interner} {word : String}
    {history : List String} (reg : Registered t history)
    (count : t.hashes.size + 1 < 2 ^ 32) (query : word.toUTF8.data.size + 8 < 2 ^ 64)
    (width : t.text.toUTF8.data.size + word.toUTF8.data.size < 2 ^ 64)
    (run : Intern t word key u)
    (s : ReadState) (xs : List Local) (room : s.locals.size + xs.length < 2 ^ 64)
    (guards : s.stack.size + xs.length < 2 ^ 64) (usage : s.usage.size + xs.length < 2 ^ 64) :
    let inside := enter missing s xs
    let names := checkerText u
    spelling u key = word ∧ inside.locals = s.locals ++ xs.toArray ∧
      (∀ i : Fin inside.locals.size,
        Reads missing k rest order items functions key fallback inside i e ghost pass ↔
          names.spell inside.locals[i].name = some word ∧
          ∀ j : Fin inside.locals.size, i.val < j.val → names.spell inside.locals[j].name ≠ some word) ∧
      end_locals inside.locals s.locals.size.toUInt64 = ((), s.locals) := by
  obtain ⟨updated, rank⟩ := registered_step reg count query width run
  obtain ⟨render, named⟩ := spelling_at u key updated
    ((registered_rank updated word key).mpr ⟨by simp, rank⟩)
  obtain ⟨rows, stack, debts⟩ := enter_shape missing s xs room
  have fits : (enter missing s xs).locals.size < 2 ^ 64 := by simpa [rows] using room
  have sized : Sized (enter missing s xs) := by unfold Sized; omega
  exact ⟨render, rows, fun i => last_read missing k rest order items functions key fallback
    e ghost pass _ i (text_unique u updated) named fits sized, leave_names missing s xs room⟩

end
end Vesper.ModalCorrespondence.Access
