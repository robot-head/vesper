/-! Read the packed call frame information (CFI) of a supplied DWARF row.
The proofs cover stack-pointer-based frame addresses and the physical
general-register and spill locations used for handler allocation. -/

namespace VesperProofs.EvidenceUnwind.Reader.CFI

set_option autoImplicit false
open Vesper.HandlerEvidence
open FiberUnwind.Vesper hiding Row

abbrev RawRow := FiberUnwind.Vesper.Row

-- CFI rule kinds in src/cfi.ves.
def unavailable : UInt64 := 0
def sameValue : UInt64 := 1
def savedOffset : UInt64 := 2
def valueOffset : UInt64 := 3
def otherRegister : UInt64 := 4
def expression : UInt64 := 5
def byRegister : UInt64 := 1

/-! The CFI reader starts with five CFA fields and three words per
column. The last column is the return address. The callee-saved columns
start as same-value. An explicit undefined rule overrides that default. -/

def headerWords : Nat := 5
def ruleWords : Nat := 3

def defaultRules (abi : UInt64) (r : RawRow) : Bool :=
  let count := (register_count abi).toNat
  r.words.size == headerWords + ruleWords * (count + 1) &&
    (List.range count).all (fun i => row_rule r (UInt64.ofNat i) == (sameValue, 0, 0)) &&
    row_rule r (register_count abi) == (unavailable, 0, 0)

-- Three blocks per zeroed word and per initialized register. The entry,
-- the two last tests, construction of the row and the exit take six.
def initFuel (abi : UInt64) : Nat :=
  let count := (register_count abi).toNat
  3 * (headerWords + ruleWords * (count + 1) + count) + 6

def initialized (abi : UInt64) : Prop :=
  («row_new$fuel» (m := Option) (initFuel abi) abi).map (defaultRules abi) = some true

set_option maxRecDepth 8192 in
theorem sysv_initial : initialized (tag .sysvX64) := by
  unfold initialized
  decide +kernel

set_option maxRecDepth 8192 in
theorem arm_initial : initialized (tag .arm64) := by
  unfold initialized
  decide +kernel

set_option maxRecDepth 8192 in
theorem win_initial : initialized (tag .winX64) := by
  unfold initialized
  decide +kernel

def point (index : UInt64) : UInt64 := UInt64.ofNat headerWords + index * UInt64.ofNat ruleWords

def Fits (r : RawRow) (index : UInt64) : Prop :=
  headerWords + index.toNat * ruleWords + ruleWords ≤ r.words.size ∧
    r.words.size < 2^64

theorem read_written (r : RawRow) (index value : UInt64) (fits : index.toNat < r.words.size) :
    word (set_word r index value).2 index = value := by
  simp [word, set_word, fits, «Option::unwrap_or»]

theorem read_other (r : RawRow) (index other value : UInt64) (ne : index ≠ other) :
    word (set_word r index value).2 other = word r other := by
  have diff : index.toNat ≠ other.toNat := fun eq => ne (UInt64.toNat_inj.mp eq)
  simp [word, set_word, diff]

theorem write_size (r : RawRow) (index value : UInt64) :
    (set_word r index value).2.words.size = r.words.size := by
  simp [set_word]

theorem read_column (r : RawRow) (i : UInt64) :
    row_rule r i = (word r (point i), word r (point i + 1), word r (point i + 2)) := by
  rfl

theorem write_column (r : RawRow) (i k op len : UInt64) :
    (set_rule r (some i) k op len).2 =
      (set_word (set_word (set_word r (point i) k).2 (point i + 1) op).2 (point i + 2) len).2 := by
  rfl

theorem dropped (r : RawRow) (k op len : UInt64) :
    (set_rule r none k op len).2 = r := by rfl

theorem within (r : RawRow) (i : UInt64) (fit : Fits r i) :
    (point i).toNat = headerWords + i.toNat * ruleWords ∧
      (point i + 1).toNat = (point i).toNat + 1 ∧
      (point i + 2).toNat = (point i).toNat + 2 ∧
      (point i).toNat + 2 < r.words.size := by
  unfold Fits headerWords ruleWords at fit
  unfold point headerWords ruleWords
  simp only [UInt64.toNat_add, UInt64.toNat_mul, show (UInt64.ofNat 5).toNat = 5 from rfl,
    show (UInt64.ofNat 3).toNat = 3 from rfl, show (2 : UInt64).toNat = 2 from rfl,
    show (1 : UInt64).toNat = 1 from rfl]
  have width : i.toNat * 3 < 2^64 := by omega
  have start : 5 + i.toNat * 3 < 2^64 := by omega
  have next : 5 + i.toNat * 3 + 1 < 2^64 := by omega
  have last : 5 + i.toNat * 3 + 2 < 2^64 := by omega
  simp only [Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt start, Nat.mod_eq_of_lt next,
    Nat.mod_eq_of_lt last, true_and]
  omega

theorem read_back (r : RawRow) (i k op len : UInt64) (fit : Fits r i) :
    row_rule (set_rule r (some i) k op len).2 i = (k, op, len) := by
  obtain ⟨_, next, last, inside⟩ := within _ _ fit
  rw [write_column, read_column]
  have first : point i + 1 ≠ point i := by rw [Ne, ← UInt64.toNat_inj]; omega
  have second : point i + 2 ≠ point i := by rw [Ne, ← UInt64.toNat_inj]; omega
  have third : point i + 2 ≠ point i + 1 := by rw [Ne, ← UInt64.toNat_inj]; omega
  rw [read_other _ _ _ _ second, read_other _ _ _ _ first, read_written _ _ _ (by omega),
    read_other _ _ _ _ third, read_written _ _ _ (by rw [write_size]; omega),
    read_written _ _ _ (by rw [write_size, write_size]; omega)]

theorem other_column (r : RawRow) (i j k op len : UInt64) (fi : Fits r i) (fj : Fits r j)
    (ne : i ≠ j) :
    row_rule (set_rule r (some i) k op len).2 j = row_rule r j := by
  obtain ⟨pi, i1, i2, _⟩ := within _ _ fi
  obtain ⟨pj, j1, j2, _⟩ := within _ _ fj
  unfold headerWords ruleWords at pi pj
  have diff : i.toNat ≠ j.toNat := fun eq => ne (UInt64.toNat_inj.mp eq)
  have away (x : UInt64) (lo : (point j).toNat ≤ x.toNat) (hi : x.toNat ≤ (point j).toNat + 2) :
      word (set_rule r (some i) k op len).2 x = word r x := by
    have d0 : point i ≠ x := by rw [Ne, ← UInt64.toNat_inj]; omega
    have d1 : point i + 1 ≠ x := by rw [Ne, ← UInt64.toNat_inj]; omega
    have d2 : point i + 2 ≠ x := by rw [Ne, ← UInt64.toNat_inj]; omega
    rw [write_column, read_other _ _ _ _ d2, read_other _ _ _ _ d1, read_other _ _ _ _ d0]
  rw [read_column, read_column, away (point j) (by omega) (by omega),
    away (point j + 1) (by omega) (by omega), away (point j + 2) (by omega) (by omega)]

theorem restored (r initial : RawRow) (i : UInt64) (fits : Fits r i) :
    row_rule (restore_rule r initial (some i)).2 i = row_rule initial i := by
  have restore : (restore_rule r initial (some i)).2 =
      (set_rule r (some i) (row_rule initial i).1 (row_rule initial i).2.1
        (row_rule initial i).2.2).2 := by rfl
  rw [restore, read_back _ _ _ _ _ fits]

/-- Source of a caller column before any register lookup or stack read. -/
def interpret (k op len number cfa : UInt64) : Recovery :=
  if k = unavailable then .Unavailable
  else if k = sameValue then .CalleeRegister number
  else if k = savedOffset then .Memory (cfa + op)
  else if k = valueOffset then .CfaValue (cfa + op)
  else if k = otherRegister then .CalleeRegister op
  else .Expression op len (k == expression)

theorem rule_meaning (r : RawRow) (i k op len number cfa : UInt64)
    (found : row_rule r i = (k, op, len)) :
    recovery r i number cfa = interpret k op len number cfa := by
  simp [recovery, found, interpret, unavailable, sameValue, savedOffset, valueOffset,
    otherRegister, expression]
  rfl

theorem explicit_rule (r : RawRow) (i k op len number cfa : UInt64) (fit : Fits r i) :
    recovery (set_rule r (some i) k op len).2 i number cfa = interpret k op len number cfa :=
  rule_meaning _ _ _ _ _ _ _ (read_back r i k op len fit)

theorem undefined (r : RawRow) (i number cfa : UInt64) (fit : Fits r i) :
    recovery (set_rule r (some i) unavailable 0 0).2 i number cfa = .Unavailable ∧
    recovery (set_rule r (some i) sameValue 0 0).2 i number cfa = .CalleeRegister number := by
  rw [explicit_rule _ _ _ _ _ _ _ fit, explicit_rule _ _ _ _ _ _ _ fit]
  exact ⟨rfl, rfl⟩

/-- Decode the rule based on the stack pointer. Other base registers
and expression CFAs are outside this fragment. -/
theorem from_stack (r : RawRow) (abi sp : UInt64) :
    stack_cfa r abi sp =
      if row_cfa_kind r = byRegister ∧ row_cfa_register r = stack_register abi
      then some (sp + row_cfa_offset r) else none := by
  by_cases k : row_cfa_kind r = byRegister <;>
    by_cases reg : row_cfa_register r = stack_register abi <;>
      simp [stack_cfa, from_sp, byRegister] at k reg ⊢ <;> simp [k, reg]

theorem forward (sp top cfa : UInt64) :
    advances sp top cfa = true ↔ sp.toNat < cfa.toNat ∧ cfa.toNat ≤ top.toNat := by
  simp [advances, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  split
  · exact iff_of_false (by decide) (by omega)
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

theorem growing (r : RawRow) (abi sp top cfa : UInt64)
    (rule : stack_cfa r abi sp = some cfa) (ok : advances sp top cfa = true) :
    0 < (row_cfa_offset r).toNat ∧
      cfa.toNat = sp.toNat + (row_cfa_offset r).toNat ∧ cfa.toNat ≤ top.toNat := by
  rw [from_stack] at rule
  split at rule <;> simp at rule
  obtain ⟨lt, le⟩ := (forward sp top cfa).mp ok
  rw [← rule, UInt64.toNat_add] at lt le ⊢
  have bound := (row_cfa_offset r).toNat_lt
  have safe : sp.toNat + (row_cfa_offset r).toNat < 2^64 := by
    by_cases h : 2^64 ≤ sp.toNat + (row_cfa_offset r).toNat
    case neg => omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at lt
    omega
  rw [Nat.mod_eq_of_lt safe] at lt le ⊢
  omega

/-! The allocation table indexes the switch's general-register vector.
DWARF names registers by column and stores rules in unwinder slot order.
These orders differ on x86. Reconcile all three before using a rule. -/

noncomputable def generalSlot (t : TargetABI) (number : UInt64) : Option UInt64 := do
  let abi := tag t
  let fuel := blocksPerSlot * (calleeSaved t).length
  let some slot ← «register_index$fuel» (m := Option) fuel abi number | none
  if slot < general_count abi && register_number abi slot == some number &&
      (register_bytes abi slot).toNat == wordSize then
    some slot
  else none

noncomputable def destination (t : TargetABI) (i : Nat) : Option (UInt64 × UInt64) := do
  let reg ← (calleeSaved t)[i]?
  let number := column t reg
  let slot ← generalSlot t number
  return (slot, number)

noncomputable def origin (t : TargetABI) (number : UInt64) : Option Nat := do
  let _ ← generalSlot t number
  (calleeSaved t).findIdx? fun r => column t r == number

noncomputable def roundTrip (t : TargetABI) (i : Nat) : Bool :=
  match destination t i with
  | none => false
  | some (slot, number) =>
    slot < general_count (tag t) &&
      register_number (tag t) slot == some number &&
      (register_bytes (tag t) slot).toNat == wordSize &&
      number != stack_register (tag t) && origin t number == some i

set_option maxRecDepth 4096 in
private theorem every_slot (t : TargetABI) :
    (List.range (calleeSaved t).length).all (roundTrip t) = true := by
  cases t <;> decide +kernel

theorem general_columns (t : TargetABI) (i : Nat) (live : i < (calleeSaved t).length) :
    ∃ slot number, destination t i = some (slot, number) ∧
      slot < general_count (tag t) ∧ register_number (tag t) slot = some number ∧
      (register_bytes (tag t) slot).toNat = wordSize ∧
      number ≠ stack_register (tag t) ∧ origin t number = some i := by
  have h := List.all_eq_true.mp (every_slot t) i (List.mem_range.mpr live)
  unfold roundTrip at h
  split at h
  · contradiction
  · rename_i slot number dest
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    exact ⟨slot, number, dest, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem inverse (t : TargetABI) (i : Nat) (slot number : UInt64)
    (dest : destination t i = some (slot, number)) : origin t number = some i := by
  have live : i < (calleeSaved t).length := by
    by_cases h : i < (calleeSaved t).length
    · exact h
    simp [destination, List.getElem?_eq_none (Nat.le_of_not_lt h)] at dest
  obtain ⟨s, n, hs, _, _, _, _, back⟩ := general_columns t i live
  rw [dest, Option.some.injEq, Prod.mk.injEq] at hs
  exact hs.2.symm ▸ back

/-- The allocation checker can name a physical word or register. A
computed value or an expression gives no such evidence. -/
noncomputable def route (t : TargetABI) (r : RawRow) (sp cfa : UInt64) :
    Location → Option Location
  | .spill a => some (.spill a)
  | .reg i => do
    let (slot, number) ← destination t i
    match recovery r slot number cfa with
    | .CalleeRegister n => (origin t n).map Location.reg
    | .Memory a =>
      if sp ≤ a ∧ a.toNat + wordSize ≤ cfa.toNat then some (.spill a.toNat) else none
    | _ => none

/-- The abstract row uses a distance below the frame address and
indexes into the vector of saved registers. Reconstruct it directly
from the three words for this column. -/
noncomputable def decodeRule (t : TargetABI) (r : RawRow) (cfa : UInt64) (i : Nat) : Rule :=
  match destination t i with
  | none => .unavailable
  | some (slot, _) =>
    let (k, op, _) := row_rule r slot
    if k = sameValue then .same
    else if k = savedOffset then .offset (cfa.toNat - (cfa + op).toNat)
    else if k = otherRegister then ((origin t op).map Rule.register).getD .unavailable
    else .unavailable

noncomputable def decode (t : TargetABI) (r : RawRow) (cfa : UInt64) : Row :=
  ⟨cfa.toNat, decodeRule t r cfa⟩

private theorem spill (sp cfa a : UInt64) :
    (if wordSize ≤ cfa.toNat - a.toNat ∧ sp.toNat + (cfa.toNat - a.toNat) ≤ cfa.toNat then
        some (Location.spill (cfa.toNat - (cfa.toNat - a.toNat))) else none) =
    (if sp ≤ a ∧ a.toNat + wordSize ≤ cfa.toNat then some (.spill a.toNat) else none) := by
  have width : 0 < wordSize := by decide
  simp only [UInt64.le_iff_toNat_le]
  split <;> split
  · rw [Nat.sub_sub_self (by omega)]
  all_goals first | rfl | omega

theorem read_rule (t : TargetABI) (r : RawRow) (sp cfa : UInt64) (l : Location) :
    source sp.toNat (decode t r cfa) l = route t r sp cfa l := by
  cases l with
  | spill => rfl
  | reg i =>
    cases dest : destination t i with
    | none => simp [source, decode, decodeRule, route, dest]
    | some pair =>
      obtain ⟨slot, number⟩ := pair
      obtain ⟨k, op, len, found⟩ : ∃ k op len, row_rule r slot = (k, op, len) :=
        ⟨_, _, _, rfl⟩
      have back := inverse t i slot number dest
      have action := rule_meaning r slot k op len number cfa found
      by_cases same : k = sameValue
      · subst k
        simp [source, decode, decodeRule, route, dest, action, interpret, found, back,
          sameValue, unavailable]
      by_cases saved : k = savedOffset
      · subst k
        simp [source, decode, decodeRule, route, dest, action, interpret, found,
          savedOffset, sameValue, unavailable]
        have h := spill sp cfa (cfa + op)
        simp at h
        exact h
      by_cases other : k = otherRegister
      · subst k
        cases orig : origin t op <;>
          simp [source, decode, decodeRule, route, dest, action, interpret, found, orig,
            otherRegister, valueOffset, savedOffset, sameValue, unavailable]
      simp [source, decode, decodeRule, route, dest, action, interpret, found, same, saved, other]
      by_cases missing : k = unavailable
      · rw [ite_eq_left missing]
      rw [ite_eq_right missing]
      by_cases immediate : k = valueOffset
      · rw [ite_eq_left immediate]
      rw [ite_eq_right immediate]

/-! An unsupported CFA cannot produce a caller. Its projected
frame address is then the current SP, which fails the strict increase
test even for a spill that the other rules would leave in place. -/

noncomputable def rowsFrom (t : TargetABI) : UInt64 → List RawRow → List Row
  | _, [] => []
  | sp, r :: rs =>
    let cfa := (stack_cfa r (tag t) sp).getD sp
    decode t r cfa :: rowsFrom t cfa rs

/-- Trace a single caller location directly through the packed rows. -/
noncomputable def locate (t : TargetABI) (top : UInt64) :
    UInt64 → List RawRow → Location → Option Location
  | _, [], l => some l
  | sp, r :: rs, l =>
    match stack_cfa r (tag t) sp with
    | none => none
    | some cfa =>
      if advances sp top cfa then
        (locate t top cfa rs l).bind (route t r sp cfa)
      else none

/-- Recover successive banks, always looking up the previous one.
An unsupported base, a repeated address or a step past the top fails
closed for this allocation check. -/
noncomputable def walkRows (t : TargetABI) (top : UInt64) :
    UInt64 → View → List RawRow → View
  | _, bank, [] => bank
  | sp, bank, r :: rs =>
    match stack_cfa r (tag t) sp with
    | none => fun _ => none
    | some cfa =>
      if advances sp top cfa then
        walkRows t top cfa (fun l => (route t r sp cfa l).bind bank) rs
      else fun _ => none

theorem packed_trace (t : TargetABI) (top sp : UInt64) (rs : List RawRow) (l : Location) :
    trace top.toNat sp.toNat (rowsFrom t sp rs) l = locate t top sp rs l := by
  induction rs generalizing sp with
  | nil => rfl
  | cons r rs ih =>
    rw [rowsFrom, trace, locate]
    cases h : stack_cfa r (tag t) sp with
    | none => simp [decode]
    | some cfa =>
      have base : (decode t r cfa).cfa = cfa.toNat := rfl
      simp only [Option.getD_some, forward, base, ih]
      have step : source sp.toNat (decode t r cfa) = route t r sp cfa :=
        funext (read_rule t r sp cfa)
      rw [step]

theorem parallel (t : TargetABI) (top sp : UInt64) (bank : View) (rs : List RawRow) (l : Location) :
    walkRows t top sp bank rs l = (locate t top sp rs l).bind bank := by
  induction rs generalizing sp bank with
  | nil => rfl
  | cons r rs ih =>
    rw [walkRows, locate]
    cases h : stack_cfa r (tag t) sp with
    | none => rfl
    | some cfa =>
      dsimp only
      split
      · rw [ih, Option.bind_assoc]
      · rfl

theorem packed_walk (t : TargetABI) (top sp : UInt64) (bank : View) (rs : List RawRow)
    (l : Location) :
    unwind top.toNat sp.toNat bank (rowsFrom t sp rs) l = walkRows t top sp bank rs l := by
  rw [trace_exact, packed_trace, parallel]

/-- Follow the requested location to a register named by the ABI or to
an absolute spill. Two equal words do not justify two allocations of
the same location. -/
noncomputable def storage (t : TargetABI) (top sp : UInt64)
    (rs : List RawRow) (e : AllocationEntry) : Option Location :=
  (locate t top sp rs e.location).bind (Checked.address t)

def Correct (t : TargetABI) (env : List Slot) (bank : View) (top sp : UInt64)
    (rs : List RawRow) (entries : List AllocationEntry) : Prop :=
  (∀ e ∈ entries,
    selected env e.query (walkRows t top sp bank rs e.location) ∧
    ∃ actual, storage t top sp rs e = some actual ∧ inCalleeSavedOrSpill t actual) ∧
  NonAliasing (entries.filterMap (storage t top sp rs))

theorem locations (t : TargetABI) (env : List Slot) (bank : View) (top sp : UInt64)
    (rs : List RawRow) (entries : List AllocationEntry) :
    Checked.Correct t env bank top.toNat sp.toNat (rowsFrom t sp rs) entries ↔
      Correct t env bank top sp rs entries := by
  have atPark : Checked.physical t top.toNat sp.toNat (rowsFrom t sp rs) = storage t top sp rs := by
    funext e
    unfold Checked.physical storage
    rw [packed_trace]
  simp only [Checked.Correct, Correct, atPark, packed_walk]

/-- Admission uses the live bank. The corresponding conclusions below
refer to the bank read from the parked switch image. -/
noncomputable def accepts (t : TargetABI) (env : List Slot) (bank : View) (top sp : UInt64)
    (rs : List RawRow) (entries : List AllocationEntry) : Bool :=
  Checked.accepts t env bank top.toNat sp.toNat (rowsFrom t sp rs) entries

open FiberSwitch in
theorem arm_rows (s : CPU) (valid : Valid s) (top : UInt64) (env : List Slot)
    (rs : List RawRow) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_code s = some out ∧
      Reads .arm64 (fun p => out.mem (UInt64.ofNat p))
        (out.mem (s.x 0)).toNat top.toNat (s.x 0).toNat bank ∧
      (accepts .arm64 env (Arm.running s top.toNat) top s.sp rs entries = true ↔
        Correct .arm64 env bank top s.sp rs entries) := by
  obtain ⟨out, bank, ran, image, table⟩ :=
    arm_table s valid top.toNat env (rowsFrom .arm64 s.sp rs) entries
  exact ⟨out, bank, ran, image, table.trans (locations _ _ _ _ _ _ _)⟩

open FiberSwitchX86 in
theorem sysv_rows (p : Platform) (s : Machine) (base : Nat) (valid : Valid p s base)
    (top sp : UInt64) (start : s.rsp + wordBytes = sp.toNat) (env : List Slot)
    (rs : List RawRow) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_x86_code s = some out ∧
      Reads .sysvX64 (fun a => (out.mem a).word)
        (out.mem s.rdi).word.toNat top.toNat s.rdi bank ∧
      (accepts .sysvX64 env (SysV.running s top.toNat) top sp rs entries = true ↔
        Correct .sysvX64 env bank top sp rs entries) := by
  obtain ⟨out, bank, ran, image, table⟩ :=
    sysv_table p s base valid top.toNat env (rowsFrom .sysvX64 sp rs) entries
  rw [start] at table
  exact ⟨out, bank, ran, image, table.trans (locations _ _ _ _ _ _ _)⟩

-- This uses the Windows switch image and register layout. The input is
-- still a sequence of DWARF rows. Windows PE decoding is a separate path.
open Win64 in
theorem win_rows (s : Entry) (base : Nat) (valid : Valid s base) (top sp : UInt64)
    (start : s.rsp + FiberSwitchX86.wordBytes + homeBytes = sp.toNat) (env : List Slot)
    (rs : List RawRow) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_win_code s = some out ∧
      Reads .winX64 out.mem (out.mem s.rcx).toNat top.toNat s.rcx bank ∧
      (accepts .winX64 env (running s top.toNat) top sp rs entries = true ↔
        Correct .winX64 env bank top sp rs entries) := by
  obtain ⟨out, bank, ran, image, table⟩ :=
    win_table s base top.toNat valid env (rowsFrom .winX64 sp rs) entries
  rw [start] at table
  exact ⟨out, bank, ran, image, table.trans (locations _ _ _ _ _ _ _)⟩

-- Header field positions from src/cfi.ves.
def cfaKindWord : UInt64 := 0
def cfaRegisterWord : UInt64 := 1
def cfaOffsetWord : UInt64 := 2

/-- Writing a fitted column leaves all three words for an SP-based
frame address alone. This includes writes to the last (return) slot. -/
theorem same_cfa (r : RawRow) (i k op len abi sp : UInt64) (fit : Fits r i) :
    stack_cfa (set_rule r (some i) k op len).2 abi sp = stack_cfa r abi sp := by
  obtain ⟨pi, next, last, _⟩ := within _ _ fit
  unfold headerWords at pi
  have unchanged (x : UInt64) (before : x.toNat < headerWords) :
      word (set_rule r (some i) k op len).2 x = word r x := by
    unfold headerWords at before
    have d0 : point i ≠ x := by rw [Ne, ← UInt64.toNat_inj]; omega
    have d1 : point i + 1 ≠ x := by rw [Ne, ← UInt64.toNat_inj]; omega
    have d2 : point i + 2 ≠ x := by rw [Ne, ← UInt64.toNat_inj]; omega
    rw [write_column, read_other _ _ _ _ d2, read_other _ _ _ _ d1, read_other _ _ _ _ d0]
  rw [from_stack, from_stack]
  have kind : row_cfa_kind (set_rule r (some i) k op len).2 = row_cfa_kind r :=
    unchanged cfaKindWord (by decide)
  have reg : row_cfa_register (set_rule r (some i) k op len).2 = row_cfa_register r :=
    unchanged cfaRegisterWord (by decide)
  have offset : row_cfa_offset (set_rule r (some i) k op len).2 = row_cfa_offset r :=
    unchanged cfaOffsetWord (by decide)
  rw [kind, reg, offset]

/-- Apply one decoded register instruction and look up the column it
changes in the caller bank. The unmodified bank is the only source for
a register-to-register rule. -/
noncomputable def changed (t : TargetABI) (r : RawRow) (top sp : UInt64)
    (bank : View) (i : Nat) (slot kind op : UInt64) : Option UInt64 :=
  walkRows t top sp bank [(set_rule r (some slot) kind op 0).2] (.reg i)

theorem registers (t : TargetABI) (r : RawRow) (top sp cfa : UInt64) (bank : View)
    (i j : Nat) (slot number second other : UInt64)
    (dest : destination t i = some (slot, number))
    (src : destination t j = some (second, other))
    (fit : Fits r slot) (base : stack_cfa r (tag t) sp = some cfa)
    (step : advances sp top cfa = true) :
    changed t r top sp bank i slot unavailable 0 = none ∧
    changed t r top sp bank i slot sameValue 0 = bank (.reg i) ∧
    changed t r top sp bank i slot otherRegister other = bank (.reg j) := by
  have old := inverse t i slot number dest
  have fromOther := inverse t j second other src
  have one (k op : UInt64) :
      changed t r top sp bank i slot k op =
        (route t (set_rule r (some slot) k op 0).2 sp cfa (.reg i)).bind bank := by
    unfold changed
    rw [walkRows, same_cfa _ _ _ _ _ _ _ fit, base]
    simp [step, walkRows]
  have get (k op : UInt64) := explicit_rule r slot k op 0 number cfa fit
  rw [one, one, one]
  simp [route, dest, get, interpret, old, fromOther, sameValue, unavailable, savedOffset,
    valueOffset, otherRegister]

theorem frame_spill (t : TargetABI) (r : RawRow) (top sp cfa op : UInt64)
    (bank : View) (i : Nat) (slot number : UInt64)
    (dest : destination t i = some (slot, number)) (fit : Fits r slot)
    (base : stack_cfa r (tag t) sp = some cfa) (step : advances sp top cfa = true) :
    changed t r top sp bank i slot savedOffset op =
      if sp ≤ cfa + op ∧ (cfa + op).toNat + wordSize ≤ cfa.toNat then
        bank (.spill (cfa + op).toNat)
      else none := by
  unfold changed
  rw [walkRows, same_cfa _ _ _ _ _ _ _ fit, base]
  have get := explicit_rule r slot savedOffset op 0 number cfa fit
  simp [step, walkRows, route, dest, get]
  simp [interpret, savedOffset, sameValue, unavailable]
  split <;> rfl

end VesperProofs.EvidenceUnwind.Reader.CFI
