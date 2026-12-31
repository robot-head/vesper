/- The two switch symbols and their instruction semantics come from the
   preceding StateExports helpers. Rows describe the register and offset
   cases of Cursor::dwarf after decoding the CFI. Row production and
   agreement with the generated call sites are separate obligations. -/
namespace VesperProofs.EvidenceUnwind

open Vesper.HandlerEvidence

-- Registers use the order in RegisterFrame.general. A spill address is
-- absolute. Stack words live above the switch call, never in the saved
-- return slot, the publication cell or a partial word at the stack top.
abbrev View := Location → Option UInt64

def readable (sp top cell addr : Nat) : Bool :=
  decide (sp ≤ addr ∧ addr + wordSize ≤ top ∧ top < UInt64.size ∧
    (addr + wordSize ≤ cell ∨ cell + wordSize ≤ addr)) && addr % wordSize == 0

def view (sp top cell : Nat) (regs : List UInt64) (mem : Nat → UInt64) : View
  | .reg i => regs[i]?
  | .spill addr => if readable sp top cell addr then some (mem addr) else none

inductive Rule where
  | unavailable
  | same
  | register (source : Nat)
  | offset (belowCfa : Nat)

structure Row where
  cfa : Nat
  rule : Nat → Rule

def source (sp : Nat) (r : Row) : Location → Option Location
  | .spill a => some (.spill a)
  | .reg i =>
    match r.rule i with
    | .unavailable => none
    | .same => some (.reg i)
    | .register other => some (.reg other)
    | .offset n =>
      if wordSize ≤ n ∧ sp + n ≤ r.cfa then some (.spill (r.cfa - n)) else none

-- Walk frames innermost first, computing the caller's bank from the
-- callee's bank in parallel. Reject non-increasing or out-of-stack CFAs.
def unwind (top sp : Nat) (bank : View) : List Row → View
  | [] => bank
  | r :: rs =>
    if sp < r.cfa ∧ r.cfa ≤ top then
      unwind top r.cfa (fun l => (source sp r l).bind bank) rs
    else fun _ => none

-- Independently trace one requested location in reverse, from the caller
-- to the physical register or stack word at the park.
def trace (top sp : Nat) : List Row → Location → Option Location
  | [], l => some l
  | r :: rs, l =>
    if sp < r.cfa ∧ r.cfa ≤ top then (trace top r.cfa rs l).bind (source sp r)
    else none

theorem trace_exact (top sp : Nat) (bank : View) (rows : List Row) (l : Location) :
    unwind top sp bank rows l = (trace top sp rows l).bind bank := by
  induction rows generalizing bank sp with
  | nil => rfl
  | cons r rs ih =>
    rw [unwind, trace]
    split
    · rw [ih, Option.bind_assoc]
    · rfl

theorem spills_separate (sp top cell : Nat) (regs : List UInt64) (mem : Nat → UInt64)
    (a b : Nat) (x y : UInt64)
    (first : view sp top cell regs mem (.spill a) = some x)
    (second : view sp top cell regs mem (.spill b) = some y) (distinct : x ≠ y) :
    a + wordSize ≤ b ∨ b + wordSize ≤ a := by
  have different : a ≠ b := by
    intro eq
    subst a
    exact distinct (Option.some.inj (first.symm.trans second))
  simp [view, readable, wordSize] at first second ⊢
  omega

-- The allocation premise is about the machine *before* parking. A depth
-- calculation selects the source slot. Its actual live location is checked
-- against the unwind route, with no assumed identity in the parked image.
structure Allocation (env : List Slot) (q : Query) (bank : View)
    (top sp : Nat) (rows : List Row) (destination : Location) where
  depthIndex : Nat
  physical : Location
  resolved : depth q (env.map Slot.site) = some depthIndex
  live : ∀ slot, env.reverse[depthIndex]? = some slot →
    slot.identity < UInt64.size ∧ bank physical = some (UInt64.ofNat slot.identity)
  route : trace top sp rows destination = some physical

def selected (env : List Slot) (q : Query) (answer : Option UInt64) : Prop :=
  ∃ slot, dispatch q env = some slot ∧ answer.map UInt64.toNat = some slot.identity

theorem lexical_unwind {env : List Slot} {q : Query} {bank : View}
    {top sp : Nat} {rows : List Row} {destination : Location}
    (a : Allocation env q bank top sp rows destination) :
    selected env q (unwind top sp bank rows destination) := by
  have bound := depth_in_bounds _ _ _ a.resolved
  rw [List.length_map] at bound
  have fits : a.depthIndex < env.reverse.length := by simpa
  let slot := env.reverse[a.depthIndex]
  have present : env.reverse[a.depthIndex]? = some slot := List.getElem?_eq_getElem fits
  obtain ⟨small, held⟩ := a.live slot present
  refine ⟨slot, ?_, ?_⟩
  · rw [← lexical_load, load, a.resolved, Option.bind_some]
    exact present
  · rw [trace_exact, a.route, Option.bind_some, held, Option.map_some,
        UInt64.toNat_ofNat_of_lt' small]

/-! ## Checking an entire allocation at a park

Resolve a query against the installation vector and follow its unwind
route back to the live machine. Check the word there against the selected
installation. Compare *locations* separately so equal words cannot hide
an alias. Register numbers in a row index the general-register vector. -/

namespace Checked

def address (abi : TargetABI) : Location → Option Location
  | .reg i => ((calleeSaved abi)[i]?).map Location.reg
  | .spill a => some (.spill a)

def physical (abi : TargetABI) (top sp : Nat) (rows : List Row)
    (e : AllocationEntry) : Option Location :=
  (trace top sp rows e.location).bind (address abi)

def matchesEntry (env : List Slot) (bank : View) (top sp : Nat)
    (rows : List Row) (e : AllocationEntry) : Bool :=
  match load env.reverse (depth e.query (env.map Slot.site)) with
  | none => false
  | some slot =>
    ((trace top sp rows e.location).bind bank).map UInt64.toNat == some slot.identity

theorem matches_exact (env : List Slot) (bank : View) (top sp : Nat)
    (rows : List Row) (e : AllocationEntry) :
    matchesEntry env bank top sp rows e = true ↔
      selected env e.query (unwind top sp bank rows e.location) := by
  rw [matchesEntry, lexical_load, selected, trace_exact]
  cases dispatch e.query env <;> simp

/-- Every successful read names a callee-saved register of this ABI or a
complete aligned word apart from the switch's publication cell. -/
theorem read_location (abi : TargetABI) (top sp cell : Nat)
    (regs : List UInt64) (mem : Nat → UInt64)
    (size : regs.length = (calleeSaved abi).length)
    (l : Location) (w : UInt64) (found : view sp top cell regs mem l = some w) :
    ∃ actual, address abi l = some actual ∧ inCalleeSavedOrSpill abi actual := by
  cases l with
  | reg i =>
    have bound : i < regs.length := List.getElem?_eq_some_iff.mp found |>.choose
    have fits : i < (calleeSaved abi).length := size ▸ bound
    exact ⟨.reg ((calleeSaved abi)[i]), by simp [address, fits], List.getElem_mem fits⟩
  | spill a =>
    simp only [view] at found
    split at found
    · rename_i read
      simp only [readable, Bool.and_eq_true, beq_iff_eq] at read
      exact ⟨.spill a, rfl, read.2⟩
    · contradiction

def accepts (abi : TargetABI) (env : List Slot) (bank : View) (top sp : Nat)
    (rows : List Row) (entries : List AllocationEntry) : Bool :=
  entries.all (matchesEntry env bank top sp rows) &&
    decide (entries.filterMap (physical abi top sp rows)).Nodup

def Correct (abi : TargetABI) (env : List Slot) (bank : View) (top sp : Nat)
    (rows : List Row) (entries : List AllocationEntry) : Prop :=
  (∀ e ∈ entries,
    selected env e.query (unwind top sp bank rows e.location) ∧
    ∃ actual, physical abi top sp rows e = some actual ∧ inCalleeSavedOrSpill abi actual) ∧
  NonAliasing (entries.filterMap (physical abi top sp rows))

theorem apart (abi : TargetABI) {ls : List Location}
    (valid : ∀ l ∈ ls, inCalleeSavedOrSpill abi l)
    (unique : ls.Nodup) : NonAliasing ls := by
  induction ls with
  | nil => exact .nil
  | cons l rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    refine List.Pairwise.cons ?_ (ih (fun a h => valid a (List.mem_cons_of_mem _ h)) tail)
    intro r mem
    have ne : l ≠ r := fun eq => fresh (eq ▸ mem)
    have left := valid l (List.mem_cons_self ..)
    have right := valid r (List.mem_cons_of_mem _ mem)
    cases l <;> cases r
    · exact fun eq => ne (congrArg Location.reg eq)
    · trivial
    · trivial
    · exact aligned_distinct_spills_disjoint left right (fun eq => ne (congrArg Location.spill eq))

theorem accepts_exact (abi : TargetABI) (env : List Slot) (top sp cell : Nat)
    (regs : List UInt64) (mem : Nat → UInt64)
    (size : regs.length = (calleeSaved abi).length)
    (rows : List Row) (entries : List AllocationEntry) :
    accepts abi env (view sp top cell regs mem) top sp rows entries = true ↔
      Correct abi env (view sp top cell regs mem) top sp rows entries := by
  rw [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  simp only [matches_exact]
  constructor
  · rintro ⟨good, unique⟩
    have available (e : AllocationEntry) (he : e ∈ entries) :
        ∃ actual, physical abi top sp rows e = some actual ∧ inCalleeSavedOrSpill abi actual := by
      obtain ⟨slot, _, held⟩ := good e he
      rw [trace_exact] at held
      unfold physical
      cases route : trace top sp rows e.location with
      | none => simp [route] at held
      | some l =>
        rw [route, Option.bind_some] at held
        cases read : view sp top cell regs mem l with
        | none => simp [read] at held
        | some w => exact read_location abi top sp cell regs mem size l w read
    refine ⟨fun e he => ⟨good e he, available e he⟩, apart abi ?_ unique⟩
    intro l inside
    obtain ⟨e, he, atLoc⟩ := List.mem_filterMap.mp inside
    obtain ⟨a, ha, valid⟩ := available e he
    rwa [Option.some.inj (atLoc.symm.trans ha)]
  · rintro ⟨good, free⟩
    exact ⟨fun e he => (good e he).1, nonAliasing_nodup free⟩

/-- The two caller registers request the same innermost slot. Distinct
aligned spills are legal even when their contents coincide. An alias, a
partial word, the publication cell, the outer identity, a reversed frame
and an out-of-range register are all rejected. -/
theorem equal_words :
    let env : List Slot := [⟨⟨1, 2, none⟩, 7⟩, ⟨⟨1, 3, none⟩, 11⟩]
    let entries : List AllocationEntry := [⟨.effect 1, .reg 0⟩, ⟨.effect 1, .reg 1⟩]
    let test := fun (cell cfa : Nat) (first : Rule) (word : UInt64) =>
      accepts .sysvX64 env (view 64 128 cell [7, 7, 7, 7, 7, 7] (fun _ => word)) 128 64
        [⟨cfa, fun i => if i = 0 then first else .offset 8⟩] entries
    test 0 96 (.offset 16) 7 = true ∧
    test 0 96 (.offset 8) 7 = false ∧
    test 0 96 (.offset 12) 7 = false ∧
    test 80 96 (.offset 16) 7 = false ∧
    test 0 96 (.offset 16) 11 = false ∧
    test 0 64 (.offset 16) 7 = false ∧
    test 0 96 (.register 6) 7 = false := by
  decide +kernel

end Checked

namespace Arm

open FiberSwitch

-- X19 through X29. The link register and floating-point slots are not
-- general-purpose evidence locations.
def registerCount := 11

def running (s : CPU) (top : Nat) : View :=
  view s.sp.toNat top (s.x 0).toNat ((registers s).take registerCount)
    (fun p => s.mem (UInt64.ofNat p))

noncomputable def parked (s out : CPU) (top : Nat) : View :=
  let base := out.mem (s.x 0)
  view (base.toNat + frameBytes) top (s.x 0).toNat
    ((readWords out.mem base 0 frameWords).take registerCount)
    (fun p => out.mem (UInt64.ofNat p))

theorem image (s : CPU) (valid : Valid s) (top : Nat) :
    ∃ out, execute switch_code s = some out ∧ parked s out top = running s top := by
  obtain ⟨out, ran, _, _, _, _, _, _, _, _, _, ptr, sp, _, saved, outside⟩ :=
    switch_refines s valid
  refine ⟨out, ran, ?_⟩
  simp only [parked, running, ptr, sp, saved]
  funext l
  cases l with
  | reg => rfl
  | spill p =>
    simp only [view]
    split
    · rename_i hp
      simp only [readable, Bool.and_eq_true, wordSize] at hp
      have bounds := of_decide_eq_true hp.1
      have address : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt' (by omega)
      rw [outside _ (by intro eq; rw [eq] at address; omega)
        (Or.inr (by rw [address]; unfold frameWords wordBytes; unfold frameBytes at sp; omega))]
    · rfl

theorem lexical_park (s : CPU) (valid : Valid s) (top : Nat)
    (env : List Slot) (q : Query) (rows : List Row) (dst : Location)
    (a : Allocation env q (running s top) top s.sp.toNat rows dst) :
    ∃ out, execute switch_code s = some out ∧
      selected env q (unwind top s.sp.toNat (parked s out top) rows dst) := by
  obtain ⟨out, ran, eq⟩ := image s valid top
  exact ⟨out, ran, eq.symm ▸ lexical_unwind a⟩

/-- One execution preserves the whole table. The pre-park check reads
the actual register vector and live stack, with no separate routing or
non-aliasing hypothesis. -/
theorem allocation_table (s : CPU) (valid : Valid s) (top : Nat)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out, execute switch_code s = some out ∧
      (Checked.accepts .arm64 env (running s top) top s.sp.toNat rows entries = true ↔
        Checked.Correct .arm64 env (parked s out top) top s.sp.toNat rows entries) := by
  obtain ⟨out, ran, eq⟩ := image s valid top
  refine ⟨out, ran, ?_⟩
  rw [eq]
  exact Checked.accepts_exact .arm64 env top s.sp.toNat (s.x 0).toNat
    ((registers s).take registerCount) (fun p => s.mem (UInt64.ofNat p)) rfl rows entries

end Arm

namespace SysV

open FiberSwitchX86

def general (r : Preserved) : List UInt64 := [r.r15, r.r14, r.r13, r.r12, r.rbx, r.rbp]

def running (s : Machine) (top : Nat) : View :=
  view (s.rsp + wordBytes) top s.rdi (general s.saved) (fun p => (s.mem p).word)

def parked (s out : Machine) (top : Nat) : View :=
  let base := (out.mem s.rdi).word.toNat
  view (base + frameBytes) top s.rdi (general (readFrame out.mem base))
    (fun p => (out.mem p).word)

theorem image (p : Platform) (s : Machine) (base : Nat) (valid : Valid p s base) (top : Nat) :
    ∃ out, execute switch_x86_code s = some out ∧ parked s out top = running s top := by
  obtain ⟨out, ran, _, _, _, _, _, _, _, _, ptr, saved, _, _, _, _, _, outside⟩ :=
    switch_correct p s base valid
  refine ⟨out, ran, ?_⟩
  have sp : base + frameBytes = s.rsp + wordBytes := by rw [valid.entry]; rfl
  simp only [parked, running, ptr, sp, saved]
  funext l
  cases l with
  | reg => rfl
  | spill addr =>
    simp only [view]
    split
    · rename_i hp
      simp only [readable, Bool.and_eq_true, decide_eq_true_eq, wordSize, wordBytes,
        valid.entry] at hp
      rw [outside _ (Or.inr (by omega)) (by omega)]
    · rfl

theorem lexical_park (p : Platform) (s : Machine) (base : Nat)
    (valid : Valid p s base) (top : Nat) (env : List Slot) (q : Query)
    (rows : List Row) (dst : Location)
    (a : Allocation env q (running s top) top (s.rsp + wordBytes) rows dst) :
    ∃ out, execute switch_x86_code s = some out ∧
      selected env q (unwind top (s.rsp + wordBytes) (parked s out top) rows dst) := by
  obtain ⟨out, ran, eq⟩ := image p s base valid top
  exact ⟨out, ran, eq.symm ▸ lexical_unwind a⟩

theorem allocation_table (p : Platform) (s : Machine) (base : Nat)
    (valid : Valid p s base) (top : Nat)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out, execute switch_x86_code s = some out ∧
      (Checked.accepts .sysvX64 env (running s top) top (s.rsp + wordBytes) rows entries = true ↔
        Checked.Correct .sysvX64 env (parked s out top) top (s.rsp + wordBytes) rows entries) := by
  obtain ⟨out, ran, eq⟩ := image p s base valid top
  refine ⟨out, ran, ?_⟩
  rw [eq]
  exact Checked.accepts_exact .sysvX64 env top (s.rsp + wordBytes) s.rdi
    (general s.saved) (fun a => (s.mem a).word) rfl rows entries

end SysV

end VesperProofs.EvidenceUnwind
