import VerifiedCodegen

/-!
Composition of the existing instruction-selection simulation for finite,
straight-line slot-IR programs. `Admissible` is a semantic verification
condition: each reachable row has in-range operands, and explicit hardware
faults/control rows are excluded. It is not a theorem about Rust lowering,
frame/call conventions, byte encodings, or the source checker.
-/
namespace Vesper.CodegenComposition
open Vesper.VerifiedCodegen

/-- Slot execution stops at the first abort. -/
def execute (rows : List Lir) : Store → Res Store :=
  rows.foldr (fun row rest store => (lirStep row store).bind rest) Res.ok

@[simp] theorem execute_cons (row : Lir) (rest : List Lir) (store : Store) :
    execute (row :: rest) store = (lirStep row store).bind (execute rest) := rfl

/-- Flatten the actual selection table, without introducing a new selector. -/
def compile (rows : List Lir) : List M := rows.flatMap select

/-- Preconditions for every reachable row, computed over source execution.
An abort does not require facts about its unreachable suffix. -/
noncomputable def Admissible : List Lir → Store → Prop
  | [], _ => True
  | row :: rest, s => DataRow row ∧ row ≠ .trap .fault ∧ Typed row s ∧
      ∀ next, lirStep row s = .ok next → Admissible rest next

theorem run_append (first second : List M) (m : Mach) :
    run (first ++ second) m = (run first m).bind (run second) := by
  induction first generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, run]
    cases h : Mach.step i m <;> simp [Res.bind, ih]

theorem compile_append (first second : List Lir) :
    compile (first ++ second) = compile first ++ compile second := by
  simp [compile, List.flatMap_append]

theorem execute_append (first second : List Lir) (s : Store) :
    execute (first ++ second) s = (execute first s).bind (execute second) := by
  induction first generalizing s with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.cons_append, execute_cons]
    cases h : lirStep row s <;> simp [Res.bind, ih]

/-- Forward simulation of the entire flattened instruction stream. -/
theorem compiled_program_simulates (rows : List Lir) (s : Store) (m : Mach)
    (typed : Admissible rows s) (related : Rel s m) :
    Sim (execute rows s) (run (compile rows) m) := by
  induction rows generalizing s m with
  | nil => exact related
  | cons row rest ih =>
    obtain ⟨data, _, operands, tail⟩ := typed
    have sim := select_simulates row s m related data operands
    simp only [compile, List.flatMap_cons, run_append, execute_cons]
    cases hs : lirStep row s with
    | ok next =>
      cases hm : run (select row) m with
      | ok machine =>
        have rel : Rel next machine := by simpa [hs, hm, Sim] using sim
        simpa [compile, Res.bind] using ih next machine (tail next hs) rel
      | abort failure => simp [hs, hm, Sim] at sim
    | abort failure =>
      cases hm : run (select row) m with
      | ok machine => simp [hs, hm, Sim] at sim
      | abort targetFailure =>
        simpa [hs, hm, Sim, Res.bind] using sim

/-- Logical row execution cannot manufacture a hardware fault. -/
theorem row_has_no_fault (row : Lir) (s : Store) (safe : row ≠ .trap .fault) :
    lirStep row s ≠ .abort .fault := by
  cases row <;> simp_all [lirStep]
  case arith op k d a b =>
    cases op <;> simp [checkedArith] <;> split <;> try simp_all
    all_goals split <;> simp_all
  case neg k d a => split <;> simp

theorem execution_has_no_fault (rows : List Lir) (s : Store)
    (typed : Admissible rows s) : execute rows s ≠ .abort .fault := by
  induction rows generalizing s with
  | nil => simp [execute]
  | cons row rest ih =>
    obtain ⟨_, safe, _, tail⟩ := typed
    have noFault := row_has_no_fault row s safe
    simp only [execute_cons]
    cases hs : lirStep row s with
    | ok next => simpa [Res.bind] using ih next (tail next hs)
    | abort failure => simpa [hs, Res.bind] using noFault

/-- The complete selected stream cannot fault, not just each isolated row. -/
theorem compiled_program_has_no_fault (rows : List Lir) (s : Store) (m : Mach)
    (typed : Admissible rows s) (related : Rel s m) :
    run (compile rows) m ≠ .abort .fault := by
  have simulation := compiled_program_simulates rows s m typed related
  have noFault := execution_has_no_fault rows s typed
  intro bad
  cases hs : execute rows s with
  | ok next => simp [hs, bad, Sim] at simulation
  | abort failure =>
    have same : failure = .fault := by simpa [hs, bad, Sim] using simulation
    exact noFault (hs.trans (congrArg Res.abort same))

/-- Aborting prefixes prevent execution of arbitrary suffixes on both sides. -/
theorem abort_skips_suffix (first second : List Lir) (s : Store) (m : Mach)
    (typed : Admissible first s) (related : Rel s m) (failure : Failure)
    (aborts : execute first s = .abort failure) :
    execute (first ++ second) s = .abort failure ∧
      run (compile (first ++ second)) m = .abort failure := by
  constructor
  · simp [execute_append, aborts]
  · have sim := compiled_program_simulates first s m typed related
    cases hm : run (compile first) m with
    | ok next => simp [aborts, hm, Sim] at sim
    | abort target =>
      have same : failure = target := by simpa [aborts, hm, Sim] using sim
      simp [compile_append, run_append, hm, same]

/-- A row cannot rely on the initial store after a preceding row changes it. -/
theorem ill_typed_continuation_rejected (s : Store) :
    ¬ Admissible [.const 0 2, .not 1 0] s := by
  simp [Admissible, DataRow, Typed, lirStep, InRange, Kind.lo, Kind.hi, upd]

def overflowExample : List Lir :=
  [.const 0 255, .const 1 1, .arith .add .u8 2 0 1, .trap .fault]

/-- The final fault is unreachable because checked addition aborts first. -/
theorem overflow_example (s : Store) :
    Admissible overflowExample s ∧ execute overflowExample s = .abort .overflow := by
  simp [overflowExample, Admissible, DataRow, Typed, lirStep, execute,
    checkedArith, fits, InRange, Kind.lo, Kind.hi, upd, Res.bind]

theorem compiled_overflow_example (s : Store) (m : Mach) (related : Rel s m) :
    run (compile overflowExample) m = .abort .overflow := by
  simpa using (abort_skips_suffix overflowExample [] s m
    (overflow_example s).1 related .overflow (overflow_example s).2).2

def additionExample : List Lir :=
  [.const 0 40, .const 1 2, .arith .add .u8 2 0 1]

theorem addition_example (s : Store) :
    Admissible additionExample s ∧
      execute additionExample s = .ok (upd (upd (upd s (.slot 0) 40) (.slot 1) 2) (.slot 2) 42) := by
  simp [additionExample, Admissible, DataRow, Typed, lirStep, execute,
    checkedArith, fits, InRange, Kind.lo, Kind.hi, upd, Res.bind]

theorem compiled_addition_example (s : Store) (m : Mach) (related : Rel s m) :
    ∃ result, run (compile additionExample) m = .ok result ∧ result.mem (.slot 2) = 42 := by
  have sim := compiled_program_simulates additionExample s m (addition_example s).1 related
  rw [(addition_example s).2] at sim
  cases hm : run (compile additionExample) m with
  | abort failure => simp [hm, Sim] at sim
  | ok result =>
    refine ⟨result, rfl, ?_⟩
    have rel := (show Rel _ result from by simpa [hm, Sim] using sim) (.slot 2)
    simpa [upd, enc, W] using rel

/-- A slot-IR sequence annotated with proof-only ghost obligations that emit no
machine instructions and perform no store updates. -/
inductive AnnotatedLir where
  | runtime (row : Lir)
  | ghost (obligation : Prop) (discharged : obligation)

/-- Erase all proof-only ghost annotations, preserving runtime slot-IR rows in order. -/
def eraseGhostRows : List AnnotatedLir → List Lir
  | [] => []
  | .runtime row :: rest => row :: eraseGhostRows rest
  | .ghost _ _ :: rest => eraseGhostRows rest

/-- Execute an annotated slot-IR program; ghost annotations are silent identities. -/
def executeAnnotated : List AnnotatedLir → Store → Res Store
  | [], s => .ok s
  | .runtime row :: rest, s => (lirStep row s).bind (executeAnnotated rest)
  | .ghost _ _ :: rest, s => executeAnnotated rest s

/-- Admissibility for an annotated slot-IR program checks every reachable runtime row. -/
noncomputable def AdmissibleAnnotated : List AnnotatedLir → Store → Prop
  | [], _ => True
  | .runtime row :: rest, s =>
    DataRow row ∧ row ≠ .trap .fault ∧ Typed row s ∧
      ∀ next, lirStep row s = .ok next → AdmissibleAnnotated rest next
  | .ghost _ _ :: rest, s => AdmissibleAnnotated rest s

theorem admissible_erase_iff (prog : List AnnotatedLir) (s : Store) :
    AdmissibleAnnotated prog s ↔ Admissible (eraseGhostRows prog) s := by
  induction prog generalizing s with
  | nil => simp [AdmissibleAnnotated, eraseGhostRows, Admissible]
  | cons item rest ih =>
    cases item with
    | ghost _ _ => exact ih s
    | runtime row =>
      simp only [AdmissibleAnnotated, eraseGhostRows, Admissible]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun next => imp_congr_right fun _ => ih next

theorem execute_annotated_erases (prog : List AnnotatedLir) (s : Store) :
    executeAnnotated prog s = execute (eraseGhostRows prog) s := by
  induction prog generalizing s with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | ghost _ _ => exact ih s
    | runtime row =>
      simp only [executeAnnotated, eraseGhostRows, execute_cons]
      cases lirStep row s <;> simp [Res.bind, ih]

/-- Forward simulation from ghost-annotated slot IR to the erased compiled target machine code. -/
theorem annotated_lir_machine_simulates (prog : List AnnotatedLir) (s : Store) (m : Mach)
    (typed : AdmissibleAnnotated prog s) (related : Rel s m) :
    Sim (executeAnnotated prog s) (run (compile (eraseGhostRows prog)) m) := by
  rw [execute_annotated_erases]
  exact compiled_program_simulates (eraseGhostRows prog) s m
    ((admissible_erase_iff prog s).mp typed) related

/-- Erasing checked ghost rows preserves absence of hardware faults on target execution. -/
theorem annotated_lir_has_no_fault (prog : List AnnotatedLir) (s : Store) (m : Mach)
    (typed : AdmissibleAnnotated prog s) (related : Rel s m) :
    run (compile (eraseGhostRows prog)) m ≠ .abort .fault :=
  compiled_program_has_no_fault (eraseGhostRows prog) s m
    ((admissible_erase_iff prog s).mp typed) related

end Vesper.CodegenComposition

#print axioms Vesper.CodegenComposition.execute_cons
#print axioms Vesper.CodegenComposition.run_append
#print axioms Vesper.CodegenComposition.compile_append
#print axioms Vesper.CodegenComposition.execute_append
#print axioms Vesper.CodegenComposition.compiled_program_simulates
#print axioms Vesper.CodegenComposition.row_has_no_fault
#print axioms Vesper.CodegenComposition.execution_has_no_fault
#print axioms Vesper.CodegenComposition.compiled_program_has_no_fault
#print axioms Vesper.CodegenComposition.abort_skips_suffix

#print axioms Vesper.CodegenComposition.ill_typed_continuation_rejected
#print axioms Vesper.CodegenComposition.overflow_example
#print axioms Vesper.CodegenComposition.compiled_overflow_example
#print axioms Vesper.CodegenComposition.addition_example
#print axioms Vesper.CodegenComposition.compiled_addition_example
#print axioms Vesper.CodegenComposition.admissible_erase_iff
#print axioms Vesper.CodegenComposition.execute_annotated_erases
#print axioms Vesper.CodegenComposition.annotated_lir_machine_simulates
#print axioms Vesper.CodegenComposition.annotated_lir_has_no_fault
