import TerminalQueueExtract

namespace Vesper.TerminalQueue

def Live {α : Type} (rows : Array α) (head : UInt64) (xs : List α) : Prop :=
  ∃ pre, rows.toList = pre ++ xs ∧ head.toNat = pre.length ∧ rows.size < 2^64

theorem push {α : Type} {rows : Array α} {head : UInt64} {xs : List α}
    (h : Live rows head xs) (room : rows.size + 1 < 2^64) (x : α) :
    Live (rows.push x) head (xs ++ [x]) := by
  obtain ⟨pre, eq, hd, _⟩ := h
  exact ⟨pre, by simp [eq], hd, by simpa using room⟩

theorem count {α : Type} {rows : Array α} {head : UInt64} {xs : List α}
    (h : Live rows head xs) : (rows.size.toUInt64 - head).toNat = xs.length := by
  obtain ⟨pre, eq, hd, fits⟩ := h
  have size : rows.size = pre.length + xs.length := by
    simpa using congrArg List.length eq
  have sizeNat : rows.size.toUInt64.toNat = rows.size := Nat.mod_eq_of_lt fits
  rw [UInt64.toNat_sub, sizeNat, hd]
  omega

theorem ready_count (s : SchedulerState) (xs : List ReadyEntry)
    (h : Live s.ready s.ready_head xs) : (scheduler_ready_count s).toNat = xs.length :=
  count h
theorem completed_count (s : SchedulerState) (xs : List UInt64)
    (h : Live s.completed s.completed_head xs) : (scheduler_completed_count s).toNat = xs.length :=
  count h
theorem failure_count (s : SchedulerState) (xs : List UInt32)
    (h : Live s.failures s.failures_head xs) : (scheduler_failure_count s).toNat = xs.length :=
  count h

theorem complete_step (s : SchedulerState) (x : UInt64) :
    (scheduler_apply_step s (.Complete x)).2 = {s with completed := s.completed.push x} := rfl
theorem fail_step (s : SchedulerState) (x : UInt32) :
    (scheduler_apply_step s (.Failed x)).2 = {s with failures := s.failures.push x} := rfl
theorem yield_step (s : SchedulerState) (x : UInt64) :
    (scheduler_apply_step s (.Yield x)).2 = {s with ready := s.ready.push ⟨x, .Yield⟩} := rfl
theorem io_step (s : SchedulerState) (x : UInt64) :
    (scheduler_apply_step s (.Io x)).2 = {s with in_flight := s.in_flight + 1} := rfl

theorem enqueue (s : SchedulerState) (id : UInt64) (ok : Bool) (bytes : UInt64) (err : UInt32) :
    (scheduler_enqueue_io s id ok bytes err).2 =
    {s with in_flight := (if 0 < s.in_flight then s.in_flight - 1 else s.in_flight), ready := s.ready.push ⟨id, if ok then .IoOk bytes else .IoErr err⟩} := by
  simp only [scheduler_enqueue_io, «$block_scheduler_enqueue_io_0», decide_eq_true_eq]
  split <;> cases ok <;> rfl

theorem idle (s : SchedulerState) (xs : List ReadyEntry)
    (h : Live s.ready s.ready_head xs) :
    scheduler_is_idle s = true ↔ xs = [] ∧ s.in_flight = 0 := by
  have c := ready_count s xs h
  simp only [scheduler_is_idle, «$block_scheduler_is_idle_0», «$block_scheduler_is_idle_1», «$block_scheduler_is_idle_2», «$block_scheduler_is_idle_3»]
  change (if scheduler_ready_count s == 0 then s.in_flight == 0 else false) = true ↔ _
  by_cases z : scheduler_ready_count s = 0
  · have nil : xs = [] := by
      rw [z] at c
      exact List.length_eq_zero_iff.mp c.symm
    simp [z, nil]
  · have nonempty : xs ≠ [] := by
      intro eq
      subst xs
      exact z (UInt64.toNat_inj.mp c)
    simp [z, nonempty]

theorem empty_data {α : Type} {rows : Array α} {head : UInt64}
    (h : Live rows head []) : rows.size.toUInt64 ≤ head := by
  obtain ⟨pre, eq, hd, fits⟩ := h
  have size : rows.size = pre.length := by simpa using congrArg List.length eq
  have n : rows.size.toUInt64.toNat = rows.size := Nat.mod_eq_of_lt fits
  exact UInt64.le_iff_toNat_le.mpr (by omega)

theorem next_data {α : Type} {rows : Array α} {head : UInt64} {x : α} {xs : List α}
    (h : Live rows head (x::xs)) :
    ¬ rows.size.toUInt64 ≤ head ∧ rows[head.toNat]? = some x ∧
    ((head + 1 = rows.size.toUInt64) ↔ xs = []) ∧
    Live rows (head+1) xs := by
  obtain ⟨pre, eq, hd, fits⟩ := h
  have size : rows.size = pre.length + 1 + xs.length := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg List.length eq
  have n : rows.size.toUInt64.toNat = rows.size := Nat.mod_eq_of_lt fits
  have plus : (head+1).toNat = pre.length + 1 := by
    rw [UInt64.toNat_add, hd]
    change (pre.length + 1) % (2^64) = pre.length + 1
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have := UInt64.le_iff_toNat_le.mp k
    omega
  · rw [← Array.getElem?_toList, eq, hd]
    simp
  · rw [← UInt64.toNat_inj, plus, n]
    constructor
    · intro a
      exact List.length_eq_zero_iff.mp (by omega)
    · intro a
      simp [a] at size
      omega
  · exact ⟨pre ++ [x], by simp [eq], by simp [plus], fits⟩

theorem completed_empty (s : SchedulerState) (h : Live s.completed s.completed_head []) :
    scheduler_take_completed s = (none,s) := by
  simp [scheduler_take_completed, empty_data h]

theorem failure_empty (s : SchedulerState) (h : Live s.failures s.failures_head []) :
    scheduler_take_failure s = (none,s) := by
  simp [scheduler_take_failure, empty_data h]

theorem completed_next (s : SchedulerState) (x : UInt64) (xs : List UInt64)
    (h : Live s.completed s.completed_head (x::xs)) :
    scheduler_take_completed s =
      (some x, if xs = [] then {s with completed := #[], completed_head := 0}
        else {s with completed_head := s.completed_head+1}) := by
  obtain ⟨guard, row, last, _⟩ := next_data h
  simp [scheduler_take_completed, guard, row, «Option::unwrap_or», last]
  split <;> rfl

theorem failure_next (s : SchedulerState) (x : UInt32) (xs : List UInt32)
    (h : Live s.failures s.failures_head (x::xs)) :
    scheduler_take_failure s =
      (some x, if xs = [] then {s with failures := #[], failures_head := 0}
        else {s with failures_head := s.failures_head+1}) := by
  obtain ⟨guard, row, last, _⟩ := next_data h
  simp [scheduler_take_failure, guard, row, «Option::unwrap_or», last]
  split <;> rfl

theorem completed_pop (s : SchedulerState) (x : UInt64) (xs : List UInt64)
    (h : Live s.completed s.completed_head (x::xs)) :
    Live (scheduler_take_completed s).2.completed (scheduler_take_completed s).2.completed_head xs := by
  rw [completed_next s x xs h]
  split
  · next eq => subst xs; exact ⟨[], rfl, rfl, by change 0 < 2^64; decide⟩
  · exact (next_data h).2.2.2

theorem failure_pop (s : SchedulerState) (x : UInt32) (xs : List UInt32)
    (h : Live s.failures s.failures_head (x::xs)) :
    Live (scheduler_take_failure s).2.failures (scheduler_take_failure s).2.failures_head xs := by
  rw [failure_next s x xs h]
  split
  · next eq => subst xs; exact ⟨[], rfl, rfl, by change 0 < 2^64; decide⟩
  · exact (next_data h).2.2.2


inductive Action where
  | complete (value : UInt64)
  | failed (code : UInt32)
  | takeCompleted
  | takeFailure
  | yield (id : UInt64)
  | issue (id : UInt64)
  | arrived (id : UInt64) (ok : Bool) (bytes : UInt64) (err : UInt32)

abbrev Answer := Option UInt64 × Option UInt32
abbrev View := List UInt64 × List UInt32

def sourceStep (s : SchedulerState) : Action → Answer × SchedulerState
  | .complete x => ((none,none), (scheduler_apply_step s (.Complete x)).2)
  | .failed x => ((none,none), (scheduler_apply_step s (.Failed x)).2)
  | .takeCompleted => let (x,t) := scheduler_take_completed s; ((x,none),t)
  | .takeFailure => let (x,t) := scheduler_take_failure s; ((none,x),t)
  | .yield x => ((none,none), (scheduler_apply_step s (.Yield x)).2)
  | .issue x => ((none,none), (scheduler_apply_step s (.Io x)).2)
  | .arrived id ok bytes err => ((none,none), (scheduler_enqueue_io s id ok bytes err).2)

def reference (v : View) : Action → Answer × View
  | .complete x => ((none,none), (v.1 ++ [x],v.2))
  | .failed x => ((none,none), (v.1,v.2 ++ [x]))
  | .takeCompleted => ((v.1.head?,none),(v.1.drop 1,v.2))
  | .takeFailure => ((none,v.2.head?),(v.1,v.2.drop 1))
  | _ => ((none,none),v)

def Models (s : SchedulerState) (v : View) : Prop :=
  Live s.completed s.completed_head v.1 ∧ Live s.failures s.failures_head v.2

def Fits (s : SchedulerState) : Action → Prop
  | .complete _ => s.completed.size + 1 < 2^64
  | .failed _ => s.failures.size + 1 < 2^64
  | _ => True

theorem model_initial : Models scheduler_new ([],[]) :=
  ⟨⟨[],rfl,rfl,by decide⟩,⟨[],rfl,rfl,by decide⟩⟩

theorem step_refines (s : SchedulerState) (v : View) (a : Action)
    (h : Models s v) (fits : Fits s a) :
    (sourceStep s a).1 = (reference v a).1 ∧
    Models (sourceStep s a).2 (reference v a).2 := by
  rcases v with ⟨cs,fs⟩
  rcases h with ⟨hc,hf⟩
  cases a with
  | complete x =>
      rw [show sourceStep s (.complete x) = ((none,none), {s with completed := s.completed.push x}) from by simp [sourceStep, complete_step]]
      exact ⟨rfl,push hc fits x,hf⟩
  | failed x =>
      rw [show sourceStep s (.failed x) = ((none,none), {s with failures := s.failures.push x}) from by simp [sourceStep, fail_step]]
      exact ⟨rfl,hc,push hf fits x⟩
  | takeCompleted =>
      cases cs with
      | nil => simp [sourceStep, reference, completed_empty s hc, Models, hc,hf]
      | cons x xs =>
          have popped := completed_pop s x xs hc
          rw [completed_next s x xs hc] at popped
          simp only [sourceStep, completed_next s x xs hc, reference, List.head?_cons, List.drop_succ_cons, List.drop_zero, Models]
          refine ⟨True.intro,popped,?_⟩
          split <;> exact hf
  | takeFailure =>
      cases fs with
      | nil => simp [sourceStep, reference, failure_empty s hf, Models, hc,hf]
      | cons x xs =>
          have popped := failure_pop s x xs hf
          rw [failure_next s x xs hf] at popped
          simp only [sourceStep, failure_next s x xs hf, reference, List.head?_cons, List.drop_succ_cons, List.drop_zero, Models]
          refine ⟨True.intro,?_,popped⟩
          split <;> exact hc
  | yield id => exact ⟨rfl,hc,hf⟩
  | issue id => exact ⟨rfl,hc,hf⟩
  | arrived id ok bytes err =>
      simp only [sourceStep, reference, enqueue, Models]
      exact ⟨True.intro,hc,hf⟩

def sourceHistory (s : SchedulerState) : List Action → List Answer × SchedulerState
  | [] => ([],s)
  | a::as => let (x,t) := sourceStep s a; let (xs,u) := sourceHistory t as; (x::xs,u)

def referenceHistory (v : View) : List Action → List Answer × View
  | [] => ([],v)
  | a::as => let (x,t) := reference v a; let (xs,u) := referenceHistory t as; (x::xs,u)

def FitsHistory (s : SchedulerState) : List Action → Prop
  | [] => True
  | a::as => Fits s a ∧ FitsHistory (sourceStep s a).2 as

theorem history_refines (s : SchedulerState) (v : View) (as : List Action)
    (h : Models s v) (fits : FitsHistory s as) :
    (sourceHistory s as).1 = (referenceHistory v as).1 ∧
    Models (sourceHistory s as).2 (referenceHistory v as).2 := by
  induction as generalizing s v with
  | nil => exact ⟨rfl,h⟩
  | cons a as ih =>
      obtain ⟨ans, inv⟩ := step_refines s v a h fits.1
      obtain ⟨tail, final⟩ := ih (sourceStep s a).2 (reference v a).2 inv fits.2
      simp only [sourceHistory, referenceHistory]
      exact ⟨by rw [ans,tail], final⟩

theorem source_history (as : List Action) (fits : FitsHistory scheduler_new as) :
    (sourceHistory scheduler_new as).1 = (referenceHistory ([],[]) as).1 ∧
    Models (sourceHistory scheduler_new as).2 (referenceHistory ([],[]) as).2 :=
  history_refines _ _ _ model_initial fits


def c0 := (scheduler_apply_step scheduler_new (.Complete 0)).2
def c1 := (scheduler_apply_step c0 (.Complete 91)).2
def f0 := (scheduler_apply_step c1 (.Failed 0)).2
def f1 := (scheduler_apply_step f0 (.Failed 7)).2
def poppedC := (scheduler_take_completed f1).2
def poppedF := (scheduler_take_failure poppedC).2
def finalC := (scheduler_take_completed poppedF).2
def finalF := (scheduler_take_failure finalC).2
def issued := (scheduler_apply_step (scheduler_apply_step scheduler_new (.Io 27)).2 (.Io 28)).2
def arrival1 := (scheduler_enqueue_io issued 27 true 99 3).2
def arrival2 := (scheduler_enqueue_io arrival1 28 false 99 3).2
def arrival3 := (scheduler_enqueue_io arrival2 29 true 0 0).2

theorem initial_counts : scheduler_completed_count scheduler_new = 0 ∧
    scheduler_failure_count scheduler_new = 0 ∧ scheduler_is_idle scheduler_new = true := by decide +kernel
theorem empty_takes : (scheduler_take_completed scheduler_new).1 = none ∧
    (scheduler_take_failure scheduler_new).1 = none := by decide +kernel
theorem complete_zero : (scheduler_take_completed f1).1 = some 0 := by decide +kernel
theorem fail_zero : (scheduler_take_failure poppedC).1 = some 0 := by decide +kernel
theorem head_c : poppedC.completed_head = 1 ∧ poppedC.completed.size = 2 ∧
    scheduler_failure_count poppedC = 2 := by decide +kernel
theorem head_f : poppedF.failures_head = 1 ∧ poppedF.failures.size = 2 ∧
    scheduler_completed_count poppedF = 1 := by decide +kernel
theorem second_c : (scheduler_take_completed poppedF).1 = some 91 := by decide +kernel
theorem second_f : (scheduler_take_failure finalC).1 = some 7 := by decide +kernel
theorem reset_c : finalC.completed_head = 0 ∧ finalC.completed.size = 0 := by decide +kernel
theorem reset_f : finalF.failures_head = 0 ∧ finalF.failures.size = 0 := by decide +kernel
theorem terminal_idle : scheduler_is_idle f1 = true := by decide +kernel
theorem issue_count : issued.in_flight = 2 ∧ scheduler_is_idle issued = false := by decide +kernel
theorem arrival_count : arrival3.in_flight = 0 ∧ scheduler_ready_count arrival3 = 3 ∧
    scheduler_is_idle arrival3 = false := by decide +kernel
theorem arrival_ok : (arrival1.ready[0]?.map (fun r => match r.event with
    | .IoOk n => n | _ => 0)) = some 99 := by decide +kernel
theorem arrival_err : (arrival2.ready[1]?.map (fun r => match r.event with
    | .IoErr n => n | _ => 0)) = some 3 := by decide +kernel
theorem read_again : (scheduler_take_completed finalF).1 = none ∧
    (scheduler_take_failure finalF).1 = none := by decide +kernel
theorem interleave : (sourceHistory scheduler_new
    [.complete 0, .failed 0, .complete 91, .failed 7, .takeCompleted,
      .takeFailure, .complete 13, .failed 8, .takeCompleted, .takeFailure,
      .takeCompleted, .takeFailure, .takeCompleted, .takeFailure]).1 =
    [(none,none),(none,none),(none,none),(none,none),(some 0,none),
     (none,some 0),(none,none),(none,none),(some 91,none),(none,some 7),
     (some 13,none),(none,some 8),(none,none),(none,none)] := by decide +kernel

end Vesper.TerminalQueue

#print axioms Vesper.TerminalQueue.push
#print axioms Vesper.TerminalQueue.count
#print axioms Vesper.TerminalQueue.ready_count
#print axioms Vesper.TerminalQueue.completed_count
#print axioms Vesper.TerminalQueue.failure_count
#print axioms Vesper.TerminalQueue.complete_step
#print axioms Vesper.TerminalQueue.fail_step
#print axioms Vesper.TerminalQueue.yield_step
#print axioms Vesper.TerminalQueue.io_step
#print axioms Vesper.TerminalQueue.enqueue
#print axioms Vesper.TerminalQueue.idle
#print axioms Vesper.TerminalQueue.empty_data
#print axioms Vesper.TerminalQueue.next_data
#print axioms Vesper.TerminalQueue.completed_empty
#print axioms Vesper.TerminalQueue.failure_empty
#print axioms Vesper.TerminalQueue.completed_next
#print axioms Vesper.TerminalQueue.failure_next
#print axioms Vesper.TerminalQueue.completed_pop
#print axioms Vesper.TerminalQueue.failure_pop
#print axioms Vesper.TerminalQueue.model_initial
#print axioms Vesper.TerminalQueue.step_refines
#print axioms Vesper.TerminalQueue.history_refines
#print axioms Vesper.TerminalQueue.source_history
#print axioms Vesper.TerminalQueue.initial_counts
#print axioms Vesper.TerminalQueue.empty_takes
#print axioms Vesper.TerminalQueue.complete_zero
#print axioms Vesper.TerminalQueue.fail_zero
#print axioms Vesper.TerminalQueue.head_c
#print axioms Vesper.TerminalQueue.head_f
#print axioms Vesper.TerminalQueue.second_c
#print axioms Vesper.TerminalQueue.second_f
#print axioms Vesper.TerminalQueue.reset_c
#print axioms Vesper.TerminalQueue.reset_f
#print axioms Vesper.TerminalQueue.terminal_idle
#print axioms Vesper.TerminalQueue.issue_count
#print axioms Vesper.TerminalQueue.arrival_count
#print axioms Vesper.TerminalQueue.arrival_ok
#print axioms Vesper.TerminalQueue.arrival_err
#print axioms Vesper.TerminalQueue.read_again
#print axioms Vesper.TerminalQueue.interleave
