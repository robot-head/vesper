import ReadModesComplete
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

abbrev ModeEntry := UInt64 × List UInt8

def modeEntry (ck : Ck) (proj : Projections) (l : L) (id index : UInt64) (call : Ex) : Option ModeEntry :=
  let par := modeParameter ck proj id index
  if par == absent then Option.none
  else if modeClass proj par == some (true,true) then
    some (selectedOperand ck call index l proj par,
      (List.range' 0 (path_count proj par).toNat).map (fun j => path_pass proj par j.toUInt64))
  else Option.none

def entriesForArgs (ck : Ck) (proj : Projections) (l : L) (id : UInt64) (call : Ex) (i n : Nat) :
    List ModeEntry :=
  (List.range' i n).filterMap (fun j => modeEntry ck proj l id j.toUInt64 call)

def entriesForCall (ck : Ck) (proj : Projections) (l : L) (i : Nat) : List ModeEntry :=
  let call := sourceCall ck i
  if call.kind != 9 then [] else entriesForArgs ck proj l i.toUInt64 call 0 (callArity ck i)

def entriesForCalls (ck : Ck) (proj : Projections) (l : L) (i n : Nat) : List ModeEntry :=
  (List.range' i n).flatMap (entriesForCall ck proj l)

def streamPasses (entries : List ModeEntry) : List UInt8 := entries.flatMap Prod.snd

def streamReads (start : Nat) : List ModeEntry → List MixedRead
  | [] => []
  | e::es => ⟨e.1,start.toUInt64⟩ :: streamReads (start+e.2.length) es

theorem stream_reads_append (a b : List ModeEntry) (start : Nat) :
    streamReads start (a++b) = streamReads start a ++ streamReads (start+(streamPasses a).length) b := by
  induction a generalizing start with
  | nil => simp [streamReads,streamPasses]
  | cons e es ih =>
    simp only [List.cons_append,streamReads,ih,List.cons.injEq,true_and,streamPasses,List.flatMap_cons,List.length_append]
    rw [Nat.add_assoc]

theorem mode_step_stream (ck : Ck) (proj : Projections) (l : L) (id index : UInt64)
    (call : Ex) (modes out : ReadModes)
    (h : modeStep ck proj l id index call modes = some out) :
    let es := (modeEntry ck proj l id index call).toList
    out.passes.toList = modes.passes.toList ++ streamPasses es ∧
    out.reads.toList = modes.reads.toList ++ streamReads modes.passes.size es := by
  let par := modeParameter ck proj id index
  by_cases hp : par = absent
  · have same : out = modes := by
      simpa [modeStep,par,hp,eq_comm] using h
    simp [modeEntry,par,hp,same,streamPasses,streamReads]
  · cases hc : modeClass proj par with
    | none => simp [modeStep,par,hp,hc] at h
    | some pair =>
      rcases pair with ⟨s,e⟩
      cases s <;> cases e
      all_goals
        simp [modeStep,modeEntry,par,hp,hc] at h ⊢
      · subst out; simp [streamPasses,streamReads]
      · subst out; simp [streamPasses,streamReads]
      · subst out; simp [streamPasses,streamReads]
      · have same : out = addSelected modes proj par (selectedOperand ck call index l proj par) := h.2.symm
        rw [same]
        constructor
        · simpa [streamPasses] using selected_mode_order modes proj par (selectedOperand ck call index l proj par)
        · simp [streamReads,addSelected,par]

theorem args_fold_stream (ck : Ck) (proj : Projections) (l : L) (id : UInt64) (call : Ex)
    (i n : Nat) (modes out : ReadModes)
    (h : argsFold ck proj l id call i n modes = some out) :
    let es := entriesForArgs ck proj l id call i n
    out.passes.toList = modes.passes.toList ++ streamPasses es ∧
    out.reads.toList = modes.reads.toList ++ streamReads modes.passes.size es := by
  induction n generalizing i modes with
  | zero =>
    have same : out = modes := by simpa [argsFold,eq_comm] using h
    simp [entriesForArgs,same,streamPasses,streamReads]
  | succ n ih =>
    cases hs : modeStep ck proj l id i.toUInt64 call modes with
    | none => simp [argsFold,hs] at h
    | some mid =>
      have hm : argsFold ck proj l id call (i+1) n mid = some out := by
        simpa [argsFold,hs] using h
      obtain ⟨p1,r1⟩ := mode_step_stream ck proj l id i.toUInt64 call modes mid hs
      obtain ⟨p2,r2⟩ := ih (i+1) mid hm
      have size : mid.passes.size = modes.passes.size +
          (streamPasses (modeEntry ck proj l id i.toUInt64 call).toList).length := by
        simpa using congrArg List.length p1
      have entries : entriesForArgs ck proj l id call i (n+1) =
          (modeEntry ck proj l id i.toUInt64 call).toList ++ entriesForArgs ck proj l id call (i+1) n := by
        unfold entriesForArgs
        rw [List.range'_succ]
        cases he : modeEntry ck proj l id i.toUInt64 call <;> simp [he]
      rw [entries]
      constructor
      · rw [p2,p1]
        simp [streamPasses,List.append_assoc]
      · rw [r2,r1,size,stream_reads_append]
        simp [List.append_assoc]

theorem call_fold_stream (ck : Ck) (proj : Projections) (l : L)
    (i : Nat) (modes out : ReadModes)
    (h : callFold ck proj l i modes = some out) :
    let es := entriesForCall ck proj l i
    out.passes.toList = modes.passes.toList ++ streamPasses es ∧
    out.reads.toList = modes.reads.toList ++ streamReads modes.passes.size es := by
  by_cases hc : (sourceCall ck i).kind = 9
  · simp [callFold,hc] at h
    simpa [entriesForCall,hc] using args_fold_stream ck proj l i.toUInt64 (sourceCall ck i) 0 (callArity ck i) modes out h
  · have hh : callFold ck proj l i modes = some modes := by simp [callFold,hc]
    have same : out = modes := Option.some.inj (h.symm.trans hh)
    simp [entriesForCall,hc,same,streamPasses,streamReads]

theorem calls_fold_stream (ck : Ck) (proj : Projections) (l : L)
    (i n : Nat) (modes out : ReadModes)
    (h : callsFold ck proj l i n modes = some out) :
    let es := entriesForCalls ck proj l i n
    out.passes.toList = modes.passes.toList ++ streamPasses es ∧
    out.reads.toList = modes.reads.toList ++ streamReads modes.passes.size es := by
  induction n generalizing i modes with
  | zero =>
    have same : out = modes := by simpa [callsFold,eq_comm] using h
    simp [entriesForCalls,same,streamPasses,streamReads]
  | succ n ih =>
    cases hs : callFold ck proj l i modes with
    | none => simp [callsFold,hs] at h
    | some mid =>
      have hm : callsFold ck proj l (i+1) n mid = some out := by
        simpa [callsFold,hs] using h
      obtain ⟨p1,r1⟩ := call_fold_stream ck proj l i modes mid hs
      obtain ⟨p2,r2⟩ := ih (i+1) mid hm
      have size : mid.passes.size = modes.passes.size + (streamPasses (entriesForCall ck proj l i)).length := by
        simpa using congrArg List.length p1
      have entries : entriesForCalls ck proj l i (n+1) =
          entriesForCall ck proj l i ++ entriesForCalls ck proj l (i+1) n := by
        unfold entriesForCalls
        rw [List.range'_succ]
        rfl
      rw [entries]
      constructor
      · rw [p2,p1]
        simp [streamPasses,List.append_assoc]
      · rw [r2,r1,size,stream_reads_append]
        simp [List.append_assoc]

theorem read_modes_complete_stream (ck ck' : Ck) (a : Ast) (l : L)
    (proj : Projections) (extra : Nat) (out : ReadModes)
    (skipped : l.skipped = 0) (paramFit : ck.params.size < 2^64)
    (multiple : multipleModel ck 0 ck.params.size = true)
    (multipleFuel : 5*ck.params.size+4 ≤ extra+callsCost ck' proj 0 ck'.exs.size+4)
    (produced : «projections_of$fuel» (m := Option)
      (extra+callsCost ck' proj 0 ck'.exs.size+2) ck a = some (proj,ck'))
    (exFit : ck'.exs.size < 2^64) (projFit : proj.params.size < 2^64)
    (irFit : l.program.insts.size < 2^64)
    (ready : callsReady ck' proj l extra 0 ck'.exs.size emptyModes)
    (accepted : «read_modes$fuel» (m := Option)
      (extra+callsCost ck' proj 0 ck'.exs.size+8) ck a l = some (some out,ck')) :
    proj.valid = true ∧
    out.passes.toList = streamPasses (entriesForCalls ck' proj l 0 ck'.exs.size) ∧
    out.reads.toList = streamReads 0 (entriesForCalls ck' proj l 0 ck'.exs.size) := by
  rw [read_modes_complete ck ck' a l proj extra skipped paramFit multiple multipleFuel
    produced exFit projFit irFit ready] at accepted
  have result := congrArg Prod.fst (Option.some.inj accepted)
  cases hv : proj.valid
  · simp [hv] at result
  · have hf : callsFold ck' proj l 0 ck'.exs.size emptyModes = some out := by
      simpa [hv] using result
    exact ⟨rfl,by simpa [emptyModes] using calls_fold_stream ck' proj l 0 ck'.exs.size emptyModes out hf⟩

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.stream_reads_append
#print axioms Vesper.CanonicalProjection.mode_step_stream
#print axioms Vesper.CanonicalProjection.args_fold_stream
#print axioms Vesper.CanonicalProjection.call_fold_stream
#print axioms Vesper.CanonicalProjection.calls_fold_stream
#print axioms Vesper.CanonicalProjection.read_modes_complete_stream
