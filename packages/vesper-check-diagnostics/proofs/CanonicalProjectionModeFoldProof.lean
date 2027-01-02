import ModeStep
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def argsFold (ck : Ck) (proj : Projections) (l : L) (id : UInt64) (call : Ex) (i : Nat) :
    Nat → ReadModes → Option ReadModes
  | 0,modes => some modes
  | n+1,modes => match modeStep ck proj l id i.toUInt64 call modes with
    | .none => Option.none
    | some out => argsFold ck proj l id call (i+1) n out

def argsCost (ck : Ck) (proj : Projections) (id : UInt64) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => argsCost ck proj id (i+1) n + modeStepCost ck proj id i.toUInt64

def argsReady (ck : Ck) (proj : Projections) (l : L) (id : UInt64) (call : Ex)
    (extra i : Nat) : Nat → ReadModes → Prop
  | 0,_ => True
  | n+1,modes =>
    stepReady ck proj l id i.toUInt64 call modes extra ∧
      match modeStep ck proj l id i.toUInt64 call modes with
      | .none => True
      | some out => argsReady ck proj l id call extra (i+1) n out

theorem args_scan (ck : Ck) (proj : Projections) (l : L) (id : UInt64) (call : Ex)
    (oi ob : UInt64) (i n extra : Nat) (modes : ReadModes)
    (fit : i+n < 2^64) (projFit : proj.params.size < 2^64) (irFit : l.program.insts.size < 2^64)
    (ready : argsReady ck proj l id call extra i n modes) :
    «$block_read_modes_20$fuel» (m := Option) (extra+argsCost ck proj id i n)
      oi ob i.toUInt64 (i+n).toUInt64 modes proj id call ck l =
    match argsFold ck proj l id call i n modes with
    | .none => some (Option.none,ck)
    | some out => «$block_read_modes_22$fuel» (m := Option) extra oi ob out proj ck l := by
  induction n generalizing i modes with
  | zero => simp [argsCost,argsFold,«$block_read_modes_20$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    let tail := extra+argsCost ck proj id (i+1) n
    have fe : extra+argsCost ck proj id i (n+1) = tail+modeStepCost ck proj id i.toUInt64 := by
      simp [argsCost,tail]; omega
    rw [fe,mode_step_replay ck proj l oi ob i.toUInt64 (i+(n+1)).toUInt64 id call modes tail
      hlt projFit irFit (step_ready_mono ck proj l id i.toUInt64 call modes extra tail (by dsimp [tail]; omega) ready.1)]
    cases h : modeStep ck proj l id i.toUInt64 call modes with
    | none => simp [argsFold,h]
    | some out =>
      have hr : argsReady ck proj l id call extra (i+1) n out := by
        simpa [h] using ready.2
      simp only [argsFold,h]
      rw [step,next,show tail = extra+argsCost ck proj id (i+1) n from rfl,ih (i+1) out hf hr]

def sourceCall (ck : Ck) (i : Nat) : Ex := «Ck::ex» ck (n32 i.toUInt64)

def callArity (ck : Ck) (i : Nat) : Nat := (w (sourceCall ck i).n).toNat

def callFold (ck : Ck) (proj : Projections) (l : L) (i : Nat)
    (modes : ReadModes) : Option ReadModes :=
  let call := sourceCall ck i
  if call.kind != 9 then some modes
  else argsFold ck proj l i.toUInt64 call 0 (callArity ck i) modes

def callCost (ck : Ck) (proj : Projections) (i : Nat) : Nat :=
  if (sourceCall ck i).kind != 9 then 5
  else argsCost ck proj i.toUInt64 0 (callArity ck i) + 7

def callReady (ck : Ck) (proj : Projections) (l : L) (i extra : Nat) (modes : ReadModes) : Prop :=
  if (sourceCall ck i).kind != 9 then True
  else argsReady ck proj l i.toUInt64 (sourceCall ck i) extra 0 (callArity ck i) modes

theorem args_ready_mono (ck : Ck) (proj : Projections) (l : L) (id : UInt64) (call : Ex)
    (i n a b : Nat) (modes : ReadModes) (hle : a ≤ b)
    (ready : argsReady ck proj l id call a i n modes) :
    argsReady ck proj l id call b i n modes := by
  induction n generalizing i modes with
  | zero => simp [argsReady]
  | succ n ih =>
    refine ⟨step_ready_mono ck proj l id i.toUInt64 call modes a b hle ready.1,?_⟩
    cases h : modeStep ck proj l id i.toUInt64 call modes with
    | none => simp
    | some out =>
      exact ih (i+1) out (by simpa [h] using ready.2)

theorem call_step_replay (ck : Ck) (proj : Projections) (l : L) (i : Nat) (ob : UInt64)
    (modes : ReadModes) (tail : Nat) (hlt : i.toUInt64 < ob)
    (projFit : proj.params.size < 2^64) (irFit : l.program.insts.size < 2^64)
    (ready : callReady ck proj l i tail modes) :
    «$block_read_modes_13$fuel» (m := Option) (tail+callCost ck proj i)
      i.toUInt64 ob modes proj ck l =
    match callFold ck proj l i modes with
    | .none => some (Option.none,ck)
    | some out => «$block_read_modes_13$fuel» (m := Option) tail (i.toUInt64+1) ob out proj ck l := by
  let call := sourceCall ck i
  let n := callArity ck i
  by_cases hc : call.kind = 9
  · have co : callCost ck proj i = argsCost ck proj i.toUInt64 0 n+7 := by
      simp [callCost,call,hc,n]
    have fe : tail+(argsCost ck proj i.toUInt64 0 n+7) =
      (tail+3+argsCost ck proj i.toUInt64 0 n)+4 := by omega
    rw [co,fe,«$block_read_modes_13$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_read_modes_14$fuel»]
    change (if call.kind != 9 then _ else _) = _
    simp only [hc,bne_self_eq_false]
    rw [«$block_read_modes_17$fuel»,«$block_read_modes_18$fuel»]
    have ar : (0 : Nat)+n < 2^64 := by
      simpa [n,callArity] using (w (sourceCall ck i).n).toNat_lt
    have conv : n.toUInt64 = w call.n := by apply UInt64.toNat_inj.mp; simp [n,callArity,call]
    have hr : argsReady ck proj l i.toUInt64 call tail 0 n modes := by
      simpa [callReady,call,hc,n] using ready
    have scan := args_scan ck proj l i.toUInt64 call i.toUInt64 ob 0 n (tail+3) modes ar projFit irFit
      (args_ready_mono ck proj l i.toUInt64 call 0 n tail (tail+3) modes (by omega) hr)
    simp only [Nat.zero_add,conv,show (0 : Nat).toUInt64 = 0 from rfl] at scan
    change «$block_read_modes_20$fuel» (m := Option) (tail+3+argsCost ck proj i.toUInt64 0 n) i.toUInt64 ob 0 (w call.n) modes proj i.toUInt64 call ck l = _
    rw [scan]
    cases h : argsFold ck proj l i.toUInt64 call 0 n modes with
    | none => simp [callFold,call,hc,n,h]
    | some out =>
      change «$block_read_modes_22$fuel» (m := Option) (tail+3) i.toUInt64 ob out proj ck l = _
      rw [«$block_read_modes_22$fuel»,«$block_read_modes_58$fuel»,«$block_read_modes_59$fuel»]
      simp [callFold,call,hc,n,h]
  · have co : callCost ck proj i = 5 := by simp [callCost,call,hc]
    rw [co,«$block_read_modes_13$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_read_modes_14$fuel»]
    change (if call.kind != 9 then _ else _) = _
    simp only [bne_iff_ne.mpr hc,ite_true]
    rw [«$block_read_modes_16$fuel»,«$block_read_modes_58$fuel»,«$block_read_modes_59$fuel»]
    simp [callFold,call,hc]

def callsFold (ck : Ck) (proj : Projections) (l : L) (i : Nat) :
    Nat → ReadModes → Option ReadModes
  | 0,modes => some modes
  | n+1,modes => match callFold ck proj l i modes with
    | .none => Option.none
    | some out => callsFold ck proj l (i+1) n out

def callsCost (ck : Ck) (proj : Projections) (i : Nat) : Nat → Nat
  | 0 => 2
  | n+1 => callsCost ck proj (i+1) n + callCost ck proj i

def callsReady (ck : Ck) (proj : Projections) (l : L) (extra i : Nat) :
    Nat → ReadModes → Prop
  | 0,_ => True
  | n+1,modes => callReady ck proj l i extra modes ∧
    match callFold ck proj l i modes with
    | .none => True
    | some out => callsReady ck proj l extra (i+1) n out

theorem call_ready_mono (ck : Ck) (proj : Projections) (l : L) (i a b : Nat) (modes : ReadModes)
    (hle : a ≤ b) (ready : callReady ck proj l i a modes) :
    callReady ck proj l i b modes := by
  by_cases hc : (sourceCall ck i).kind = 9
  · simp [callReady,hc] at ready ⊢
    exact args_ready_mono ck proj l i.toUInt64 (sourceCall ck i) 0 (callArity ck i) a b modes hle ready
  · simp [callReady,hc]

theorem calls_scan (ck : Ck) (proj : Projections) (l : L)
    (i n extra : Nat) (modes : ReadModes)
    (fit : i+n < 2^64) (projFit : proj.params.size < 2^64) (irFit : l.program.insts.size < 2^64)
    (ready : callsReady ck proj l extra i n modes) :
    «$block_read_modes_13$fuel» (m := Option) (extra+callsCost ck proj i n)
      i.toUInt64 (i+n).toUInt64 modes proj ck l =
    some (callsFold ck proj l i n modes,ck) := by
  induction n generalizing i modes with
  | zero => simp [callsCost,callsFold,«$block_read_modes_13$fuel»,«$block_read_modes_15$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    let tail := extra+callsCost ck proj (i+1) n
    have fe : extra+callsCost ck proj i (n+1) = tail+callCost ck proj i := by
      simp [callsCost,tail]; omega
    rw [fe,call_step_replay ck proj l i (i+(n+1)).toUInt64 modes tail hlt projFit irFit
      (call_ready_mono ck proj l i extra tail modes (by dsimp [tail]; omega) ready.1)]
    cases h : callFold ck proj l i modes with
    | none => simp [callsFold,h]
    | some out =>
      have hr : callsReady ck proj l extra (i+1) n out := by
        simpa [h] using ready.2
      simp only [callsFold,h]
      rw [step,next,show tail = extra+callsCost ck proj (i+1) n from rfl,ih (i+1) out hf hr]

theorem calls_scan_start (ck : Ck) (proj : Projections) (l : L)
    (extra : Nat) (modes : ReadModes)
    (fit : ck.exs.size < 2^64) (projFit : proj.params.size < 2^64) (irFit : l.program.insts.size < 2^64)
    (ready : callsReady ck proj l extra 0 ck.exs.size modes) :
    «$block_read_modes_11$fuel» (m := Option) (extra+callsCost ck proj 0 ck.exs.size+1)
      modes proj ck l = some (callsFold ck proj l 0 ck.exs.size modes,ck) := by
  rw [«$block_read_modes_11$fuel»]
  simpa using calls_scan ck proj l 0 ck.exs.size extra modes (by simpa using fit) projFit irFit ready

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.args_scan
#print axioms Vesper.CanonicalProjection.args_ready_mono
#print axioms Vesper.CanonicalProjection.call_step_replay
#print axioms Vesper.CanonicalProjection.call_ready_mono
#print axioms Vesper.CanonicalProjection.calls_scan
#print axioms Vesper.CanonicalProjection.calls_scan_start
