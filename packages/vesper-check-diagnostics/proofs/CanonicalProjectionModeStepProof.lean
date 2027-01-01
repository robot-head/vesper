import ArgumentProjection
import Composition
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def modeParameter (ck : Ck) (proj : Projections) (id index : UInt64) : UInt64 :=
  argumentProjectionModel ck proj (n32 id) index

def modeClass (proj : Projections) (par : UInt64) : Option (Bool × Bool) :=
  classifyModes proj par 0 (path_count proj par).toNat false false

def modeStep (ck : Ck) (proj : Projections) (l : L) (id index : UInt64)
    (call : Ex) (modes : ReadModes) : Option ReadModes :=
  let par := modeParameter ck proj id index
  if par == absent then some modes else
    match modeClass proj par with
    | .none => Option.none
    | some (shared,exclusive) =>
      if shared && exclusive then
        let operand := selectedOperand ck call index l proj par
        if operand == absent || firstModeModel modes operand 0 modes.reads.size != absent
        then Option.none else some (addSelected modes proj par operand)
      else some modes

def modeStepCost (ck : Ck) (proj : Projections) (id index : UInt64) : Nat :=
  let par := modeParameter ck proj id index
  if par == absent then 5
  else
    let base := classifyCost proj par 0 (path_count proj par).toNat
    if modeClass proj par == some (true,true) then base+3*(path_count proj par).toNat+17
    else base+10

def selectedScanCost (ck : Ck) (proj : Projections) (l : L) (call : Ex)
    (index par : UInt64) : Nat :=
  readScanCost l.program proj par l.ctx.nmap (selectedArgument ck call index).start
    (selectedArgument ck call index).end 0 l.program.insts.size

def stepReady (ck : Ck) (proj : Projections) (l : L) (id index : UInt64)
    (call : Ex) (modes : ReadModes) (fuel : Nat) : Prop :=
  9*proj.params.size+40 ≤ fuel ∧
  let par := modeParameter ck proj id index
  if par == absent then True
  else if modeClass proj par == some (true,true) then
    modes.reads.size < 2^64 ∧
    7*modes.reads.size+4 ≤ fuel ∧
    selectedScanCost ck proj l call index par+2 ≤ fuel ∧
    ∀ k ∈ List.range' 0 (path_count proj par).toNat,
      3*(path_at proj par k.toUInt64).len.toNat+4 +
        selectedScanCost ck proj l call index par+2 ≤ fuel
  else True

theorem step_ready_mono (ck : Ck) (proj : Projections) (l : L) (id index : UInt64)
    (call : Ex) (modes : ReadModes) (a b : Nat) (hle : a ≤ b)
    (h : stepReady ck proj l id index call modes a) :
    stepReady ck proj l id index call modes b := by
  have base : 9*proj.params.size+40 ≤ a := h.1
  refine ⟨by omega,?_⟩
  let par := modeParameter ck proj id index
  by_cases hp : par = absent
  · simp [par,hp]
  · by_cases hm : modeClass proj par = some (true,true)
    · have hr : modes.reads.size < 2^64 ∧ 7*modes.reads.size+4 ≤ a ∧
          selectedScanCost ck proj l call index par+2 ≤ a ∧
          ∀ k ∈ List.range' 0 (path_count proj par).toNat,
            3*(path_at proj par k.toUInt64).len.toNat+4+
              selectedScanCost ck proj l call index par+2 ≤ a := by
        simpa [par,hp,hm] using h.2
      rcases hr with ⟨fit,first,scan,paths⟩
      simpa [par,hp,hm] using
        (show modes.reads.size < 2^64 ∧ 7*modes.reads.size+4 ≤ b ∧
          selectedScanCost ck proj l call index par+2 ≤ b ∧
          ∀ k ∈ List.range' 0 (path_count proj par).toNat,
            3*(path_at proj par k.toUInt64).len.toNat+4+
              selectedScanCost ck proj l call index par+2 ≤ b
         from ⟨fit,by omega,by omega,fun k hk => Nat.le_trans (paths k hk) hle⟩)
    · simp [par,hp,hm]

theorem mode_step_replay (ck : Ck) (proj : Projections) (l : L)
    (oi ob ai ab id : UInt64) (call : Ex) (modes : ReadModes) (tail : Nat)
    (hlt : ai < ab) (fit : proj.params.size < 2^64) (irFit : l.program.insts.size < 2^64)
    (ready : stepReady ck proj l id ai call modes tail) :
    «$block_read_modes_20$fuel» (m := Option)
      (tail+modeStepCost ck proj id ai) oi ob ai ab modes proj id call ck l =
    match modeStep ck proj l id ai call modes with
    | .none => some (Option.none,ck)
    | some out => «$block_read_modes_20$fuel» (m := Option) tail oi ob (ai+1) ab out proj id call ck l := by
  let par := modeParameter ck proj id ai
  let count := (path_count proj par).toNat
  let cost := classifyCost proj par 0 count
  have baseReady : 9*proj.params.size+40 ≤ tail := ready.1
  by_cases hp : par = absent
  · have sc : modeStepCost ck proj id ai = 5 := by simp [modeStepCost,par,hp]
    rw [sc,«$block_read_modes_20$fuel»]
    simp only [hlt,decide_true,ite_true]
    have harg : «argument_projection$fuel» (m := Option) (tail+3) ck proj (n32 id) ai = some par :=
      argument_projection_replay ck proj (n32 id) ai (tail+3) fit (by omega)
    rw [argument_projection_continuation proj oi ob ai ab id modes call ck l (tail+2) par harg]
    simp only [hp,beq_self_eq_true,ite_true]
    rw [«$block_read_modes_56$fuel»,«$block_read_modes_57$fuel»]
    simp [modeStep,par,hp]
  · by_cases hm : modeClass proj par = some (true,true)
    · have sc : modeStepCost ck proj id ai = cost+3*count+17 := by
        simp [modeStepCost,par,hp,hm,cost,count]
      rw [sc]
      have fe : tail+(cost+3*count+17) =
        (((tail+3)+3*count+6)+4)+cost+1+2+1 := by omega
      rw [fe,«$block_read_modes_20$fuel»]
      simp only [hlt,decide_true,ite_true]
      have harg : «argument_projection$fuel» (m := Option)
          ((((tail+3)+3*count+6)+4)+cost+1+1)
          ck proj (n32 id) ai = some par :=
        argument_projection_replay ck proj (n32 id) ai _ fit (by omega)
      have cond : classifyModes proj par 0 count false false = some (true,true) := hm
      have stepPremises : modes.reads.size < 2^64 ∧ 7*modes.reads.size+4 ≤ tail ∧
          selectedScanCost ck proj l call ai par+2 ≤ tail ∧
          ∀ k ∈ List.range' 0 count, 3*(path_at proj par k.toUInt64).len.toNat+4+
            selectedScanCost ck proj l call ai par+2 ≤ tail := by
        simpa [stepReady,par,hp,hm,count] using ready.2
      rcases stepPremises with ⟨readFit,first,scan,paths⟩
      have out := selected_argument_mixed_composed ck l proj par oi ob ai ab id call modes (tail+3)
          harg hp cond irFit readFit
          (by dsimp [selectedScanCost] at scan; omega)
          (by omega)
          (by intro k hk; have h := paths k hk; dsimp [selectedScanCost] at h; omega)
      rw [out]
      by_cases bad : (selectedOperand ck call ai l proj par == absent ||
          firstModeModel modes (selectedOperand ck call ai l proj par) 0 modes.reads.size != absent) = true
      · simp [modeStep,par,hp,hm,bad]
      · have bad' : (selectedOperand ck call ai l proj par == absent ||
          firstModeModel modes (selectedOperand ck call ai l proj par) 0 modes.reads.size != absent) = false := by
          cases h : (selectedOperand ck call ai l proj par == absent ||
            firstModeModel modes (selectedOperand ck call ai l proj par) 0 modes.reads.size != absent) <;> simp_all
        simp only [bad',Bool.false_eq_true,ite_false]
        rw [«$block_read_modes_54$fuel»,«$block_read_modes_56$fuel»,«$block_read_modes_57$fuel»]
        simp [modeStep,par,hp,hm,bad']
    · have sc : modeStepCost ck proj id ai = cost+10 := by
        simp [modeStepCost,par,hp,hm,cost,count]
      rw [sc]
      have fe : tail+(cost+10) = ((tail+2+4)+cost+1)+2+1 := by omega
      rw [fe,«$block_read_modes_20$fuel»]
      simp only [hlt,decide_true,ite_true]
      have harg : «argument_projection$fuel» (m := Option)
          (((tail+2+4)+cost+1)+1) ck proj (n32 id) ai = some par :=
        argument_projection_replay ck proj (n32 id) ai _ fit (by omega)
      rw [argument_projection_continuation proj oi ob ai ab id modes call ck l
        ((tail+2+4)+cost+1) par harg]
      simp only [show (par == absent) = false from beq_eq_false_iff_ne.mpr hp,Bool.false_eq_true,ite_false]
      rw [classify_modes_start proj par oi ob ai ab id ai modes call ck l (tail+2)]
      change (match modeClass proj par with
        | .none => some (Option.none,ck)
        | some (s,e) => if s && e then _ else _) = _
      cases he : modeClass proj par with
      | none => simp [modeStep,par,hp,he]
      | some pair =>
        rcases pair with ⟨s,e⟩
        cases s <;> cases e <;> simp [he] at hm
        all_goals
          simp only [Bool.false_and,Bool.and_false,Bool.false_eq_true,ite_false]
          rw [«$block_read_modes_56$fuel»,«$block_read_modes_57$fuel»]
          simp [modeStep,par,hp,he]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.step_ready_mono
#print axioms Vesper.CanonicalProjection.mode_step_replay
