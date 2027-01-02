import DeclGeneration
import PermutationLinked
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

def matchModel (a : Ast) (p : Projections) (arg : ArgNode) (pi : UInt64) : Bool :=
  if pi == absent then false
  else if list_len a arg.projections != path_count p pi * 2 then false
  else outerOK a p arg pi (path_count p pi) 0 (path_count p pi).toNat

def matchCost (a : Ast) (p : Projections) (arg : ArgNode) (pi : UInt64) : Nat :=
  if pi == absent then 3
  else if list_len a arg.projections != path_count p pi * 2 then 5
  else outerCost a p arg pi (path_count p pi) 0 (path_count p pi).toNat+6

theorem argument_match_total (a : Ast) (p : Projections) (arg : ArgNode) (pi : UInt64) (ck : Ck)
    (fuel : Nat) (enough : matchCost a p arg pi ≤ fuel) :
    «argument_matches$fuel» (m := Option) fuel ck a p arg pi =
      some (matchModel a p arg pi,ck) := by
  by_cases hp : pi = absent
  · have e : 3 ≤ fuel := by simpa [matchCost,hp] using enough
    have fe : fuel = (fuel-3)+3 := by omega
    rw [fe,«argument_matches$fuel»,«$block_argument_matches_0$fuel»]
    simp only [hp,absent,beq_self_eq_true,ite_true]
    rw [«$block_argument_matches_1$fuel»]
    simp [matchModel,absent]
  · by_cases hl : list_len a arg.projections = path_count p pi * 2
    · have e : outerCost a p arg pi (path_count p pi) 0 (path_count p pi).toNat+6 ≤ fuel := by
        simpa [matchCost,hp,hl] using enough
      let rest := fuel-(outerCost a p arg pi (path_count p pi) 0 (path_count p pi).toNat+6)
      have fe : fuel = rest+outerCost a p arg pi (path_count p pi) 0 (path_count p pi).toNat+6 := by
        dsimp [rest]; omega
      rw [fe,argument_matches_replay a p arg pi ck rest hp hl]
      simp [matchModel,hp,hl]
    · have e : 5 ≤ fuel := by simpa [matchCost,hp,hl] using enough
      have fe : fuel = (fuel-5)+5 := by omega
      rw [fe,«argument_matches$fuel»,«$block_argument_matches_0$fuel»]
      simp only [show (pi == (18446744073709551615 : UInt64)) = false from beq_eq_false_iff_ne.mpr hp,
        Bool.false_eq_true,ite_false]
      rw [«$block_argument_matches_2$fuel»,«$block_argument_matches_3$fuel»]
      simp only [bne_iff_ne.mpr hl,ite_true]
      rw [«$block_argument_matches_5$fuel»]
      simp [matchModel,hp,hl]

def srcArg (a : Ast) (i : Nat) : ArgNode :=
  «Arena::get_or» a.args (idx_from_raw (UInt32.ofInt (Int.ofNat i.toUInt64.toNat)))
    (ArgNode.mk 0 false none 0)

abbrev DirectRow := UInt32 × UInt32 × UInt64
abbrev DirectRows := Nat → DirectRow

def actualDirectAt (ck : Ck) (a : Ast) (i fuel : Nat) : Option DirectRow :=
  let arg := srcArg a i
  let v := expr_at a arg.expr
  «direct_argument$fuel» (m := Option) fuel ck
    (UInt64.ofInt (Int.ofNat v.start.toNat)) (UInt64.ofInt (Int.ofNat v.end.toNat)) arg.pass

def validationStep (ck : Ck) (a : Ast) (direct : DirectRows) (i : Nat)
    (proj : Projections) : Bool × Projections :=
  let arg := srcArg a i
  if list_len a arg.projections == 0 then (true,proj)
  else
    let (place,call,pos) := direct i
    if !arg.explicit || place == 4294967295 then
      (false,{proj with valid := false,mismatches := #[]})
    else
      let pi := argumentProjectionModel ck proj call pos
      if matchModel a proj arg pi then (true,proj)
      else (true,{proj with valid := false,mismatches := proj.mismatches.push place})

def validationStepCost (a : Ast) (i : Nat) : Nat :=
  if list_len a (srcArg a i).projections == 0 then 5 else 11

def validationStepReady (ck : Ck) (a : Ast) (direct : DirectRows) (i extra : Nat)
    (proj : Projections) : Prop :=
  let arg := srcArg a i
  if list_len a arg.projections == 0 then True
  else
    (∀ fuel ≥ extra, actualDirectAt ck a i fuel = some (direct i)) ∧
    let (place,call,pos) := direct i
    if !arg.explicit || place == 4294967295 then True
    else 9*proj.params.size+40 ≤ extra ∧
      matchCost a proj arg (argumentProjectionModel ck proj call pos) ≤ extra

theorem validation_ready_mono (ck : Ck) (a : Ast) (direct : DirectRows) (i extra tail : Nat)
    (proj : Projections) (hle : extra ≤ tail)
    (h : validationStepReady ck a direct i extra proj) :
    validationStepReady ck a direct i tail proj := by
  by_cases hz : list_len a (srcArg a i).projections = 0
  · simp [validationStepReady,hz]
  · rcases hd : direct i with ⟨place,call,pos⟩
    simp [validationStepReady,hz,hd] at h ⊢
    refine ⟨fun fuel hf => h.1 fuel (Nat.le_trans hle hf),?_⟩
    intro hex hp
    obtain ⟨a1,a2⟩ := h.2 hex hp
    exact ⟨Nat.le_trans a1 hle,Nat.le_trans a2 hle⟩

theorem validation_step_replay (ck : Ck) (a : Ast) (direct : DirectRows) (i tail : Nat)
    (bound : UInt64) (proj : Projections) (hlt : i.toUInt64 < bound)
    (fit : proj.params.size < 2^64) (ready : validationStepReady ck a direct i tail proj) :
    «$block_projections_of_28$fuel» (m := Option) (tail+validationStepCost a i)
      i.toUInt64 bound proj a ck =
    let (keep,out) := validationStep ck a direct i proj
    if keep then «$block_projections_of_28$fuel» (m := Option) tail (i.toUInt64+1) bound out a ck
    else some (out,ck) := by
  let arg := srcArg a i
  by_cases hz : list_len a arg.projections = 0
  · have sc : validationStepCost a i = 5 := by simp [validationStepCost,arg,hz]
    rw [sc,«$block_projections_of_28$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_projections_of_29$fuel»]
    change (if list_len a arg.projections != 0 then _ else _) = _
    simp only [hz,bne_self_eq_false]
    rw [«$block_projections_of_32$fuel»,«$block_projections_of_33$fuel»,«$block_projections_of_44$fuel»]
    simp [validationStep,arg,hz]
  · have sc : validationStepCost a i = 11 := by simp [validationStepCost,arg,hz]
    rw [sc,«$block_projections_of_28$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_projections_of_29$fuel»]
    change (if list_len a arg.projections != 0 then _ else _) = _
    simp only [bne_iff_ne.mpr hz,ite_true]
    rw [«$block_projections_of_31$fuel»]
    have hd : ∀ fuel ≥ tail, actualDirectAt ck a i fuel = some (direct i) := by
      have hr := ready
      simp [validationStepReady,arg,hz] at hr
      exact hr.1
    have actual := hd (tail+8) (by omega)
    change (do let row ← actualDirectAt ck a i (tail+8); if !arg.explicit then «$block_projections_of_34$fuel» (m := Option) (tail+8) i.toUInt64 bound proj arg row.1 row.2.1 row.2.2 a ck else «$block_projections_of_35$fuel» (m := Option) (tail+8) i.toUInt64 bound proj arg row.1 row.2.1 row.2.2 a ck) = _
    simp only [actual]
    rcases dir : direct i with ⟨place,call,pos⟩
    change (if !arg.explicit then _ else _) = _
    have guard : (if !arg.explicit then
        «$block_projections_of_34$fuel» (m := Option) (tail+8) i.toUInt64 bound proj arg place call pos a ck
      else «$block_projections_of_35$fuel» (m := Option) (tail+8) i.toUInt64 bound proj arg place call pos a ck) =
      «$block_projections_of_36$fuel» (m := Option) (tail+7) i.toUInt64 bound proj arg place call pos a ck
        (!arg.explicit || place == 4294967295) := by
      cases he : arg.explicit
      · simp only [Bool.not_false,ite_true,Bool.true_or]
        rw [«$block_projections_of_34$fuel»]
      · simp only [Bool.not_true,Bool.false_eq_true,ite_false,Bool.false_or]
        rw [«$block_projections_of_35$fuel»]
    rw [guard]
    by_cases hb : (!arg.explicit || place == 4294967295) = true
    · simp only [hb]
      rw [«$block_projections_of_36$fuel»,«$block_projections_of_37$fuel»,«$block_projections_of_30$fuel»]
      simp [validationStep,arg,hz,dir,hb]
    · have hb' : (!arg.explicit || place == 4294967295) = false := by
        cases h : (!arg.explicit || place == 4294967295)
        · rfl
        · exact False.elim (hb h)
      simp only [hb']
      rw [«$block_projections_of_36$fuel»,«$block_projections_of_38$fuel»,«$block_projections_of_39$fuel»]
      have hr : 9*proj.params.size+40 ≤ tail ∧
          matchCost a proj arg (argumentProjectionModel ck proj call pos) ≤ tail := by
        have hr := ready
        simp [validationStepReady,arg,hz,dir,hb'] at hr
        exact hr.2
      let pi := argumentProjectionModel ck proj call pos
      have hp := argument_projection_replay ck proj call pos (tail+4) fit (by have h := hr.1; omega)
      simp only [hp]
      have hm := argument_match_total a proj arg pi ck (tail+4) (by have h := hr.2; dsimp [pi]; omega)
      change (do let matched ← «argument_matches$fuel» (m := Option) (tail+4) ck a proj arg pi
                 if !matched.1 then _ else _) = _
      simp only [hm]
      change (if !matchModel a proj arg pi then _ else _) = _
      cases h : matchModel a proj arg pi
      · simp only [Bool.not_false,ite_true]
        rw [«$block_projections_of_41$fuel»,«$block_projections_of_43$fuel»,«$block_projections_of_33$fuel»,«$block_projections_of_44$fuel»]
        simp [validationStep,arg,hz,dir,hb',pi,h]
      · simp only [Bool.not_true,Bool.false_eq_true,ite_false]
        rw [«$block_projections_of_42$fuel»,«$block_projections_of_43$fuel»,«$block_projections_of_33$fuel»,«$block_projections_of_44$fuel»]
        simp [validationStep,arg,hz,dir,hb',pi,h]

def validationFold (ck : Ck) (a : Ast) (direct : DirectRows) (i : Nat) :
    Nat → Projections → Projections
  | 0,p => p
  | n+1,p =>
    let (keep,out) := validationStep ck a direct i p
    if keep then validationFold ck a direct (i+1) n out else out

def validationCost (a : Ast) (i : Nat) : Nat → Nat
  | 0 => 2
  | n+1 => validationCost a (i+1) n + validationStepCost a i

def validationReady (ck : Ck) (a : Ast) (direct : DirectRows) (extra i : Nat) :
    Nat → Projections → Prop
  | 0,_ => True
  | n+1,p =>
    validationStepReady ck a direct i extra p ∧
    let (keep,out) := validationStep ck a direct i p
    if keep then validationReady ck a direct extra (i+1) n out else True

theorem validation_storage_step (ck : Ck) (a : Ast) (direct : DirectRows) (i : Nat) (proj : Projections) :
    (validationStep ck a direct i proj).2.params = proj.params ∧
    (validationStep ck a direct i proj).2.paths = proj.paths ∧
    (validationStep ck a direct i proj).2.syms = proj.syms := by
  by_cases hz : list_len a (srcArg a i).projections = 0
  · simp [validationStep,hz]
  · rcases hd : direct i with ⟨place,call,pos⟩
    by_cases hb : (!(srcArg a i).explicit || place == 4294967295) = true
    · simp [validationStep,hz,hd,hb]
    · cases hm : matchModel a proj (srcArg a i) (argumentProjectionModel ck proj call pos) <;> simp [validationStep,hz,hd,hb,hm]

theorem validation_scan (ck : Ck) (a : Ast) (direct : DirectRows) (i n extra : Nat)
    (proj : Projections) (fit : i+n < 2^64) (projFit : proj.params.size < 2^64)
    (ready : validationReady ck a direct extra i n proj) :
    «$block_projections_of_28$fuel» (m := Option) (extra+validationCost a i n)
      i.toUInt64 (i+n).toUInt64 proj a ck = some (validationFold ck a direct i n proj,ck) := by
  induction n generalizing i proj with
  | zero => simp [validationCost,validationFold,«$block_projections_of_28$fuel»,«$block_projections_of_30$fuel»]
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
    let tail := extra+validationCost a (i+1) n
    have fe : extra+validationCost a i (n+1) = tail+validationStepCost a i := by
      simp [validationCost,tail]; omega
    rw [fe,validation_step_replay ck a direct i tail (i+(n+1)).toUInt64 proj hlt projFit
      (validation_ready_mono ck a direct i extra tail proj (by dsimp [tail]; omega) ready.1)]
    rcases h : validationStep ck a direct i proj with ⟨keep,out⟩
    cases keep
    · simp [validationFold,h]
    · have hr : validationReady ck a direct extra (i+1) n out := by simpa [h] using ready.2
      have storage := (validation_storage_step ck a direct i proj).1
      rw [h] at storage
      change out.params = proj.params at storage
      have fit' : out.params.size < 2^64 := by rw [storage]; exact projFit
      simp only [h,validationFold,ite_true]
      rw [step,next,show tail = extra+validationCost a (i+1) n from rfl,ih (i+1) out hf fit' hr]

theorem validation_start (ck : Ck) (a : Ast) (direct : DirectRows) (d : DeclStorage)
    (extra : Nat) (fit : a.args.items.size < 2^64) (projFit : d.params.size < 2^64)
    (ready : validationReady ck a direct extra 0 a.args.items.size (declaredProjection d true)) :
    «$block_projections_of_3$fuel» (m := Option) (extra+validationCost a 0 a.args.items.size+1)
      d.params d.paths d.syms a ck =
    some (validationFold ck a direct 0 a.args.items.size (declaredProjection d true),ck) := by
  rw [«$block_projections_of_3$fuel»]
  simpa [declaredProjection,«Arena::len»,«$block_Arena::len_0»] using
    validation_scan ck a direct 0 a.args.items.size extra (declaredProjection d true)
      (by simpa using fit) projFit ready

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.argument_match_total
#print axioms Vesper.CanonicalProjection.validation_ready_mono
#print axioms Vesper.CanonicalProjection.validation_step_replay
#print axioms Vesper.CanonicalProjection.validation_storage_step
#print axioms Vesper.CanonicalProjection.validation_scan
#print axioms Vesper.CanonicalProjection.validation_start
