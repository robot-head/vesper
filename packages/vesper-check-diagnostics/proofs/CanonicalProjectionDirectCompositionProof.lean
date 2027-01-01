import DirectLoops
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def directModelRows (ck : Ck) (a : Ast) : DirectRows :=
  fun i =>
    let arg := srcArg a i
    let v := expr_at a arg.expr
    directBinding ck (rootIndex v.start) (rootIndex v.end) arg.pass

def directModelBound (ck : Ck) (a : Ast) (i : Nat) : Nat :=
  let arg := srcArg a i
  let v := expr_at a arg.expr
  13*ck.exs.size+4+directCallsCost ck (rootIndex v.start) (rootIndex v.end) 0 ck.exs.size+2

theorem actual_direct_model (ck : Ck) (a : Ast) (i fuel : Nat)
    (fit : ck.exs.size < 2^64) (enough : directModelBound ck a i ≤ fuel) :
    actualDirectAt ck a i fuel = some (directModelRows ck a i) := by
  exact direct_argument_replay ck (rootIndex (expr_at a (srcArg a i).expr).start)
    (rootIndex (expr_at a (srcArg a i).expr).end) (srcArg a i).pass fuel fit enough

def directModelStepReady (ck : Ck) (a : Ast) (i extra : Nat) (proj : Projections) : Prop :=
  let arg := srcArg a i
  if list_len a arg.projections == 0 then True
  else
    directModelBound ck a i ≤ extra ∧
    let (place,call,pos) := directModelRows ck a i
    if !arg.explicit || place == 4294967295 then True
    else 9*proj.params.size+40 ≤ extra ∧
      matchCost a proj arg (argumentProjectionModel ck proj call pos) ≤ extra

def directModelReady (ck : Ck) (a : Ast) (extra i : Nat) : Nat → Projections → Prop
  | 0,_ => True
  | n+1,p =>
    directModelStepReady ck a i extra p ∧
    let (keep,out) := validationStep ck a (directModelRows ck a) i p
    if keep then directModelReady ck a extra (i+1) n out else True

theorem model_step_ready (ck : Ck) (a : Ast) (i extra : Nat) (p : Projections)
    (fit : ck.exs.size < 2^64) (ready : directModelStepReady ck a i extra p) :
    validationStepReady ck a (directModelRows ck a) i extra p := by
  by_cases hz : list_len a (srcArg a i).projections = 0
  · simp [validationStepReady,hz]
  · simp [validationStepReady,directModelStepReady,hz] at ready ⊢
    exact ⟨fun fuel h => actual_direct_model ck a i fuel fit (Nat.le_trans ready.1 h),ready.2⟩

theorem direct_model_ready (ck : Ck) (a : Ast) (extra i n : Nat) (p : Projections)
    (fit : ck.exs.size < 2^64) (ready : directModelReady ck a extra i n p) :
    validationReady ck a (directModelRows ck a) extra i n p := by
  induction n generalizing i p with
  | zero => trivial
  | succ n ih =>
    refine ⟨model_step_ready ck a i extra p fit ready.1,?_⟩
    rcases h : validationStep ck a (directModelRows ck a) i p with ⟨keep,out⟩
    cases keep
    · simp
    · change validationReady ck a (directModelRows ck a) extra (i+1) n out
      exact ih (i+1) out (by simpa [h] using ready.2)

theorem projections_of_from_binding (ck : Ck) (a : Ast) (extra : Nat)
    (ckFit : ck.exs.size < 2^64) (paramFit : a.params.items.size < 2^64) (argFit : a.args.items.size < 2^64)
    (projFit : (declFold a 0 a.params.items.size emptyDecl).2.params.size < 2^64)
    (ready : directModelReady ck a extra 0 a.args.items.size
      (declaredProjection (declFold a 0 a.params.items.size emptyDecl).2 true)) :
    «projections_of$fuel» (m := Option)
      ((extra+validationCost a 0 a.args.items.size+1)+declCost a 0 a.params.items.size+2) ck a =
    some (completeProducer ck a (directModelRows ck a),ck) := by
  exact projections_of_complete ck a (directModelRows ck a) extra paramFit argFit projFit
    (direct_model_ready ck a extra 0 a.args.items.size _ ckFit ready)

theorem read_modes_from_direct_binding (ck : Ck) (a : Ast) (l : L)
    (declExtra readExtra : Nat)
    (skipped : l.skipped = 0) (ckParamFit : ck.params.size < 2^64)
    (multiple : multipleModel ck 0 ck.params.size = true)
    (paramFit : a.params.items.size < 2^64) (argFit : a.args.items.size < 2^64)
    (declFit : (declFold a 0 a.params.items.size emptyDecl).2.params.size < 2^64)
    (declReady : directModelReady ck a declExtra 0 a.args.items.size
      (declaredProjection (declFold a 0 a.params.items.size emptyDecl).2 true))
    (exFit : ck.exs.size < 2^64)
    (projFit : (completeProducer ck a (directModelRows ck a)).params.size < 2^64)
    (irFit : l.program.insts.size < 2^64)
    (multipleFuel : 5*ck.params.size+4 ≤ readExtra+callsCost ck (completeProducer ck a (directModelRows ck a)) 0 ck.exs.size+4)
    (fuelLink :
       ((declExtra+validationCost a 0 a.args.items.size+1)+declCost a 0 a.params.items.size+2) =
       readExtra+callsCost ck (completeProducer ck a (directModelRows ck a)) 0 ck.exs.size+2)
    (readReady : callsReady ck (completeProducer ck a (directModelRows ck a)) l readExtra 0 ck.exs.size emptyModes)
    (out : ReadModes)
    (accepted : «read_modes$fuel» (m := Option)
      (readExtra+callsCost ck (completeProducer ck a (directModelRows ck a)) 0 ck.exs.size+8) ck a l =
      some (some out,ck)) :
    let proj := completeProducer ck a (directModelRows ck a)
    proj.valid = true ∧
    out.passes.toList = streamPasses (entriesForCalls ck proj l 0 ck.exs.size) ∧
    out.reads.toList = streamReads 0 (entriesForCalls ck proj l 0 ck.exs.size) := by
  exact read_modes_from_producer ck a l (directModelRows ck a) declExtra readExtra skipped ckParamFit multiple
    paramFit argFit declFit
    (direct_model_ready ck a declExtra 0 a.args.items.size _ exFit declReady)
    exFit projFit irFit multipleFuel fuelLink readReady out accepted

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.actual_direct_model
#print axioms Vesper.CanonicalProjection.model_step_ready
#print axioms Vesper.CanonicalProjection.direct_model_ready
#print axioms Vesper.CanonicalProjection.projections_of_from_binding
#print axioms Vesper.CanonicalProjection.read_modes_from_direct_binding
