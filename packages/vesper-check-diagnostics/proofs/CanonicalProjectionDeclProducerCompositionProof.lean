import DeclValidation
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def completeProducer (ck : Ck) (a : Ast) (direct : DirectRows) : Projections :=
  let (valid,d) := declFold a 0 a.params.items.size emptyDecl
  if valid then validationFold ck a direct 0 a.args.items.size (declaredProjection d true)
  else declaredProjection d false

theorem projections_of_complete (ck : Ck) (a : Ast) (direct : DirectRows) (extra : Nat)
    (paramFit : a.params.items.size < 2^64) (argFit : a.args.items.size < 2^64)
    (projFit : (declFold a 0 a.params.items.size emptyDecl).2.params.size < 2^64)
    (ready : validationReady ck a direct extra 0 a.args.items.size
      (declaredProjection (declFold a 0 a.params.items.size emptyDecl).2 true)) :
    «projections_of$fuel» (m := Option)
      ((extra+validationCost a 0 a.args.items.size+1)+declCost a 0 a.params.items.size+2) ck a =
    some (completeProducer ck a direct,ck) := by
  rw [declaration_generation a ck (extra+validationCost a 0 a.args.items.size+1) paramFit]
  rcases h : declFold a 0 a.params.items.size emptyDecl with ⟨valid,d⟩
  cases valid
  · simp [completeProducer,h]
  · simp only [ite_true]
    rw [validation_start ck a direct d extra argFit (by simpa [h] using projFit) (by simpa [h] using ready)]
    simp [completeProducer,h]

-- The caller can choose a single enough fuel budget satisfying both
-- declaration generation / argument validation and the actual publication
-- scans. The direct-root precondition is the real emitted subcall
-- equality in validationReady, not a claim about arbitrary parser binding.
theorem read_modes_from_producer (ck : Ck) (a : Ast) (l : L) (direct : DirectRows)
    (declExtra readExtra : Nat)
    (skipped : l.skipped = 0) (ckParamFit : ck.params.size < 2^64)
    (multiple : multipleModel ck 0 ck.params.size = true)
    (paramFit : a.params.items.size < 2^64) (argFit : a.args.items.size < 2^64)
    (declFit : (declFold a 0 a.params.items.size emptyDecl).2.params.size < 2^64)
    (declReady : validationReady ck a direct declExtra 0 a.args.items.size
      (declaredProjection (declFold a 0 a.params.items.size emptyDecl).2 true))
    (exFit : ck.exs.size < 2^64)
    (projFit : (completeProducer ck a direct).params.size < 2^64)
    (irFit : l.program.insts.size < 2^64)
    (multipleFuel : 5*ck.params.size+4 ≤ readExtra+callsCost ck (completeProducer ck a direct) 0 ck.exs.size+4)
    (fuelLink :
       ((declExtra+validationCost a 0 a.args.items.size+1)+declCost a 0 a.params.items.size+2) =
       readExtra+callsCost ck (completeProducer ck a direct) 0 ck.exs.size+2)
    (readReady : callsReady ck (completeProducer ck a direct) l readExtra 0 ck.exs.size emptyModes)
    (out : ReadModes)
    (accepted : «read_modes$fuel» (m := Option)
      (readExtra+callsCost ck (completeProducer ck a direct) 0 ck.exs.size+8) ck a l =
      some (some out,ck)) :
    let proj := completeProducer ck a direct
    proj.valid = true ∧
    out.passes.toList = streamPasses (entriesForCalls ck proj l 0 ck.exs.size) ∧
    out.reads.toList = streamReads 0 (entriesForCalls ck proj l 0 ck.exs.size) := by
  have produced := projections_of_complete ck a direct declExtra paramFit argFit declFit declReady
  rw [fuelLink] at produced
  exact read_modes_complete_stream ck ck a l (completeProducer ck a direct) readExtra out skipped
    ckParamFit multiple multipleFuel produced exFit projFit irFit readReady accepted

theorem validation_storage (ck : Ck) (a : Ast) (direct : DirectRows) (i n : Nat) (proj : Projections) :
    (validationFold ck a direct i n proj).params = proj.params ∧
    (validationFold ck a direct i n proj).paths = proj.paths ∧
    (validationFold ck a direct i n proj).syms = proj.syms := by
  induction n generalizing i proj with
  | zero => simp [validationFold]
  | succ n ih =>
    rcases h : validationStep ck a direct i proj with ⟨keep,out⟩
    have storage := validation_storage_step ck a direct i proj
    rw [h] at storage
    cases keep
    · simpa [validationFold,h] using storage
    · obtain ⟨hp,ht,hs⟩ := ih (i+1) out
      obtain ⟨sp,st,ss⟩ := storage
      change out.params = proj.params at sp
      change out.paths = proj.paths at st
      change out.syms = proj.syms at ss
      simp [validationFold,h,hp,ht,hs,sp,st,ss]

theorem complete_storage (ck : Ck) (a : Ast) (direct : DirectRows) :
    let d := (declFold a 0 a.params.items.size emptyDecl).2
    (completeProducer ck a direct).params = d.params ∧
    (completeProducer ck a direct).paths = d.paths ∧
    (completeProducer ck a direct).syms = d.syms := by
  rcases h : declFold a 0 a.params.items.size emptyDecl with ⟨valid,d⟩
  cases valid
  · simp [completeProducer,h,declaredProjection]
  · simpa [completeProducer,h,declaredProjection] using
      validation_storage ck a direct 0 a.args.items.size (declaredProjection d true)

-- Distinctness is a separate logical premise: the actual projections_sound
-- function rejects overlapping path pairs. The producer does NOT enforce
-- distinctness (see case23). Given that separate guard's pairwise disjoint
-- path premise, equal (mode,path) rows are impossible. No theorem about the
-- larger projections_sound walk is claimed by this reduced replay.
theorem disjoint_path_rows_nodup (rows : List (UInt32 × List UInt32))
    (nonoverlap : rows.Pairwise (fun a b => ¬ a.2 <+: b.2 ∧ ¬ b.2 <+: a.2)) :
    rows.Nodup := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    have hw := List.pairwise_cons.mp nonoverlap
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      have bad := (hw.1 head hm).1
      exact bad ⟨[],by simp⟩
    · exact ih hw.2

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.projections_of_complete
#print axioms Vesper.CanonicalProjection.read_modes_from_producer
#print axioms Vesper.CanonicalProjection.validation_storage
#print axioms Vesper.CanonicalProjection.complete_storage
#print axioms Vesper.CanonicalProjection.disjoint_path_rows_nodup
