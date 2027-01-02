import DeclEncoding
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

def projectedArgGood (ck : Ck) (a : Ast) (direct : DirectRows) (i : Nat)
    (p : Projections) : Bool :=
  let arg := srcArg a i
  if list_len a arg.projections == 0 then true else
    let (place,call,pos) := direct i
    arg.explicit && place != 4294967295 &&
      matchModel a p arg (argumentProjectionModel ck p call pos)

theorem validation_step_valid (ck : Ck) (a : Ast) (direct : DirectRows) (i : Nat) (p : Projections)
    (h : (validationStep ck a direct i p).2.valid = true) :
    p.valid = true ∧ (validationStep ck a direct i p).1 = true ∧
      projectedArgGood ck a direct i p = true := by
  let arg := srcArg a i
  by_cases hz : list_len a arg.projections = 0
  · simp [validationStep,projectedArgGood,arg,hz] at h ⊢
    exact h
  · rcases hd : direct i with ⟨place,call,pos⟩
    by_cases hb : (!arg.explicit || place == 4294967295) = true
    · simp [validationStep,arg,hz,hd,hb] at h
    · have hb' : (!arg.explicit || place == 4294967295) = false := by
        cases h : (!arg.explicit || place == 4294967295) <;> simp_all
      cases hm : matchModel a p arg (argumentProjectionModel ck p call pos)
      · simp [validationStep,arg,hz,hd,hb',hm] at h
      · have hg : arg.explicit = true ∧ place ≠ 4294967295 := by simpa using hb'
        simp [validationStep,projectedArgGood,arg,hz,hd,hm,hg.1,hg.2] at h ⊢
        exact h

theorem match_model_permutation (a : Ast) (p : Projections) (arg : ArgNode) (pi : UInt64)
    (ck : Ck) (h : matchModel a p arg pi = true)
    (noWrap : (path_count p pi).toNat * 2 < 2^64)
    (distinct : (declRows p pi (path_count p pi)).Nodup) :
    (list_len a arg.projections).toNat = (path_count p pi).toNat * 2 ∧
    (declRows p pi (path_count p pi)).Perm (writtenRows a arg (path_count p pi)) := by
  by_cases hp : pi = absent
  · simp [matchModel,hp] at h
  · by_cases hl : list_len a arg.projections = path_count p pi * 2
    · have ok : outerOK a p arg pi (path_count p pi) 0 (path_count p pi).toNat = true := by
        simpa [matchModel,hp,hl] using h
      have actual := argument_matches_replay a p arg pi ck 0 hp hl
      rw [ok] at actual
      exact argument_matches_permutation a p arg pi ck 0 hp hl noWrap distinct actual
    · simp [matchModel,hp,hl] at h

theorem validation_step_distinct_argument (ck : Ck) (a : Ast) (direct : DirectRows)
    (i : Nat) (p : Projections)
    (h : (validationStep ck a direct i p).2.valid = true)
    (written : list_len a (srcArg a i).projections ≠ 0)
    (nowrap : (path_count p (argumentProjectionModel ck p (direct i).2.1 (direct i).2.2)).toNat*2 < 2^64)
    (nonoverlap : (declRows p (argumentProjectionModel ck p (direct i).2.1 (direct i).2.2)
      (path_count p (argumentProjectionModel ck p (direct i).2.1 (direct i).2.2))).Pairwise
        (fun a b => ¬ a.2 <+: b.2 ∧ ¬ b.2 <+: a.2)) :
    let pi := argumentProjectionModel ck p (direct i).2.1 (direct i).2.2
    (list_len a (srcArg a i).projections).toNat = (path_count p pi).toNat*2 ∧
    (declRows p pi (path_count p pi)).Perm (writtenRows a (srcArg a i) (path_count p pi)) := by
  have good := (validation_step_valid ck a direct i p h).2.2
  rcases hd : direct i with ⟨place,call,pos⟩
  have hmatch : matchModel a p (srcArg a i) (argumentProjectionModel ck p call pos) = true := by
    simp [projectedArgGood,written,hd] at good
    exact good.2
  simp only [hd] at nowrap nonoverlap ⊢
  exact match_model_permutation a p (srcArg a i) (argumentProjectionModel ck p call pos) ck hmatch
    nowrap (disjoint_path_rows_nodup _ nonoverlap)

def allValidated (ck : Ck) (a : Ast) (direct : DirectRows) (i : Nat) :
    Nat → Projections → Prop
  | 0,p => p.valid = true
  | n+1,p =>
    p.valid = true ∧ projectedArgGood ck a direct i p = true ∧
    (validationStep ck a direct i p).1 = true ∧
    allValidated ck a direct (i+1) n (validationStep ck a direct i p).2

theorem all_validated_initial (ck : Ck) (a : Ast) (direct : DirectRows) (i n : Nat) (p : Projections)
    (h : allValidated ck a direct i n p) : p.valid = true := by
  cases n
  · exact h
  · exact h.1

theorem validation_fold_all (ck : Ck) (a : Ast) (direct : DirectRows) (i n : Nat) (p : Projections)
    (h : (validationFold ck a direct i n p).valid = true) :
    allValidated ck a direct i n p := by
  induction n generalizing i p with
  | zero => exact h
  | succ n ih =>
    rcases hs : validationStep ck a direct i p with ⟨keep,out⟩
    cases keep
    · have hv : out.valid = true := by simpa [validationFold,hs] using h
      have hv' : (validationStep ck a direct i p).2.valid = true := by simpa [hs] using hv
      have bad := (validation_step_valid ck a direct i p hv').2.1
      simp [hs] at bad
    · have backend : (validationFold ck a direct (i+1) n out).valid = true := by
        simpa [validationFold,hs] using h
      have hv := ih (i+1) out backend
      have hv' : (validationStep ck a direct i p).2.valid = true := by
        rw [hs]
        exact all_validated_initial ck a direct (i+1) n out hv
      obtain ⟨pvalid,keep,good⟩ := validation_step_valid ck a direct i p hv'
      exact ⟨pvalid,good,keep,by simpa [hs] using hv⟩

theorem producer_validates_every_argument (ck : Ck) (a : Ast) (direct : DirectRows)
    (accepted : (completeProducer ck a direct).valid = true) :
    let result := declFold a 0 a.params.items.size emptyDecl
    result.1 = true ∧ allValidated ck a direct 0 a.args.items.size (declaredProjection result.2 true) := by
  rcases hs : declFold a 0 a.params.items.size emptyDecl with ⟨ok,d⟩
  cases ok
  · simp [completeProducer,declaredProjection,hs] at accepted
  · have hv : (validationFold ck a direct 0 a.args.items.size (declaredProjection d true)).valid = true := by
      simpa [completeProducer,hs] using accepted
    exact ⟨rfl,validation_fold_all ck a direct 0 a.args.items.size (declaredProjection d true) hv⟩

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.validation_step_valid
#print axioms Vesper.CanonicalProjection.match_model_permutation
#print axioms Vesper.CanonicalProjection.validation_step_distinct_argument
#print axioms Vesper.CanonicalProjection.all_validated_initial
#print axioms Vesper.CanonicalProjection.validation_fold_all
#print axioms Vesper.CanonicalProjection.producer_validates_every_argument
