import FullInner
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation
theorem projections_sound_pairwise (ck : FullSoundCk) (out : FullResult) (ctx : FullArgs) (p : Projections) (i : UInt32)
    (fuel : Nat) (fit : p.params.size < 2^64)
    (enough : 9*p.params.size+6 ≤ fuel)
    (h : «full_projections_sound$fuel» (m := Option) fuel ck p i ctx.shared ctx.reborrows ctx.outside ctx.writes ctx.parents ctx.uses ctx.selectors ctx.lo ctx.hi = some (true,out)) :
    admissionSelected ck.base p i ≠ absent ∧
    (declRows p (admissionSelected ck.base p i) (path_count p (admissionSelected ck.base p i))).Pairwise
      (fun a b => ¬ a.2 <+: b.2 ∧ ¬ b.2 <+: a.2) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [«full_projections_sound$fuel»] at h
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [«$block_full_projections_sound_0$fuel»] at h
      let param := admissionParam ck.base i
      let pi := admissionSelected ck.base p i
      change (do let selected ← «projected_at$fuel» (m := Option) fuel p param.start param.end
                 if selected == 18446744073709551615 then
                   «$block_full_projections_sound_1$fuel» (m := Option) fuel ck ctx.outside ctx.reborrows ctx.shared ctx.writes
                 else «$block_full_projections_sound_2$fuel» (m := Option) fuel selected param ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses) = _ at h
      have choose := projected_at_replay p param.start param.end fuel fit (by omega)
      rw [choose] at h
      change (if pi == 18446744073709551615 then
                   «$block_full_projections_sound_1$fuel» (m := Option) fuel ck ctx.outside ctx.reborrows ctx.shared ctx.writes
                 else «$block_full_projections_sound_2$fuel» (m := Option) fuel pi param ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses) = _ at h
      by_cases bad : pi = absent
      · simp [bad,absent] at h
        cases fuel <;> simp [VesperDiverge.diverge] at h
      · have good : pi ≠ (18446744073709551615 : UInt64) := by simpa [absent] using bad
        simp only [beq_iff_eq,good,ite_false] at h
        cases fuel with
        | zero => simp [«$block_full_projections_sound_2$fuel»,VesperDiverge.diverge] at h
        | succ fuel =>
          rw [«$block_full_projections_sound_2$fuel»] at h
          cases fuel with
          | zero => simp [«$block_full_projections_sound_3$fuel»,VesperDiverge.diverge] at h
          | succ fuel =>
            rw [«$block_full_projections_sound_3$fuel»] at h
            refine ⟨bad,admission_pairs_canonical p pi ?_⟩
            intro j k hj hk
            exact (full_all_loops fuel).1 0 (path_count p pi) pi param false ck out ctx p
              (admission_path_fits p pi) h j k hj (by simp) hk

theorem validation_step_sound_argument (ck : Ck) (a : Ast) (direct : DirectRows)
    (i : Nat) (p : Projections) (sound : FullSoundCk) (out : FullResult) (ctx : FullArgs) (formal : UInt32) (fuel : Nat)
    (fit : p.params.size < 2^64) (enough : 9*p.params.size+6 ≤ fuel)
    (accepted : «full_projections_sound$fuel» (m := Option) fuel sound p formal ctx.shared ctx.reborrows ctx.outside ctx.writes ctx.parents ctx.uses ctx.selectors ctx.lo ctx.hi = some (true,out))
    (sameFormal : admissionSelected sound.base p formal =
      argumentProjectionModel ck p (direct i).2.1 (direct i).2.2)
    (valid : (validationStep ck a direct i p).2.valid = true)
    (written : list_len a (srcArg a i).projections ≠ 0)
    (nowrap : (path_count p (argumentProjectionModel ck p (direct i).2.1 (direct i).2.2)).toNat*2 < 2^64) :
    let pi := argumentProjectionModel ck p (direct i).2.1 (direct i).2.2
    (list_len a (srcArg a i).projections).toNat = (path_count p pi).toNat*2 ∧
    (declRows p pi (path_count p pi)).Perm (writtenRows a (srcArg a i) (path_count p pi)) := by
  have pairs := (projections_sound_pairwise sound out ctx p formal fuel fit enough accepted).2
  rw [sameFormal] at pairs
  exact validation_step_distinct_argument ck a direct i p valid written nowrap pairs

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.projections_sound_pairwise
#print axioms Vesper.CanonicalProjection.validation_step_sound_argument
