import SoundInner
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

theorem admission_symbols_size (p : Projections) (d : ProjPath) (i n : Nat) (a : Array UInt32) :
    (appendSymbols p d i n a).size = a.size+n := by
  induction n generalizing i a with
  | zero => simp [appendSymbols]
  | succ n ih =>
    rw [appendSymbols,ih]
    simp; omega

theorem admission_path_fits (p : Projections) (pi : UInt64) (i : Nat) :
    (admissionPath p pi i).size < 2^64 := by
  simp [admissionPath,admission_symbols_size]
  exact (path_at p pi i.toUInt64).len.toNat_lt

def admissionParam (ck : SoundCk) (i : UInt32) : ParamSig :=
  «SoundCk::param» ck (UInt64.ofInt (Int.ofNat i.toNat))

def admissionSelected (ck : SoundCk) (p : Projections) (i : UInt32) : UInt64 :=
  projectedAtModel p (admissionParam ck i).start (admissionParam ck i).end 0 p.params.size

theorem declaration_admission_pairwise (ck out : SoundCk) (p : Projections) (i : UInt32)
    (fuel : Nat) (fit : p.params.size < 2^64)
    (enough : 9*p.params.size+6 ≤ fuel)
    (h : «declaration_admission$fuel» (m := Option) fuel ck p i = some (true,out)) :
    admissionSelected ck p i ≠ absent ∧
    (declRows p (admissionSelected ck p i) (path_count p (admissionSelected ck p i))).Pairwise
      (fun a b => ¬ a.2 <+: b.2 ∧ ¬ b.2 <+: a.2) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [«declaration_admission$fuel»] at h
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [«$block_declaration_admission_0$fuel»] at h
      let param := admissionParam ck i
      let pi := admissionSelected ck p i
      change (do let selected ← «projected_at$fuel» (m := Option) fuel p param.start param.end
                 if selected == 18446744073709551615 then
                   «$block_declaration_admission_1$fuel» (m := Option) fuel ck
                 else «$block_declaration_admission_2$fuel» (m := Option) fuel selected param ck p) = _ at h
      have choose := projected_at_replay p param.start param.end fuel fit (by omega)
      rw [choose] at h
      change (if pi == 18446744073709551615 then
                   «$block_declaration_admission_1$fuel» (m := Option) fuel ck
                 else «$block_declaration_admission_2$fuel» (m := Option) fuel pi param ck p) = _ at h
      by_cases bad : pi = absent
      · simp [bad,absent] at h
        cases fuel <;> simp [VesperDiverge.diverge] at h
      · have good : pi ≠ (18446744073709551615 : UInt64) := by simpa [absent] using bad
        simp only [beq_iff_eq,good,ite_false] at h
        cases fuel with
        | zero => simp [«$block_declaration_admission_2$fuel»,VesperDiverge.diverge] at h
        | succ fuel =>
          rw [«$block_declaration_admission_2$fuel»] at h
          cases fuel with
          | zero => simp [«$block_declaration_admission_3$fuel»,VesperDiverge.diverge] at h
          | succ fuel =>
            rw [«$block_declaration_admission_3$fuel»] at h
            refine ⟨bad,admission_pairs_canonical p pi ?_⟩
            intro j k hj hk
            exact (admission_all_loops fuel).1 0 (path_count p pi) pi param ck out p
              (admission_path_fits p pi) h j k hj (by simp) hk

theorem validation_step_admitted_argument (ck : Ck) (a : Ast) (direct : DirectRows)
    (i : Nat) (p : Projections) (sound out : SoundCk) (formal : UInt32) (fuel : Nat)
    (fit : p.params.size < 2^64) (enough : 9*p.params.size+6 ≤ fuel)
    (accepted : «declaration_admission$fuel» (m := Option) fuel sound p formal = some (true,out))
    (sameFormal : admissionSelected sound p formal =
      argumentProjectionModel ck p (direct i).2.1 (direct i).2.2)
    (valid : (validationStep ck a direct i p).2.valid = true)
    (written : list_len a (srcArg a i).projections ≠ 0)
    (nowrap : (path_count p (argumentProjectionModel ck p (direct i).2.1 (direct i).2.2)).toNat*2 < 2^64) :
    let pi := argumentProjectionModel ck p (direct i).2.1 (direct i).2.2
    (list_len a (srcArg a i).projections).toNat = (path_count p pi).toNat*2 ∧
    (declRows p pi (path_count p pi)).Perm (writtenRows a (srcArg a i) (path_count p pi)) := by
  have pairs := (declaration_admission_pairwise sound out p formal fuel fit enough accepted).2
  rw [sameFormal] at pairs
  exact validation_step_distinct_argument ck a direct i p valid written nowrap pairs

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.admission_symbols_size
#print axioms Vesper.CanonicalProjection.admission_path_fits
#print axioms Vesper.CanonicalProjection.declaration_admission_pairwise
#print axioms Vesper.CanonicalProjection.validation_step_admitted_argument
