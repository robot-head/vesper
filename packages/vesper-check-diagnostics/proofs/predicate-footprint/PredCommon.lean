import RecursiveFootprint
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
structure PredCommon (fuel : Nat) : Prop where
  encode_pred_1 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_encode_pred_1$fuel» (m:=Option) fuel «a» «p»)
  encode_pred_11 : ∀ («$slot30_goal» : «Term») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_encode_pred_11$fuel» (m:=Option) fuel «$slot30_goal» «a» «p»)
  encode_pred_10 : ∀ («$slot30_goal» : «Term») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_encode_pred_10$fuel» (m:=Option) fuel «$slot30_goal» «a» «p»)
  encode_pred_9 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_encode_pred_9$fuel» (m:=Option) fuel «a» «p»)
  encode_pred_5 : ∀ («a» : «Ast») («p» : «Prover») («$value22» : «Term»), PreservesState p («$block_encode_pred_5$fuel» (m:=Option) fuel «a» «p» «$value22»)
  encode_pred_6 : ∀ («$slot23_$try9» : «Term») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_encode_pred_6$fuel» (m:=Option) fuel «$slot23_$try9» «a» «p»)
  encode_pred_7 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_encode_pred_7$fuel» (m:=Option) fuel «a» «p»)
  encode_pred_3 : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesState p («$block_encode_pred_3$fuel» (m:=Option) fuel «a» «old» «p» «pred» «value»)
  encode_pred_2 : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesState p («$block_encode_pred_2$fuel» (m:=Option) fuel «a» «old» «p» «pred» «value»)
  encode_pred_0 : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesState p («$block_encode_pred_0$fuel» (m:=Option) fuel «a» «old» «p» «pred» «value»)
  encode_pred_Main : ∀ («a» : «Ast») («p» : «Prover») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)), PreservesState p («encode_pred$fuel» (m:=Option) fuel «a» «p» «pred» «value» «old»)
theorem PredCommon_all (fuel : Nat) : PredCommon fuel := by
  induction fuel with
  | zero =>
    constructor <;> intro <;> intro <;> try contradiction
    all_goals repeat' intro
    all_goals contradiction
  | succ fuel ih =>
    constructor
    · intro «a» p out q h
      simp only [«$block_encode_pred_1$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot30_goal» «a» p out q h
      simp only [«$block_encode_pred_11$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot30_goal» «a» p out q h
      simp only [«$block_encode_pred_10$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.encode_pred_11; exact h)
    · intro «a» p out q h
      simp only [«$block_encode_pred_9$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p «$value22» out q h
      simp only [«$block_encode_pred_5$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.encode_pred_10; exact h) | (apply ih.encode_pred_9; exact h)
    · intro «$slot23_$try9» «a» p out q h
      simp only [«$block_encode_pred_6$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.encode_pred_5; exact h)
    · intro «a» p out q h
      simp only [«$block_encode_pred_7$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «old» p «pred» «value» out q h
      simp only [«$block_encode_pred_3$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try contradiction
      all_goals
        apply Eq.trans
        · first | (cases h; rfl) | (apply ih.encode_pred_6; exact h) | (apply ih.encode_pred_7; exact h)
        · apply state_triple_result (encode_preserves _ _ _ _ _ _ _ _ _)
          assumption
    · intro «a» «old» p «pred» «value» out q h
      simp only [«$block_encode_pred_2$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.encode_pred_3; exact h)
    · intro «a» «old» p «pred» «value» out q h
      simp only [«$block_encode_pred_0$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.encode_pred_1; exact h) | (apply ih.encode_pred_2; exact h)
    · intro «a» p «pred» «value» «old» out q h
      simp only [«encode_pred$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.encode_pred_0; exact h)
theorem PredCommon_encode_pred (fuel : Nat) («a» : «Ast») («p» : «Prover») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)) : PreservesState p («encode_pred$fuel» (m:=Option) fuel «a» «p» «pred» «value» «old») := (PredCommon_all fuel).encode_pred_Main «a» «p» «pred» «value» «old»
end Vesper
#print axioms Vesper.PredCommon_all
#print axioms Vesper.PredCommon_encode_pred
