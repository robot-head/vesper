import PredCommon
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
structure AssumePredCommon (fuel : Nat) : Prop where
  assume_pred_1 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_pred_1$fuel» (m:=Option) fuel «a» «p»)
  assume_pred_13 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_pred_13$fuel» (m:=Option) fuel «a» «p»)
  assume_pred_15 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_pred_15$fuel» (m:=Option) fuel «a» «p»)
  assume_pred_14 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_pred_14$fuel» (m:=Option) fuel «a» «p»)
  assume_pred_9 : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («$value33» : _root_.«UInt64»), PreservesState p («$block_assume_pred_9$fuel» (m:=Option) fuel «a» «p» «reach» «$value33»)
  assume_pred_10 : ∀ («$slot34_w» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64»), PreservesState p («$block_assume_pred_10$fuel» (m:=Option) fuel «$slot34_w» «a» «p» «reach»)
  assume_pred_11 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_pred_11$fuel» (m:=Option) fuel «a» «p»)
  assume_pred_5 : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («$value17» : «Term»), PreservesState p («$block_assume_pred_5$fuel» (m:=Option) fuel «a» «p» «reach» «$value17»)
  assume_pred_6 : ∀ («$slot18_t» : «Term») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64»), PreservesState p («$block_assume_pred_6$fuel» (m:=Option) fuel «$slot18_t» «a» «p» «reach»)
  assume_pred_7 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_pred_7$fuel» (m:=Option) fuel «a» «p»)
  assume_pred_3 : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_assume_pred_3$fuel» (m:=Option) fuel «a» «old» «p» «pred» «reach» «value»)
  assume_pred_2 : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_assume_pred_2$fuel» (m:=Option) fuel «a» «old» «p» «pred» «reach» «value»)
  assume_pred_0 : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («value» : «Val»), PreservesState p («$block_assume_pred_0$fuel» (m:=Option) fuel «a» «old» «p» «pred» «reach» «value»)
  assume_pred_Main : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)), PreservesState p («assume_pred$fuel» (m:=Option) fuel «a» «p» «reach» «pred» «value» «old»)
theorem AssumePredCommon_all (fuel : Nat) : AssumePredCommon fuel := by
  induction fuel with
  | zero =>
    constructor <;> intro <;> intro <;> try contradiction
    all_goals repeat' intro
    all_goals contradiction
  | succ fuel ih =>
    constructor
    · intro «a» p out q h
      simp only [«$block_assume_pred_1$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p out q h
      simp only [«$block_assume_pred_13$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p out q h
      simp only [«$block_assume_pred_15$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p out q h
      simp only [«$block_assume_pred_14$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_15; exact h) | rfl)
    · intro «a» p «reach» «$value33» out q h
      simp only [«$block_assume_pred_9$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_13; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_14; exact h) | rfl)
    · intro «$slot34_w» «a» p «reach» out q h
      simp only [«$block_assume_pred_10$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_9; exact h) | rfl)
    · intro «a» p out q h
      simp only [«$block_assume_pred_11$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p «reach» «$value17» out q h
      simp only [«$block_assume_pred_5$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_10; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_11; exact h) | rfl)
    · intro «$slot18_t» «a» p «reach» out q h
      simp only [«$block_assume_pred_6$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_5; exact h) | rfl)
    · intro «a» p out q h
      simp only [«$block_assume_pred_7$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «old» p «pred» «reach» «value» out q h
      simp only [«$block_assume_pred_3$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try contradiction
      all_goals
        apply Eq.trans
        · first | (cases h; rfl) | (apply ih.assume_pred_6; exact h) | (apply ih.assume_pred_7; exact h)
        · apply state_pair_result (PredCommon_encode_pred _ _ _ _ _ _)
          assumption
    · intro «a» «old» p «pred» «reach» «value» out q h
      simp only [«$block_assume_pred_2$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_3; exact h) | rfl)
    · intro «a» «old» p «pred» «reach» «value» out q h
      simp only [«$block_assume_pred_0$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_2; exact h) | rfl)
    · intro «a» p «reach» «pred» «value» «old» out q h
      simp only [«assume_pred$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply Eq.trans <;> first | (apply ih.assume_pred_0; exact h) | rfl)
theorem AssumePredCommon_assume_pred (fuel : Nat) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)) : PreservesState p («assume_pred$fuel» (m:=Option) fuel «a» «p» «reach» «pred» «value» «old») := (AssumePredCommon_all fuel).assume_pred_Main «a» «p» «reach» «pred» «value» «old»
end Vesper
#print axioms Vesper.AssumePredCommon_all
#print axioms Vesper.AssumePredCommon_assume_pred
