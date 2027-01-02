import EncoderComposition
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
structure ConstantFootprint (fuel : Nat) : Prop where
  c12 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_constant_term_12$fuel» (m:=Option) fuel «a» «p»)
  c19 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_constant_term_19$fuel» (m:=Option) fuel «a» «p»)
  c25 : ∀ («$slot72_value» : «ExprNode») («a» : «Ast») («p» : «Prover») («$value81» : «Shape»), PreservesState p («$block_constant_term_25$fuel» (m:=Option) fuel «$slot72_value» «a» «p» «$value81»)
  c23 : ∀ («$slot72_value» : «ExprNode») («$slot77_declared» : «Shape») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_constant_term_23$fuel» (m:=Option) fuel «$slot72_value» «$slot77_declared» «a» «p»)
  c24 : ∀ («$slot72_value» : «ExprNode») («a» : «Ast») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_24$fuel» (m:=Option) fuel «$slot72_value» «a» «p» «want»)
  c21 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_21$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c20 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_20$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c18 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape») («$value52» : _root_.«Bool»), PreservesState p («$block_constant_term_18$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want» «$value52»)
  c16 : ∀ («$slot25_c» : «ConstantDecl») («$slot47_lit_kind» : _root_.«UInt8») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_16$fuel» (m:=Option) fuel «$slot25_c» «$slot47_lit_kind» «a» «e» «p» «want»)
  c17 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_17$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c14 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_14$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c13 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_13$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c10 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_10$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c9 : ∀ («$slot25_c» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_9$fuel» (m:=Option) fuel «$slot25_c» «a» «e» «p» «want»)
  c6 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_constant_term_6$fuel» (m:=Option) fuel «a» «p»)
  c3 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_constant_term_3$fuel» (m:=Option) fuel «a» «p»)
  c1 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_1$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «a» «e» «p» «want»)
  c2 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_2$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «a» «e» «p» «want»)
  c4 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape») («$value17» : «ConstantDecl»), PreservesState p («$block_constant_term_4$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «a» «e» «p» «want» «$value17»)
  c5 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («$slot18_$try3» : «ConstantDecl») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_5$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «$slot18_$try3» «a» «e» «p» «want»)
  c8 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_8$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «a» «e» «p» «want»)
  c27 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_27$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «a» «e» «p» «want»)
  c28 : ∀ («$loop3_index» : _root_.«UInt64») («$loop4_bound» : _root_.«UInt64») («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_28$fuel» (m:=Option) fuel «$loop3_index» «$loop4_bound» «a» «e» «p» «want»)
  c0 : ∀ («a» : «Ast») («e» : «ExprNode») («p» : «Prover») («want» : «Shape»), PreservesState p («$block_constant_term_0$fuel» (m:=Option) fuel «a» «e» «p» «want»)
  cMain : ∀ («a» : «Ast») («p» : «Prover») («e» : «ExprNode») («want» : «Shape»), PreservesState p («constant_term$fuel» (m:=Option) fuel «a» «p» «e» «want»)
theorem constant_footprint (fuel : Nat) : ConstantFootprint fuel := by
  induction fuel with
  | zero =>
    constructor <;> intro <;> intro <;> try contradiction
    all_goals repeat' intro
    all_goals contradiction
  | succ fuel ih =>
    constructor
    · intro «a» p out q h
      simp only [«$block_constant_term_12$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p out q h
      simp only [«$block_constant_term_19$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot72_value» «a» p «$value81» out q h
      simp only [«$block_constant_term_25$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot72_value» «$slot77_declared» «a» p out q h
      simp only [«$block_constant_term_23$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c25; exact h)
    · intro «$slot72_value» «a» p «want» out q h
      simp only [«$block_constant_term_24$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c25; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_21$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c23; exact h) | (apply ih.c24; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_20$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c21; exact h)
    · intro «$slot25_c» «a» «e» p «want» «$value52» out q h
      simp only [«$block_constant_term_18$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c19; exact h) | (apply ih.c20; exact h)
    · intro «$slot25_c» «$slot47_lit_kind» «a» «e» p «want» out q h
      simp only [«$block_constant_term_16$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c18; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_17$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c18; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_14$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c16; exact h) | (apply ih.c17; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_13$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c14; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_10$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c12; exact h) | (apply ih.c13; exact h)
    · intro «$slot25_c» «a» «e» p «want» out q h
      simp only [«$block_constant_term_9$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c10; exact h)
    · intro «a» p out q h
      simp only [«$block_constant_term_6$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» p out q h
      simp only [«$block_constant_term_3$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$loop3_index» «$loop4_bound» «a» «e» p «want» out q h
      simp only [«$block_constant_term_1$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c3; exact h) | (apply ih.c2; exact h)
    · intro «$loop3_index» «$loop4_bound» «a» «e» p «want» out q h
      simp only [«$block_constant_term_2$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c6; exact h) | (apply ih.c5; exact h)
    · intro «$loop3_index» «$loop4_bound» «a» «e» p «want» «$value17» out q h
      simp only [«$block_constant_term_4$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c9; exact h) | (apply ih.c8; exact h)
    · intro «$loop3_index» «$loop4_bound» «$slot18_$try3» «a» «e» p «want» out q h
      simp only [«$block_constant_term_5$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c4; exact h)
    · intro «$loop3_index» «$loop4_bound» «a» «e» p «want» out q h
      simp only [«$block_constant_term_8$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c27; exact h)
    · intro «$loop3_index» «$loop4_bound» «a» «e» p «want» out q h
      simp only [«$block_constant_term_27$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c28; exact h)
    · intro «$loop3_index» «$loop4_bound» «a» «e» p «want» out q h
      simp only [«$block_constant_term_28$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c1; exact h)
    · intro «a» «e» p «want» out q h
      simp only [«$block_constant_term_0$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c1; exact h)
    · intro «a» p «e» «want» out q h
      simp only [«constant_term$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.c0; exact h)
theorem constant_term_preserves (fuel:Nat) (a:Ast) (p:Prover) (e:ExprNode) (want:Shape) : PreservesState p («constant_term$fuel» (m:=Option) fuel a p e want) := (constant_footprint fuel).cMain a p e want
end Vesper
#print axioms Vesper.constant_footprint
#print axioms Vesper.constant_term_preserves
