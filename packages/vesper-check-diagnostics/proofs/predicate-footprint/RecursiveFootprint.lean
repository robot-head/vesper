import ConstantFootprint
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem state_pair_result {A : Type} {p : Prover} {r : Option (A × Prover)} (H : PreservesState p r) (row : A × Prover) (h : r = some row) : encoderProtected row.2 = encoderProtected p := by
  rcases row with ⟨a,q⟩
  exact H a q h

theorem state_triple_result {A B : Type} {p : Prover} {r : Option (A × Prover × B)} (H : PreservesRows p r) (row : A × Prover × B) (h : r = some row) : encoderProtected row.2.1 = encoderProtected p := by
  rcases row with ⟨a,q,b⟩
  exact H a q b h

structure RecursiveFootprint (fuel : Nat) : Prop where
  e1 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_1$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e11 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_11$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e24 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_24$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e28 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_28$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e30 : ∀ («$slot27_s» : «Shape») («$slot74_inner» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_30$fuel» (m:=Option) fuel «$slot27_s» «$slot74_inner» «a» «nodes» «p»)
  e29 : ∀ («$slot27_s» : «Shape») («$slot74_inner» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_29$fuel» (m:=Option) fuel «$slot27_s» «$slot74_inner» «a» «nodes» «p»)
  e26 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_26$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p»)
  e25 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_25$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p»)
  e20 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («$value53» : _root_.«Bool»), PreservesRows p («$block_encode_20$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p» «$value53»)
  e23 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («$value57» : _root_.«Bool»), PreservesRows p («$block_encode_23$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p» «$value57»)
  e21 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_21$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p»)
  e22 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_22$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p» «pred»)
  e18 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_18$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e19 : ∀ («$slot16_e» : «ExprNode») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_19$fuel» (m:=Option) fuel «$slot16_e» «$slot27_s» «a» «nodes» «p»)
  e17 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred») («$value46» : _root_.«Bool»), PreservesRows p («$block_encode_17$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred» «$value46»)
  e15 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_15$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e16 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_16$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e13 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_13$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e12 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_12$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e10 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred») («$value32» : _root_.«Bool»), PreservesRows p («$block_encode_10$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred» «$value32»)
  e8 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_8$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e9 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («$slot27_s» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_9$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» «p» «pred»)
  e6 : ∀ («$slot16_e» : «ExprNode») («$slot22_suffix» : _root_.«UInt32») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («pred» : «Pred»), PreservesRows p («$block_encode_6$fuel» (m:=Option) fuel «$slot16_e» «$slot22_suffix» «a» «nodes» «p» «pred»)
  e36 : ∀ («$slot112_lit» : «Lit») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_36$fuel» (m:=Option) fuel «$slot112_lit» «a» «nodes» «p»)
  e38 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («want» : «Shape»), PreservesRows p («$block_encode_38$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «p» «want»)
  e37 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («want» : «Shape»), PreservesRows p («$block_encode_37$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «p» «want»)
  e33 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («want» : «Shape»), PreservesRows p («$block_encode_33$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «p» «want»)
  e45 : ∀ («$slot157_t» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_45$fuel» (m:=Option) fuel «$slot157_t» «a» «nodes» «p»)
  e54 : ∀ («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_54$fuel» (m:=Option) fuel «a» «id» «nodes» «old» «p» «pred» «value»)
  e65 : ∀ («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_65$fuel» (m:=Option) fuel «$slot215_x» «a» «nodes» «p»)
  e69 : ∀ («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_69$fuel» (m:=Option) fuel «$slot215_x» «a» «nodes» «p»)
  e73 : ∀ («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_73$fuel» (m:=Option) fuel «$slot215_x» «a» «nodes» «p»)
  e75 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_75$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e74 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_74$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e71 : ∀ («$slot16_e» : «ExprNode») («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_71$fuel» (m:=Option) fuel «$slot16_e» «$slot215_x» «a» «nodes» «p»)
  e70 : ∀ («$slot16_e» : «ExprNode») («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_70$fuel» (m:=Option) fuel «$slot16_e» «$slot215_x» «a» «nodes» «p»)
  e67 : ∀ («$slot16_e» : «ExprNode») («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_67$fuel» (m:=Option) fuel «$slot16_e» «$slot215_x» «a» «nodes» «p»)
  e66 : ∀ («$slot16_e» : «ExprNode») («$slot215_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_66$fuel» (m:=Option) fuel «$slot16_e» «$slot215_x» «a» «nodes» «p»)
  e61 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («$value207» : «Term»), PreservesRows p («$block_encode_61$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «p» «$value207»)
  e62 : ∀ («$slot16_e» : «ExprNode») («$slot208_$try4» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_62$fuel» (m:=Option) fuel «$slot16_e» «$slot208_$try4» «a» «nodes» «p»)
  e63 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_63$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e101 : ∀ («$slot271_op» : «Op») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover») («$value348» : «Term»), PreservesRows p («$block_encode_101$fuel» (m:=Option) fuel «$slot271_op» «$slot321_x» «a» «nodes» «p» «$value348»)
  e102 : ∀ («$slot271_op» : «Op») («$slot321_x» : «Term») («$slot349_$try7» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_102$fuel» (m:=Option) fuel «$slot271_op» «$slot321_x» «$slot349_$try7» «a» «nodes» «p»)
  e103 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_103$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e93 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_93$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e83 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_83$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e80 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_80$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e79 : ∀ («a» : «Ast») («nodes» : _root_.«UInt64») («p» : «Prover»), PreservesRows p («$block_encode_79$fuel» (m:=Option) fuel «a» «nodes» «p»)
  e0 : ∀ («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_0$fuel» (m:=Option) fuel «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e2 : ∀ («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_2$fuel» (m:=Option) fuel «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e3 : ∀ («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_3$fuel» (m:=Option) fuel «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e5 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_5$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e7 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_7$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e34 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_34$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e35 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_35$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e41 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_41$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e42 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_42$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e43 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_43$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e44 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_44$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e46 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_46$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e48 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_48$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e49 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_49$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e50 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape») («$value170» : _root_.«Bool»), PreservesRows p («$block_encode_50$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want» «$value170»)
  e51 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_51$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e52 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_52$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want»)
  e53 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («id» : _root_.«UInt32») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape») («$value175» : _root_.«Bool»), PreservesRows p («$block_encode_53$fuel» (m:=Option) fuel «$slot16_e» «a» «id» «nodes» «old» «p» «pred» «value» «want» «$value175»)
  e55 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_55$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want»)
  e56 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_56$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want»)
  e58 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_58$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want»)
  e59 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_59$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want»)
  e60 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_60$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want»)
  e78 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_78$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want»)
  e81 : ∀ («$slot16_e» : «ExprNode») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape») («$value263» : «Op»), PreservesRows p («$block_encode_81$fuel» (m:=Option) fuel «$slot16_e» «a» «nodes» «old» «p» «pred» «value» «want» «$value263»)
  e82 : ∀ («$slot16_e» : «ExprNode») («$slot264_$try5» : «Op») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_82$fuel» (m:=Option) fuel «$slot16_e» «$slot264_$try5» «a» «nodes» «old» «p» «pred» «value» «want»)
  e85 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_85$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «a» «nodes» «old» «p» «pred» «value» «want»)
  e86 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_86$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» «p» «pred» «value» «want»)
  e87 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_87$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» «p» «pred» «value» «want»)
  e88 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («want» : «Shape»), PreservesRows p («$block_encode_88$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «a» «nodes» «old» «p» «pred» «value» «want»)
  e89 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_89$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» «p» «pred» «value»)
  e90 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_90$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» «p» «pred» «value»)
  e91 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («$value313» : «Term»), PreservesRows p («$block_encode_91$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» «p» «pred» «value» «$value313»)
  e92 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («$slot314_$try6» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_92$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «$slot314_$try6» «a» «nodes» «old» «p» «pred» «value»)
  e95 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_95$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» «p» «pred» «value»)
  e96 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_96$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» «p» «pred» «value»)
  e97 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («$value326» : _root_.«Bool»), PreservesRows p («$block_encode_97$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» «p» «pred» «value» «$value326»)
  e98 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_98$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot321_x» «a» «nodes» «old» «p» «pred» «value»)
  e99 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot280_width» : «Shape») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val»), PreservesRows p («$block_encode_99$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» «p» «pred» «value»)
  e100 : ∀ («$slot16_e» : «ExprNode») («$slot271_op» : «Op») («$slot321_x» : «Term») («a» : «Ast») («nodes» : _root_.«UInt64») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («value» : «Val») («$value331» : «Shape»), PreservesRows p («$block_encode_100$fuel» (m:=Option) fuel «$slot16_e» «$slot271_op» «$slot321_x» «a» «nodes» «old» «p» «pred» «value» «$value331»)
  eMain : ∀ («a» : «Ast») («p» : «Prover») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)) («id» : _root_.«UInt32») («want» : «Shape») («nodes» : _root_.«UInt64»), PreservesRows p («encode$fuel» (m:=Option) fuel «a» «p» «pred» «value» «old» «id» «want» «nodes»)
theorem recursive_footprint (fuel : Nat) : RecursiveFootprint fuel := by
  induction fuel with
  | zero =>
    constructor <;> intro <;> intro <;> try contradiction
    all_goals repeat' intro
    all_goals contradiction
  | succ fuel ih =>
    constructor
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_1$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_11$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_24$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_28$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot27_s» «$slot74_inner» «a» «nodes» p out q remaining h
      simp only [«$block_encode_30$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot27_s» «$slot74_inner» «a» «nodes» p out q remaining h
      simp only [«$block_encode_29$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e30; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p out q remaining h
      simp only [«$block_encode_26$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e28; exact h) | (apply ih.e29; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p out q remaining h
      simp only [«$block_encode_25$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e26; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p «$value53» out q remaining h
      simp only [«$block_encode_20$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e24; exact h) | (apply ih.e25; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p «$value57» out q remaining h
      simp only [«$block_encode_23$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e20; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p out q remaining h
      simp only [«$block_encode_21$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e23; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_22$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e23; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_18$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e21; exact h) | (apply ih.e22; exact h)
    · intro «$slot16_e» «$slot27_s» «a» «nodes» p out q remaining h
      simp only [«$block_encode_19$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e20; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» «$value46» out q remaining h
      simp only [«$block_encode_17$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e18; exact h) | (apply ih.e19; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_15$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e17; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_16$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e17; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_13$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e15; exact h) | (apply ih.e16; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_12$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e13; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» «$value32» out q remaining h
      simp only [«$block_encode_10$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e11; exact h) | (apply ih.e12; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_8$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e10; exact h)
    · intro «$slot16_e» «$slot22_suffix» «$slot27_s» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_9$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e10; exact h)
    · intro «$slot16_e» «$slot22_suffix» «a» «nodes» p «pred» out q remaining h
      simp only [«$block_encode_6$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e8; exact h) | (apply ih.e9; exact h)
    · intro «$slot112_lit» «a» «nodes» p out q remaining h
      simp only [«$block_encode_36$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot16_e» «a» «nodes» p «want» out q remaining h
      simp only [«$block_encode_38$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot16_e» «a» «nodes» p «want» out q remaining h
      simp only [«$block_encode_37$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e38; exact h)
    · intro «$slot16_e» «a» «nodes» p «want» out q remaining h
      simp only [«$block_encode_33$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e36; exact h) | (apply ih.e37; exact h)
    · intro «$slot157_t» «a» «nodes» p out q remaining h
      simp only [«$block_encode_45$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «id» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_54$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_65$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_69$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_73$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_75$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_74$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e75; exact h)
    · intro «$slot16_e» «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_71$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e73; exact h) | (apply ih.e74; exact h)
    · intro «$slot16_e» «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_70$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e71; exact h)
    · intro «$slot16_e» «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_67$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e69; exact h) | (apply ih.e70; exact h)
    · intro «$slot16_e» «$slot215_x» «a» «nodes» p out q remaining h
      simp only [«$block_encode_66$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e67; exact h)
    · intro «$slot16_e» «a» «nodes» p «$value207» out q remaining h
      simp only [«$block_encode_61$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e65; exact h) | (apply ih.e66; exact h)
    · intro «$slot16_e» «$slot208_$try4» «a» «nodes» p out q remaining h
      simp only [«$block_encode_62$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e61; exact h)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_63$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot271_op» «$slot321_x» «a» «nodes» p «$value348» out q remaining h
      simp only [«$block_encode_101$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «$slot271_op» «$slot321_x» «$slot349_$try7» «a» «nodes» p out q remaining h
      simp only [«$block_encode_102$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e101; exact h)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_103$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_93$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_83$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_80$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl)
    · intro «a» «nodes» p out q remaining h
      simp only [«$block_encode_79$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e80; exact h)
    · intro «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_0$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e1; exact h) | (apply ih.e2; exact h)
    · intro «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_2$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e3; exact h)
    · intro «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_3$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e6; exact h) | (apply ih.e7; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_5$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e33; exact h) | (apply ih.e34; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_7$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e5; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_34$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e35; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_35$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e41; exact h) | (apply ih.e42; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_41$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try contradiction
      all_goals
        apply Eq.trans
        · first | (apply ih.e45; exact h) | (apply ih.e46; exact h)
        · apply state_pair_result (constant_term_preserves _ _ _ _ _)
          assumption
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_42$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e43; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_43$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e48; exact h) | (apply ih.e49; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_44$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e43; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_46$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e44; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_48$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e50; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_49$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e50; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» «$value170» out q remaining h
      simp only [«$block_encode_50$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e51; exact h) | (apply ih.e52; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_51$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e53; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_52$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e53; exact h)
    · intro «$slot16_e» «a» «id» «nodes» «old» p «pred» «value» «want» «$value175» out q remaining h
      simp only [«$block_encode_53$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e54; exact h) | (apply ih.e55; exact h)
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_55$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e56; exact h)
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_56$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e58; exact h) | (apply ih.e59; exact h)
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_58$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try contradiction
      all_goals
        apply Eq.trans
        · first | (apply ih.e62; exact h) | (apply ih.e63; exact h)
        · apply state_triple_result (ih.eMain _ _ _ _ _ _ _ _)
          assumption
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_59$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e60; exact h)
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_60$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e79; exact h) | (apply ih.e78; exact h)
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_78$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e83; exact h) | (apply ih.e82; exact h)
    · intro «$slot16_e» «a» «nodes» «old» p «pred» «value» «want» «$value263» out q remaining h
      simp only [«$block_encode_81$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e85; exact h) | (apply ih.e86; exact h)
    · intro «$slot16_e» «$slot264_$try5» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_82$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e81; exact h)
    · intro «$slot16_e» «$slot271_op» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_85$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e87; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_86$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e87; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_87$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e88; exact h) | (apply ih.e89; exact h)
    · intro «$slot16_e» «$slot271_op» «a» «nodes» «old» p «pred» «value» «want» out q remaining h
      simp only [«$block_encode_88$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e90; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_89$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e90; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_90$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try contradiction
      all_goals
        apply Eq.trans
        · first | (apply ih.e93; exact h) | (apply ih.e92; exact h)
        · apply state_triple_result (ih.eMain _ _ _ _ _ _ _ _)
          assumption
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «a» «nodes» «old» p «pred» «value» «$value313» out q remaining h
      simp only [«$block_encode_91$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e95; exact h) | (apply ih.e96; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «$slot314_$try6» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_92$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e91; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_95$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e97; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_96$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e97; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» p «pred» «value» «$value326» out q remaining h
      simp only [«$block_encode_97$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e98; exact h) | (apply ih.e99; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot321_x» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_98$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e100; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot280_width» «$slot321_x» «a» «nodes» «old» p «pred» «value» out q remaining h
      simp only [«$block_encode_99$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e100; exact h)
    · intro «$slot16_e» «$slot271_op» «$slot321_x» «a» «nodes» «old» p «pred» «value» «$value331» out q remaining h
      simp only [«$block_encode_100$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals try contradiction
      all_goals
        apply Eq.trans
        · first | (apply ih.e102; exact h) | (apply ih.e103; exact h)
        · apply state_triple_result (ih.eMain _ _ _ _ _ _ _ _)
          assumption
    · intro «a» p «pred» «value» «old» «id» «want» «nodes» out q remaining h
      simp only [«encode$fuel»,pure,Bind.bind,Option.bind] at h
      repeat' split at h
      all_goals try (simp only [Bind.bind,Option.bind] at h)
      all_goals repeat' split at h
      all_goals first | contradiction | (cases h; rfl) | (apply ih.e0; exact h)
theorem encode_preserves (fuel:Nat) (a:Ast) (p:Prover) (pred:Pred) (v:Val) (old:Array Local) (id:UInt32) (want:Shape) (nodes:UInt64) : PreservesRows p («encode$fuel» (m:=Option) fuel a p pred v old id want nodes) := (recursive_footprint fuel).eMain a p pred v old id want nodes
end Vesper
#print axioms Vesper.recursive_footprint
#print axioms Vesper.encode_preserves
#print axioms Vesper.state_pair_result
#print axioms Vesper.state_triple_result
