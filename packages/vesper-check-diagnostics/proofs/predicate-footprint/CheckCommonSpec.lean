import AssumePredCommon
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
structure CheckPredCommon (fuel : Nat) : Prop where
  check_7 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_7$fuel» (m:=Option) fuel «a» «p»)
  check_21 : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («$value53» : _root_.«UInt64»), PreservesState p («$block_check_21$fuel» (m:=Option) fuel «a» «p» «reach» «$value53»)
  check_22 : ∀ («$slot54_w» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64»), PreservesState p («$block_check_22$fuel» (m:=Option) fuel «$slot54_w» «a» «p» «reach»)
  check_23 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_23$fuel» (m:=Option) fuel «a» «p»)
  check_18 : ∀ («$slot46_goal» : «Term») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64»), PreservesState p («$block_check_18$fuel» (m:=Option) fuel «$slot46_goal» «a» «p» «reach»)
  check_32 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_32$fuel» (m:=Option) fuel «a» «p»)
  check_41 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_41$fuel» (m:=Option) fuel «a» «p»)
  check_39 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_39$fuel» (m:=Option) fuel «a» «end» «p» «pred» «start»)
  check_47 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_47$fuel» (m:=Option) fuel «a» «p»)
  check_45 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_45$fuel» (m:=Option) fuel «a» «p»)
  check_46 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_46$fuel» (m:=Option) fuel «a» «p»)
  check_44 : ∀ («a» : «Ast») («p» : «Prover») («$value135» : _root_.«Bool»), PreservesState p («$block_check_44$fuel» (m:=Option) fuel «a» «p» «$value135»)
  check_42 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_42$fuel» (m:=Option) fuel «a» «p»)
  check_43 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_43$fuel» (m:=Option) fuel «a» «p»)
  check_40 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_40$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_38 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32») («$value110» : _root_.«Bool»), PreservesState p («$block_check_38$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start» «$value110»)
  check_36 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_36$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_37 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_37$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_34 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_34$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_33 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_33$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_31 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_31$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_29 : ∀ («$slot46_goal» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_29$fuel» (m:=Option) fuel «$slot46_goal» «a» «end» «p» «pred» «reach» «start»)
  check_30 : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_30$fuel» (m:=Option) fuel «$slot80_verdict» «a» «end» «p» «pred» «start»)
  check_28 : ∀ («$slot46_goal» : «Term») («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («$value85» : _root_.«Bool»), PreservesState p («$block_check_28$fuel» (m:=Option) fuel «$slot46_goal» «$slot80_verdict» «a» «end» «p» «pred» «reach» «start» «$value85»)
  check_26 : ∀ («$slot46_goal» : «Term») («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_26$fuel» (m:=Option) fuel «$slot46_goal» «$slot80_verdict» «a» «end» «p» «pred» «reach» «start»)
  check_27 : ∀ («$slot46_goal» : «Term») («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_27$fuel» (m:=Option) fuel «$slot46_goal» «$slot80_verdict» «a» «end» «p» «pred» «reach» «start»)
  check_20 : ∀ («$slot46_goal» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_20$fuel» (m:=Option) fuel «$slot46_goal» «a» «end» «p» «pred» «reach» «start»)
  check_19 : ∀ («$slot46_goal» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_19$fuel» (m:=Option) fuel «$slot46_goal» «a» «end» «p» «pred» «reach» «start»)
  check_14 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («$value35» : «Term»), PreservesState p («$block_check_14$fuel» (m:=Option) fuel «a» «end» «p» «pred» «reach» «start» «$value35»)
  check_15 : ∀ («$slot36_t» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_15$fuel» (m:=Option) fuel «$slot36_t» «a» «end» «p» «pred» «reach» «start»)
  check_16 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_16$fuel» (m:=Option) fuel «a» «p»)
  check_13 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_13$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_11 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_11$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_12 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_12$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_9 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_9$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_8 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_8$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_3 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val») («$value3» : _root_.«Bool»), PreservesState p («$block_check_3$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value» «$value3»)
  check_1 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_1$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_6 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val») («$value7» : _root_.«Bool»), PreservesState p («$block_check_6$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value» «$value7»)
  check_4 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_4$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_5 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_5$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_2 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_2$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_0 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_0$fuel» (m:=Option) fuel «a» «end» «old» «p» «pred» «reach» «start» «value»)
  check_Main : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32»), PreservesState p («check$fuel» (m:=Option) fuel «a» «p» «reach» «pred» «value» «old» «start» «end»)
theorem CheckPredCommon_zero : CheckPredCommon 0 := by
  constructor <;> intro <;> intro <;> try contradiction
  all_goals repeat' intro
  all_goals contradiction
end Vesper
#print axioms Vesper.CheckPredCommon_zero
