import CheckCommonJoin
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
structure BoxCheck (fuel : Nat) : Prop where
  check_box_1 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_box_1$fuel» (m:=Option) fuel «a» «p»)
  check_box_11 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_box_11$fuel» (m:=Option) fuel «a» «p»)
  check_box_13 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_13$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_12 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_12$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_10 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («$value35» : _root_.«Bool»), PreservesState p («$block_check_box_10$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v» «$value35»)
  check_box_8 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_8$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_9 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_9$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_7 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («$value30» : _root_.«Bool»), PreservesState p («$block_check_box_7$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v» «$value30»)
  check_box_5 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_5$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_6 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_6$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_3 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_3$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_2 : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_2$fuel» (m:=Option) fuel «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_box_0 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_box_0$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_box_Main : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32»), PreservesState p («check_box$fuel» (m:=Option) fuel «a» «p» «reach» «v» «written» «old» «start» «end»)
theorem BoxCheck_zero : BoxCheck 0 := by
  constructor <;> intro <;> intro <;> try contradiction
  all_goals repeat' intro
  all_goals contradiction
end Vesper
#print axioms Vesper.BoxCheck_zero
