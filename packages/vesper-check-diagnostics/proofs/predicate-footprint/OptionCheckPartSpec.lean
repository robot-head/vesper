import ResultCheckPartJoin
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
structure OptionCheck (fuel : Nat) : Prop where
  check_option_1 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_1$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_5 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_5$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_13 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_13$fuel» (m:=Option) fuel «a» «p»)
  check_option_21 : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («start» : _root_.«UInt32») («v» : «Val») («$value86» : _root_.«UInt64»), PreservesState p («$block_check_option_21$fuel» (m:=Option) fuel «$slot55_pred» «a» «end» «old» «p» «start» «v» «$value86»)
  check_option_22 : ∀ («$slot55_pred» : «Pred») («$slot87_r» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_22$fuel» (m:=Option) fuel «$slot55_pred» «$slot87_r» «a» «end» «old» «p» «start» «v»)
  check_option_23 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_23$fuel» (m:=Option) fuel «a» «p»)
  check_option_17 : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («$value69» : _root_.«UInt64»), PreservesState p («$block_check_option_17$fuel» (m:=Option) fuel «$slot55_pred» «a» «end» «old» «p» «reach» «start» «v» «$value69»)
  check_option_18 : ∀ («$slot55_pred» : «Pred») («$slot70_w» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_18$fuel» (m:=Option) fuel «$slot55_pred» «$slot70_w» «a» «end» «old» «p» «reach» «start» «v»)
  check_option_19 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_19$fuel» (m:=Option) fuel «a» «p»)
  check_option_15 : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_15$fuel» (m:=Option) fuel «$slot55_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_option_14 : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_14$fuel» (m:=Option) fuel «$slot55_pred» «a» «end» «old» «p» «reach» «start» «v»)
  check_option_11 : ∀ («$slot41_payload» : _root_.«UInt32») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_11$fuel» (m:=Option) fuel «$slot41_payload» «a» «end» «old» «p» «reach» «start» «v»)
  check_option_10 : ∀ («$slot41_payload» : _root_.«UInt32») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_10$fuel» (m:=Option) fuel «$slot41_payload» «a» «end» «old» «p» «reach» «start» «v»)
  check_option_9 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_9$fuel» (m:=Option) fuel «a» «p»)
  check_option_7 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_7$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_6 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_6$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_3 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_3$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_2 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_2$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_0 : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_0$fuel» (m:=Option) fuel «a» «end» «old» «p» «reach» «start» «v» «written»)
  check_option_Main : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32»), PreservesState p («check_option$fuel» (m:=Option) fuel «a» «p» «reach» «v» «written» «old» «start» «end»)
theorem OptionCheck_zero : OptionCheck 0 := by
  constructor <;> intro <;> intro <;> try contradiction
  all_goals repeat' intro
  all_goals contradiction
end Vesper
#print axioms Vesper.OptionCheck_zero
