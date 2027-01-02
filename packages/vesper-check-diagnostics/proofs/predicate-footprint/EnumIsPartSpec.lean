import FieldKeepPartJoin
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
structure EnumIs (fuel : Nat) : Prop where
  enum_is_10 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_10$fuel» (m:=Option) fuel «a» «p»)
  enum_is_14 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_14$fuel» (m:=Option) fuel «a» «p»)
  enum_is_6 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_6$fuel» (m:=Option) fuel «a» «p»)
  enum_is_19 : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_19$fuel» (m:=Option) fuel «$slot2_lit» «a» «p»)
  enum_is_28 : ∀ («a» : «Ast») («p» : «Prover») («$value105» : _root_.«UInt64»), PreservesState p («$block_enum_is_28$fuel» (m:=Option) fuel «a» «p» «$value105»)
  enum_is_29 : ∀ («$slot106_$try16» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_29$fuel» (m:=Option) fuel «$slot106_$try16» «a» «p»)
  enum_is_30 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_30$fuel» (m:=Option) fuel «a» «p»)
  enum_is_24 : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («$value91» : _root_.«UInt64»), PreservesState p («$block_enum_is_24$fuel» (m:=Option) fuel «$slot2_lit» «a» «p» «$value91»)
  enum_is_25 : ∀ («$slot2_lit» : _root_.«UInt64») («$slot92_$try15» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_25$fuel» (m:=Option) fuel «$slot2_lit» «$slot92_$try15» «a» «p»)
  enum_is_26 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_26$fuel» (m:=Option) fuel «a» «p»)
  enum_is_20 : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («$value78» : «Term»), PreservesState p («$block_enum_is_20$fuel» (m:=Option) fuel «$slot2_lit» «a» «p» «$value78»)
  enum_is_21 : ∀ («$slot2_lit» : _root_.«UInt64») («$slot79_$try14» : «Term») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_21$fuel» (m:=Option) fuel «$slot2_lit» «$slot79_$try14» «a» «p»)
  enum_is_22 : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_22$fuel» (m:=Option) fuel «a» «p»)
  enum_is_17 : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_17$fuel» (m:=Option) fuel «$slot2_lit» «a» «p» «scrutinee» «v»)
  enum_is_18 : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_18$fuel» (m:=Option) fuel «$slot2_lit» «a» «p»)
  enum_is_3 : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_3$fuel» (m:=Option) fuel «$slot2_lit» «a» «count» «p» «scrutinee» «v»)
  enum_is_1 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_1$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v»)
  enum_is_2 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_2$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v»)
  enum_is_4 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64») («$value23» : «Term»), PreservesState p («$block_enum_is_4$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v» «$value23»)
  enum_is_5 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot24_$try11» : «Term») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_5$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot24_$try11» «$slot2_lit» «a» «count» «p» «scrutinee» «v»)
  enum_is_8 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64») («$value36» : _root_.«UInt64»), PreservesState p («$block_enum_is_8$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v» «$value36»)
  enum_is_9 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («$slot37_$try12» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_9$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot2_lit» «$slot37_$try12» «a» «count» «p» «scrutinee» «v»)
  enum_is_12 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64») («$value51» : _root_.«UInt64»), PreservesState p («$block_enum_is_12$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «a» «count» «p» «scrutinee» «v» «$value51»)
  enum_is_13 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot52_$try13» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_13$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot52_$try13» «a» «count» «p» «scrutinee» «v»)
  enum_is_16 : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_16$fuel» (m:=Option) fuel «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v»)
  enum_is_0 : ∀ («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_0$fuel» (m:=Option) fuel «a» «count» «p» «scrutinee» «v»)
  enum_is_Main : ∀ («a» : «Ast») («p» : «Prover») («scrutinee» : «Val») («count» : _root_.«UInt64») («v» : _root_.«UInt64»), PreservesState p («enum_is$fuel» (m:=Option) fuel «a» «p» «scrutinee» «count» «v»)
theorem EnumIs_zero : EnumIs 0 := by
  constructor <;> intro <;> intro <;> try contradiction
  all_goals repeat' intro
  all_goals contradiction
end Vesper
#print axioms Vesper.EnumIs_zero
