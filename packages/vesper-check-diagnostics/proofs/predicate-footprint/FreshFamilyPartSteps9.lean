import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_63 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_63$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_63$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_65; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_64; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_64 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_64$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» p
  exact fresh_ordinary_child_succ fuel «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» p ih.fresh_typed_Main ih.fresh_typed_66 ih.fresh_typed_67

theorem FreshFamilyPart_next_fresh_typed_67 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot235_i» : _root_.«UInt64») («$slot247_item» : «Val») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_67$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_67$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_68; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_68 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot235_i» : _root_.«UInt64») («$slot247_item» : «Val») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_68$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot235_i» «$slot247_item» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_68$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_70; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_70 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop226_index» : _root_.«UInt64») («$loop227_bound» : _root_.«UInt64») («$slot222_mark» : _root_.«UInt64») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_70$fuel» (m:=Option) (fuel+1) «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» «p») := by
  intro «$loop226_index» «$loop227_bound» «$slot222_mark» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_70$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_63; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_Main (fuel : Nat) (ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover») («written» : _root_.«UInt32») («depth» : _root_.«UInt64»), FreshPreservesState p («fresh_typed$fuel» (m:=Option) (fuel+1) «a» «p» «written» «depth») := by
  intro «a» p «written» «depth» out q h
  simp only [«fresh_typed$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_63
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_64
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_67
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_68
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_70
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_Main
