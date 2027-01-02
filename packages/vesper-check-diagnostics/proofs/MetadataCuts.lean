import Metadata
open Vesper
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
namespace MetadataCuts
def view (root left right : ExprNode) (pre post : UInt32) (s : Shape) (p : Pred)
    (i : UInt64) (other pm : ParamNode) : MetadataViews :=
  ⟨pm.name,other.name,pm.ty,pre,post,UInt32.ofInt (Int.ofNat (i+1).toNat),s,p,root,left,right,36⟩
theorem selected_operands (a : Ast) (root : ExprNode) (pre post : UInt32) (s : Shape) (p : Pred)
    (i : UInt64) (other pm : ParamNode) (n : Nat)
    (hl : (expr_at a root.b).kind = 2) (hr : (expr_at a root.c).kind = 2)
    (hln : (expr_at a root.b).a = p.binder) (hrn : (expr_at a root.c).a = other.name)
    (hls : fold_integer_suffix_kind a root.b = Option.none)
    (hrs : fold_integer_suffix_kind a root.c = Option.none) :
    «$block_project_metadata_64$fuel» (m:=Option) (n+13) root pre post s p a i other pm =
      some (some (view root (expr_at a root.b) (expr_at a root.c) pre post s p i other pm)) := by
  simp only [«$block_project_metadata_64$fuel», «$block_project_metadata_67$fuel», «$block_project_metadata_68$fuel», «$block_project_metadata_70$fuel», «$block_project_metadata_71$fuel», «$block_project_metadata_73$fuel», «$block_project_metadata_74$fuel», «$block_project_metadata_76$fuel», «$block_project_metadata_77$fuel», «$block_project_metadata_79$fuel», «$block_project_metadata_80$fuel», «$block_project_metadata_82$fuel», «$block_project_metadata_83$fuel», Nat.add_succ, Nat.add_zero, hl,hr,hln,hrn,hls,hrs, bne_self_eq_false, Bool.false_eq_true, ite_false, «Option::is_some», view]
  rfl
#print axioms selected_operands
end MetadataCuts
