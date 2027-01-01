import RootExtract
open Vesper

namespace CaptureRoot
set_option linter.unusedSimpArgs false

theorem field_step (a : Ast) (i : UInt32) (f : Nat)
    (h : (expr_at a i).kind = 7) :
    «root$fuel» (m := Option) (f+5) a i =
      «root$fuel» (m := Option) f a (expr_at a i).a := by
  simp [«root$fuel», «$block_root_0$fuel», «$block_root_1$fuel»,
    «$block_root_2$fuel», «$block_root_3$fuel», «$block_root_4$fuel», h]

theorem index_step (a : Ast) (i : UInt32) (f : Nat)
    (h : (expr_at a i).kind = 8) :
    «root$fuel» (m := Option) (f+5) a i =
      «root$fuel» (m := Option) f a (expr_at a i).a := by
  simp [«root$fuel», «$block_root_0$fuel», «$block_root_1$fuel»,
    «$block_root_2$fuel», «$block_root_3$fuel», «$block_root_4$fuel», h]

theorem name_end (a : Ast) (i : UInt32) (f : Nat)
    (h : (expr_at a i).kind = 2) :
    «root$fuel» (m := Option) (f+8) a i = some (expr_at a i).a := by
  simp [«root$fuel», «$block_root_0$fuel», «$block_root_1$fuel»,
    «$block_root_2$fuel», «$block_root_3$fuel», «$block_root_4$fuel», h]

theorem other_end (a : Ast) (i : UInt32) (f : Nat)
    (h7 : (expr_at a i).kind ≠ 7)
    (h8 : (expr_at a i).kind ≠ 8)
    (h2 : (expr_at a i).kind ≠ 2) :
    «root$fuel» (m := Option) (f+8) a i = some Vesper.none := by
  simp [«root$fuel», «$block_root_0$fuel», «$block_root_1$fuel»,
    «$block_root_2$fuel», «$block_root_3$fuel», «$block_root_4$fuel», h7, h8, h2]

theorem widen_exact (i : UInt32) : (UInt64.ofInt (i.toNat : Int)).toNat = i.toNat := by
  have hi := i.toNat_lt
  have hb : i.toNat < 2^64 := by omega
  simp [UInt64.ofInt]
  omega

theorem read_present (a : Ast) (i : UInt32) (x : ExprNode)
    (h : a.exprs.items[i.toNat]? = some x) : expr_at a i = x := by
  simp [expr_at, read_expr, «Arena::at»]
  rw [widen_exact, h]
  rfl

theorem read_missing (a : Ast) (i : UInt32)
    (h : a.exprs.items[i.toNat]? = Option.none) : (expr_at a i).kind = 0 := by
  simp [expr_at, read_expr, «Arena::at»]
  rw [widen_exact, h]
  rfl

inductive Walk (a : Ast) : UInt32 → UInt32 → Nat → Prop
  | name (i : UInt32) (h : (expr_at a i).kind = 2) : Walk a i (expr_at a i).a 0
  | other (i : UInt32) (h7 : (expr_at a i).kind ≠ 7)
      (h8 : (expr_at a i).kind ≠ 8) (h2 : (expr_at a i).kind ≠ 2) : Walk a i Vesper.none 0
  | field (i r : UInt32) (n : Nat) (h : (expr_at a i).kind = 7)
      (tail : Walk a (expr_at a i).a r n) : Walk a i r (n+1)
  | index (i r : UInt32) (n : Nat) (h : (expr_at a i).kind = 8)
      (tail : Walk a (expr_at a i).a r n) : Walk a i r (n+1)

theorem finite_walk (a : Ast) (i r : UInt32) (n : Nat) (w : Walk a i r n) (f : Nat) :
    «root$fuel» (m := Option) (f+8+5*n) a i = some r := by
  induction w with
  | name i h => simpa using name_end a i f h
  | other i h7 h8 h2 => simpa using other_end a i f h7 h8 h2
  | field i r n h tail ih =>
    rw [show f+8+5*(n+1) = (f+8+5*n)+5 by omega, field_step a i _ h, ih]
  | index i r n h tail ih =>
    rw [show f+8+5*(n+1) = (f+8+5*n)+5 by omega, index_step a i _ h, ih]

theorem invalid_read (a : Ast) (i : UInt32) (f : Nat)
    (h : a.exprs.items[i.toNat]? = Option.none) :
    «root$fuel» (m := Option) (f+8) a i = some Vesper.none := by
  have z := read_missing a i h
  apply other_end a i f <;> rw [z] <;> decide

end CaptureRoot
#print axioms CaptureRoot.field_step
#print axioms CaptureRoot.index_step
#print axioms CaptureRoot.name_end
#print axioms CaptureRoot.other_end
#print axioms CaptureRoot.widen_exact
#print axioms CaptureRoot.read_present
#print axioms CaptureRoot.read_missing
#print axioms CaptureRoot.finite_walk
#print axioms CaptureRoot.invalid_read

