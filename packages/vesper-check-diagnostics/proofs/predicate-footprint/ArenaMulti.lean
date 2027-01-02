import ArenaBind
namespace Vesper
set_option maxRecDepth 32000

-- Actual block 39 invokes fresh_val with a restricted ctx/wires projection,
-- then TWO full-state fresh_typed calls. Both recursive state results are
-- discharged; the second cannot justify the first by itself.
theorem arena_result_children_succ (fuel : Nat) (written : UInt32) (a : Ast) (depth : UInt64) (p : Prover)
    (child : ∀ a p ty depth, ArenaResult p («fresh_typed$fuel» (m:=Option) fuel a p ty depth))
    (tagFresh : ∀ p s, ArenaResult p («fresh_val$fuel» (m:=Option) fuel p s))
    (yes : ∀ (tag ok err : Val) (a : Ast) (p : Prover),
      ArenaResult p («$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p))
    (no : ∀ (tag ok err : Val) (a : Ast) (p : Prover),
      ArenaResult p («$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p)) :
    ArenaResult p («$block_fresh_typed_39$fuel» (m:=Option) (fuel+1) written a depth p) := by
  change ArenaResult p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (tag,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      («result_arg$fuel» (m:=Option) fuel a written 0).bind fun ty0 =>
      («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)).bind fun (ok,p1) =>
      («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
      («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
      if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2
      else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2)
  refine arena_tag_projected_bind p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun tag p0 =>
    («result_arg$fuel» (m:=Option) fuel a written 0).bind fun ty0 =>
    («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)).bind fun (ok,p1) =>
    («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) (tagFresh p (shape 0 1)) ?_
  intro tag p0
  refine arena_bind_readonly p0 («result_arg$fuel» (m:=Option) fuel a written 0) (fun ty0 =>
    («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)).bind fun (ok,p1) =>
    («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) ?_
  intro ty0
  refine arena_bind_state p0 («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)) (fun ok p1 =>
    («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) (child a p0 ty0 (depth+1)) ?_
  intro ok p1
  refine arena_bind_readonly p1 («result_arg$fuel» (m:=Option) fuel a written 1) (fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) ?_
  intro ty1
  refine arena_bind_state p1 («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)) (fun err p2 =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) (child a p1 ty1 (depth+1)) ?_
  intro err p2
  by_cases h : tag.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using yes tag ok err a p2
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using no tag ok err a p2

-- Actual block 9 is the analogous one-full-child Option arm.
theorem arena_option_child_succ (fuel : Nat) (payload : UInt32) (a : Ast) (depth : UInt64) (p : Prover)
    (child : ∀ a p ty depth, ArenaResult p («fresh_typed$fuel» (m:=Option) fuel a p ty depth))
    (tagFresh : ∀ p s, ArenaResult p («fresh_val$fuel» (m:=Option) fuel p s))
    (yes : ∀ (tag item : Val) (a : Ast) (p : Prover),
      ArenaResult p («$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p))
    (no : ∀ (tag item : Val) (a : Ast) (p : Prover),
      ArenaResult p («$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p)) :
    ArenaResult p («$block_fresh_typed_9$fuel» (m:=Option) (fuel+1) payload a depth p) := by
  change ArenaResult p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (tag,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      («fresh_typed$fuel» (m:=Option) fuel a p0 payload (depth+1)).bind fun (item,p1) =>
      if tag.kind == 5 then «$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p1
      else «$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p1)
  refine arena_tag_projected_bind p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun tag p0 =>
    («fresh_typed$fuel» (m:=Option) fuel a p0 payload (depth+1)).bind fun (item,p1) =>
    if tag.kind == 5 then «$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p1 else «$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p1) (tagFresh p (shape 0 1)) ?_
  intro tag p0
  refine arena_bind_state p0 («fresh_typed$fuel» (m:=Option) fuel a p0 payload (depth+1)) (fun item p1 =>
    if tag.kind == 5 then «$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p1 else «$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p1) (child a p0 payload (depth+1)) ?_
  intro item p1
  by_cases h : tag.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using yes tag item a p1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using no tag item a p1

-- Actual block 64 is the ordinary direct-child loop. Read-only element_type
-- comes from the genuine emitted query, and the actual child response is
-- preserved by the supplied predecessor-fuel family theorem.
theorem arena_ordinary_child_succ (fuel : Nat) (i bound mark : UInt64) (ty : UInt32)
    (a : Ast) (depth : UInt64) (p : Prover)
    (child : ∀ a p ty depth, ArenaResult p («fresh_typed$fuel» (m:=Option) fuel a p ty depth))
    (failed : ∀ (mark : UInt64) (a : Ast) (p : Prover),
      ArenaResult p («$block_fresh_typed_66$fuel» (m:=Option) fuel mark a p))
    (next : ∀ (i bound mark slot : UInt64) (item : Val) (ty : UInt32) (a : Ast) (depth : UInt64) (p : Prover),
      ArenaResult p («$block_fresh_typed_67$fuel» (m:=Option) fuel i bound mark slot item ty a depth p)) :
    ArenaResult p («$block_fresh_typed_64$fuel» (m:=Option) (fuel+1) i bound mark ty a depth p) := by
  change ArenaResult p
    ((«fresh_typed$fuel» (m:=Option) fuel a p (element_type a ty i) (depth+1)).bind fun (item,p1) =>
      if item.kind == 5 then «$block_fresh_typed_66$fuel» (m:=Option) fuel mark a p1
      else «$block_fresh_typed_67$fuel» (m:=Option) fuel i bound mark i item ty a depth p1)
  refine arena_bind_state p («fresh_typed$fuel» (m:=Option) fuel a p (element_type a ty i) (depth+1)) (fun item p1 =>
    if item.kind == 5 then «$block_fresh_typed_66$fuel» (m:=Option) fuel mark a p1 else «$block_fresh_typed_67$fuel» (m:=Option) fuel i bound mark i item ty a depth p1) (child a p (element_type a ty i) (depth+1)) ?_
  intro item p1
  by_cases h : item.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using failed mark a p1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using next i bound mark i item ty a depth p1

end Vesper
#print axioms Vesper.arena_result_children_succ
#print axioms Vesper.arena_option_child_succ
#print axioms Vesper.arena_ordinary_child_succ
