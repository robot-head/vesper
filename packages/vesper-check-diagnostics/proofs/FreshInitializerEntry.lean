import Composition
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def initLoop (a : Ast) (f : FnNode) (n : Nat) (i bound : UInt64) (p : Prover)
    (entry : Array Local) (fr : Frame) :=
  «$block_init_parameters_1$fuel» (m := Option) n i bound Decision.ContractUnsupported a entry f fr p

def initRow (a : Ast) (f : FnNode) (i : UInt64) :=
  a.params[(UInt64.ofInt (Int.ofNat (list_at a f.params i).toNat)).toNat]?

theorem init_entry_exit (a : Ast) (f : FnNode) (n : Nat) (i bound : UInt64) (p : Prover)
    (entry : Array Local) (fr : Frame) (hi : ¬ i < bound) :
    initLoop a f (n+2) i bound p entry fr = some (Decision.ContractVerified,p,entry,fr) := by
  simp only [initLoop, «$block_init_parameters_1$fuel», hi, decide_false, Bool.false_eq_true, ite_false,
    «$block_init_parameters_3$fuel», pure]
#print axioms init_entry_exit

theorem init_entry_ghost (a : Ast) (f : FnNode) (n : Nat) (i bound : UInt64) (p : Prover)
    (entry : Array Local) (fr : Frame) (pm : ParamNode)
    (hi : i < bound) (hr : initRow a f i = some pm) (he : erased a pm.ty = true) :
    initLoop a f (n+7) i bound p entry fr =
      initLoop a f n (i+1) bound p (entry.push ⟨pm.name,unit⟩)
        {fr with locals := fr.locals.push ⟨pm.name,unit⟩} := by
  unfold initRow at hr
  simp only [initLoop, «$block_init_parameters_1$fuel», hi, decide_true, ite_true,
    «$block_init_parameters_2$fuel», hr, «$block_init_parameters_5$fuel»,
    «$block_init_parameters_4$fuel», he, «$block_init_parameters_8$fuel»,
    «$block_init_parameters_35$fuel», «$block_init_parameters_36$fuel»]
#print axioms init_entry_ghost

theorem init_entry_known (a : Ast) (f : FnNode) (n : Nat) (i bound : UInt64) (p q : Prover)
    (entry : Array Local) (fr : Frame) (pm : ParamNode) (v : Val)
    (hi : i < bound) (hr : initRow a f i = some pm) (he : erased a pm.ty = false)
    (hs : supported (type_shape a (before a pm.ty)) = true)
    (hm : pm.pass=0 ∨ pm.pass=1 ∨ pm.pass=2) (href : pm.pass=1 → refined_update a pm.ty=false)
    (hf : «fresh_typed$fuel» (m := Option) (n+4) a p (before a pm.ty) 0 = some (v,q))
    (hk : v.kind ≠ 5) :
    initLoop a f (n+22) i bound p entry fr =
      initLoop a f n (i+1) bound q (entry.push ⟨pm.name,v⟩)
        {fr with locals := fr.locals.push ⟨pm.name,v⟩} := by
  unfold initRow at hr
  rcases hm with h0 | h1 | h2
  all_goals
    simp only [initLoop, «$block_init_parameters_1$fuel», hi, decide_true, ite_true,
      «$block_init_parameters_2$fuel», hr, «$block_init_parameters_5$fuel»,
      «$block_init_parameters_4$fuel», he, Bool.false_eq_true, ite_false,
      «$block_init_parameters_9$fuel», «$block_init_parameters_10$fuel», hs, Bool.not_true,
      «$block_init_parameters_13$fuel», «$block_init_parameters_15$fuel», «$block_init_parameters_16$fuel»,
      «$block_init_parameters_17$fuel», «$block_init_parameters_18$fuel», «$block_init_parameters_19$fuel»,
      «$block_init_parameters_20$fuel», «$block_init_parameters_14$fuel»,
      «$block_init_parameters_22$fuel», «$block_init_parameters_24$fuel», «$block_init_parameters_25$fuel»,
      «$block_init_parameters_26$fuel», «$block_init_parameters_23$fuel», «$block_init_parameters_28$fuel»,
      «$block_init_parameters_29$fuel», «$block_init_parameters_32$fuel», «$block_init_parameters_33$fuel»,
      «$block_init_parameters_35$fuel», «$block_init_parameters_36$fuel», *, beq_self_eq_true,
      Bool.not_true, Bool.not_false, beq_eq_false_iff_ne, hk, hf, Option.bind_some,
      Bool.false_eq_true, ite_false, ite_true]
    <;> simp [Option.bind, hk]
#print axioms init_entry_known
-- A successful finite row trace records the actual metadata and producer results.
-- It is intentionally not a completeness assertion for the full verifier.
inductive InitRows (a : Ast) (f : FnNode) (bound : UInt64) :
    Nat → UInt64 → Prover → List Local → Prover → Prop where
  | done {n i p} (hi : ¬i < bound) : InitRows a f bound (n+2) i p [] p
  | ghost {n i p pm rows r} (hi : i<bound) (hr : initRow a f i=some pm)
      (he : erased a pm.ty=true)
      (rest : InitRows a f bound n (i+1) p rows r) :
      InitRows a f bound (n+7) i p (⟨pm.name,unit⟩::rows) r
  | runtime {n i p q pm v rows r} (hi : i<bound) (hr : initRow a f i=some pm)
      (he : erased a pm.ty=false) (hs : supported (type_shape a (before a pm.ty))=true)
      (hm : pm.pass=0 ∨ pm.pass=1 ∨ pm.pass=2)
      (href : pm.pass=1 → refined_update a pm.ty=false)
      (hf : «fresh_typed$fuel» (m:=Option) (n+4) a p (before a pm.ty) 0=some (v,q))
      (hk : v.kind≠5) (rest : InitRows a f bound n (i+1) q rows r) :
      InitRows a f bound (n+22) i p (⟨pm.name,v⟩::rows) r

theorem init_rows_replay {a f bound n i p rows q}
    (h : InitRows a f bound n i p rows q) (entry : Array Local) (fr : Frame) :
    initLoop a f n i bound p entry fr =
      some (Decision.ContractVerified,q,rows.foldl Array.push entry,
        {fr with locals := rows.foldl Array.push fr.locals}) := by
  induction h generalizing entry fr with
  | done hi => exact init_entry_exit _ _ _ _ _ _ _ _ hi
  | ghost hi hr he rest ih =>
    rw [init_entry_ghost _ _ _ _ _ _ _ _ _ hi hr he, ih]
    rfl
  | runtime hi hr he hs hm href hf hk rest ih =>
    rw [init_entry_known _ _ _ _ _ _ _ _ _ _ _ hi hr he hs hm href hf hk, ih]
    rfl
#print axioms init_rows_replay

theorem initialized_rows_paired {a f bound n i p rows q}
    (h : InitRows a f bound n i p rows q) (entry : Array Local) (fr : Frame)
    (same : entry=fr.locals) :
    ∃ localFrame : Frame,
      initLoop a f n i bound p entry fr =
        some (Decision.ContractVerified,q,rows.foldl Array.push entry,localFrame) ∧
      localFrame.locals=rows.foldl Array.push entry ∧ localFrame.reach=fr.reach := by
  refine ⟨{fr with locals := rows.foldl Array.push fr.locals}, init_rows_replay h entry fr, ?_, rfl⟩
  simp [same]
#print axioms initialized_rows_paired
end Vesper
