import EntryProjectionEmitted
import ActualScalarForward
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

theorem entry_initial_literal_exact :
    item7_initial_arena.wires=#[] ∧ item7_initial_arena.kids=#[] ∧
    item7_initial_arena.labels=#[] ∧ item7_initial_arena.pending_kids=#[] ∧
    item7_initial_arena.pending_labels=#[] := ⟨rfl,rfl,rfl,rfl,rfl⟩

def entryLocal (row : Item7ParamRow) (v : Val) : Local := ⟨row.pm.name,v⟩
def entryPushFrame (fr : Item7Frame) (row : Item7ParamRow) (v : Val) : Item7Frame :=
  {fr with locals:=fr.locals.push (entryLocal row v)}

-- Exact normally emitted projected guard/parameter/push path for inout.
-- Source metadata lookup adapters are explicit; the actual fresh return
-- premise is supplied by the prior forward producer theorem.
theorem entry_inout_step (n : Nat) (a : Ast) (p q : Prover)
    (row : Item7ParamRow) (entry : Array Local) (fr : Item7Frame) (v : Val)
    (herased : row.erased=false) (hpass : row.pm.pass=1)
    (hsupport : supported (type_shape a row.before_ty)=true)
    (hrefined : «item7_refined_update$fuel» (m:=Option) (n+6) a row.pm.ty row.before_ty row.after_ty=some false)
    (fresh : «fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0=some (v,q))
    (healthy : v.kind≠5) :
    «item7_entry_step$fuel» (m:=Option) (n+18) a p row entry fr =
      some (true,q,entry.push (entryLocal row v),entryPushFrame fr row v) := by
  simp only [«item7_entry_step$fuel»,«$block_item7_entry_step_0$fuel»,herased,
    Bool.false_eq_true,ite_false,«$block_item7_entry_step_2$fuel»,«$block_item7_entry_step_3$fuel»,hsupport,
    Bool.not_true,«$block_item7_entry_step_6$fuel»,hpass,
    «$block_item7_entry_step_8$fuel»,«$block_item7_entry_step_10$fuel»,«$block_item7_entry_step_12$fuel»,
    «$block_item7_entry_step_13$fuel»,«$block_item7_entry_step_7$fuel»,«$block_item7_entry_step_15$fuel»,
    «$block_item7_entry_step_17$fuel»,hrefined,Bind.bind,Option.bind,
    «$block_item7_entry_step_19$fuel»,«$block_item7_entry_step_16$fuel»,«$block_item7_entry_step_21$fuel»,
    «$block_item7_entry_step_22$fuel»,fresh,beq_eq_false_iff_ne.mpr healthy,
    «$block_item7_entry_step_25$fuel»,«$block_item7_entry_step_26$fuel»,entryLocal,entryPushFrame]
  rfl

theorem entry_iteration (fuel : Nat) (a : Ast) (p q : Prover)
    (rows : Array Item7ParamRow) (i bound : UInt64) (row : Item7ParamRow)
    (entry nextEntry : Array Local) (fr nextFr : Item7Frame)
    (hi : i<bound) (hrow : rows[i.toNat]?=some row)
    (hstep : «item7_entry_step$fuel» (m:=Option) (fuel+3) a p row entry fr=some (true,q,nextEntry,nextFr)) :
    «$block_item7_entry_prepare_1$fuel» (m:=Option) (fuel+7) i bound a entry fr p rows =
      «$block_item7_entry_prepare_1$fuel» (m:=Option) fuel (i+1) bound a nextEntry nextFr q rows := by
  rw [«$block_item7_entry_prepare_1$fuel»]
  simp only [hi,decide_true,ite_true,«$block_item7_entry_prepare_2$fuel»,hrow,
    «$block_item7_entry_prepare_5$fuel»,«$block_item7_entry_prepare_4$fuel»,hstep,Bind.bind,Option.bind,
    Bool.not_true,Bool.false_eq_true,ite_false,«$block_item7_entry_prepare_9$fuel»,
    «$block_item7_entry_prepare_10$fuel»,«$block_item7_entry_prepare_12$fuel»]

theorem entry_terminal (fuel : Nat) (a : Ast) (p : Prover)
    (rows : Array Item7ParamRow) (i bound : UInt64)
    (entry : Array Local) (fr : Item7Frame) (hi : ¬i<bound) :
    «$block_item7_entry_prepare_1$fuel» (m:=Option) (fuel+2) i bound a entry fr p rows =
      some (true,p,entry,fr) := by
  rw [«$block_item7_entry_prepare_1$fuel»]
  simp [hi]

theorem entry_two (fuel : Nat) (a : Ast) (p q r : Prover)
    (row0 row1 : Item7ParamRow) (v0 v1 : Val) (entry : Array Local) (fr : Item7Frame)
    (h0 : «item7_entry_step$fuel» (m:=Option) (fuel+10) a p row0 entry fr =
      some (true,q,entry.push (entryLocal row0 v0),entryPushFrame fr row0 v0))
    (h1 : «item7_entry_step$fuel» (m:=Option) (fuel+3) a q row1
       (entry.push (entryLocal row0 v0)) (entryPushFrame fr row0 v0) =
      some (true,r,(entry.push (entryLocal row0 v0)).push (entryLocal row1 v1),
        entryPushFrame (entryPushFrame fr row0 v0) row1 v1))
    (hn : ∃ slack, fuel=slack+2) :
    «item7_entry_prepare$fuel» (m:=Option) (fuel+16) a p #[row0,row1] entry fr =
      some (true,r,(entry.push (entryLocal row0 v0)).push (entryLocal row1 v1),
          entryPushFrame (entryPushFrame fr row0 v0) row1 v1) := by
  rw [«item7_entry_prepare$fuel»,«$block_item7_entry_prepare_0$fuel»]
  change «$block_item7_entry_prepare_1$fuel» (m:=Option) (fuel+14) 0 2 a entry fr p #[row0,row1]=_
  rw [show fuel+14=fuel+7+7 by omega,entry_iteration (fuel+7) a p q #[row0,row1] 0 2 row0
    entry _ fr _ (by decide) rfl (by simpa using h0)]
  change «$block_item7_entry_prepare_1$fuel» (m:=Option) (fuel+7) 1 2 a (entry.push (entryLocal row0 v0)) (entryPushFrame fr row0 v0) q #[row0,row1]=_
  rw [entry_iteration fuel a q r #[row0,row1] 1 2 row1 _ _ _ _ (by decide) rfl h1]
  change «$block_item7_entry_prepare_1$fuel» (m:=Option) fuel 2 2 a ((entry.push (entryLocal row0 v0)).push (entryLocal row1 v1)) (entryPushFrame (entryPushFrame fr row0 v0) row1 v1) r #[row0,row1]=_
  obtain ⟨slack,he⟩:=hn
  rw [he,entry_terminal slack a r #[row0,row1] 2 2 _ _ (by decide)]
end Vesper
#print axioms Vesper.entry_initial_literal_exact
#print axioms Vesper.entry_inout_step
#print axioms Vesper.entry_iteration
#print axioms Vesper.entry_terminal
#print axioms Vesper.entry_two
