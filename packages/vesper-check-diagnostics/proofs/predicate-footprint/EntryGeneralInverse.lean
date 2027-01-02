import EntryProjectionCuts
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

def EntryRowGuard (a : Ast) (row : Item7ParamRow) (queryFuel : Nat) : Prop :=
  row.erased=false ∧ supported (type_shape a row.before_ty)=true ∧
  (row.pm.pass=0 ∨ row.pm.pass=1 ∨ row.pm.pass=2) ∧
  (row.pm.pass=1 → «item7_refined_update$fuel» (m:=Option) queryFuel a row.pm.ty row.before_ty row.after_ty=some false)

def EntryResponse (row : Item7ParamRow) (entry : Array Local) (fr : Item7Frame)
    (v : Val) (q : Prover) : Bool × Prover × Array Local × Item7Frame :=
  if v.kind=5 then (false,q,entry,fr)
  else (true,q,entry.push (entryLocal row v),entryPushFrame fr row v)

-- All three nonerased ordinary modes use the same actual child residual.
-- The inout query is executed only on the original inout branch.
theorem entry_step_reduce (n : Nat) (a : Ast) (p : Prover)
    (row : Item7ParamRow) (entry : Array Local) (fr : Item7Frame)
    (guard : EntryRowGuard a row (n+6)) :
    «item7_entry_step$fuel» (m:=Option) (n+18) a p row entry fr =
      («fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0).map
        (fun r => EntryResponse row entry fr r.1 r.2) := by
  rcases guard with ⟨he,hs,hpass,hr⟩
  rcases hpass with h | h | h
  · simp only [«item7_entry_step$fuel»,«$block_item7_entry_step_0$fuel»,he,
      Bool.false_eq_true,ite_false,«$block_item7_entry_step_2$fuel»,«$block_item7_entry_step_3$fuel»,hs,
      Bool.not_true,«$block_item7_entry_step_6$fuel»,h,
      «$block_item7_entry_step_9$fuel»,«$block_item7_entry_step_10$fuel»,«$block_item7_entry_step_12$fuel»,
      «$block_item7_entry_step_13$fuel»,«$block_item7_entry_step_7$fuel»,«$block_item7_entry_step_15$fuel»,
      «$block_item7_entry_step_18$fuel»,«$block_item7_entry_step_19$fuel»,«$block_item7_entry_step_16$fuel»,
      «$block_item7_entry_step_21$fuel»,«$block_item7_entry_step_22$fuel»]
    cases hret : «fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0 with
    | none => rfl
    | some ret =>
      rcases ret with ⟨v,q⟩
      by_cases hk : v.kind=5 <;> simp [hret,EntryResponse,hk,entryLocal,entryPushFrame]
  · have hq:=hr h
    simp only [«item7_entry_step$fuel»,«$block_item7_entry_step_0$fuel»,he,
      Bool.false_eq_true,ite_false,«$block_item7_entry_step_2$fuel»,«$block_item7_entry_step_3$fuel»,hs,
      Bool.not_true,«$block_item7_entry_step_6$fuel»,h,
      «$block_item7_entry_step_8$fuel»,«$block_item7_entry_step_10$fuel»,«$block_item7_entry_step_12$fuel»,
      «$block_item7_entry_step_13$fuel»,«$block_item7_entry_step_7$fuel»,«$block_item7_entry_step_15$fuel»,
      «$block_item7_entry_step_17$fuel»,hq,Bind.bind,Option.bind,
      «$block_item7_entry_step_19$fuel»,«$block_item7_entry_step_16$fuel»,«$block_item7_entry_step_21$fuel»,
      «$block_item7_entry_step_22$fuel»]
    cases hret : «fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0 with
    | none => rfl
    | some ret =>
      rcases ret with ⟨v,q⟩
      by_cases hk : v.kind=5 <;> simp [hret,EntryResponse,hk,entryLocal,entryPushFrame]
  · simp only [«item7_entry_step$fuel»,«$block_item7_entry_step_0$fuel»,he,
      Bool.false_eq_true,ite_false,«$block_item7_entry_step_2$fuel»,«$block_item7_entry_step_3$fuel»,hs,
      Bool.not_true,«$block_item7_entry_step_6$fuel»,h,
      «$block_item7_entry_step_8$fuel»,«$block_item7_entry_step_10$fuel»,«$block_item7_entry_step_11$fuel»,
      «$block_item7_entry_step_13$fuel»,«$block_item7_entry_step_7$fuel»,«$block_item7_entry_step_15$fuel»,
      «$block_item7_entry_step_18$fuel»,«$block_item7_entry_step_19$fuel»,«$block_item7_entry_step_16$fuel»,
      «$block_item7_entry_step_21$fuel»,«$block_item7_entry_step_22$fuel»]
    cases hret : «fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0 with
    | none => rfl
    | some ret =>
      rcases ret with ⟨v,q⟩
      by_cases hk : v.kind=5 <;> simp [hret,EntryResponse,hk,entryLocal,entryPushFrame]

theorem entry_step_inverse (n : Nat) (a : Ast) (p q : Prover)
    (row : Item7ParamRow) (entry entry' : Array Local) (fr fr' : Item7Frame)
    (guard : EntryRowGuard a row (n+6))
    (h : «item7_entry_step$fuel» (m:=Option) (n+18) a p row entry fr=some (true,q,entry',fr')) :
    ∃ v, «fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0=some (v,q) ∧
      v.kind≠5 ∧ entry'=entry.push (entryLocal row v) ∧ fr'=entryPushFrame fr row v := by
  rw [entry_step_reduce n a p row entry fr guard] at h
  cases hf : «fresh_typed$fuel» (m:=Option) (n+2) a p row.before_ty 0 with
  | none => simp [hf] at h
  | some ret =>
    rcases ret with ⟨v,z⟩
    by_cases hk : v.kind=5
    · simp [hf,EntryResponse,hk] at h
    · simp [hf,EntryResponse,hk] at h
      obtain ⟨rfl,he,hfr⟩:=h
      exact ⟨v,rfl,hk,he.symm,hfr.symm⟩

-- Invert actual ordered loop step, not an assumed source execution trace.
theorem entry_loop_inverse_next (fuel : Nat) (a : Ast) (p final : Prover)
    (rows : Array Item7ParamRow) (i bound : UInt64) (row : Item7ParamRow)
    (entry finalEntry : Array Local) (fr finalFr : Item7Frame)
    (hi : i<bound) (hrow : rows[i.toNat]?=some row)
    (h : «$block_item7_entry_prepare_1$fuel» (m:=Option) (fuel+7) i bound a entry fr p rows=some (true,final,finalEntry,finalFr)) :
    ∃ q nextEntry nextFr,
      «item7_entry_step$fuel» (m:=Option) (fuel+3) a p row entry fr=some (true,q,nextEntry,nextFr) ∧
      «$block_item7_entry_prepare_1$fuel» (m:=Option) fuel (i+1) bound a nextEntry nextFr q rows=some (true,final,finalEntry,finalFr) := by
  rw [«$block_item7_entry_prepare_1$fuel»] at h
  simp only [hi,decide_true,ite_true,«$block_item7_entry_prepare_2$fuel»,hrow,
    «$block_item7_entry_prepare_5$fuel»,«$block_item7_entry_prepare_4$fuel»] at h
  cases hs : «item7_entry_step$fuel» (m:=Option) (fuel+3) a p row entry fr with
  | none => simp [hs,Bind.bind,Option.bind] at h
  | some status =>
    rcases status with ⟨ok,q,e,f⟩
    cases ok
    · simp [hs,Bind.bind,Option.bind] at h
    · refine ⟨q,e,f,rfl,?_⟩
      simpa only [hs,Bind.bind,Option.bind,Bool.not_true,Bool.false_eq_true,ite_false,«$block_item7_entry_prepare_9$fuel»,«$block_item7_entry_prepare_10$fuel»,«$block_item7_entry_prepare_12$fuel»] using h

end Vesper
#print axioms Vesper.entry_step_reduce
#print axioms Vesper.entry_step_inverse
#print axioms Vesper.entry_loop_inverse_next
