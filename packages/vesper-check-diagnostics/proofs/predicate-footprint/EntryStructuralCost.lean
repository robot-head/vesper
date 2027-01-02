import EntryGeneralInventory
import OrdinaryStructuralCost
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Exact static per-row cost, with the original guard metadata at the
-- true residual query fuel. No output state/descriptor occurs here.
def EntryRowsCostReady (a : Ast) (rows : Array Item7ParamRow) (slack : Nat)
    (cost : Nat → Nat × Nat) : Prop :=
  ∀ j row, rows[j]?=some row → j<rows.size →
    EntryRowGuard a row (slack+7*(rows.size-(j+1))+6) ∧
    OrdinaryStaticCost a row.before_ty 0 (cost j).1 (cost j).2

theorem entry_inventory_cost_inverse (a : Ast) (rows : Array Item7ParamRow) (slack i n : Nat)
    (p q : Prover) (entry finalEntry : Array Local) (fr finalFr : Item7Frame)
    (range : i+n=rows.size) (fit : rows.size<2^64)
    (cost : Nat → Nat × Nat) (ready : EntryRowsCostReady a rows slack cost)
    (budget : PendingBudget p (slack+15+7*n))
    (wireRoom : p.wires.size+(ordinaryCostSum cost i n).1≤2^64)
    (kidRoom : p.kids.size+(ordinaryCostSum cost i n).2<2^64)
    (accepted : «$block_item7_entry_prepare_1$fuel» (m:=Option) (slack+15+7*n)
      i.toUInt64 rows.size.toUInt64 a entry fr p rows=some (true,q,finalEntry,finalFr)) :
    ∃ inv, EntryInventoryTrace a rows slack i n p q inv ∧
      finalEntry=entry++entryInventoryLocals inv ∧
      finalFr={fr with locals:=fr.locals++entryInventoryLocals inv} ∧
      OrdinaryExactCost p q (ordinaryCostSum cost i n).1 (ordinaryCostSum cost i n).2 := by
  induction n generalizing i p q entry finalEntry fr finalFr with
  | zero =>
    have he : i=rows.size := by omega
    subst i
    rw [show slack+15+7*0=slack+13+2 by omega,
      entry_terminal (slack+13) a p rows rows.size.toUInt64 rows.size.toUInt64 entry fr (by simp)] at accepted
    have hh : p=q ∧ entry=finalEntry ∧ fr=finalFr := by simpa using accepted
    obtain ⟨rfl,rfl,rfl⟩:=hh
    exact ⟨[],.done,by simp [entryInventoryLocals],by cases fr; simp [entryInventoryLocals],by simp [OrdinaryExactCost,ordinaryCostSum]⟩
  | succ n ih =>
    have hi : i<rows.size := by omega
    have hi64 : i.toUInt64<rows.size.toUInt64 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      simp [Nat.mod_eq_of_lt (show i<2^64 by omega),Nat.mod_eq_of_lt fit,hi]
    let row:=rows[i]
    have hrow : rows[i]?=some row := by simp [row,hi]
    have hiNat : i.toUInt64.toNat=i := by simp [Nat.mod_eq_of_lt (show i<2^64 by omega)]
    have hrow64 : rows[i.toUInt64.toNat]?=some row := by rw [hiNat];exact hrow
    have nextIndex : i.toUInt64+1=(i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt (show i<2^64 by omega),Nat.mod_eq_of_lt (show i+1<2^64 by omega)]
    rw [show slack+15+7*(n+1)=slack+15+7*n+7 by omega] at accepted
    obtain ⟨middle,e,f,hstep,rest⟩:=entry_loop_inverse_next (slack+15+7*n) a p q rows i.toUInt64 rows.size.toUInt64 row entry finalEntry fr finalFr hi64 hrow64 accepted
    have gd:=ready i row hrow hi
    have hcount : rows.size-(i+1)=n := by omega
    rw [hcount] at gd
    rw [show slack+15+7*n+3=slack+7*n+18 by omega] at hstep
    obtain ⟨v,hfresh,healthy,he,hf⟩:=entry_step_inverse (slack+7*n) a p middle row entry e fr f gd.1 hstep
    have hb:=pending_budget_weaken budget (show slack+7*n+2≤slack+15+7*(n+1) by omega)
    have wr : p.wires.size+(cost i).1≤2^64 := by
      simp only [ordinaryCostSum] at wireRoom;omega
    have kr : p.kids.size+(cost i).2<2^64 := by
      simp only [ordinaryCostSum] at kidRoom;omega
    have outFit:=ordinary_cost_fits _ a row.before_ty 0 p v middle (cost i).1 (cost i).2 gd.2 hb wr kr hfresh healthy
    obtain ⟨schema,run⟩:=ordinary_run_complete _ a row.before_ty 0 p v middle (ordinary_cost_domain gd.2) hb outFit hfresh healthy
    have pref:=(fresh_typed_init _ a p row.before_ty 0 v middle hb hfresh).1
    have growth:=ordinary_actual_exact_cost _ a row.before_ty 0 p v middle (cost i).1 (cost i).2 gd.2 hb hfresh healthy
    have hbNext : PendingBudget middle (slack+15+7*n) := by
      have old:=pending_budget_weaken budget (show slack+15+7*n≤slack+15+7*(n+1) by omega)
      simpa [PendingBudget,PendingShape,pref.2.2.2.1,pref.2.2.2.2] using old
    have wrNext : middle.wires.size+(ordinaryCostSum cost (i+1) n).1≤2^64 := by
      simp only [ordinaryCostSum] at wireRoom;have h:=growth.1;omega
    have krNext : middle.kids.size+(ordinaryCostSum cost (i+1) n).2<2^64 := by
      simp only [ordinaryCostSum] at kidRoom;have h:=growth.2;omega
    rw [nextIndex] at rest
    obtain ⟨tail,tr,te,tf,tailCost⟩:=ih (i+1) middle q e finalEntry f finalFr (by omega) hbNext wrNext krNext rest
    refine ⟨(row,entryLocal row v,schema)::tail,.next hrow run pref tr,?_,?_,?_⟩
    · rw [te,he]
      exact entry_inventory_cons entry row v schema tail
    · rw [tf,hf]
      change {fr with locals:=fr.locals.push (entryLocal row v)++entryInventoryLocals tail} = _
      rw [entry_inventory_cons fr.locals row v schema tail]
    · obtain ⟨hw,hk⟩:=growth
      obtain ⟨htw,htk⟩:=tailCost
      simp only [OrdinaryExactCost,ordinaryCostSum]
      exact ⟨by omega,by omega⟩

theorem entry_prepare_cost_inventory (a : Ast) (rows : Array Item7ParamRow) (slack : Nat)
    (p q : Prover) (entry finalEntry : Array Local) (fr finalFr : Item7Frame)
    (fit : rows.size<2^64) (cost : Nat → Nat × Nat) (ready : EntryRowsCostReady a rows slack cost)
    (budget : PendingBudget p (slack+15+7*rows.size))
    (wireRoom : p.wires.size+(ordinaryCostSum cost 0 rows.size).1≤2^64)
    (kidRoom : p.kids.size+(ordinaryCostSum cost 0 rows.size).2<2^64)
    (aligned : StoredAligned p)
    (accepted : «item7_entry_prepare$fuel» (m:=Option) (slack+17+7*rows.size)
      a p rows entry fr=some (true,q,finalEntry,finalFr)) :
    ∃ inv, EntryInventoryTrace a rows slack 0 rows.size p q inv ∧
      finalEntry=entry++entryInventoryLocals inv ∧
      finalFr={fr with locals:=fr.locals++entryInventoryLocals inv} ∧
      ArenaGrow p q ∧ StoredAligned q ∧ entryInventoryValid q inv ∧
      OrdinaryExactCost p q (ordinaryCostSum cost 0 rows.size).1 (ordinaryCostSum cost 0 rows.size).2 := by
  rw [show slack+17+7*rows.size=slack+15+7*rows.size+2 by omega,
    «item7_entry_prepare$fuel»,«$block_item7_entry_prepare_0$fuel»] at accepted
  obtain ⟨inv,tr,he,hf,exactCost⟩:=entry_inventory_cost_inverse a rows slack 0 rows.size p q entry finalEntry fr finalFr
    (by omega) fit cost ready budget wireRoom kidRoom accepted
  have hv:=entry_inventory_valid tr aligned
  exact ⟨inv,tr,he,hf,entry_inventory_prefix tr,hv.1,hv.2,exactCost⟩

-- Empty selected initial arena, with exact structural sum room rather
-- than n times a global depth cap. This permits long small-row lists.
theorem entry_initial_cost_inventory (a : Ast) (rows : Array Item7ParamRow) (slack : Nat)
    (p q : Prover) (finalEntry : Array Local) (finalFr : Item7Frame)
    (hwire : p.wires=item7_initial_arena.wires) (hkid : p.kids=item7_initial_arena.kids)
    (hlabel : p.labels=item7_initial_arena.labels)
    (hpk : p.pending_kids=item7_initial_arena.pending_kids)
    (hpl : p.pending_labels=item7_initial_arena.pending_labels)
    (fit : rows.size<2^64) (cost : Nat→Nat×Nat) (ready : EntryRowsCostReady a rows slack cost)
    (fuelFit : 3*(slack+15+7*rows.size)<2^64)
    (wireRoom : (ordinaryCostSum cost 0 rows.size).1≤2^64)
    (kidRoom : (ordinaryCostSum cost 0 rows.size).2<2^64)
    (accepted : «item7_entry_prepare$fuel» (m:=Option) (slack+17+7*rows.size)
      a p rows #[] ⟨#[],truth p.ctx⟩=some (true,q,finalEntry,finalFr)) :
    ∃ inv, EntryInventoryTrace a rows slack 0 rows.size p q inv ∧
      finalEntry=entryInventoryLocals inv ∧ finalFr=⟨entryInventoryLocals inv,truth p.ctx⟩ ∧
      ArenaGrow p q ∧ StoredAligned q ∧ entryInventoryValid q inv ∧
      OrdinaryExactCost p q (ordinaryCostSum cost 0 rows.size).1 (ordinaryCostSum cost 0 rows.size).2 := by
  obtain ⟨hw,hk,hl,hp,hpl'⟩:=entry_initial_literal_exact
  have h0:=ordinary_empty_arena_room p (slack+15+7*rows.size)
    (hkid.trans hk) (hlabel.trans hl) (hwire.trans hw) (hpk.trans hp) (hpl.trans hpl') fuelFit
  have wr : p.wires.size+(ordinaryCostSum cost 0 rows.size).1≤2^64 := by rw [hwire,hw];simpa using wireRoom
  have kr : p.kids.size+(ordinaryCostSum cost 0 rows.size).2<2^64 := by rw [hkid,hk];simpa using kidRoom
  obtain ⟨inv,tr,he,hf,grow,aligned,valid,exactCost⟩:=
    entry_prepare_cost_inventory a rows slack p q #[] finalEntry ⟨#[],truth p.ctx⟩ finalFr fit cost ready h0.2.1 wr kr h0.1 accepted
  exact ⟨inv,tr,by simpa using he,by simpa using hf,grow,aligned,valid,exactCost⟩

-- The existing independent static metadata condition admits a cost
-- function for every finite row table, with no execution-derived cost.
theorem entry_ready_static_cost {a rows slack} (ready : EntryRowsReady a rows slack) :
    ∃ cost, EntryRowsCostReady a rows slack cost := by
  classical
  have chosen : ∀ j row, rows[j]?=some row → j<rows.size →
      ∃ c : Nat×Nat, OrdinaryStaticCost a row.before_ty 0 c.1 c.2 := by
    intro j row h hi
    obtain ⟨w,k,hc⟩:=ordinary_domain_cost (ready j row h hi).2
    exact ⟨(w,k),hc⟩
  let cost : Nat→Nat×Nat := fun j =>
    if h : j<rows.size then
      Classical.choose (chosen j rows[j] (by simp [h]) h) else (0,0)
  refine ⟨cost,?_⟩
  intro j row h hi
  have he : rows[j]=row := by simpa [hi] using h
  have spec := Classical.choose_spec (chosen j rows[j] (by simp [hi]) hi)
  refine ⟨(ready j row h hi).1,?_⟩
  simp only [cost,dite_eq_left hi]
  simpa only [he] using spec

-- Independent arithmetic witness: cost summation itself has no
-- artificial seven-row cap for a finite sequence of small leaves.
theorem ordinary_cost_sum_constant (w k start n : Nat) :
    ordinaryCostSum (fun _=>(w,k)) start n=(n*w,n*k) := by
  induction n generalizing start with
  | zero => simp [ordinaryCostSum]
  | succ n ih =>
    simp [ordinaryCostSum,ih,Nat.succ_mul,Nat.add_comm]

theorem small_one_hundred_room :
    (ordinaryCostSum (fun _=>(8,0)) 0 100).1≤2^64 ∧
    (ordinaryCostSum (fun _=>(8,0)) 0 100).2<2^64 := by
  rw [ordinary_cost_sum_constant]
  decide

end Vesper
#print axioms Vesper.entry_inventory_cost_inverse
#print axioms Vesper.entry_prepare_cost_inventory
#print axioms Vesper.entry_initial_cost_inventory
#print axioms Vesper.entry_ready_static_cost
#print axioms Vesper.ordinary_cost_sum_constant
#print axioms Vesper.small_one_hundred_room
