import EntryGeneralInverse
import OrdinaryGrowthComplete
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Selected finite source rows, with guards at their true decreasing
-- residual query fuel. No returned Prover, Val, schema, step or child
-- result occurs in this static input condition.
def EntryRowsReady (a : Ast) (rows : Array Item7ParamRow) (slack : Nat) : Prop :=
  ∀ j row, rows[j]?=some row → j<rows.size →
    EntryRowGuard a row (slack+7*(rows.size-(j+1))+6) ∧
    OrdinaryDomain a row.before_ty 0

-- Finite ordered inventory retains the actual row index, actual selected
-- row and actual descriptor run with source written type and input/output
-- state. Each constructor will be derived from inverse of actual return.
inductive EntryInventoryTrace (a : Ast) (rows : Array Item7ParamRow) (slack : Nat) :
    Nat → Nat → Prover → Prover → List (Item7ParamRow × Local × OrdinaryDescriptorSchema) → Prop
  | done {i p} : EntryInventoryTrace a rows slack i 0 p p []
  | next {i n p q final row v schema inv} :
      rows[i]?=some row →
      OrdinaryRun a row.before_ty 0 (slack+7*n+2) p schema v q →
      InitPrefix p q →
      EntryInventoryTrace a rows slack (i+1) n q final inv →
      EntryInventoryTrace a rows slack i (n+1) p final ((row,entryLocal row v,schema)::inv)

def entryInventoryLocals (inv : List (Item7ParamRow × Local × OrdinaryDescriptorSchema)) : Array Local :=
  (inv.map fun item=>item.2.1).toArray

def entryInventoryValid (p : Prover) (inv : List (Item7ParamRow × Local × OrdinaryDescriptorSchema)) : Prop :=
  ∀ item ∈ inv, item.2.1.name=item.1.pm.name ∧ RealizesOrdinary p item.2.2 item.2.1.val

theorem entry_inventory_cons (e : Array Local) (row : Item7ParamRow) (v : Val) (s : OrdinaryDescriptorSchema)
    (tail : List (Item7ParamRow × Local × OrdinaryDescriptorSchema)) :
    e.push (entryLocal row v) ++ entryInventoryLocals tail =
      e ++ entryInventoryLocals ((row,entryLocal row v,s)::tail) := by
  apply Array.toList_inj.mp
  simp only [Array.toList_append,Array.toList_push,entryInventoryLocals,List.map_cons,List.append_assoc,List.singleton_append]

theorem entry_inventory_prefix {a rows slack i n p q inv}
    (h : EntryInventoryTrace a rows slack i n p q inv) :
    ArenaGrow p q := by
  induction h with
  | done => exact ⟨⟨#[],by simp⟩,⟨#[],by simp⟩,⟨#[],by simp⟩⟩
  | next hr run pref tail ih =>
    obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩⟩:=init_to_arena pref
    obtain ⟨⟨w',hw'⟩,⟨k',hk'⟩,⟨l',hl'⟩⟩:=ih
    exact ⟨⟨w++w',by rw [hw',hw,Array.append_assoc]⟩,
      ⟨k++k',by rw [hk',hk,Array.append_assoc]⟩,⟨l++l',by rw [hl',hl,Array.append_assoc]⟩⟩

theorem entry_inventory_valid {a rows slack i n p q inv}
    (h : EntryInventoryTrace a rows slack i n p q inv) (aligned : StoredAligned p) :
    StoredAligned q ∧ entryInventoryValid q inv := by
  induction h with
  | done => exact ⟨aligned,by simp [entryInventoryValid]⟩
  | next hr run pref tail ih =>
    have sound:=(ordinary_run_sound run aligned).2
    obtain ⟨hq,valid⟩:=ih sound.2
    refine ⟨hq,?_⟩
    intro item mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl|mem
    · exact ⟨rfl,realizes_arena_grow (entry_inventory_prefix tail) sound.1⟩
    · exact valid item mem

-- Actual loop acceptance -> actual child-run inventory. Resource bound
-- uses the previous conservative per-depth maximum; no guessed final
-- fit, child return, or step sequence. The bound is deliberately coarse.
theorem entry_inventory_inverse (a : Ast) (rows : Array Item7ParamRow) (slack i n : Nat)
    (p q : Prover) (entry finalEntry : Array Local) (fr finalFr : Item7Frame)
    (range : i+n=rows.size) (fit : rows.size<2^64)
    (ready : EntryRowsReady a rows slack)
    (budget : PendingBudget p (slack+15+7*n))
    (wireRoom : p.wires.size+n*OrdinaryAllocBound 0≤2^64)
    (kidRoom : p.kids.size+n*OrdinaryAllocBound 0<2^64)
    (accepted : «$block_item7_entry_prepare_1$fuel» (m:=Option) (slack+15+7*n)
      i.toUInt64 rows.size.toUInt64 a entry fr p rows=some (true,q,finalEntry,finalFr)) :
    ∃ inv, EntryInventoryTrace a rows slack i n p q inv ∧
      finalEntry=entry++entryInventoryLocals inv ∧
      finalFr={fr with locals:=fr.locals++entryInventoryLocals inv} := by
  induction n generalizing i p q entry finalEntry fr finalFr with
  | zero =>
    have he : i=rows.size := by omega
    subst i
    rw [show slack+15+7*0=slack+13+2 by omega,
      entry_terminal (slack+13) a p rows rows.size.toUInt64 rows.size.toUInt64 entry fr (by simp)] at accepted
    have hh : p=q ∧ entry=finalEntry ∧ fr=finalFr := by simpa using accepted
    obtain ⟨rfl,rfl,rfl⟩:=hh
    exact ⟨[],.done,by simp [entryInventoryLocals],by cases fr; simp [entryInventoryLocals]⟩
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
    have wr : p.wires.size+OrdinaryAllocBound 0≤2^64 := by
      rw [Nat.succ_mul] at wireRoom;omega
    have kr : p.kids.size+OrdinaryAllocBound 0<2^64 := by
      rw [Nat.succ_mul] at kidRoom;omega
    have outFit:=ordinary_actual_fits _ a row.before_ty 0 p v middle gd.2 hb wr kr hfresh healthy
    obtain ⟨schema,run⟩:=ordinary_run_complete _ a row.before_ty 0 p v middle gd.2 hb outFit hfresh healthy
    have pref:=(fresh_typed_init _ a p row.before_ty 0 v middle hb hfresh).1
    have growth:=ordinary_actual_growth _ a row.before_ty 0 p v middle gd.2 hb hfresh healthy
    have hbNext : PendingBudget middle (slack+15+7*n) := by
      have old:=pending_budget_weaken budget (show slack+15+7*n≤slack+15+7*(n+1) by omega)
      simpa [PendingBudget,PendingShape,pref.2.2.2.1,pref.2.2.2.2] using old
    have wrNext : middle.wires.size+n*OrdinaryAllocBound 0≤2^64 := by
      rw [Nat.succ_mul] at wireRoom;have h:=growth.1;omega
    have krNext : middle.kids.size+n*OrdinaryAllocBound 0<2^64 := by
      rw [Nat.succ_mul] at kidRoom;have h:=growth.2;omega
    rw [nextIndex] at rest
    obtain ⟨tail,tr,te,tf⟩:=ih (i+1) middle q e finalEntry f finalFr (by omega) hbNext wrNext krNext rest
    refine ⟨(row,entryLocal row v,schema)::tail,.next hrow run pref tr,?_,?_⟩
    · rw [te,he]
      exact entry_inventory_cons entry row v schema tail
    · rw [tf,hf]
      change {fr with locals:=fr.locals.push (entryLocal row v)++entryInventoryLocals tail} = _
      rw [entry_inventory_cons fr.locals row v schema tail]

theorem entry_prepare_inventory (a : Ast) (rows : Array Item7ParamRow) (slack : Nat)
    (p q : Prover) (entry finalEntry : Array Local) (fr finalFr : Item7Frame)
    (fit : rows.size<2^64) (ready : EntryRowsReady a rows slack)
    (budget : PendingBudget p (slack+15+7*rows.size))
    (wireRoom : p.wires.size+rows.size*OrdinaryAllocBound 0≤2^64)
    (kidRoom : p.kids.size+rows.size*OrdinaryAllocBound 0<2^64)
    (aligned : StoredAligned p)
    (accepted : «item7_entry_prepare$fuel» (m:=Option) (slack+17+7*rows.size)
      a p rows entry fr=some (true,q,finalEntry,finalFr)) :
    ∃ inv, EntryInventoryTrace a rows slack 0 rows.size p q inv ∧
      finalEntry=entry++entryInventoryLocals inv ∧
      finalFr={fr with locals:=fr.locals++entryInventoryLocals inv} ∧
      ArenaGrow p q ∧ StoredAligned q ∧ entryInventoryValid q inv := by
  rw [show slack+17+7*rows.size=slack+15+7*rows.size+2 by omega,
    «item7_entry_prepare$fuel»,«$block_item7_entry_prepare_0$fuel»] at accepted
  obtain ⟨inv,tr,he,hf⟩:=entry_inventory_inverse a rows slack 0 rows.size p q entry finalEntry fr finalFr
    (by omega) fit ready budget wireRoom kidRoom accepted
  exact ⟨inv,tr,he,hf,entry_inventory_prefix tr,entry_inventory_valid tr aligned⟩

-- Source row identity and ordering for every inventory position.
theorem entry_inventory_count {a rows slack i n p q inv}
    (h : EntryInventoryTrace a rows slack i n p q inv) : inv.length=n := by
  induction h with
  | done => rfl
  | next hr run pref tail ih => simp [ih]

theorem entry_inventory_row {a rows slack i n p q inv}
    (h : EntryInventoryTrace a rows slack i n p q inv) (j : Nat)
    (item : Item7ParamRow × Local × OrdinaryDescriptorSchema) (hj : inv[j]?=some item) :
    rows[i+j]?=some item.1 := by
  induction h generalizing j item with
  | done => simp at hj
  | next hr run pref tail ih =>
    cases j with
    | zero =>
      simp at hj
      cases hj
      simpa using hr
    | succ j =>
      have ht := ih j item (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using ht

-- Empty selected fields from the original emitted initializer projection.
-- The source loop still needs actual static metadata and accepted return;
-- capacity is the conservative sum bound, not an arbitrary parameter limit.
theorem entry_initial_inventory (a : Ast) (rows : Array Item7ParamRow) (slack : Nat)
    (p q : Prover) (finalEntry : Array Local) (finalFr : Item7Frame)
    (hwire : p.wires=item7_initial_arena.wires) (hkid : p.kids=item7_initial_arena.kids)
    (hlabel : p.labels=item7_initial_arena.labels)
    (hpk : p.pending_kids=item7_initial_arena.pending_kids)
    (hpl : p.pending_labels=item7_initial_arena.pending_labels)
    (fit : rows.size<2^64) (ready : EntryRowsReady a rows slack)
    (fuelFit : 3*(slack+15+7*rows.size)<2^64)
    (room : rows.size*OrdinaryAllocBound 0<2^64)
    (accepted : «item7_entry_prepare$fuel» (m:=Option) (slack+17+7*rows.size)
      a p rows #[] ⟨#[],truth p.ctx⟩=some (true,q,finalEntry,finalFr)) :
    ∃ inv, EntryInventoryTrace a rows slack 0 rows.size p q inv ∧
      finalEntry=entryInventoryLocals inv ∧ finalFr=⟨entryInventoryLocals inv,truth p.ctx⟩ ∧
      ArenaGrow p q ∧ StoredAligned q ∧ entryInventoryValid q inv := by
  obtain ⟨hw,hk,hl,hp,hpl'⟩:=entry_initial_literal_exact
  have h0:=ordinary_empty_arena_room p (slack+15+7*rows.size)
    (hkid.trans hk) (hlabel.trans hl) (hwire.trans hw) (hpk.trans hp) (hpl.trans hpl') fuelFit
  have wr : p.wires.size+rows.size*OrdinaryAllocBound 0≤2^64 := by rw [hwire,hw];simp;omega
  have kr : p.kids.size+rows.size*OrdinaryAllocBound 0<2^64 := by rw [hkid,hk];simpa using room
  obtain ⟨inv,tr,he,hf,grow,aligned,valid⟩:=
    entry_prepare_inventory a rows slack p q #[] finalEntry ⟨#[],truth p.ctx⟩ finalFr fit ready h0.2.1 wr kr h0.1 accepted
  exact ⟨inv,tr,by simpa using he,by simpa using hf,grow,aligned,valid⟩

end Vesper
#print axioms Vesper.entry_inventory_cons
#print axioms Vesper.entry_inventory_prefix
#print axioms Vesper.entry_inventory_valid
#print axioms Vesper.entry_inventory_inverse
#print axioms Vesper.entry_prepare_inventory
#print axioms Vesper.entry_inventory_count
#print axioms Vesper.entry_inventory_row
#print axioms Vesper.entry_initial_inventory
