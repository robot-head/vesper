import Entry
namespace Vesper
set_option maxRecDepth 16000

-- The independent planned wire list records ascending source indices.
def wireSuffix (next : UInt64) (i : Nat) : Nat → List UInt64
  | 0 => []
  | n+1 => input_bit (next+i.toUInt64) :: wireSuffix next (i+1) n

theorem wire_suffix_length (next : UInt64) (i n : Nat) : (wireSuffix next i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [wireSuffix, ih]
#print axioms wire_suffix_length

-- Independent planned state, not a fresh_typed execution or shape witness.
def atomTerm (p : Prover) (kind width : UInt64) : Term :=
  {kind:=kind, bits:= (wireSuffix p.ctx.next 0 width.toNat).toArray,
    defined:=opposite p.ctx.falsity}

def atomContext (p : Prover) (width : UInt64) : Context :=
  {p.ctx with next:=p.ctx.next+width}

def atomOutput (p : Prover) (kind width : UInt64) : Val × Prover :=
  let t := atomTerm p kind width
  (⟨kind,width,p.wires.size.toUInt64⟩,
    {p with ctx:=atomContext p width,wires:=p.wires++t.bits})

def pairOutput (p p2 : Prover) (left right : Val) (ll lr : UInt32) : Val × Prover :=
  (⟨7,2,p2.kids.size.toUInt64⟩,publishPair (restorePending p p2) left right ll lr)

-- Explicit finite resource guard for the ordinary scalar branch. The exact
-- raw emitted finite fuel threshold is established in Atom.lean.
def AtomCapacity (p : Prover) (kind width : UInt64) : Prop :=
  0<width.toNat ∧ width.toNat≤128 ∧ (kind=0 → width=1) ∧
  p.ctx.next.toNat+width.toNat≤p.ctx.g.inputs.toNat ∧
  p.ctx.next.toNat+width.toNat<2^64 ∧ p.wires.size<2^64

-- Parameterized over a leaf fuel predicate; Atom.lean instantiates the
-- predicate and proves actual leaf correspondence.
inductive InitSchedule (AtomFuel : Nat → UInt64 → Prop) (a : Ast) :
    UInt32 → InitTree → UInt64 → Nat → Prover → Val → Prover → Prop where
  | atom {written kind width depth n p}
      (metadata : InitMetadata a written (.scalar kind width))
      (capacity : AtomCapacity p kind width) (fuel : AtomFuel n width) :
      InitSchedule AtomFuel a written (.scalar kind width) depth (n+11) p
        (atomOutput p kind width).1 (atomOutput p kind width).2
  | pair {written leftTy rightTy ll lr tl tr depth n p p1 p2 left right}
      (ho : ordinary a (resolvedType a written))
      (hs : type_shape a (resolvedType a written)=shape 7 0)
      (hd : depth<6)
      (hc : «element_count$fuel» (m:=Option) (n+12) a (resolvedType a written)=some 2)
      (ht0 : «element_type$fuel» (m:=Option) (n+10) a (resolvedType a written) 0=some leftTy)
      (hl0 : «element_label$fuel» (m:=Option) (n+8) a (resolvedType a written) 0=some ll)
      (ht1 : «element_type$fuel» (m:=Option) (n+5) a (resolvedType a written) 1=some rightTy)
      (hl1 : «element_label$fuel» (m:=Option) (n+3) a (resolvedType a written) 1=some lr)
      (leftPlan : InitSchedule AtomFuel a leftTy tl (depth+1) (n+10) p left p1)
      (rightPlan : InitSchedule AtomFuel a rightTy tr (depth+1) (n+5) (appendPending p1 left ll) right p2)
      (hpend : p.pending_kids.size=p.pending_labels.size)
      (hpmax : p.pending_kids.size+2<2^64)
      (hbal : p2.kids.size=p2.labels.size) (hmax : p2.kids.size≤65536) :
      InitSchedule AtomFuel a written (.pair ll lr tl tr) depth (n+28) p
        (pairOutput p p2 left right ll lr).1 (pairOutput p p2 left right ll lr).2

-- The atomic correspondence is established from exact actual fresh loop
-- fuel and fresh_val writeback in Atom.lean; it is not an axiom.
def AtomCorrespondence (AtomFuel : Nat → UInt64 → Prop) (a : Ast) : Prop :=
  ∀ written kind width depth n p,
    InitMetadata a written (.scalar kind width) →
    AtomCapacity p kind width → AtomFuel n width →
    «fresh_typed$fuel» (m:=Option) (n+11) a p written depth=some (atomOutput p kind width) ∧
    InitShape (atomOutput p kind width).2 (atomOutput p kind width).1 (.scalar kind width) ∧
    InitPrefix p (atomOutput p kind width).2

theorem init_schedule_composition {AtomFuel a written tree depth n p v q}
    (atomic : AtomCorrespondence AtomFuel a)
    (plan : InitSchedule AtomFuel a written tree depth n p v q) :
    «fresh_typed$fuel» (m:=Option) n a p written depth=some (v,q) ∧
    InitShape q v tree ∧ InitPrefix p q := by
  induction plan with
  | atom hmeta cap fuel => exact atomic _ _ _ _ _ _ hmeta cap fuel
  | pair ho hs hd hc ht0 hl0 ht1 hl1 leftPlan rightPlan hpend hpmax hbal hmax ihL ihR =>
    obtain ⟨hleft,hsleft,hpleft⟩ := ihL
    obtain ⟨hright,hsright,hpright⟩ := ihR
    have hrun := actual_fresh_dispatch_pair _ _ _ _ _ _ _ _ _ _ _ _ _
      ho hs hd hc ht0 hleft (init_shape_known hsleft) hl0 ht1 hright (init_shape_known hsright) hl1
    obtain ⟨hpub,hshape,hprefix⟩ := actual_child_shape_publication _ _ _ _ _ _ _ _ _
      hpleft hsleft hpright hsright hpend hpmax hbal hmax
    rw [hpub] at hrun
    exact ⟨hrun,hshape,hprefix⟩
#print axioms init_schedule_composition

def RowShape (q : Prover) (item : Local × Option InitTree) : Prop :=
  match item.2 with
  | Option.none => item.1.val=unit
  | some tree => InitShape q item.1.val tree

theorem row_shape_mono {p q item} (hp : InitPrefix p q) (h : RowShape p item) :
    RowShape q item := by
  cases item with
  | mk row annotation =>
    cases annotation with
    | none => exact h
    | some tree => exact init_shape_prefix h hp
#print axioms row_shape_mono

inductive PlannedEntryRows (AtomFuel : Nat → UInt64 → Prop) (a : Ast) (f : FnNode) (bound : UInt64) :
    Nat → UInt64 → Prover → List (Local × Option InitTree) → Prover → Prop where
  | done {n i p} (hi : ¬ i<bound) :
      PlannedEntryRows AtomFuel a f bound (n+2) i p [] p
  | ghost {n i p pm rows r} (hi : i<bound) (hr : initRow a f i=some pm)
      (he : erased a pm.ty=true) (rest : PlannedEntryRows AtomFuel a f bound n (i+1) p rows r) :
      PlannedEntryRows AtomFuel a f bound (n+7) i p ((⟨pm.name,unit⟩,Option.none)::rows) r
  | runtime {n i p q pm v tree rows r}
      (hi : i<bound) (hr : initRow a f i=some pm)
      (he : erased a pm.ty=false) (hs : supported (type_shape a (before a pm.ty))=true)
      (hm : pm.pass=0 ∨ pm.pass=1 ∨ pm.pass=2)
      (href : pm.pass=1 → refined_update a pm.ty=false)
      (plan : InitSchedule AtomFuel a (before a pm.ty) tree 0 (n+4) p v q)
      (rest : PlannedEntryRows AtomFuel a f bound n (i+1) q rows r) :
      PlannedEntryRows AtomFuel a f bound (n+22) i p ((⟨pm.name,v⟩,some tree)::rows) r

theorem planned_entry_rows {AtomFuel a f bound n i p rows q}
    (atomic : AtomCorrespondence AtomFuel a)
    (plan : PlannedEntryRows AtomFuel a f bound n i p rows q) :
    InitRows a f bound n i p (rows.map Prod.fst) q ∧
    InitPrefix p q ∧ ∀ item ∈ rows, RowShape q item := by
  induction plan with
  | done hi =>
    exact ⟨.done hi,InitPrefix.refl _,by simp⟩
  | ghost hi hr he rest ih =>
    obtain ⟨htrace,hprefix,hrows⟩ := ih
    refine ⟨.ghost hi hr he htrace,hprefix,?_⟩
    intro item hitem
    simp only [List.mem_cons] at hitem
    rcases hitem with rfl|hitem
    · rfl
    · exact hrows item hitem
  | runtime hi hr he hs hm href plan rest ih =>
    obtain ⟨hactual,hshape,hfirst⟩ := init_schedule_composition atomic plan
    obtain ⟨htrace,hprefix,hrows⟩ := ih
    refine ⟨.runtime hi hr he hs hm href hactual (init_shape_known hshape) htrace,
      hfirst.trans hprefix,?_⟩
    intro item hitem
    simp only [List.mem_cons] at hitem
    rcases hitem with rfl|hitem
    · exact init_shape_prefix hshape hprefix
    · exact hrows item hitem
#print axioms planned_entry_rows

theorem planned_paired_frame {AtomFuel a f bound n i p rows q}
    (atomic : AtomCorrespondence AtomFuel a)
    (plan : PlannedEntryRows AtomFuel a f bound n i p rows q)
    (entry : Array Local) (fr : Frame) (same : entry=fr.locals) :
    (∃ out : Frame, initLoop a f n i bound p entry fr =
        some (Decision.ContractVerified,q,(rows.map Prod.fst).foldl Array.push entry,out) ∧
      out.locals=(rows.map Prod.fst).foldl Array.push entry ∧ out.reach=fr.reach) ∧
    InitPrefix p q ∧ ∀ item ∈ rows, RowShape q item := by
  obtain ⟨htrace,hprefix,hshape⟩ := planned_entry_rows atomic plan
  exact ⟨initialized_rows_paired htrace entry fr same,hprefix,hshape⟩
#print axioms planned_paired_frame

end Vesper
