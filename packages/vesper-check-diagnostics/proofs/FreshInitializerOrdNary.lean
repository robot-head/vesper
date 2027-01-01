import Nary
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 250000

-- Ordinal type tree. Finite branching is direct, not right-associated
-- binary and not an array element of an invented shape.
inductive OrdInitTree where
  | atom (kind width : UInt64)
  | product (count : Nat) (labels : Fin count → UInt32)
      (children : Fin count → OrdInitTree)

inductive OrdInitShape (p : Prover) : Val → OrdInitTree → Prop where
  | atom {v kind width} (h : InitShape p v (.scalar kind width)) :
      OrdInitShape p v (.atom kind width)
  | prod {v count labels children ks ls}
      (h : PackedShape p v ks ls)
      (hcount : ks.size=count)
      (hlabel : ∀ i : Fin count, ls[i.val]?=some (labels i))
      (hchild : ∀ i : Fin count, OrdInitShape p (ks[i.val]'(by omega)) (children i)) :
      OrdInitShape p v (.product count labels children)

theorem ord_shape_known {p v tree} (h : OrdInitShape p v tree) : v.kind≠5 := by
  cases h with
  | atom h => exact init_shape_known h
  | prod h _ _ _ => simp [h.kind]
#print axioms ord_shape_known

theorem packed_shape_arena_prefix {p q v ks ls}
    (h : PackedShape p v ks ls) (hp : InitArenaPrefix p q) :
    PackedShape q v ks ls := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩⟩ := hp
  refine ⟨h.kind,h.width,h.positive,h.bounded,h.rows,?_,?_,h.nonwrap,?_,?_⟩
  · rw [hk,Array.size_append]; have hb := h.kidBound; omega
  · rw [hl,Array.size_append]; have hb := h.labelBound; omega
  · intro i hi
    have hfit : i<2^64 := by have hh := h.bounded; omega
    have haddr : v.at.toNat+i<2^64 := by have hb := h.nonwrap; omega
    have hsum : (v.at+i.toUInt64).toNat=v.at.toNat+i := by
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt hfit,Nat.mod_eq_of_lt haddr]
    have hine : ¬ v.width≤i.toUInt64 := by
      apply UInt64.not_le.mpr
      apply UInt64.lt_iff_toNat_lt.mpr
      simpa [h.width,Nat.mod_eq_of_lt hfit] using hi
    have hb : v.at.toNat+i<p.kids.size := by have hbound := h.kidBound; omega
    have hsame : kid q v i.toUInt64=kid p v i.toUInt64 := by
      simp [kid,h.kind,hine,hsum,hk,Array.getElem?_append_left hb]
    exact hsame.trans (h.child i hi)
  · intro i hi
    have hb : v.at.toNat+i<p.labels.size := by have hbound := h.labelBound; omega
    rw [hl,Array.getElem?_append_left hb]
    exact h.label i hi
#print axioms packed_shape_arena_prefix

theorem ord_shape_arena_prefix {p q v tree}
    (h : OrdInitShape p v tree) (hp : InitArenaPrefix p q) :
    OrdInitShape q v tree := by
  induction h with
  | atom h => exact .atom (arena_shape_prefix h hp)
  | prod h hc hl hchild ih =>
    exact .prod (packed_shape_arena_prefix h hp) hc hl (fun i => ih i)
#print axioms ord_shape_arena_prefix

theorem arena_prefix_refl (p : Prover) : InitArenaPrefix p p :=
  ⟨⟨#[],by simp⟩,⟨#[],by simp⟩,⟨#[],by simp⟩⟩
#print axioms arena_prefix_refl

theorem arena_prefix_trans {p q r : Prover} (h : InitArenaPrefix p q) (h' : InitArenaPrefix q r) :
    InitArenaPrefix p r := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩⟩ := h
  obtain ⟨⟨w',hw'⟩,⟨k',hk'⟩,⟨l',hl'⟩⟩ := h'
  exact ⟨⟨w++w',by simp [hw',hw,Array.append_assoc]⟩,
    ⟨k++k',by simp [hk',hk,Array.append_assoc]⟩,
    ⟨l++l',by simp [hl',hl,Array.append_assoc]⟩⟩
#print axioms arena_prefix_trans

def arena_of_prefix {p q : Prover} (h : InitPrefix p q) : InitArenaPrefix p q :=
  ⟨h.1,h.2.1,h.2.2.1⟩

-- Pure finite schedule data: states before and after each child,
-- independent result descriptors and resolved labels/type identifiers.
-- Actual initializer result/shape/prefix facts are not fields.
structure OrdRowsData (count : Nat) where
  state : Nat → Prover
  output : Fin count → Prover
  value : Fin count → Val
  label : Fin count → UInt32
  written : Fin count → UInt32
  pending : ∀ i : Fin count, state (i.val+1)=appendPending (output i) (value i) (label i)

def ordRowsFrom {count : Nat} (d : OrdRowsData count) (i : Nat) : Nat → List (Val × UInt32)
  | 0 => []
  | r+1 =>
    if h : i<count then
      (d.value ⟨i,h⟩,d.label ⟨i,h⟩)::ordRowsFrom d (i+1) r
    else []

def childFuel (reserve count i : Nat) := reserve+5*(count-(i+1))+5
def labelFuel (reserve count i : Nat) := reserve+5*(count-(i+1))+3
def rowFuel (reserve remaining : Nat) := reserve+5*remaining+2

def OrdRowsMetadata (a : Ast) (ty : UInt32) (reserve count : Nat) (d : OrdRowsData count) : Prop :=
  ∀ i : Fin count,
    «element_type$fuel» (m:=Option) (childFuel reserve count i.val) a ty i.val.toUInt64=some (d.written i) ∧
    «element_label$fuel» (m:=Option) (labelFuel reserve count i.val) a ty i.val.toUInt64=some (d.label i)

def OrdRowsActual (a : Ast) (depth : UInt64) (reserve count : Nat) (d : OrdRowsData count) : Prop :=
  ∀ i : Fin count,
    «fresh_typed$fuel» (m:=Option) (childFuel reserve count i.val) a (d.state i.val) (d.written i) (depth+1)=some (d.value i,d.output i) ∧
    (d.value i).kind≠5 ∧ InitPrefix (d.state i.val) (d.output i)

theorem actual_rows_from_schedule (a : Ast) (ty : UInt32) (depth : UInt64) (reserve count : Nat)
    (d : OrdRowsData count) (hcount : count≤256)
    (hmeta : OrdRowsMetadata a ty reserve count d) (actual : OrdRowsActual a depth reserve count d)
    (remaining i : Nat) (he : i+remaining=count) :
    PackedRowsPlan a ty depth count.toUInt64 (rowFuel reserve remaining) i.toUInt64
      (d.state i) (ordRowsFrom d i remaining) (d.state count) := by
  induction remaining generalizing i with
  | zero =>
    have e : i=count := by omega
    subst i
    simp only [rowFuel,Nat.mul_zero,Nat.add_zero,ordRowsFrom]
    exact .done
  | succ remaining ih =>
    have hi : i<count := by omega
    let idx : Fin count := ⟨i,hi⟩
    have hfit : i<2^64 := by omega
    have hfitNext : i+1<2^64 := by omega
    have hfitCount : count<2^64 := by omega
    have hword : i.toUInt64<count.toUInt64 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      simpa [Nat.mod_eq_of_lt hfit,Nat.mod_eq_of_lt hfitCount] using hi
    have hnext : i.toUInt64+1=(i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt hfit,Nat.mod_eq_of_lt hfitNext]
    have hchildFuel : childFuel reserve count i=rowFuel reserve remaining+3 := by
      unfold childFuel rowFuel; omega
    have hlabelFuel : labelFuel reserve count i=rowFuel reserve remaining+1 := by
      unfold labelFuel rowFuel; omega
    have hfuel : rowFuel reserve (remaining+1)=rowFuel reserve remaining+5 := by
      unfold rowFuel; omega
    obtain ⟨ht,hl⟩ := hmeta idx
    obtain ⟨hf,hk,hprefix⟩ := actual idx
    have htail := ih (i+1) (by omega)
    rw [← hnext,d.pending idx] at htail
    rw [hfuel]
    simp only [ordRowsFrom,hi,dif_pos]
    exact .child hword
      (by simpa [idx,hchildFuel] using ht)
      (by simpa [idx,hchildFuel] using hf) hk
      (by simpa [idx,hlabelFuel] using hl) hprefix htail
#print axioms actual_rows_from_schedule

-- Each descriptor row exactly follows the Fin ordinal model.
theorem ord_rows_length {count : Nat} (d : OrdRowsData count) (i r : Nat) (h : i+r≤count) :
    (ordRowsFrom d i r).length=r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have hi : i<count := by omega
    simp only [ordRowsFrom,dif_pos hi,List.length_cons]
    rw [ih (i+1) (by omega)]
#print axioms ord_rows_length

theorem ord_rows_get {count : Nat} (d : OrdRowsData count) (i r j : Nat)
    (h : i+r≤count) (hj : j<r) :
    (ordRowsFrom d i r)[j]?=some (d.value ⟨i+j,by omega⟩,d.label ⟨i+j,by omega⟩) := by
  induction r generalizing i j with
  | zero => omega
  | succ r ih =>
    have hi : i<count := by omega
    simp only [ordRowsFrom,dif_pos hi]
    cases j with
    | zero => simp
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using ih (i+1) j (by omega) (by omega)
#print axioms ord_rows_get


def ordKids {count : Nat} (d : OrdRowsData count) : Array Val :=
  (ordRowsFrom d 0 count |>.map Prod.fst).toArray

def ordLabels {count : Nat} (d : OrdRowsData count) : Array UInt32 :=
  (ordRowsFrom d 0 count |>.map Prod.snd).toArray

def ordPublish {count : Nat} (d : OrdRowsData count) : Val × Prover :=
  (⟨7,(ordKids d).size.toUInt64,(d.state count).kids.size.toUInt64⟩,
    publishRows (restorePending (d.state 0) (d.state count)) (ordKids d) (ordLabels d))

theorem ord_kids_size {count : Nat} (d : OrdRowsData count) : (ordKids d).size=count := by
  simp [ordKids,ord_rows_length d 0 count (by simp)]
#print axioms ord_kids_size

theorem ord_kids_get {count : Nat} (d : OrdRowsData count) (i : Fin count) :
    (ordKids d)[i.val]?=some (d.value i) := by
  have h := ord_rows_get d 0 count i.val (by simp) i.isLt
  simp [ordKids,h]
#print axioms ord_kids_get

theorem ord_labels_get {count : Nat} (d : OrdRowsData count) (i : Fin count) :
    (ordLabels d)[i.val]?=some (d.label i) := by
  have h := ord_rows_get d 0 count i.val (by simp) i.isLt
  simp [ordLabels,h]
#print axioms ord_labels_get

theorem child_final_arena {a ty depth reserve count} (d : OrdRowsData count)
    (hcount : count≤256) (hmeta : OrdRowsMetadata a ty reserve count d)
    (actual : OrdRowsActual a depth reserve count d) (i : Fin count) :
    InitArenaPrefix (d.output i) (ordPublish d).2 := by
  have hstep : InitArenaPrefix (d.output i) (d.state (i.val+1)) := by
    rw [d.pending i]
    exact ⟨⟨#[],by simp [appendPending]⟩,⟨#[],by simp [appendPending]⟩,⟨#[],by simp [appendPending]⟩⟩
  have hlen : i.val+1+(count-(i.val+1))=count := by omega
  have hrest := actual_rows_from_schedule a ty depth reserve count d hcount hmeta actual
    (count-(i.val+1)) (i.val+1) hlen
  have hf := (packed_rows_pending hrest).1
  have hfinal : InitArenaPrefix (d.state count) (ordPublish d).2 :=
    ⟨⟨#[],by simp [ordPublish,publishRows,restorePending]⟩,
      ⟨ordKids d,rfl⟩,⟨ordLabels d,rfl⟩⟩
  exact arena_prefix_trans hstep (arena_prefix_trans hf hfinal)
#print axioms child_final_arena

-- The recursive constructor supplies actual resolved finite metadata and
-- independent planned intermediate states, not child execution/shape or
-- prefix facts. The induction will derive all of those.
inductive OrdInitSchedule (a : Ast) :
    UInt32 → OrdInitTree → UInt64 → Nat → Prover → Val → Prover → Prop where
  | atom {written kind width depth n p}
      (hmeta : InitMetadata a written (.scalar kind width))
      (capacity : AtomCapacity p kind width) (fuel : concreteAtomFuel n width) :
      OrdInitSchedule a written (.atom kind width) depth (n+11) p
        (atomOutput p kind width).1 (atomOutput p kind width).2
  | product {written depth reserve count children}
      (d : OrdRowsData count)
      (ho : ordinary a (resolvedType a written))
      (hs : type_shape a (resolvedType a written)=shape 7 0)
      (hd : depth<6) (hpositive : 0<count) (hcount : count≤256)
      (hc : «element_count$fuel» (m:=Option) (rowFuel reserve count) a (resolvedType a written)=some count.toUInt64)
      (hmeta : OrdRowsMetadata a (resolvedType a written) reserve count d)
      (plans : ∀ i : Fin count,
        OrdInitSchedule a (d.written i) (children i) (depth+1) (childFuel reserve count i.val)
          (d.state i.val) (d.value i) (d.output i))
      (hpend : (d.state 0).pending_kids.size=(d.state 0).pending_labels.size)
      (hmax : (d.state 0).pending_kids.size+count<2^64)
      (hbal : (d.state count).kids.size=(d.state count).labels.size)
      (hpool : (d.state count).kids.size≤65536) :
      OrdInitSchedule a written (.product count d.label children) depth (rowFuel reserve count+16)
        (d.state 0) (ordPublish d).1 (ordPublish d).2

theorem ordinal_recursive_initialization {a written tree depth fuel p v q}
    (h : OrdInitSchedule a written tree depth fuel p v q) :
    «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q) ∧
      OrdInitShape q v tree ∧ InitPrefix p q := by
  induction h with
  | atom hmeta cap fuel =>
    obtain ⟨hr,hs,hp⟩ := concrete_atomic_correspondence a _ _ _ _ _ _ hmeta cap fuel
    exact ⟨hr,.atom hs,hp⟩
  | @product written depth reserve count children d ho hs hd hpos hcount hc hmeta plans hpend hmax hbal hpool ih =>
    have actual : OrdRowsActual a depth reserve count d := by
      intro i
      obtain ⟨hr,hshape,hprefix⟩ := ih i
      exact ⟨hr,ord_shape_known hshape,hprefix⟩
    have hrows := actual_rows_from_schedule a (resolvedType a written) depth reserve count d hcount hmeta actual
      count 0 (by simp)
    have hlen : (ordRowsFrom d 0 count).length=count := ord_rows_length d 0 count (by simp)
    obtain ⟨hr,hshape,hprefix⟩ := actual_packed_rows_product ho hs hd hc hrows
      (by omega) (by omega) hpend (by omega) hbal hpool
    change «fresh_typed$fuel» (m:=Option) (rowFuel reserve count+16) a (d.state 0) written depth=some (ordPublish d) at hr
    change PackedShape (ordPublish d).2 (ordPublish d).1 (ordKids d) (ordLabels d) at hshape
    refine ⟨hr,.prod hshape (ord_kids_size d) (ord_labels_get d) ?_,hprefix⟩
    intro i
    have hchild := (ih i).2.1
    have hfinal := child_final_arena d hcount hmeta actual i
    have hsel : (ordKids d)[i.val]'(by rw [ord_kids_size]; exact i.isLt)=d.value i := by
      have hget := ord_kids_get d i
      rw [Array.getElem?_eq_getElem (by rw [ord_kids_size]; exact i.isLt)] at hget
      exact Option.some.inj hget
    rw [hsel]
    exact ord_shape_arena_prefix hchild hfinal
#print axioms ordinal_recursive_initialization

def OrdRowShape (q : Prover) (item : Local × Option OrdInitTree) : Prop :=
  match item.2 with
  | Option.none => item.1.val=unit
  | some tree => OrdInitShape q item.1.val tree

inductive OrdPlannedEntryRows (a : Ast) (f : FnNode) (bound : UInt64) :
    Nat → UInt64 → Prover → List (Local × Option OrdInitTree) → Prover → Prop where
  | done {n i p} (hi : ¬ i<bound) :
      OrdPlannedEntryRows a f bound (n+2) i p [] p
  | ghost {n i p pm rows r} (hi : i<bound) (hr : initRow a f i=some pm)
      (he : erased a pm.ty=true) (rest : OrdPlannedEntryRows a f bound n (i+1) p rows r) :
      OrdPlannedEntryRows a f bound (n+7) i p ((⟨pm.name,unit⟩,Option.none)::rows) r
  | runtime {n i p q pm v tree rows r}
      (hi : i<bound) (hr : initRow a f i=some pm)
      (he : erased a pm.ty=false) (hs : supported (type_shape a (before a pm.ty))=true)
      (hm : pm.pass=0 ∨ pm.pass=1 ∨ pm.pass=2)
      (href : pm.pass=1 → refined_update a pm.ty=false)
      (plan : OrdInitSchedule a (before a pm.ty) tree 0 (n+4) p v q)
      (rest : OrdPlannedEntryRows a f bound n (i+1) q rows r) :
      OrdPlannedEntryRows a f bound (n+22) i p ((⟨pm.name,v⟩,some tree)::rows) r

theorem ordinal_planned_entry_rows {a f bound n i p rows q}
    (plan : OrdPlannedEntryRows a f bound n i p rows q) :
    InitRows a f bound n i p (rows.map Prod.fst) q ∧
    InitPrefix p q ∧ ∀ item ∈ rows, OrdRowShape q item := by
  induction plan with
  | done hi => exact ⟨.done hi,InitPrefix.refl _,by simp⟩
  | ghost hi hr he rest ih =>
    obtain ⟨htrace,hprefix,hrows⟩ := ih
    refine ⟨.ghost hi hr he htrace,hprefix,?_⟩
    intro item hitem
    simp only [List.mem_cons] at hitem
    rcases hitem with rfl|hitem
    · rfl
    · exact hrows item hitem
  | runtime hi hr he hs hm href plan rest ih =>
    obtain ⟨hactual,hshape,hfirst⟩ := ordinal_recursive_initialization plan
    obtain ⟨htrace,hprefix,hrows⟩ := ih
    refine ⟨.runtime hi hr he hs hm href hactual (ord_shape_known hshape) htrace,
      hfirst.trans hprefix,?_⟩
    intro item hitem
    simp only [List.mem_cons] at hitem
    rcases hitem with rfl|hitem
    · exact ord_shape_arena_prefix hshape (arena_of_prefix hprefix)
    · exact hrows item hitem
#print axioms ordinal_planned_entry_rows

theorem ordinal_planned_paired_frame {a f bound n i p rows q}
    (plan : OrdPlannedEntryRows a f bound n i p rows q)
    (entry : Array Local) (fr : Frame) (same : entry=fr.locals) :
    (∃ out : Frame, initLoop a f n i bound p entry fr =
        some (Decision.ContractVerified,q,(rows.map Prod.fst).foldl Array.push entry,out) ∧
      out.locals=(rows.map Prod.fst).foldl Array.push entry ∧ out.reach=fr.reach) ∧
    InitPrefix p q ∧ ∀ item ∈ rows, OrdRowShape q item := by
  obtain ⟨htrace,hprefix,hshape⟩ := ordinal_planned_entry_rows plan
  exact ⟨initialized_rows_paired htrace entry fr same,hprefix,hshape⟩
#print axioms ordinal_planned_paired_frame
end Vesper
