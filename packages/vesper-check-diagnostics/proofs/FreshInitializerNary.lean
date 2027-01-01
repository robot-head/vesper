import Atom
namespace Vesper
set_option maxRecDepth 16000

def appendRows (p : Prover) (kids : Array Val) (labels : Array UInt32) : Prover :=
  {p with pending_kids:=p.pending_kids++kids,pending_labels:=p.pending_labels++labels}

def publishRows (p : Prover) (kids : Array Val) (labels : Array UInt32) : Prover :=
  {p with kids:=p.kids++kids, labels:=p.labels++labels}

theorem publish_many_exact (p : Prover) (kids : Array Val) (labels : Array UInt32)
    (hcount : 0<kids.size) (hlimit : kids.size≤256)
    (hrows : kids.size=labels.size)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hmax : p.pending_kids.size+kids.size<2^64) (hpool : p.kids.size≤65536) :
    make_product (appendRows p kids labels) p.pending_kids.size.toUInt64 =
      (⟨7,kids.size.toUInt64,p.kids.size.toUInt64⟩,publishRows p kids labels) := by
  let q := appendRows p kids labels
  have hsmall : p.pending_kids.size<2^64 := by omega
  have hrowSmall : kids.size<2^64 := by omega
  have hstoreSmall : p.kids.size<2^64 := by omega
  have hwidth : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64=kids.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [q,appendRows,UInt64.toNat_sub,Nat.mod_eq_of_lt hmax,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hrowSmall]
    omega
  have hkn : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64≠0 := by
    rw [hwidth]
    have hpos : (0:UInt64)<kids.size.toUInt64 := UInt64.lt_iff_toNat_lt.mpr (by simpa [Nat.mod_eq_of_lt hrowSmall] using hcount)
    intro hz
    rw [hz] at hpos
    simp at hpos
  have hkw : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64≤256 := by
    rw [hwidth]
    apply UInt64.le_iff_toNat_le.mpr
    simpa [Nat.mod_eq_of_lt hrowSmall] using hlimit
  have hk : q.kids.size.toUInt64≤65536 := by
    apply UInt64.le_iff_toNat_le.mpr
    simpa [q,appendRows,Nat.mod_eq_of_lt hstoreSmall] using hpool
  rw [show appendRows p kids labels=q from rfl,product_publish q p.pending_kids.size.toUInt64 hkn hkw hk,hwidth]
  have htailK : (p.pending_kids++kids).extract p.pending_kids.size (p.pending_kids.size+kids.size)=kids := by
    rw [Array.extract_append_right]
    exact Array.extract_size
  have htailL : (p.pending_labels++labels).extract p.pending_kids.size (p.pending_kids.size+kids.size)=labels := by
    rw [hpend,hrows,Array.extract_append_right]
    exact Array.extract_size
  have hpreK : (p.pending_kids++kids).extract 0 p.pending_kids.size=p.pending_kids := by
    rw [Array.extract_append_left]
    exact Array.extract_size
  have hpreL : (p.pending_labels++labels).extract 0 p.pending_kids.size=p.pending_labels := by
    rw [hpend,Array.extract_append_left]
    exact Array.extract_size
  simp [q,appendRows,publishRows,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hmax,htailK,htailL,hpreK,hpreL]
#print axioms publish_many_exact

theorem publish_many_prefix (p : Prover) (kids : Array Val) (labels : Array UInt32) :
    InitPrefix p (publishRows p kids labels) :=
  ⟨⟨#[],by simp [publishRows]⟩,⟨kids,rfl⟩,⟨labels,rfl⟩,rfl,rfl⟩
#print axioms publish_many_prefix

theorem publish_many_ordinal (p : Prover) (kids : Array Val) (labels : Array UInt32)
    (hrows : kids.size=labels.size) (hbal : p.kids.size=p.labels.size)
    (hpool : p.kids.size≤65536) (hlimit : kids.size≤256)
    (i : Nat) (hi : i<kids.size) :
    kid (publishRows p kids labels) ⟨7,kids.size.toUInt64,p.kids.size.toUInt64⟩ i.toUInt64 = kids[i] ∧
    (publishRows p kids labels).labels[p.kids.size+i]?=some (labels[i]'(by omega)) := by
  have hs : p.kids.size<2^64 := by omega
  have hw : kids.size<2^64 := by omega
  have hi' : i<2^64 := by omega
  have hadd : p.kids.size+i<2^64 := by omega
  have hlt : i.toUInt64<kids.size.toUInt64 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    simpa [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hw] using hi
  have haddr : (p.kids.size.toUInt64+i.toUInt64).toNat=p.kids.size+i := by
    simp [UInt64.toNat_add,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hadd]
  constructor
  · simp [kid,publishRows,UInt64.not_le.mpr hlt,haddr,Array.getElem?_append_right,«Option::unwrap_or»,hi]
  · simp [publishRows,hbal,Array.getElem?_append_right,hi]
#print axioms publish_many_ordinal

theorem ordinary_product_dispatch_many (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (n : Nat) (count : UInt64)
    (ho : ordinary a (resolvedType a written))
    (hs : type_shape a (resolvedType a written)=shape 7 0)
    (hd : depth<6)
    (hc : «element_count$fuel» (m:=Option) n a (resolvedType a written)=some count) :
    «fresh_typed$fuel» (m:=Option) (n+16) a p written depth =
      productLoop a (resolvedType a written) depth n 0 count p.pending_kids.size.toUInt64 p := by
  obtain ⟨hop,hen,hseq,hres,_,_⟩ := ho
  have hty : base a (resolve a written)=resolvedType a written := rfl
  have hleaf : leaf (shape 7 0)=false := by decide +kernel
  have hd' : ¬ (6:UInt64)≤depth := UInt64.not_le.mpr hd
  simp only [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,hty,hs,hop,bne,beq_self_eq_true,
    Bool.not_true,Bool.false_eq_true,ite_false,«$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,hen,
    «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,hseq,«$block_fresh_typed_24$fuel»,
    «$block_fresh_typed_25$fuel»,hres,«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
    «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,shape,
    «$block_fresh_typed_57$fuel»,hd',decide_false,«$block_fresh_typed_58$fuel»,«$block_fresh_typed_60$fuel»,
    «$block_fresh_typed_61$fuel»,hc,productLoop]
  rfl
#print axioms ordinary_product_dispatch_many

-- The actual per-child loop trace records completed child production and
-- actual metadata read. This layer is forward and conditional on children;
-- a recursive ordinary schedule will discharge those child observations.
inductive PackedRowsPlan (a : Ast) (ty : UInt32) (depth count : UInt64) :
    Nat → UInt64 → Prover → List (Val × UInt32) → Prover → Prop where
  | done {n p} : PackedRowsPlan a ty depth count (n+2) count p [] p
  | child {n i p q v childTy label rest endp}
      (hi : i<count)
      (ht : «element_type$fuel» (m:=Option) (n+3) a ty i=some childTy)
      (hf : «fresh_typed$fuel» (m:=Option) (n+3) a p childTy (depth+1)=some (v,q))
      (hk : v.kind≠5)
      (hl : «element_label$fuel» (m:=Option) (n+1) a ty i=some label)
      (hprefix : InitPrefix p q)
      (tail : PackedRowsPlan a ty depth count n (i+1) (appendPending q v label) rest endp) :
      PackedRowsPlan a ty depth count (n+5) i p ((v,label)::rest) endp

theorem packed_rows_replay {a ty depth count n i p rows q}
    (h : PackedRowsPlan a ty depth count n i p rows q) (mark : UInt64) :
    productLoop a ty depth n i count mark p=some (projectedProduct q mark) := by
  induction h with
  | done => exact actual_product_exit _ _ _ _ _ _ _ _ (by simp)
  | child hi ht hf hk hl hprefix tail ih =>
    rw [actual_product_step _ _ _ _ _ _ _ _ _ _ _ _ hi ht hf hk hl,ih]
#print axioms packed_rows_replay

theorem packed_rows_count {a ty depth count n i p rows q}
    (h : PackedRowsPlan a ty depth count n i p rows q) :
    count.toNat=i.toNat+rows.length := by
  induction h with
  | done => simp
  | @child n i p q v childTy label rest endp hi ht hf hk hl hprefix tail ih =>
    have hfit : i.toNat+1<2^64 := by
      have H := UInt64.lt_iff_toNat_lt.mp hi
      have hc := count.toNat_lt
      omega
    have hadd : (i+1).toNat=i.toNat+1 := by simp [UInt64.toNat_add,Nat.mod_eq_of_lt hfit]
    rw [hadd] at ih
    simp only [List.length_cons]
    omega
#print axioms packed_rows_count

theorem packed_rows_pending {a ty depth count n i p rows q}
    (h : PackedRowsPlan a ty depth count n i p rows q) :
    InitArenaPrefix p q ∧
    q.pending_kids=p.pending_kids++(rows.map Prod.fst).toArray ∧
    q.pending_labels=p.pending_labels++(rows.map Prod.snd).toArray := by
  induction h with
  | done => exact ⟨⟨⟨#[],by simp⟩,⟨#[],by simp⟩,⟨#[],by simp⟩⟩,by simp,by simp⟩
  | child hi ht hf hk hl hprefix tail ih =>
    obtain ⟨⟨w,hw⟩,⟨k,hk'⟩,⟨l,hl'⟩,hp,hpl⟩ := hprefix
    obtain ⟨⟨⟨w',hw'⟩,⟨k',hk''⟩,⟨l',hl''⟩⟩,hpk,hpl'⟩ := ih
    refine ⟨⟨⟨w++w',?_⟩,⟨k++k',?_⟩,⟨l++l',?_⟩⟩,?_,?_⟩
    · simpa [appendPending,hw,Array.append_assoc] using hw'
    · simpa [appendPending,hk',Array.append_assoc] using hk''
    · simpa [appendPending,hl',Array.append_assoc] using hl''
    · rw [hpk]
      simp only [appendPending,hp,List.map_cons]
      rw [List.toArray_cons,Array.push_eq_append,Array.append_assoc]
    · rw [hpl']
      simp only [appendPending,hpl,List.map_cons]
      rw [List.toArray_cons,Array.push_eq_append,Array.append_assoc]
#print axioms packed_rows_pending

-- A direct ordinal row representation: no synthetic binary nodes.
structure PackedShape (p : Prover) (v : Val) (kids : Array Val) (labels : Array UInt32) : Prop where
  kind : v.kind=7
  width : v.width.toNat=kids.size
  positive : 0<kids.size
  bounded : kids.size≤256
  rows : kids.size=labels.size
  kidBound : v.at.toNat+kids.size≤p.kids.size
  labelBound : v.at.toNat+labels.size≤p.labels.size
  nonwrap : v.at.toNat+kids.size<2^64
  child : ∀ i : Nat, ∀ hi : i<kids.size, kid p v i.toUInt64=kids[i]'hi
  label : ∀ i : Nat, ∀ hi : i<labels.size, p.labels[v.at.toNat+i]?=some (labels[i]'hi)

theorem published_many_shape (p : Prover) (kids : Array Val) (labels : Array UInt32)
    (hcount : 0<kids.size) (hlimit : kids.size≤256)
    (hrows : kids.size=labels.size) (hbal : p.kids.size=p.labels.size) (hpool : p.kids.size≤65536) :
    PackedShape (publishRows p kids labels) ⟨7,kids.size.toUInt64,p.kids.size.toUInt64⟩ kids labels := by
  have hp : p.kids.size<2^64 := by omega
  have hw : kids.size<2^64 := by omega
  refine ⟨rfl,?_,hcount,hlimit,hrows,?_,?_,?_,?_,?_⟩
  · simp [Nat.mod_eq_of_lt hw]
  · simp [publishRows,Nat.mod_eq_of_lt hp]
  · simp [publishRows,Nat.mod_eq_of_lt hp,hbal, Nat.mod_le]
  · simp [Nat.mod_eq_of_lt hp]; omega
  · intro i hi
    exact (publish_many_ordinal p kids labels hrows hbal hpool hlimit i hi).1
  · intro i hi
    have hk : i<kids.size := by omega
    simpa [Nat.mod_eq_of_lt hp] using (publish_many_ordinal p kids labels hrows hbal hpool hlimit i hk).2
#print axioms published_many_shape

theorem actual_packed_rows_product {a written depth p n count rows q}
    (ho : ordinary a (resolvedType a written))
    (hs : type_shape a (resolvedType a written)=shape 7 0)
    (hd : depth<6)
    (hc : «element_count$fuel» (m:=Option) n a (resolvedType a written)=some count)
    (plan : PackedRowsPlan a (resolvedType a written) depth count n 0 p rows q)
    (hcount : 0<rows.length) (hlimit : rows.length≤256)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hmax : p.pending_kids.size+rows.length<2^64)
    (hbal : q.kids.size=q.labels.size) (hpool : q.kids.size≤65536) :
    let ks := (rows.map Prod.fst).toArray
    let ls := (rows.map Prod.snd).toArray
    let base := restorePending p q
    let v : Val := ⟨7,ks.size.toUInt64,q.kids.size.toUInt64⟩
    let out := publishRows base ks ls
    «fresh_typed$fuel» (m:=Option) (n+16) a p written depth=some (v,out) ∧
      PackedShape out v ks ls ∧ InitPrefix p out := by
  dsimp only
  let ks := (rows.map Prod.fst).toArray
  let ls := (rows.map Prod.snd).toArray
  let base := restorePending p q
  obtain ⟨harena,hkids,hlabels⟩ := packed_rows_pending plan
  have hq : q=appendRows base ks ls := by
    cases q
    simp [base,restorePending,appendRows,ks,ls] at *
    exact ⟨hkids,hlabels⟩
  have hsize : ks.size=rows.length := by simp [ks]
  have hlens : ks.size=ls.size := by simp [ks,ls]
  have hp : InitPrefix p base := by
    exact ⟨by simpa [base,restorePending] using harena.1,
      by simpa [base,restorePending] using harena.2.1,
      by simpa [base,restorePending] using harena.2.2,rfl,rfl⟩
  have hpub := publish_many_exact base ks ls (by omega) (by omega) hlens
    (by simpa [base,restorePending] using hpend) (by simp [base,restorePending,hsize]; omega)
    (by simpa [base,restorePending] using hpool)
  have hshape := published_many_shape base ks ls (by omega) (by omega) hlens hbal hpool
  have hr := ordinary_product_dispatch_many a written depth p n count ho hs hd hc
  rw [packed_rows_replay plan] at hr
  rw [hq] at hr
  change «fresh_typed$fuel» (m:=Option) (n+16) a p written depth=
    some (projectedProduct (appendRows base ks ls) base.pending_kids.size.toUInt64) at hr
  simp only [projectedProduct,hpub] at hr
  exact ⟨hr,hshape, hp.trans (publish_many_prefix base ks ls)⟩
#print axioms actual_packed_rows_product

theorem actual_pack_empty_refusal (p : Prover) :
    make_product p p.pending_kids.size.toUInt64=abandon_product p p.pending_kids.size.toUInt64 := by
  simp [make_product,abandon_product]
#print axioms actual_pack_empty_refusal

theorem actual_pack_wide_refusal (p : Prover) (mark : UInt64)
    (hwide : 256 < p.pending_kids.size.toUInt64-mark) :
    make_product p mark=abandon_product p mark := by
  simp [make_product,hwide,abandon_product]
#print axioms actual_pack_wide_refusal

theorem actual_pack_store_refusal (p : Prover) (mark : UInt64)
    (hpool : 65536 < p.kids.size.toUInt64) :
    make_product p mark=abandon_product p mark := by
  simp [make_product,hpool,abandon_product]
#print axioms actual_pack_store_refusal
end Vesper
