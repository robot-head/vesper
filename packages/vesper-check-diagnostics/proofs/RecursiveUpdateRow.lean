import Prefix
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
def fillRows (p : Prover) (v renewed : Val) (selected i : UInt64) : Nat → Prover
  | 0 => p
  | n+1 => fillRows (rowStep p v renewed selected i) v renewed selected (i+1) n

theorem fillRows_pool (p : Prover) (v renewed : Val) (selected i : UInt64) (n : Nat) :
    (fillRows p v renewed selected i n).kids = p.kids ∧
    (fillRows p v renewed selected i n).labels = p.labels := by
  induction n generalizing p i with
  | zero => simp [fillRows]
  | succ n ih =>
    simpa [fillRows,rowStep] using ih (rowStep p v renewed selected i) (i+1)
#print axioms fillRows_pool

theorem fillRows_size (p : Prover) (v renewed : Val) (selected i : UInt64) (n : Nat) :
    (fillRows p v renewed selected i n).pending_kids.size = p.pending_kids.size+n ∧
    (fillRows p v renewed selected i n).pending_labels.size = p.pending_labels.size+n := by
  induction n generalizing p i with
  | zero => simp [fillRows]
  | succ n ih =>
    obtain ⟨hk,hl⟩ := ih (rowStep p v renewed selected i) (i+1)
    rw [fillRows,hk,hl]
    simp only [rowStep, Array.size_push]
    omega
#print axioms fillRows_size

theorem publish_frame_exact (p : Prover) (mark : UInt64) :
    { p with
      kids := (make_product p mark).2.kids,
      labels := (make_product p mark).2.labels,
      pending_kids := (make_product p mark).2.pending_kids,
      pending_labels := (make_product p mark).2.pending_labels } = (make_product p mark).2 := by
  by_cases hzero : p.pending_kids.size.toUInt64 - mark = 0
  · simp [make_product,hzero,abandon_product]
  · by_cases hw : (256 : UInt64) < p.pending_kids.size.toUInt64 - mark
    · simp [make_product,hzero,hw,abandon_product]
    · by_cases hk : (65536 : UInt64) < p.kids.size.toUInt64
      · simp [make_product,hzero,hw,hk,abandon_product]
      · simp [make_product,hzero,hw,hk]
#print axioms publish_frame_exact

-- An actual returned loop result is exactly a publication of the finite row.
theorem actual_row_loop_exact :
    ∀ fuel : Nat, ∀ i bound selected mark : UInt64, ∀ renewed v : Val,
    ∀ p q : Prover, ∀ result : Val, i ≤ bound →
      «$block_update_13$fuel» (m := Option) fuel i bound selected renewed mark p v =
        some (result,q) →
      (result,q) = make_product (fillRows p v renewed selected i (bound.toNat-i.toNat)) mark := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i bound selected mark renewed v p q result hle hr
    cases fuel with
    | zero => simp [«$block_update_13$fuel»] at hr
    | succ f =>
      by_cases hi : i < bound
      · have hn : i.toNat < bound.toNat := UInt64.lt_iff_toNat_lt.mp hi
        have hstep : (i+1).toNat = i.toNat+1 := by
          simp
          have hb := bound.toNat_lt
          omega
        have hcount : bound.toNat-i.toNat = (bound.toNat-(i+1).toNat)+1 := by omega
        have hle' : i+1 ≤ bound := UInt64.le_iff_toNat_le.mpr (by omega)
        rcases f with _ | ⟨_ | ⟨_ | ⟨_ | z⟩⟩⟩
        all_goals try
          (by_cases hs : i = selected
           · subst i
             simp [«$block_update_13$fuel», hi, «$block_update_14$fuel»,
               «$block_update_16$fuel», «$block_update_18$fuel», «$block_update_19$fuel»] at hr
           · simp [«$block_update_13$fuel», hi, «$block_update_14$fuel»,
               «$block_update_17$fuel», «$block_update_18$fuel», «$block_update_19$fuel», hs] at hr)
        all_goals try contradiction
        all_goals
          rw [row_loop_step_eq z i bound selected mark renewed v p hi] at hr
          rw [hcount,fillRows]
          exact ih z (by omega) (i+1) bound selected mark renewed v (rowStep p v renewed selected i) q result hle' hr
      · have heq : i = bound := UInt64.le_antisymm hle (UInt64.not_lt.mp hi)
        subst bound
        cases f with
        | zero => simp [«$block_update_13$fuel», «$block_update_15$fuel»] at hr
        | succ z =>
          simp [«$block_update_13$fuel», «$block_update_15$fuel»] at hr
          obtain ⟨hval,hq⟩ := hr
          simp [fillRows]
          exact Prod.ext hval.symm (hq.symm.trans (publish_frame_exact p mark))
#print axioms actual_row_loop_exact

-- Exact recursive call decomposition at the real continuation fuel.
theorem actual_update_step (fuel : Nat) (p next : Prover) (v new renewed : Val)
    (steps : Array Step) (pos index : UInt64)
    (ha : pos ≠ steps.size.toUInt64)
    (hi : «kid_index$fuel» (m := Option) (fuel+4) p v
      («Option::unwrap_or» steps[pos.toNat]? ⟨none,0⟩) = some index)
    (ho : (kid p v index).kind ≠ 5)
    (hr : «update$fuel» (m := Option) (fuel+2) p (kid p v index) steps (pos+1) new = some (renewed,next))
    (hn : renewed.kind ≠ 5) :
    «update$fuel» (m := Option) (fuel+8) p v steps pos new =
      «$block_update_13$fuel» (m := Option) fuel 0 v.width index renewed next.pending_kids.size.toUInt64 next v := by
  simp [«update$fuel», «$block_update_0$fuel», «$block_update_2$fuel»,
    «$block_update_3$fuel», «$block_update_6$fuel», «$block_update_7$fuel», ha, hi, ho]
  simp [«update$fuel», «$block_update_0$fuel»] at hr
  rw [hr]
  simp [hn]
#print axioms actual_update_step

def rowKids (p : Prover) (v renewed : Val) (selected i : UInt64) : Nat → List Val
  | 0 => []
  | n+1 => (if i=selected then renewed else kid p v i) ::
      rowKids p v renewed selected (i+1) n

def rowLabels (p : Prover) (v : Val) (i : UInt64) : Nat → List UInt32
  | 0 => []
  | n+1 => «Option::unwrap_or» p.labels[(v.at+i).toNat]? none ::
      rowLabels p v (i+1) n

theorem rowKids_ext (p q : Prover) (v renewed : Val) (selected i : UInt64) (n : Nat)
    (h : p.kids = q.kids) :
    rowKids p v renewed selected i n = rowKids q v renewed selected i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have he : kid p v i = kid q v i := by simp [kid,h]
    simp [rowKids,he,ih]
#print axioms rowKids_ext

theorem rowLabels_ext (p q : Prover) (v : Val) (i : UInt64) (n : Nat)
    (h : p.labels = q.labels) :
    rowLabels p v i n = rowLabels q v i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rowLabels,h,ih]
#print axioms rowLabels_ext

theorem fillRows_pending (p : Prover) (v renewed : Val) (selected i : UInt64) (n : Nat) :
    (fillRows p v renewed selected i n).pending_kids =
       p.pending_kids ++ (rowKids p v renewed selected i n).toArray ∧
    (fillRows p v renewed selected i n).pending_labels =
       p.pending_labels ++ (rowLabels p v i n).toArray := by
  induction n generalizing p i with
  | zero => simp [fillRows,rowKids,rowLabels]
  | succ n ih =>
    obtain ⟨hk,hl⟩ := ih (rowStep p v renewed selected i) (i+1)
    simp only [fillRows,hk,hl,rowKids,rowLabels]
    rw [rowKids_ext (rowStep p v renewed selected i) p v renewed selected (i+1) n rfl,
        rowLabels_ext (rowStep p v renewed selected i) p v (i+1) n rfl]
    constructor <;> simp only [rowStep] <;> rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]
#print axioms fillRows_pending

theorem rowKids_length (p : Prover) (v renewed : Val) (selected i : UInt64) (n : Nat) :
    (rowKids p v renewed selected i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rowKids,ih]
#print axioms rowKids_length

theorem rowLabels_length (p : Prover) (v : Val) (i : UInt64) (n : Nat) :
    (rowLabels p v i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rowLabels,ih]
#print axioms rowLabels_length

theorem rowKids_at (p : Prover) (v renewed : Val) (selected i : UInt64) (n j : Nat)
    (hj : j < n) :
    (rowKids p v renewed selected i n)[j]? =
      some (if i+j.toUInt64 = selected then renewed else kid p v (i+j.toUInt64)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [rowKids]
    | succ j =>
      have hstep : i+1+j.toUInt64 = i+(j+1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add]
        omega
      simp [rowKids,ih (i+1) j (by omega),hstep]
#print axioms rowKids_at

theorem rowLabels_at (p : Prover) (v : Val) (i : UInt64) (n j : Nat) (hj : j < n) :
    (rowLabels p v i n)[j]? =
      some («Option::unwrap_or» p.labels[(v.at+(i+j.toUInt64)).toNat]? none) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [rowLabels]
    | succ j =>
      have hstep : i+1+j.toUInt64 = i+(j+1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add]
        omega
      simp [rowLabels,ih (i+1) j (by omega),hstep]
#print axioms rowLabels_at

theorem product_publish (p : Prover) (mark : UInt64)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536) :
    make_product p mark =
      (⟨7, p.pending_kids.size.toUInt64 - mark, p.kids.size.toUInt64⟩,
       { p with kids := p.kids ++ p.pending_kids.extract mark.toNat p.pending_kids.size.toUInt64.toNat,
                labels := p.labels ++ p.pending_labels.extract mark.toNat p.pending_kids.size.toUInt64.toNat,
                pending_kids := p.pending_kids.extract 0 mark.toNat,
                pending_labels := p.pending_labels.extract 0 mark.toNat }) := by
  have hw' : ¬ (256 : UInt64) < UInt64.ofNat p.pending_kids.size - mark := UInt64.not_lt.mpr hw
  have hk' : ¬ (65536 : UInt64) < UInt64.ofNat p.kids.size := UInt64.not_lt.mpr hk
  simp [make_product, hn, hw', hk']
#print axioms product_publish


theorem fillRows_exact (p : Prover) (v renewed : Val) (selected i : UInt64) (n : Nat) :
    fillRows p v renewed selected i n =
      {p with
       pending_kids := p.pending_kids ++ (rowKids p v renewed selected i n).toArray,
       pending_labels := p.pending_labels ++ (rowLabels p v i n).toArray} := by
  induction n generalizing p i with
  | zero => simp [fillRows,rowKids,rowLabels]
  | succ n ih =>
    simp only [fillRows,ih,rowKids,rowLabels]
    rw [rowKids_ext (rowStep p v renewed selected i) p v renewed selected (i+1) n rfl,
        rowLabels_ext (rowStep p v renewed selected i) p v (i+1) n rfl]
    simp only [rowStep]
    congr 1 <;> rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]
#print axioms fillRows_exact

def rebuiltRoot (p : Prover) (v : Val) : Val :=
  ⟨7,v.width,p.kids.size.toUInt64⟩

def rebuiltState (p : Prover) (v renewed : Val) (selected : UInt64) : Prover :=
  {p with
   kids := p.kids ++ (rowKids p v renewed selected 0 v.width.toNat).toArray,
   labels := p.labels ++ (rowLabels p v 0 v.width.toNat).toArray}

theorem publish_rebuilt (p : Prover) (v renewed : Val) (selected : UInt64)
    (hwidth : 0 < v.width ∧ v.width ≤ 256)
    (hpool : p.kids.size < 65537)
    (hpend : p.pending_kids.size + v.width.toNat < 2^64)
    (hlabel : p.pending_labels.size = p.pending_kids.size) :
    make_product (fillRows p v renewed selected 0 v.width.toNat) p.pending_kids.size.toUInt64 =
       (rebuiltRoot p v, rebuiltState p v renewed selected) := by
  -- First unfold exact model pending suffix. The actual publication is admitted
  -- since its width is exactly the bounded v.width; both slices have equal ends.
  rw [fillRows_exact]
  let filled := {p with
    pending_kids := p.pending_kids ++ (rowKids p v renewed selected 0 v.width.toNat).toArray,
    pending_labels := p.pending_labels ++ (rowLabels p v 0 v.width.toNat).toArray}
  change make_product filled p.pending_kids.size.toUInt64 = _
  have hsize : filled.pending_kids.size = p.pending_kids.size + v.width.toNat := by
    simp [filled, rowKids_length]
  have hlsize : filled.pending_labels.size = p.pending_kids.size + v.width.toNat := by
    simp [filled,rowLabels_length,hlabel]
  have hmark : p.pending_kids.size.toUInt64.toNat = p.pending_kids.size := by
    simp
    omega
  have hend : filled.pending_kids.size.toUInt64.toNat = p.pending_kids.size+v.width.toNat := by
    rw [hsize]
    exact Nat.mod_eq_of_lt hpend
  have hword : filled.pending_kids.size.toUInt64 - p.pending_kids.size.toUInt64 = v.width := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_sub,hmark,hend]
    omega
  have hnonzero : filled.pending_kids.size.toUInt64 - p.pending_kids.size.toUInt64 ≠ 0 := by
    rw [hword]
    exact UInt64.pos_iff_ne_zero.mp hwidth.1
  have hw : filled.pending_kids.size.toUInt64 - p.pending_kids.size.toUInt64 ≤ 256 := by simpa [hword] using hwidth.2
  have hk : filled.kids.size.toUInt64 ≤ 65536 := by
    apply UInt64.le_iff_toNat_le.mpr
    simp [filled]
    omega
  rw [product_publish filled p.pending_kids.size.toUInt64 hnonzero hw hk,hword,hend,hmark]
  have hkt : List.take v.width.toNat (rowKids p v renewed selected 0 v.width.toNat) =
      rowKids p v renewed selected 0 v.width.toNat := List.take_of_length_le (by rw [rowKids_length]; exact Nat.le_refl _)
  have hlt : List.take v.width.toNat (rowLabels p v 0 v.width.toNat) =
      rowLabels p v 0 v.width.toNat := List.take_of_length_le (by rw [rowLabels_length]; exact Nat.le_refl _)
  have he : p.pending_labels.extract p.pending_kids.size (p.pending_kids.size+v.width.toNat) = #[] :=
    Array.extract_eq_empty_of_le (by omega)
  simp [filled,rebuiltRoot,rebuiltState,hlabel,hkt,hlt,he]
#print axioms publish_rebuilt

theorem actual_rebuild_step (fuel : Nat) (p next q : Prover) (v new renewed result : Val)
    (steps : Array Step) (pos selected : UInt64)
    (ha : pos ≠ steps.size.toUInt64)
    (hi : «kid_index$fuel» (m := Option) (fuel+4) p v
      («Option::unwrap_or» steps[pos.toNat]? ⟨none,0⟩) = some selected)
    (ho : (kid p v selected).kind ≠ 5)
    (hr : «update$fuel» (m := Option) (fuel+2) p (kid p v selected) steps (pos+1) new = some (renewed,next))
    (hn : renewed.kind ≠ 5)
    (hwidth : 0 < v.width ∧ v.width ≤ 256)
    (hpool : next.kids.size < 65537)
    (hpend : next.pending_kids.size + v.width.toNat < 2^64)
    (hlabel : next.pending_labels.size = next.pending_kids.size)
    (hresult : «update$fuel» (m := Option) (fuel+8) p v steps pos new = some (result,q)) :
    (result,q) = (rebuiltRoot next v, rebuiltState next v renewed selected) := by
  rw [actual_update_step fuel p next v new renewed steps pos selected ha hi ho hr hn] at hresult
  have h := actual_row_loop_exact fuel 0 v.width selected next.pending_kids.size.toUInt64 renewed v next q result (by simp) hresult
  simpa [publish_rebuilt next v renewed selected hwidth hpool hpend hlabel] using h
#print axioms actual_rebuild_step

theorem rebuilt_kid (p : Prover) (v renewed : Val) (selected i : UInt64)
    (hi : i < v.width)
    (hsize : p.kids.size + v.width.toNat < 2^64) :
    kid (rebuiltState p v renewed selected) (rebuiltRoot p v) i =
      if i = selected then renewed else kid p v i := by
  have hn : i.toNat < v.width.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have hpos : (p.kids.size.toUInt64+i).toNat = p.kids.size+i.toNat := by
    have hsmall : p.kids.size < 2^64 := by omega
    simp [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (show p.kids.size+i.toNat < 2^64 by omega)]
  have hread : (rowKids p v renewed selected 0 v.width.toNat).toArray[i.toNat]? =
      some (if i = selected then renewed else kid p v i) := by
    simpa using rowKids_at p v renewed selected 0 v.width.toNat i.toNat hn
  have hle : ¬ v.width ≤ i := UInt64.not_le.mpr hi
  have hrow : (p.kids ++ (rowKids p v renewed selected 0 v.width.toNat).toArray)[(p.kids.size.toUInt64+i).toNat]? =
    some (if i = selected then renewed else kid p v i) := by
    rw [hpos, Array.getElem?_append_right (by omega)]
    simpa using hread
  simp [kid,rebuiltState,rebuiltRoot,hle,«Option::unwrap_or»] at *
  rw [hrow]
  rfl
#print axioms rebuilt_kid

theorem rebuilt_label (p : Prover) (v renewed : Val) (selected i : UInt64)
    (hi : i < v.width)
    (hsize : p.kids.size + v.width.toNat < 2^64)
    (halign : p.kids.size = p.labels.size)
    (hr : (v.at+i).toNat < p.labels.size) :
    (rebuiltState p v renewed selected).labels[((rebuiltRoot p v).at+i).toNat]? =
       p.labels[(v.at+i).toNat]? := by
  have hn : i.toNat < v.width.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have hpos : (p.kids.size.toUInt64+i).toNat = p.labels.size+i.toNat := by
    have hsmall : p.kids.size < 2^64 := by omega
    simp [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (show p.kids.size+i.toNat < 2^64 by omega),halign]
    omega
  have hread : (rowLabels p v 0 v.width.toNat).toArray[i.toNat]? =
      some («Option::unwrap_or» p.labels[(v.at+i).toNat]? none) := by
    simpa using rowLabels_at p v 0 v.width.toNat i.toNat hn
  change (p.labels ++ (rowLabels p v 0 v.width.toNat).toArray)[(p.kids.size.toUInt64+i).toNat]? = _
  rw [hpos,Array.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left,hread]
  rw [Array.getElem?_eq_getElem hr]
  simp [«Option::unwrap_or»]
#print axioms rebuilt_label

theorem actual_update_rebuilt_child (fuel : Nat) (p next q : Prover) (v new renewed result : Val)
    (steps : Array Step) (pos selected i : UInt64)
    (ha : pos ≠ steps.size.toUInt64)
    (hi : «kid_index$fuel» (m := Option) (fuel+4) p v
      («Option::unwrap_or» steps[pos.toNat]? ⟨none,0⟩) = some selected)
    (ho : (kid p v selected).kind ≠ 5)
    (hr : «update$fuel» (m := Option) (fuel+2) p (kid p v selected) steps (pos+1) new = some (renewed,next))
    (hn : renewed.kind ≠ 5)
    (hwidth : 0 < v.width ∧ v.width ≤ 256)
    (hpool : next.kids.size < 65537)
    (hpend : next.pending_kids.size + v.width.toNat < 2^64)
    (hlabel : next.pending_labels.size = next.pending_kids.size)
    (hresult : «update$fuel» (m := Option) (fuel+8) p v steps pos new = some (result,q))
    (hvalid : RowValid p v) (hi' : i < v.width) :
    kid q result i = if i = selected then renewed else kid p v i := by
  have h := actual_rebuild_step fuel p next q v new renewed result steps pos selected ha hi ho hr hn hwidth hpool hpend hlabel hresult
  have hsize : next.kids.size + v.width.toNat < 2^64 := by
    have hbound := UInt64.le_iff_toNat_le.mp hwidth.2
    simp at hbound
    omega
  have hp := actual_update_extends (fuel+2) p next (kid p v selected) new renewed steps (pos+1) hr
  obtain ⟨hret,hstate⟩ := Prod.mk.inj h
  rw [hret,hstate,rebuilt_kid next v renewed selected i hi' hsize]
  rw [prefix_kid p next v i hp hvalid]
#print axioms actual_update_rebuilt_child

theorem actual_update_preserves_sibling (fuel pathFuel : Nat) (p next q : Prover)
    (v new renewed result : Val) (steps tail : Array Step) (pos selected i : UInt64)
    (ha : pos ≠ steps.size.toUInt64)
    (hi : «kid_index$fuel» (m := Option) (fuel+4) p v
      («Option::unwrap_or» steps[pos.toNat]? ⟨none,0⟩) = some selected)
    (ho : (kid p v selected).kind ≠ 5)
    (hr : «update$fuel» (m := Option) (fuel+2) p (kid p v selected) steps (pos+1) new = some (renewed,next))
    (hn : renewed.kind ≠ 5)
    (hwidth : 0 < v.width ∧ v.width ≤ 256)
    (hpool : next.kids.size < 65537)
    (hpend : next.pending_kids.size + v.width.toNat < 2^64)
    (hlabel : next.pending_labels.size = next.pending_kids.size)
    (hresult : «update$fuel» (m := Option) (fuel+8) p v steps pos new = some (result,q))
    (hvalid : RowValid p v) (hp : PoolValid p) (hi' : i < v.width) (hdiff : i ≠ selected) :
    «project$fuel» (m := Option) pathFuel q (kid q result i) tail =
    «project$fuel» (m := Option) pathFuel p (kid p v i) tail := by
  rw [actual_update_rebuilt_child fuel p next q v new renewed result steps pos selected i ha hi ho hr hn hwidth hpool hpend hlabel hresult hvalid hi', if_neg hdiff]
  exact actual_update_old_path (fuel+8) pathFuel p q v (kid p v i) new result steps tail pos hresult hp (kid_valid p v i hp)
#print axioms actual_update_preserves_sibling
end Vesper
