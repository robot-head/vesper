import Core
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

-- The old rows are a literal prefix, not merely equal sizes.
def Extends (p q : Prover) : Prop :=
    ∃ kids labels, q.kids = p.kids ++ kids ∧ q.labels = p.labels ++ labels

theorem extends_refl (p : Prover) : Extends p p := by
  exact ⟨#[], #[], by simp, by simp⟩
#print axioms extends_refl

theorem extends_trans {p q r : Prover} (h₁ : Extends p q) (h₂ : Extends q r) :
    Extends p r := by
  obtain ⟨ks,ls,hk,hl⟩ := h₁
  obtain ⟨ks',ls',hk',hl'⟩ := h₂
  refine ⟨ks++ks',ls++ls',?_,?_⟩
  · simp [hk',hk,Array.append_assoc]
  · simp [hl',hl,Array.append_assoc]
#print axioms extends_trans

theorem prefix_label (p q : Prover) (i : Nat) (he : Extends p q)
    (hi : i < p.labels.size) : q.labels[i]? = p.labels[i]? := by
  obtain ⟨_,ls,_,hl⟩ := he
  rw [hl]
  exact Array.getElem?_append_left hi
#print axioms prefix_label

def RowValid (p : Prover) (v : Val) : Prop :=
  v.kind = 7 → ∀ i : UInt64, i < v.width →
    (v.at+i).toNat < p.kids.size ∧ (v.at+i).toNat < p.labels.size

def PoolValid (p : Prover) : Prop :=
  ∀ i : Nat, ∀ v : Val, p.kids[i]? = some v → RowValid p v


theorem named_scan_equal (p q : Prover) (step : Step) (v : Val) (bound : UInt64)
    (h : ∀ i : UInt64, i < bound → p.labels[(v.at+i).toNat]? = q.labels[(v.at+i).toNat]?) :
    ∀ fuel : Nat, ∀ i : UInt64,
      «$block_kid_index_16$fuel» (m := Option) fuel i bound p step v =
      «$block_kid_index_16$fuel» (m := Option) fuel i bound q step v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i
    cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hi : i < bound
      · cases f with
        | zero => simp [«$block_kid_index_16$fuel», hi, «$block_kid_index_17$fuel»]
        | succ g =>
          have he := h i hi
          have he' : p.labels[(v.at.toNat+i.toNat)%18446744073709551616]? =
              q.labels[(v.at.toNat+i.toNat)%18446744073709551616]? := by simpa using he
          simp [«$block_kid_index_16$fuel», hi, «$block_kid_index_17$fuel», he']
          split
          · rfl
          · cases g with
            | zero => rfl
            | succ j =>
              cases j with
              | zero => rfl
              | succ k =>
                cases k with
                | zero => rfl
                | succ z =>
                  simp [«$block_kid_index_20$fuel», «$block_kid_index_21$fuel», «$block_kid_index_23$fuel»]
                  exact ih z (by omega) (i+1)
      · cases f <;> simp [«$block_kid_index_16$fuel», hi, «$block_kid_index_18$fuel»]
#print axioms named_scan_equal

theorem prefix_index (p q : Prover) (v : Val) (step : Step)
    (he : Extends p q) (hr : RowValid p v) (fuel : Nat) :
    «kid_index$fuel» (m := Option) fuel q v step =
    «kid_index$fuel» (m := Option) fuel p v step := by
  by_cases h : v.kind = 7
  · have hs := named_scan_equal q p step v v.width
      (fun i hi => prefix_label p q (v.at+i).toNat he (hr h i hi).2)
    have hz : v.width ≠ 0 → q.labels[v.at.toNat]? = p.labels[v.at.toNat]? := by
      intro hne
      have h0 : (0 : UInt64) < v.width := UInt64.pos_iff_ne_zero.mpr hne
      exact prefix_label p q v.at.toNat he (by simpa using (hr h 0 h0).2)
    rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩
    all_goals by_cases hwidth : v.width = 0
    all_goals try simp [hwidth] at hs
    all_goals simp [«kid_index$fuel», hs, hwidth, hz]
  · rcases fuel with _ | ⟨_ | ⟨_ | f⟩⟩
    all_goals simp [«kid_index$fuel», h]
#print axioms prefix_index

theorem prefix_kid (p q : Prover) (v : Val) (i : UInt64)
    (he : Extends p q) (hr : RowValid p v) :
    kid q v i = kid p v i := by
  by_cases h : v.kind = 7
  · by_cases hi : i < v.width
    · have hb := (hr h i hi).1
      have hb' : (v.at.toNat+i.toNat)%18446744073709551616 < p.kids.size := by simpa using hb
      obtain ⟨ks,_,hk,_⟩ := he
      have hle : ¬ v.width ≤ i := UInt64.not_le.mpr hi
      simp [kid,h,hle,hk,Array.getElem?_append_left hb']
    · have hle : v.width ≤ i := UInt64.not_lt.mp hi
      simp [kid,h,hle]
  · simp [kid,h]
#print axioms prefix_kid

theorem kid_valid (p : Prover) (v : Val) (index : UInt64)
    (hp : PoolValid p) : RowValid p (kid p v index) := by
  by_cases h : v.kind = 7
  · by_cases hi : index < v.width
    · have hlo : ¬ v.width ≤ index := UInt64.not_le.mpr hi
      cases he : p.kids[(v.at+index).toNat]? with
      | none =>
        have he' : p.kids[(v.at.toNat+index.toNat)%18446744073709551616]? = Option.none := by simpa using he
        simp [kid,h,hlo,he', «Option::unwrap_or», RowValid, unknown]
      | some value =>
        have he' : p.kids[(v.at.toNat+index.toNat)%18446744073709551616]? = some value := by simpa using he
        simpa [kid,h,hlo,he', «Option::unwrap_or»] using hp (v.at+index).toNat value he
    · have hle : v.width ≤ index := UInt64.not_lt.mp hi
      simp [kid,h,hle, RowValid, unknown]
  · simp [kid,h,RowValid,unknown]
#print axioms kid_valid

theorem prefix_project_loop (p : Prover) (q : Prover) (steps : Array Step) (bound : UInt64)
    (hext : Extends p q)
    (hp : PoolValid p) :
    ∀ fuel : Nat, ∀ i : UInt64, ∀ v : Val, RowValid p v →
      «$block_project_1$fuel» (m := Option) fuel i bound v q steps =
      «$block_project_1$fuel» (m := Option) fuel i bound v p steps := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i v hr
    cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hi : i < bound
      · cases f with
        | zero => simp [«$block_project_1$fuel», hi, «$block_project_2$fuel»]
        | succ g =>
          have he := prefix_index p q v
            («Option::unwrap_or» steps[i.toNat]? ⟨none, 0⟩) hext hr g
          simp [«$block_project_1$fuel», hi, «$block_project_2$fuel», he]
          have hkid := prefix_kid p q v
          cases hz : «kid_index$fuel» (m := Option) g p v («Option::unwrap_or» steps[i.toNat]? ⟨none, 0⟩) with
          | none => simp
          | some index =>
            simp [hkid index hext hr]
            cases g with
            | zero => rfl
            | succ z =>
              simp [«$block_project_4$fuel»]
              exact ih z (by omega) (i+1) (kid p v index) (kid_valid p v index hp)
      · cases f <;> simp [«$block_project_1$fuel», hi, «$block_project_3$fuel»]
#print axioms prefix_project_loop

theorem prefix_path_stable (p : Prover) (q : Prover) (v : Val) (steps : Array Step)
    (hext : Extends p q)
    (hp : PoolValid p) (hr : RowValid p v) (fuel : Nat) :
    «project$fuel» (m := Option) fuel q v steps =
    «project$fuel» (m := Option) fuel p v steps := by
  have hloop := prefix_project_loop p q steps steps.size.toUInt64 hext hp
  rcases fuel with _ | ⟨_ | f⟩
  all_goals simp [«project$fuel», hloop, hr]
#print axioms prefix_path_stable


-- make_product appends or abandons pending suffix; neither branch removes old rows.
theorem publish_extends (p : Prover) (mark : UInt64) :
    Extends p (make_product p mark).2 := by
  have hsame : Extends p (abandon_product p mark).2 := by
    exact ⟨#[],#[],by simp [abandon_product],by simp [abandon_product]⟩
  by_cases hzero : p.pending_kids.size.toUInt64 - mark = 0
  · simpa [make_product,hzero,Extends,abandon_product] using extends_refl p
  · by_cases hw : (256 : UInt64) < p.pending_kids.size.toUInt64 - mark
    · simpa [make_product,hzero,hw,Extends,abandon_product] using extends_refl p
    · by_cases hk : (65536 : UInt64) < p.kids.size.toUInt64
      · simpa [make_product,hzero,hw,hk,Extends,abandon_product] using extends_refl p
      · refine ⟨p.pending_kids.extract mark.toNat p.pending_kids.size.toUInt64.toNat,
           p.pending_labels.extract mark.toNat p.pending_kids.size.toUInt64.toNat,?_,?_⟩
        all_goals simp [make_product,hzero,hw,hk]
#print axioms publish_extends

def rowStep (p : Prover) (v renewed : Val) (selected i : UInt64) : Prover :=
  { p with
    pending_kids := p.pending_kids.push (if i = selected then renewed else kid p v i),
    pending_labels := p.pending_labels.push («Option::unwrap_or» p.labels[(v.at+i).toNat]? none) }

theorem row_loop_step_eq (f : Nat) (i bound selected mark : UInt64)
    (renewed v : Val) (p : Prover) (hi : i < bound) :
    «$block_update_13$fuel» (m := Option) (f+5) i bound selected renewed mark p v =
    «$block_update_13$fuel» (m := Option) f (i+1) bound selected renewed mark
      (rowStep p v renewed selected i) v := by
  by_cases hs : i = selected
  · subst i
    simp [«$block_update_13$fuel», hi, «$block_update_14$fuel»,
      «$block_update_16$fuel», «$block_update_17$fuel», «$block_update_18$fuel»,
      «$block_update_19$fuel», rowStep]
  · simp [«$block_update_13$fuel», hi, «$block_update_14$fuel»,
      «$block_update_16$fuel», «$block_update_17$fuel», «$block_update_18$fuel»,
      «$block_update_19$fuel», hs, rowStep]
#print axioms row_loop_step_eq

theorem actual_row_loop_extends :
    ∀ fuel : Nat, ∀ i bound selected mark : UInt64, ∀ renewed v : Val,
    ∀ p q : Prover, ∀ result : Val,
      «$block_update_13$fuel» (m := Option) fuel i bound selected renewed mark p v =
        some (result,q) → Extends p q := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i bound selected mark renewed v p q result hr
    by_cases hi : i < bound
    · rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | z⟩⟩⟩⟩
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
        have he := ih z (by omega) _ _ _ _ _ _ _ _ _ hr
        simpa [Extends,rowStep] using he
    · rcases fuel with _ | ⟨_ | z⟩
      all_goals try simp [«$block_update_13$fuel», hi, «$block_update_15$fuel»] at hr
      obtain ⟨_,hq⟩ := hr
      rw [← hq]
      exact publish_extends p mark
#print axioms actual_row_loop_extends

-- Recursive update can append deep rows and then refuse an outer publication.
-- Even such a returned failure preserves the old pool prefix.
theorem actual_update_extends :
    ∀ fuel : Nat, ∀ p q : Prover, ∀ v new result : Val, ∀ steps : Array Step,
    ∀ pos : UInt64, «update$fuel» (m := Option) fuel p v steps pos new =
      some (result,q) → Extends p q := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro p q v new result steps pos hr
    rcases fuel with _ | ⟨_ | ⟨f⟩⟩
    all_goals try simp [«update$fuel», «$block_update_0$fuel»] at hr
    by_cases ha : pos = steps.size.toUInt64
    · cases f with
      | zero => simp [ha, «$block_update_1$fuel»] at hr
      | succ z =>
        simp [ha, «$block_update_1$fuel»] at hr
        obtain ⟨_,hq⟩ := hr
        subst q
        exact extends_refl p
    · rcases f with _ | ⟨_ | g⟩
      all_goals try simp [ha, «$block_update_2$fuel», «$block_update_3$fuel»] at hr
      let step := «Option::unwrap_or» steps[pos.toNat]? ⟨none,0⟩
      cases hk : «kid_index$fuel» (m := Option) g p v step with
      | none => simp [step,hk] at hr
      | some index =>
        simp [step,hk] at hr
        by_cases hu : (kid p v index).kind = 5
        · cases g with
          | zero => simp [hu, «$block_update_5$fuel»] at hr
          | succ z =>
            simp [hu, «$block_update_5$fuel»] at hr
            obtain ⟨_,hq⟩ := hr
            subst q
            exact extends_refl p
        · rcases g with _ | ⟨_ | z⟩
          all_goals try simp [hu, «$block_update_6$fuel», «$block_update_7$fuel»] at hr
          cases he : «update$fuel» (m := Option) z p (kid p v index) steps (pos+1) new with
          | none => simp [he] at hr
          | some pair =>
            obtain ⟨renewed,next⟩ := pair
            have hp := ih z (by omega) p next (kid p v index) new renewed steps (pos+1) he
            simp [he] at hr
            by_cases hn : renewed.kind = 5
            · cases z with
              | zero => simp [hn, «$block_update_9$fuel»] at hr
              | succ f =>
                simp [hn, «$block_update_9$fuel»] at hr
                obtain ⟨_,hq⟩ := hr
                subst q
                exact hp
            · rcases z with _ | ⟨_ | f⟩
              all_goals try simp [hn, «$block_update_10$fuel», «$block_update_11$fuel»] at hr
              exact extends_trans hp (actual_row_loop_extends f 0 v.width index next.pending_kids.size.toUInt64 renewed v next q result hr)
#print axioms actual_update_extends

theorem actual_update_old_path (fuel projectFuel : Nat) (p q : Prover)
    (v root new result : Val) (steps prior : Array Step) (pos : UInt64)
    (h : «update$fuel» (m := Option) fuel p v steps pos new = some (result,q))
    (hp : PoolValid p) (hr : RowValid p root) :
    «project$fuel» (m := Option) projectFuel q root prior =
    «project$fuel» (m := Option) projectFuel p root prior := by
  exact prefix_path_stable p q root prior
    (actual_update_extends fuel p q v new result steps pos h) hp hr projectFuel
#print axioms actual_update_old_path
end Vesper
