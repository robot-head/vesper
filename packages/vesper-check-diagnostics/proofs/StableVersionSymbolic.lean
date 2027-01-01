import Core
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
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

theorem old_kid_stable (p : Prover) (mark : UInt64) (v : Val) (index : UInt64)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hi : (v.at + index).toNat < p.kids.size) :
    kid (make_product p mark).2 v index = kid p v index := by
  rw [product_publish p mark hn hw hk]
  have hi' : (v.at.toNat + index.toNat) % 18446744073709551616 < p.kids.size := by simpa using hi
  simp [kid, Array.getElem?_append_left hi']
#print axioms old_kid_stable
theorem old_label_stable (p : Prover) (mark : UInt64) (i : Nat)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hi : i < p.labels.size) :
    (make_product p mark).2.labels[i]? = p.labels[i]? := by
  rw [product_publish p mark hn hw hk]
  exact Array.getElem?_append_left hi
#print axioms old_label_stable

theorem old_named_scan (p q : Prover) (step : Step) (v : Val) (bound : UInt64)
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
#print axioms old_named_scan
theorem old_index_stable (p : Prover) (mark : UInt64) (v : Val) (step : Step)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hr : ∀ i : UInt64, i < v.width → (v.at+i).toNat < p.labels.size) (fuel : Nat) :
    «kid_index$fuel» (m := Option) fuel (make_product p mark).2 v step =
    «kid_index$fuel» (m := Option) fuel p v step := by
  have hs := old_named_scan (make_product p mark).2 p step v v.width
    (fun i hi => old_label_stable p mark (v.at+i).toNat hn hw hk (hr i hi))
  have hz : v.width ≠ 0 →
    (make_product p mark).2.labels[v.at.toNat]? = p.labels[v.at.toNat]? := by
    intro h
    have h0 : (0 : UInt64) < v.width := by
      exact UInt64.pos_iff_ne_zero.mpr h
    exact old_label_stable p mark v.at.toNat hn hw hk (by simpa using hr 0 h0)
  rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩
  all_goals by_cases hwidth : v.width = 0
  all_goals try simp [hwidth] at hs
  all_goals simp [«kid_index$fuel», hs, hwidth, hz]
#print axioms old_index_stable
def RowValid (p : Prover) (v : Val) : Prop :=
  v.kind = 7 → ∀ i : UInt64, i < v.width →
    (v.at+i).toNat < p.kids.size ∧ (v.at+i).toNat < p.labels.size

def PoolValid (p : Prover) : Prop :=
  ∀ i : Nat, ∀ v : Val, p.kids[i]? = some v → RowValid p v

theorem old_index_valid (p : Prover) (mark : UInt64) (v : Val) (step : Step)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hr : RowValid p v) (fuel : Nat) :
    «kid_index$fuel» (m := Option) fuel (make_product p mark).2 v step =
    «kid_index$fuel» (m := Option) fuel p v step := by
  by_cases h : v.kind = 7
  · exact old_index_stable p mark v step hn hw hk (fun i hi => (hr h i hi).2) fuel
  · rcases fuel with _ | ⟨_ | ⟨_ | f⟩⟩
    all_goals simp [«kid_index$fuel», h]
#print axioms old_index_valid

theorem old_kid_valid (p : Prover) (mark : UInt64) (v : Val) (index : UInt64)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hr : RowValid p v) :
    kid (make_product p mark).2 v index = kid p v index := by
  by_cases h : v.kind = 7
  · by_cases hi : index < v.width
    · exact old_kid_stable p mark v index hn hw hk (hr h index hi).1
    · have hle : v.width ≤ index := UInt64.not_lt.mp hi
      simp [kid,h,hle]
  · simp [kid,h]
#print axioms old_kid_valid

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
theorem old_project_loop (p : Prover) (mark : UInt64) (steps : Array Step) (bound : UInt64)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hp : PoolValid p) :
    ∀ fuel : Nat, ∀ i : UInt64, ∀ v : Val, RowValid p v →
      «$block_project_1$fuel» (m := Option) fuel i bound v (make_product p mark).2 steps =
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
          have he := old_index_valid p mark v
            («Option::unwrap_or» steps[i.toNat]? ⟨none, 0⟩) hn hw hk hr g
          simp [«$block_project_1$fuel», hi, «$block_project_2$fuel», he]
          have hkid := old_kid_valid p mark v
          cases hz : «kid_index$fuel» (m := Option) g p v («Option::unwrap_or» steps[i.toNat]? ⟨none, 0⟩) with
          | none => simp
          | some index =>
            simp [hkid index hn hw hk hr]
            cases g with
            | zero => rfl
            | succ z =>
              simp [«$block_project_4$fuel»]
              exact ih z (by omega) (i+1) (kid p v index) (kid_valid p v index hp)
      · cases f <;> simp [«$block_project_1$fuel», hi, «$block_project_3$fuel»]
#print axioms old_project_loop

theorem old_path_stable (p : Prover) (mark : UInt64) (v : Val) (steps : Array Step)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hp : PoolValid p) (hr : RowValid p v) (fuel : Nat) :
    «project$fuel» (m := Option) fuel (make_product p mark).2 v steps =
    «project$fuel» (m := Option) fuel p v steps := by
  have hloop := old_project_loop p mark steps steps.size.toUInt64 hn hw hk hp
  rcases fuel with _ | ⟨_ | f⟩
  all_goals simp [«project$fuel», hloop, hr]
#print axioms old_path_stable
theorem actual_version_exact (v w : Val) :
    update_same_version v.kind v.width v.at w.kind w.width w.at = true ↔ v = w := by
  cases v
  cases w
  simp [update_same_version]
  split <;> simp_all
  split <;> simp_all
#print axioms actual_version_exact

theorem old_path_version (p : Prover) (mark : UInt64) (v : Val) (steps : Array Step)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536)
    (hp : PoolValid p) (hr : RowValid p v) (fuel : Nat) (saved : Val)
    (hv : «project$fuel» (m := Option) fuel p v steps = some saved) :
    ∃ current : Val,
      «project$fuel» (m := Option) fuel (make_product p mark).2 v steps = some current ∧
      update_same_version saved.kind saved.width saved.at current.kind current.width current.at = true := by
  refine ⟨saved, ?_, (actual_version_exact saved saved).mpr rfl⟩
  rw [old_path_stable p mark v steps hn hw hk hp hr fuel, hv]
#print axioms old_path_version
end Vesper
