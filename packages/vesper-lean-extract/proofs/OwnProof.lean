import OwnExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def held (x : Option UInt8) : Bool := x != some 0 && x != some 3

def rangeFull (bits : Array UInt8) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => held bits[i]? && rangeFull bits n (i+1)

theorem inner_full_or_tail (n extra budget : Nat) (i last row outerBound : UInt64)
    (t : Layout) (w : Writes) (tail : Bool)
    (hr : i.toNat+n = last.toNat)
    (hc : ∀ fuel, budget ≤ fuel →
      «$block_owns_linear_1$fuel» (m := Option) fuel (row+1) outerBound t w = some tail) :
    «$block_owns_linear_7$fuel» (m := Option) (extra+11+7*n+budget) row i last outerBound true t w =
      some (rangeFull w.initialized n i.toNat || tail) := by
  induction n generalizing i with
  | zero =>
    have h : ¬ i < last := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+11+7*0+budget = (extra+budget)+11 by omega]
    simp [«$block_owns_linear_7$fuel», h, «$block_owns_linear_9$fuel», «$block_owns_linear_18$fuel», rangeFull]
  | succ n ih =>
    have h : i < last := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := last.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [show extra+11+7*(n+1)+budget = (extra+11+7*n+budget)+7 by omega]
    simp only [«$block_owns_linear_7$fuel», h, decide_true, ite_true, «$block_owns_linear_8$fuel», rangeFull, held]
    by_cases h0 : w.initialized[i.toNat]? = some 0
    · simp [h0, «$block_owns_linear_10$fuel», «$block_owns_linear_12$fuel», «$block_owns_linear_13$fuel»,
        «$block_owns_linear_9$fuel», «$block_owns_linear_19$fuel»]
      rw [show extra+11+7*n+budget = (extra+8+7*n+budget)+3 by omega]
      simp [«$block_owns_linear_20$fuel», «$block_owns_linear_4$fuel», «$block_owns_linear_22$fuel», hc (extra+8+7*n+budget) (by omega)]
    · by_cases h3 : w.initialized[i.toNat]? = some 3
      · simp [h3, «$block_owns_linear_11$fuel», «$block_owns_linear_12$fuel», «$block_owns_linear_13$fuel»,
          «$block_owns_linear_9$fuel», «$block_owns_linear_19$fuel»]
        rw [show extra+11+7*n+budget = (extra+8+7*n+budget)+3 by omega]
        simp [«$block_owns_linear_20$fuel», «$block_owns_linear_4$fuel», «$block_owns_linear_22$fuel», hc (extra+8+7*n+budget) (by omega)]
      · simp [h0, h3, «$block_owns_linear_11$fuel», «$block_owns_linear_12$fuel», «$block_owns_linear_14$fuel»,
          «$block_owns_linear_15$fuel», «$block_owns_linear_17$fuel», ih (i+1) (by omega), hi]
        rw [bne_iff_ne.mpr h0, bne_iff_ne.mpr h3]
        rfl

#print axioms inner_full_or_tail
def nodeFull (t : Layout) (w : Writes) (node : UInt64) : Bool :=
  let first := (t.first[node.toNat]?).getD 0
  let last := (t.limit[node.toNat]?).getD 0
  rangeFull w.initialized (last.toNat-first.toNat) first.toNat

def outerModel (t : Layout) (w : Writes) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, row => nodeFull t w ((t.linear[row]?).getD 0) || outerModel t w n (row+1)

def validRows (t : Layout) (w : Writes) (row n : Nat) : Prop :=
  ∀ j, row ≤ j → j < row+n →
    ∃ node first last : UInt64,
      t.linear[j]? = some node ∧ t.first[node.toNat]? = some first ∧
      t.limit[node.toNat]? = some last ∧ first.toNat ≤ last.toNat ∧ last.toNat ≤ w.initialized.size

def outerBudget (w : Writes) (n : Nat) : Nat := 2 + (14+7*w.initialized.size)*n

theorem outer_loop (n fuel : Nat) (row outerBound : UInt64) (t : Layout) (w : Writes)
    (hr : row.toNat+n = outerBound.toNat)
    (hv : validRows t w row.toNat n)
    (hf : outerBudget w n ≤ fuel) :
    «$block_owns_linear_1$fuel» (m := Option) fuel row outerBound t w =
      some (outerModel t w n row.toNat) := by
  induction n generalizing row fuel with
  | zero =>
    have h : ¬ row < outerBound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have he : fuel = (fuel-2)+2 := by simp [outerBudget] at hf; omega
    rw [he]
    simp [«$block_owns_linear_1$fuel», h, «$block_owns_linear_3$fuel», outerModel]
  | succ n ih =>
    have h : row < outerBound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (row+1).toNat = row.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := outerBound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    obtain ⟨node,first,last,hn,hs,hl,horder,hsize⟩ := hv row.toNat (by omega) (by omega)
    let k := last.toNat-first.toNat
    have hk : first.toNat+k = last.toNat := by dsimp [k]; omega
    have hk' : k ≤ w.initialized.size := by dsimp [k]; omega
    have hrest : outerBudget w n + 14 + 7*k ≤ fuel := by
      simp only [outerBudget, Nat.mul_succ] at hf ⊢
      omega
    let extra := fuel - (outerBudget w n + 14 + 7*k)
    have he : fuel = (extra+11+7*k+outerBudget w n)+3 := by dsimp [extra]; omega
    have hc : ∀ f, outerBudget w n ≤ f →
        «$block_owns_linear_1$fuel» (m := Option) f (row+1) outerBound t w =
          some (outerModel t w n (row.toNat+1)) := by
      intro f hfb
      rw [ih f (row+1) (by omega) (fun j hj hj' => hv j (by omega) (by omega)) hfb, hi]
    rw [he]
    simp only [«$block_owns_linear_1$fuel», h, decide_true, ite_true, «$block_owns_linear_2$fuel», hn,
      «$block_owns_linear_5$fuel», hs, hl, «Option::unwrap_or», outerModel, nodeFull, Option.getD_some]
    exact inner_full_or_tail k extra (outerBudget w n) first last row outerBound t w
      (outerModel t w n (row.toNat+1)) hk hc

theorem owns_entry (extra : Nat) (t : Layout) (w : Writes)
    (hs : t.linear.size < 18446744073709551616)
    (hv : validRows t w 0 t.linear.size) :
    «owns_linear$fuel» (m := Option) (extra+outerBudget w t.linear.size+2) t w =
      some (outerModel t w t.linear.size 0) := by
  simp only [«owns_linear$fuel», «$block_owns_linear_0$fuel»]
  exact outer_loop t.linear.size (extra+outerBudget w t.linear.size) 0 t.linear.size.toUInt64 t w
    (by change 0 + t.linear.size = t.linear.size % 18446744073709551616; rw [Nat.zero_add, Nat.mod_eq_of_lt hs])
    hv (by omega)

#print axioms outer_loop
#print axioms owns_entry

theorem range_full_iff (bits : Array UInt8) (n i : Nat) :
    rangeFull bits n i = true ↔
      ∀ j, i ≤ j → j < i+n → bits[j]? ≠ some 0 ∧ bits[j]? ≠ some 3 := by
  induction n generalizing i with
  | zero => simp [rangeFull]; omega
  | succ n ih =>
    simp only [rangeFull, Bool.and_eq_true, held, bne_iff_ne, ih]
    constructor
    · rintro ⟨⟨h0,h3⟩,htail⟩ j hj hb
      by_cases he : j = i
      · simpa [he] using And.intro h0 h3
      · exact htail j (by omega) (by omega)
    · intro h
      exact ⟨h i (by omega) (by omega), fun j hj hb => h j (by omega) (by omega)⟩

theorem outer_iff (t : Layout) (w : Writes) (n row : Nat)
    (hv : validRows t w row n) :
    outerModel t w n row = true ↔
      ∃ j node first last, row ≤ j ∧ j < row+n ∧
        t.linear[j]? = some node ∧ t.first[node.toNat]? = some first ∧ t.limit[node.toNat]? = some last ∧
        (∀ leaf, first.toNat ≤ leaf → leaf < last.toNat →
          w.initialized[leaf]? ≠ some 0 ∧ w.initialized[leaf]? ≠ some 3) := by
  induction n generalizing row with
  | zero => simp [outerModel]; intro j h1 h2; omega
  | succ n ih =>
    obtain ⟨node,first,last,hn,hs,hl,horder,hsize⟩ := hv row (by omega) (by omega)
    have hv' : validRows t w (row+1) n := fun j h1 h2 => hv j (by omega) (by omega)
    have hspan : first.toNat+(last.toNat-first.toNat)=last.toNat := by omega
    simp only [outerModel, nodeFull, hn, hs, hl, Option.getD_some, Bool.or_eq_true, range_full_iff, hspan, ih (row+1) hv']
    constructor
    · rintro (h|⟨j,node',first',last',h1,h2,h3,h4,h5,h6⟩)
      · exact ⟨row,node,first,last,by omega,by omega,hn,hs,hl,h⟩
      · exact ⟨j,node',first',last',by omega,by omega,h3,h4,h5,h6⟩
    · rintro ⟨j,node',first',last',h1,h2,h3,h4,h5,h6⟩
      by_cases he : j=row
      · subst j
        have en : node' = node := Option.some.inj (h3.symm.trans hn)
        subst node'
        have ef : first' = first := Option.some.inj (h4.symm.trans hs)
        have el : last' = last := Option.some.inj (h5.symm.trans hl)
        subst first'; subst last'
        exact Or.inl h6
      · exact Or.inr ⟨j,node',first',last',by omega,by omega,h3,h4,h5,h6⟩

theorem owns_entry_iff (extra : Nat) (t : Layout) (w : Writes)
    (hs : t.linear.size < 18446744073709551616)
    (hv : validRows t w 0 t.linear.size) :
    «owns_linear$fuel» (m := Option) (extra+outerBudget w t.linear.size+2) t w = some true ↔
      ∃ j node first last, j < t.linear.size ∧
        t.linear[j]? = some node ∧ t.first[node.toNat]? = some first ∧ t.limit[node.toNat]? = some last ∧
        (∀ leaf, first.toNat ≤ leaf → leaf < last.toNat →
          w.initialized[leaf]? ≠ some 0 ∧ w.initialized[leaf]? ≠ some 3) := by
  rw [owns_entry extra t w hs hv]
  simpa using outer_iff t w t.linear.size 0 hv

#print axioms range_full_iff
#print axioms outer_iff
#print axioms owns_entry_iff

def sampleLayout (first limit linear : Array UInt64) : Layout :=
  ⟨false,false,none,true,0,0,0,#[],#[],first,limit,linear,0,#[],#[]⟩

def sampleWrites (bits : Array UInt8) : Writes :=
  ⟨#[],bits,#[],#[],0,0,0,0,#[],#[],#[],0,#[],#[]⟩

def observe (first limit linear : Array UInt64) (bits : Array UInt8) : Option Bool :=
  «owns_linear$fuel» (m := Option) 200 (sampleLayout first limit linear) (sampleWrites bits)

theorem no_nodes : observe #[] #[] #[] #[] = some false := by decide
theorem all_written : observe #[0] #[2] #[0] #[1,1] = some true := by decide
theorem maybe_owns : observe #[0] #[2] #[0] #[1,2] = some true := by decide
theorem foreign_not_owned : observe #[0] #[2] #[0] #[1,3] = some false := by decide
theorem zero_not_owned : observe #[0] #[2] #[0] #[1,0] = some false := by decide
theorem later_owner : observe #[0,2] #[2,4] #[0,1] #[1,0,2,1] = some true := by decide
theorem no_full_owner : observe #[0,2] #[2,4] #[0,1] #[1,0,2,3] = some false := by decide
theorem earlier_owner : observe #[0,2] #[2,4] #[0,1] #[2,1,0,3] = some true := by decide
theorem empty_interval : observe #[1] #[1] #[0] #[0] = some true := by decide
theorem subset_ignored : observe #[0,1] #[1,2] #[1] #[1,3] = some false := by decide
#print axioms no_nodes
#print axioms all_written
#print axioms maybe_owns
#print axioms foreign_not_owned
#print axioms zero_not_owned
#print axioms later_owner
#print axioms no_full_owner
#print axioms earlier_owner
#print axioms empty_interval
#print axioms subset_ignored

end Vesper

