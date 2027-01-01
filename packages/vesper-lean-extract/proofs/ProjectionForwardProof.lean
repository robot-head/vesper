import ProjectionForwardExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def buildPath (proj : Projections) (p : ProjPath) : Nat → UInt64 → Array UInt32 → Array UInt32
  | 0, _, a => a
  | n+1, i, a => buildPath proj p n (i+1) (a.push (u32_at proj.syms (p.at+i)))

def pathModel (proj : Projections) (pi k : UInt64) : Array UInt32 :=
  let p := path_at proj pi k
  buildPath proj p p.len.toNat 0 #[]

theorem build_size (proj : Projections) (p : ProjPath) (n : Nat) (i : UInt64) (a : Array UInt32) :
    (buildPath proj p n i a).size = a.size+n := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih => simp [buildPath,ih]; omega

theorem path_loop (n extra : Nat) (i bound : UInt64) (p : ProjPath) (a : Array UInt32) (proj : Projections)
    (hr : i.toNat+n=bound.toNat) :
    «$block_declared_path_1$fuel» (m := Option) (extra+2+3*n) i bound p a proj =
      some (buildPath proj p n i a) := by
  induction n generalizing i a with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_declared_path_1$fuel», h, «$block_declared_path_3$fuel», buildPath]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show extra+2+3*(n+1) = (extra+2+3*n)+3 by omega]
    simp [«$block_declared_path_1$fuel»,h,«$block_declared_path_2$fuel»,«$block_declared_path_4$fuel»,ih (i+1) _ hi,buildPath]

theorem path_entry (fuel : Nat) (proj : Projections) (pi k : UInt64)
    (hf : 4+3*(path_at proj pi k).len.toNat ≤ fuel) :
    «declared_path$fuel» (m := Option) fuel proj pi k = some (pathModel proj pi k) := by
  let n := (path_at proj pi k).len.toNat
  let extra := fuel-(4+3*n)
  rw [show fuel = (extra+2+3*n)+2 by dsimp [extra,n]; omega]
  simp only [«declared_path$fuel», «$block_declared_path_0$fuel», pathModel]
  exact path_loop n extra 0 (path_at proj pi k).len (path_at proj pi k) #[] proj (by simp [n])

def equalFields (a b : Array UInt32) : Nat → UInt64 → Bool
  | 0, _ => true
  | n+1, i => (u32_at a i == u32_at b i) && equalFields a b n (i+1)

def overlapModel (a b : Array UInt32) : Bool :=
  let bound := if a.size.toUInt64 < b.size.toUInt64 then a.size.toUInt64 else b.size.toUInt64
  equalFields a b bound.toNat 0

theorem overlap_loop (n extra : Nat) (i bound : UInt64) (a b : Array UInt32)
    (hr : i.toNat+n=bound.toNat) :
    «$block_overlaps_4$fuel» (m := Option) (extra+2+5*n) i bound a b =
      some (equalFields a b n i) := by
  induction n generalizing i with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_overlaps_4$fuel»,h,«$block_overlaps_6$fuel»,equalFields]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show extra+2+5*(n+1) = (extra+2+5*n)+5 by omega]
    by_cases he : u32_at a i = u32_at b i
    · simp [«$block_overlaps_4$fuel»,h,«$block_overlaps_5$fuel»,he,«$block_overlaps_8$fuel»,«$block_overlaps_9$fuel»,«$block_overlaps_11$fuel»,ih (i+1) hi,equalFields]
    · simp [«$block_overlaps_4$fuel»,h,«$block_overlaps_5$fuel»,he,«$block_overlaps_7$fuel»,equalFields]

theorem overlap_entry (fuel : Nat) (a b : Array UInt32)
    (hf : 6+5*a.size.toUInt64.toNat ≤ fuel) :
    «overlaps$fuel» (m := Option) fuel a b = some (overlapModel a b) := by
  by_cases h : a.size.toUInt64 < b.size.toUInt64
  · let n := a.size.toUInt64.toNat
    let extra := fuel-(6+5*n)
    rw [show fuel = (extra+2+5*n)+4 by dsimp [extra,n]; omega]
    simp only [«overlaps$fuel»,«$block_overlaps_0$fuel»,h,decide_true,ite_true,
      «$block_overlaps_1$fuel»,«$block_overlaps_3$fuel»,overlapModel]
    exact overlap_loop n extra 0 a.size.toUInt64 a b (by simp [n])
  · let n := b.size.toUInt64.toNat
    have hb : n ≤ a.size.toUInt64.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at h
      dsimp [n]; omega
    let extra := fuel-(6+5*n)
    rw [show fuel = (extra+2+5*n)+4 by dsimp [extra]; omega]
    simp only [«overlaps$fuel»,«$block_overlaps_0$fuel»,h,decide_false,Bool.false_eq_true,ite_false,
      «$block_overlaps_2$fuel»,«$block_overlaps_3$fuel»,overlapModel]
    exact overlap_loop n extra 0 b.size.toUInt64 a b (by simp [n])

#print axioms build_size
#print axioms path_loop
#print axioms path_entry
#print axioms overlap_loop
#print axioms overlap_entry
theorem path_model_size (proj : Projections) (pi k : UInt64) :
    (pathModel proj pi k).size = (path_at proj pi k).len.toNat := by
  simp [pathModel,build_size]

def coversOne (path chain : Array UInt32) : Bool :=
  decide (path.size.toUInt64 ≤ chain.size.toUInt64) && overlapModel path chain

def coverModel (proj : Projections) (pi : UInt64) (chain : Array UInt32) : Nat → UInt64 → Bool
  | 0, _ => false
  | n+1, i => coversOne (pathModel proj pi i) chain || coverModel proj pi chain n (i+1)

def rowBound (proj : Projections) (pi : UInt64) (limit : Nat) : Prop :=
  ∀ j : UInt64, j < path_count proj pi → (path_at proj pi j).len.toNat ≤ limit

def coverBudget (limit n : Nat) : Nat := 9+5*limit+7*n

theorem cover_loop (n extra limit : Nat) (i bound pi : UInt64) (proj : Projections) (chain : Array UInt32)
    (hr : i.toNat+n = bound.toNat) (hb : bound = path_count proj pi) (hl : rowBound proj pi limit) :
    «$block_covers_use_1$fuel» (m := Option) (extra+coverBudget limit n) i bound chain pi proj =
      some (coverModel proj pi chain n i) := by
  induction n generalizing i with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+coverBudget limit 0 = (extra+5*limit)+9 by simp [coverBudget]; omega]
    simp [«$block_covers_use_1$fuel»,h,«$block_covers_use_3$fuel»,coverModel]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hlen := hl i (hb ▸ h)
    have hp : (pathModel proj pi i).size.toUInt64.toNat ≤ limit := by
      rw [path_model_size]
      exact Nat.le_trans (Nat.mod_le _ _) hlen
    rw [show extra+coverBudget limit (n+1) = (extra+coverBudget limit n)+7 by simp [coverBudget]; omega]
    simp only [«$block_covers_use_1$fuel»,h,decide_true,ite_true,«$block_covers_use_2$fuel»,coverModel,coversOne]
    rw [path_entry (extra+coverBudget limit n+5) proj pi i (by simp [coverBudget]; omega)]
    simp only [Bind.bind, Option.bind]
    by_cases hle : (pathModel proj pi i).size.toUInt64 ≤ chain.size.toUInt64
    · simp only [hle,decide_true,ite_true, Bool.true_and, «$block_covers_use_4$fuel»]
      have ho : 6+5*(pathModel proj pi i).size.toUInt64.toNat ≤ extra+coverBudget limit n+4 := by unfold coverBudget; omega
      rw [overlap_entry (extra+coverBudget limit n+4) (pathModel proj pi i) chain ho]
      simp only [Bind.bind, Option.bind]
      cases hov : overlapModel (pathModel proj pi i) chain <;>
        simp [«$block_covers_use_6$fuel»,«$block_covers_use_7$fuel»,«$block_covers_use_8$fuel»,
          «$block_covers_use_9$fuel»,«$block_covers_use_11$fuel»,ih (i+1) hi]
    · simp [hle,«$block_covers_use_5$fuel»,«$block_covers_use_6$fuel»,«$block_covers_use_8$fuel»,
        «$block_covers_use_9$fuel»,«$block_covers_use_11$fuel»,ih (i+1) hi]

theorem cover_entry (fuel limit : Nat) (proj : Projections) (pi : UInt64) (chain : Array UInt32)
    (hl : rowBound proj pi limit) (hf : 2+coverBudget limit (path_count proj pi).toNat ≤ fuel) :
    «covers_use$fuel» (m := Option) fuel proj pi chain =
      some (coverModel proj pi chain (path_count proj pi).toNat 0) := by
  let extra := fuel-(2+coverBudget limit (path_count proj pi).toNat)
  rw [show fuel = (extra+coverBudget limit (path_count proj pi).toNat)+2 by dsimp [extra]; omega]
  simp only [«covers_use$fuel»,«$block_covers_use_0$fuel»]
  exact cover_loop (path_count proj pi).toNat extra limit 0 (path_count proj pi) pi proj chain (by simp) rfl hl

#print axioms path_model_size
#print axioms cover_loop
#print axioms cover_entry

def forwardModel (proj : Projections) (pi selected : UInt64) (base : Array UInt32) : Nat → UInt64 → Bool
  | 0, _ => true
  | n+1, i =>
    coverModel proj pi (base ++ pathModel proj selected i) (path_count proj pi).toNat 0 &&
      forwardModel proj pi selected base n (i+1)

def forwardBudget (proj : Projections) (pi : UInt64) (limit n : Nat) : Nat :=
  4+coverBudget limit (path_count proj pi).toNat+5*n

theorem forward_loop (n extra limit : Nat) (i bound pi selected : UInt64)
    (proj : Projections) (base chain : Array UInt32)
    (hr : i.toNat+n=bound.toNat) (hb : bound = path_count proj selected)
    (hp : rowBound proj pi limit) (hs : rowBound proj selected limit) :
    «$block_forwarded_within_8$fuel» (m := Option) (extra+forwardBudget proj pi limit n)
      i bound chain base pi proj selected =
      some (forwardModel proj pi selected base n i) := by
  induction n generalizing i chain with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+forwardBudget proj pi limit 0 = (extra+coverBudget limit (path_count proj pi).toNat)+4 by simp [forwardBudget]; omega]
    simp [«$block_forwarded_within_8$fuel»,h,«$block_forwarded_within_10$fuel»,forwardModel]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hlen := hs i (hb ▸ h)
    rw [show extra+forwardBudget proj pi limit (n+1) = (extra+forwardBudget proj pi limit n)+5 by simp [forwardBudget]; omega]
    simp only [«$block_forwarded_within_8$fuel»,h,decide_true,ite_true,«$block_forwarded_within_9$fuel»,forwardModel]
    rw [path_entry (extra+forwardBudget proj pi limit n+3) proj selected i (by unfold forwardBudget coverBudget; omega)]
    simp only [Bind.bind,Option.bind,Array.emptyWithCapacity_eq]
    rw [show (#[] : Array UInt32).append base = base by exact Array.empty_append]
    rw [show base.append (pathModel proj selected i) = base ++ pathModel proj selected i by rfl]
    rw [cover_entry (extra+forwardBudget proj pi limit n+3) limit proj pi (base ++ pathModel proj selected i) hp
      (by unfold forwardBudget; omega)]
    cases hc : coverModel proj pi (base ++ pathModel proj selected i) (path_count proj pi).toNat 0 <;>
      simp [«$block_forwarded_within_11$fuel»,«$block_forwarded_within_12$fuel»,«$block_forwarded_within_13$fuel»,
        «$block_forwarded_within_15$fuel»,ih (i+1) _ hi]

def forwardResult (proj : Projections) (pi selected : UInt64) (base : Array UInt32) : Bool :=
  if selected = 18446744073709551615 ∨ path_count proj selected = 0 then false
  else forwardModel proj pi selected base (path_count proj selected).toNat 0

theorem forward_entry (extra limit : Nat) (proj : Projections) (pi selected : UInt64) (base : Array UInt32)
    (hp : rowBound proj pi limit) (hs : rowBound proj selected limit) :
    «forwarded_within$fuel» (m := Option) (extra+forwardBudget proj pi limit (path_count proj selected).toNat+6)
      proj pi base selected = some (forwardResult proj pi selected base) := by
  simp only [«forwarded_within$fuel»,«$block_forwarded_within_0$fuel»,forwardResult]
  by_cases h : selected = 18446744073709551615
  · simp [h,«$block_forwarded_within_1$fuel»,«$block_forwarded_within_3$fuel»,«$block_forwarded_within_4$fuel»]
  · by_cases hz : path_count proj selected = 0
    · simp [h,hz,«$block_forwarded_within_2$fuel»,«$block_forwarded_within_3$fuel»,«$block_forwarded_within_4$fuel»]
    · simp only [h,hz, false_or, ite_false, beq_iff_eq,
        «$block_forwarded_within_2$fuel»,«$block_forwarded_within_3$fuel»,«$block_forwarded_within_5$fuel»,
        «$block_forwarded_within_6$fuel»]
      exact forward_loop (path_count proj selected).toNat extra limit 0 (path_count proj selected) pi selected proj base #[] (by simp) rfl hp hs

#print axioms forward_loop
#print axioms forward_entry

theorem equal_fields_iff (a b : Array UInt32) (n : Nat) (i : UInt64) :
    equalFields a b n i = true ↔ ∀ j, j<n →
      u32_at a (i+UInt64.ofNat j) = u32_at b (i+UInt64.ofNat j) := by
  induction n generalizing i with
  | zero => simp [equalFields]
  | succ n ih =>
    simp only [equalFields,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨h,ht⟩ j hj
      cases j with
      | zero => simpa using h
      | succ j => simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using ht j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using h (j+1) (by omega)

theorem covers_one_prefix (a b : Array UInt32)
    (ha : a.size < 18446744073709551616) (hb : b.size < 18446744073709551616) :
    coversOne a b = true ↔
      a.size ≤ b.size ∧ ∀ j, j<a.size → u32_at a (UInt64.ofNat j) = u32_at b (UInt64.ofNat j) := by
  have h1 : a.size.toUInt64.toNat = a.size := by
    change a.size % 18446744073709551616 = a.size; exact Nat.mod_eq_of_lt ha
  have h2 : b.size.toUInt64.toNat = b.size := by
    change b.size % 18446744073709551616 = b.size; exact Nat.mod_eq_of_lt hb
  simp only [coversOne, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,h1,h2]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    by_cases hl : a.size.toUInt64 < b.size.toUInt64
    · simpa [overlapModel,hl,equal_fields_iff,h1] using hp
    · have he : a.size=b.size := by rw [UInt64.lt_iff_toNat_lt,h1,h2] at hl; omega
      simpa [overlapModel,hl,equal_fields_iff,h2,he] using hp
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    by_cases hl : a.size.toUInt64 < b.size.toUInt64
    · simpa [overlapModel,hl,equal_fields_iff,h1] using hp
    · have he : a.size=b.size := by rw [UInt64.lt_iff_toNat_lt,h1,h2] at hl; omega
      simpa [overlapModel,hl,equal_fields_iff,h2,he] using hp

theorem cover_exists (proj : Projections) (pi : UInt64) (chain : Array UInt32) (n : Nat) (i : UInt64) :
    coverModel proj pi chain n i = true ↔
      ∃ j, j<n ∧ coversOne (pathModel proj pi (i+UInt64.ofNat j)) chain = true := by
  induction n generalizing i with
  | zero => simp [coverModel]
  | succ n ih =>
    simp only [coverModel,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨0,by omega,by simpa using h⟩
      · exact ⟨j+1,by omega,by simpa [UInt64.add_assoc,UInt64.add_comm] using h⟩
    · rintro ⟨j,hj,h⟩
      cases j with
      | zero => exact Or.inl (by simpa using h)
      | succ j => exact Or.inr ⟨j,by omega,by simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using h⟩

theorem forward_all (proj : Projections) (pi selected : UInt64) (base : Array UInt32) (n : Nat) (i : UInt64) :
    forwardModel proj pi selected base n i = true ↔
      ∀ j, j<n → coverModel proj pi (base ++ pathModel proj selected (i+UInt64.ofNat j))
        (path_count proj pi).toNat 0 = true := by
  induction n generalizing i with
  | zero => simp [forwardModel]
  | succ n ih =>
    simp only [forwardModel,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,ht⟩ j hj
      cases j with
      | zero => simpa using h
      | succ j => simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using ht j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using h (j+1) (by omega)

theorem forward_entry_all (extra limit : Nat) (proj : Projections) (pi selected : UInt64) (base : Array UInt32)
    (hp : rowBound proj pi limit) (hs : rowBound proj selected limit) :
    «forwarded_within$fuel» (m := Option) (extra+forwardBudget proj pi limit (path_count proj selected).toNat+6)
      proj pi base selected = some true ↔
      selected ≠ 18446744073709551615 ∧ path_count proj selected ≠ 0 ∧
      (∀ j, j<(path_count proj selected).toNat → ∃ k, k<(path_count proj pi).toNat ∧
        coversOne (pathModel proj pi (UInt64.ofNat k)) (base ++ pathModel proj selected (UInt64.ofNat j)) = true) := by
  rw [forward_entry extra limit proj pi selected base hp hs]
  simp only [Option.some.injEq,forwardResult]
  by_cases h : selected = 18446744073709551615
  · simp [h]
  · by_cases hz : path_count proj selected = 0
    · simp [hz]
    · simp [h,hz,forward_all,cover_exists]

#print axioms equal_fields_iff
#print axioms covers_one_prefix
#print axioms cover_exists
#print axioms forward_all
#print axioms forward_entry_all

def both : Projections :=
  ⟨#[⟨0,0,0,2⟩,⟨0,0,2,2⟩], #[⟨0,2,1⟩,⟨2,2,1⟩,⟨4,1,1⟩,⟨5,1,1⟩], #[1,2,1,3,2,3], true,#[]⟩

def one : Projections :=
  ⟨#[⟨0,0,0,1⟩,⟨0,0,1,2⟩], #[⟨0,2,1⟩,⟨2,1,1⟩,⟨3,1,1⟩], #[1,2,2,3],true,#[]⟩

def shorter : Projections :=
  ⟨#[⟨0,0,0,1⟩,⟨0,0,1,2⟩], #[⟨0,1,1⟩,⟨1,1,1⟩,⟨2,1,1⟩], #[1,2,3],true,#[]⟩

def noCaller : Projections :=
  ⟨#[⟨0,0,0,0⟩,⟨0,0,0,1⟩], #[⟨0,1,1⟩], #[2],true,#[]⟩

def obs (proj : Projections) (pi : UInt64) (base : Array UInt32) (selected : UInt64) : Option Bool :=
  «forwarded_within$fuel» (m := Option) 300 proj pi base selected

theorem all_branches_covered : obs both 0 #[1] 1 = some true := by decide
theorem one_branch_not_covered : obs one 0 #[1] 1 = some false := by decide
theorem shorter_prefix_covers : obs shorter 0 #[1] 1 = some true := by decide
theorem wrong_base : obs both 0 #[9] 1 = some false := by decide
theorem empty_base : obs both 0 #[] 1 = some false := by decide
theorem sentinel_rejected : obs both 0 #[1] 18446744073709551615 = some false := by decide
theorem missing_selected : obs both 0 #[1] 2 = some false := by decide
theorem no_caller_paths : obs noCaller 0 #[1] 1 = some false := by decide
theorem equal_path_covers : «covers_use$fuel» (m := Option) 300 both 0 #[1,2] = some true := by decide
theorem caller_path_longer_rejects : «covers_use$fuel» (m := Option) 300 both 0 #[1] = some false := by decide
theorem declared_suffix : «declared_path$fuel» (m := Option) 300 both 1 1 = some #[3] := by decide
#print axioms all_branches_covered
#print axioms one_branch_not_covered
#print axioms shorter_prefix_covers
#print axioms wrong_base
#print axioms empty_base
#print axioms sentinel_rejected
#print axioms missing_selected
#print axioms no_caller_paths
#print axioms equal_path_covers
#print axioms caller_path_longer_rejects
#print axioms declared_suffix

end Vesper

