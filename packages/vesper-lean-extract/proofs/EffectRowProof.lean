import EffectRowExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def argsEqual (a b : Array UInt32) (first second : EffNode) : Nat → UInt64 → Bool
  | 0, _ => true
  | n+1, i => (u32_at a (add (w first.a) i) == u32_at b (add (w second.a) i)) &&
      argsEqual a b first second n (i+1)

def sameEff (a b : Array UInt32) (first second : EffNode) : Bool :=
  (first.label == second.label) && (first.name == second.name) && (first.n == second.n) &&
    argsEqual a b first second (w first.n).toNat 0

theorem node_loop (n extra : Nat) (i bound : UInt64) (first second : EffNode) (t : Types)
    (hr : i.toNat+n=bound.toNat) :
    «$block_same_node_11$fuel» (m := Option) (extra+2+5*n) i bound first second t =
      some (argsEqual t.items t.items first second n i) := by
  induction n generalizing i with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_same_node_11$fuel», h, «$block_same_node_13$fuel», argsEqual]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show extra+2+5*(n+1) = (extra+2+5*n)+5 by omega]
    by_cases he : u32_at t.items (add (w first.a) i) = u32_at t.items (add (w second.a) i)
    · simp [«$block_same_node_11$fuel», h, «$block_same_node_12$fuel», he,
        «$block_same_node_15$fuel»,«$block_same_node_16$fuel»,«$block_same_node_18$fuel», ih (i+1) hi,argsEqual]
    · simp [«$block_same_node_11$fuel», h, «$block_same_node_12$fuel», he,«$block_same_node_14$fuel»,argsEqual]

theorem node_entry (extra : Nat) (t : Types) (i j : UInt64) :
    «same_node$fuel» (m := Option) (extra+10+5*(w («Types::effect_at» t i).n).toNat) t i j =
      some (sameEff t.items t.items («Types::effect_at» t i) («Types::effect_at» t j)) := by
  let a := «Types::effect_at» t i
  let b := «Types::effect_at» t j
  rw [show extra+10+5*(w a.n).toNat = (extra+2+5*(w a.n).toNat)+8 by omega]
  simp only [«same_node$fuel»,«$block_same_node_0$fuel»,sameEff]
  by_cases hl : («Types::effect_at» t i).label = («Types::effect_at» t j).label
  · by_cases hn : («Types::effect_at» t i).name = («Types::effect_at» t j).name
    · by_cases hlen : («Types::effect_at» t i).n = («Types::effect_at» t j).n
      · simp [          hl,hn,hlen,«$block_same_node_2$fuel»,«$block_same_node_3$fuel»,«$block_same_node_5$fuel»,
          «$block_same_node_6$fuel»,«$block_same_node_8$fuel»,«$block_same_node_9$fuel»]
        dsimp [a]
        rw [hlen]
        exact node_loop (w («Types::effect_at» t j).n).toNat extra 0 (w («Types::effect_at» t j).n) («Types::effect_at» t i) («Types::effect_at» t j) t (by simp)
      · simp [          hl,hn,hlen,«$block_same_node_2$fuel»,«$block_same_node_3$fuel»,«$block_same_node_5$fuel»,
          «$block_same_node_6$fuel»,«$block_same_node_7$fuel»]
    · simp [        hl,hn,«$block_same_node_2$fuel»,«$block_same_node_3$fuel»,«$block_same_node_4$fuel»,
        «$block_same_node_6$fuel»,«$block_same_node_7$fuel»]
  · simp [      hl,«$block_same_node_1$fuel»,«$block_same_node_3$fuel»,«$block_same_node_4$fuel»,
      «$block_same_node_6$fuel»,«$block_same_node_7$fuel»]

theorem row_args_loop (n extra budget : Nat) (i bound rowi rowbound : UInt64)
    (row : RowNode) (first second : EffNode) (args : Array UInt32) (effs : Array EffNode) (t : Types)
    (tail : Bool) (hr : i.toNat+n=bound.toNat)
    (hc : ∀ fuel, budget ≤ fuel →
      «$block_Types::same_row_8$fuel» (m := Option) fuel (rowi+1) rowbound row args effs t = some tail) :
    «$block_Types::same_row_24$fuel» (m := Option) (extra+3+5*n+budget)
      rowi rowbound i bound row first second args effs t =
      some (argsEqual t.items args first second n i && tail) := by
  induction n generalizing i with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+3+5*0+budget = (extra+budget)+3 by omega]
    simp [«$block_Types::same_row_24$fuel»,h,«$block_Types::same_row_26$fuel»,«$block_Types::same_row_32$fuel»,argsEqual,
      hc (extra+budget) (by omega)]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show extra+3+5*(n+1)+budget = (extra+3+5*n+budget)+5 by omega]
    by_cases he : u32_at t.items (add (w first.a) i) = u32_at args (add (w second.a) i)
    · simp [«$block_Types::same_row_24$fuel»,h,«$block_Types::same_row_25$fuel»,he,
        «$block_Types::same_row_28$fuel»,«$block_Types::same_row_29$fuel»,«$block_Types::same_row_31$fuel»,ih (i+1) hi,argsEqual]
    · simp [«$block_Types::same_row_24$fuel»,h,«$block_Types::same_row_25$fuel»,he,«$block_Types::same_row_27$fuel»,argsEqual]

#print axioms node_loop
#print axioms node_entry
#print axioms row_args_loop
def storedEff (t : Types) (row : RowNode) (i : UInt64) : EffNode :=
  «Types::effect_at» t (add (w row.a) i)

def newEff (effs : Array EffNode) (i : UInt64) : EffNode := effs[i.toNat]?.getD ⟨0,0,0,0⟩

def rowModel (t : Types) (row : RowNode) (effs : Array EffNode) (args : Array UInt32) : Nat → UInt64 → Bool
  | 0, _ => true
  | n+1, i => sameEff t.items args (storedEff t row i) (newEff effs i) &&
        rowModel t row effs args n (i+1)

def rowArity (t : Types) (row : RowNode) (bound : UInt64) (limit : Nat) : Prop :=
  ∀ i : UInt64, i < bound → (w (storedEff t row i).n).toNat ≤ limit

def rowBudget (limit n : Nat) : Nat := 2+(13+5*limit)*n

theorem row_loop (n fuel limit : Nat) (i bound : UInt64) (t : Types) (row : RowNode)
    (effs : Array EffNode) (args : Array UInt32)
    (hr : i.toNat+n = bound.toNat) (hs : bound.toNat ≤ effs.size)
    (ha : rowArity t row bound limit) (hf : rowBudget limit n ≤ fuel) :
    «$block_Types::same_row_8$fuel» (m := Option) fuel i bound row args effs t =
      some (rowModel t row effs args n i) := by
  induction n generalizing i fuel with
  | zero =>
    have h : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have he : fuel = (fuel-2)+2 := by simp [rowBudget] at hf; omega
    rw [he]
    simp [«$block_Types::same_row_8$fuel»,h,«$block_Types::same_row_10$fuel»,rowModel]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hl := ha i h
    have heff : i.toNat < effs.size := by omega
    let a := storedEff t row i
    let b := effs[i.toNat]
    let k := (w a.n).toNat
    have hk : k ≤ limit := hl
    have hbase : rowBudget limit n + 13 + 5*k ≤ fuel := by
      simp only [rowBudget,Nat.mul_succ] at hf ⊢; omega
    let extra := fuel-(rowBudget limit n+13+5*k)
    have hc : ∀ f, rowBudget limit n ≤ f →
        «$block_Types::same_row_8$fuel» (m := Option) f (i+1) bound row args effs t =
          some (rowModel t row effs args n (i+1)) := by
      intro f hf'
      exact ih f (i+1) hi hf'
    rw [show fuel = (extra+3+5*k+rowBudget limit n)+10 by dsimp [extra]; omega]
    simp only [«$block_Types::same_row_8$fuel»,h,decide_true,ite_true,«$block_Types::same_row_9$fuel»,
      rowModel,newEff,Array.getElem?_eq_getElem heff,Option.getD_some,«$block_Types::same_row_12$fuel»,
      «$block_Types::same_row_11$fuel»]
    change _ = some (sameEff t.items args a b && _)
    by_cases hlabel : («Types::effect_at» t (add (w row.a) i)).label = effs[i.toNat].label
    · by_cases hname : («Types::effect_at» t (add (w row.a) i)).name = effs[i.toNat].name
      · by_cases hn : («Types::effect_at» t (add (w row.a) i)).n = effs[i.toNat].n
        · simp [a,b,storedEff, hlabel,hname,hn,«$block_Types::same_row_15$fuel»,«$block_Types::same_row_16$fuel»,
            «$block_Types::same_row_18$fuel»,«$block_Types::same_row_19$fuel»,«$block_Types::same_row_21$fuel»,
            «$block_Types::same_row_22$fuel»,sameEff]
          simpa [a,b,k,storedEff,hn] using row_args_loop k extra (rowBudget limit n) 0 (w a.n) i bound row a b args effs t
            (rowModel t row effs args n (i+1)) (by simp [k]) hc
        · simp [a,b,storedEff, hlabel,hname,hn,«$block_Types::same_row_15$fuel»,«$block_Types::same_row_16$fuel»,
            «$block_Types::same_row_18$fuel»,«$block_Types::same_row_19$fuel»,«$block_Types::same_row_20$fuel»,sameEff]
      · simp [a,b,storedEff, hlabel,hname,«$block_Types::same_row_15$fuel»,«$block_Types::same_row_16$fuel»,
          «$block_Types::same_row_17$fuel»,«$block_Types::same_row_19$fuel»,«$block_Types::same_row_20$fuel»,sameEff]
    · simp [a,b,storedEff, hlabel,«$block_Types::same_row_14$fuel»,«$block_Types::same_row_16$fuel»,
        «$block_Types::same_row_17$fuel»,«$block_Types::same_row_19$fuel»,«$block_Types::same_row_20$fuel»,sameEff]

#print axioms row_loop

def rowResult (t : Types) (id : UInt32) (effs : Array EffNode) (args : Array UInt32) (tail : UInt32) : Bool :=
  let row := «Types::row» t id
  (row.tail == tail) && (w row.n == effs.size.toUInt64) &&
    rowModel t row effs args effs.size.toUInt64.toNat 0

theorem row_entry (extra limit : Nat) (t : Types) (id : UInt32) (effs : Array EffNode) (args : Array UInt32) (tail : UInt32)
    (ha : rowArity t («Types::row» t id) effs.size.toUInt64 limit) :
    «Types::same_row$fuel» (m := Option) (extra+rowBudget limit effs.size.toUInt64.toNat+6)
      t id effs args tail = some (rowResult t id effs args tail) := by
  simp only [«Types::same_row$fuel»,«$block_Types::same_row_0$fuel»,rowResult]
  by_cases ht : («Types::row» t id).tail = tail
  · by_cases hn : w («Types::row» t id).n = effs.size.toUInt64
    · simp [ht,hn,«$block_Types::same_row_2$fuel»,«$block_Types::same_row_3$fuel»,«$block_Types::same_row_5$fuel»,
        «$block_Types::same_row_6$fuel»]
      exact row_loop effs.size.toUInt64.toNat (extra+rowBudget limit effs.size.toUInt64.toNat) limit 0
        effs.size.toUInt64 t («Types::row» t id) effs args (by simp) (Nat.mod_le _ _) ha (by omega)
    · simp [ht,hn,«$block_Types::same_row_2$fuel»,«$block_Types::same_row_3$fuel»,«$block_Types::same_row_4$fuel»]
  · simp [ht,«$block_Types::same_row_1$fuel»,«$block_Types::same_row_3$fuel»,«$block_Types::same_row_4$fuel»]

theorem args_iff (a b : Array UInt32) (first second : EffNode) (n : Nat) (i : UInt64) :
    argsEqual a b first second n i = true ↔ ∀ j, j<n →
      u32_at a (add (w first.a) (i+UInt64.ofNat j)) =
      u32_at b (add (w second.a) (i+UInt64.ofNat j)) := by
  induction n generalizing i with
  | zero => simp [argsEqual]
  | succ n ih =>
    simp only [argsEqual,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨h,ht⟩ j hj
      cases j with
      | zero => simpa using h
      | succ j => simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using ht j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro j hj
      simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using h (j+1) (by omega)

theorem same_eff_iff (a b : Array UInt32) (first second : EffNode) :
    sameEff a b first second = true ↔
      first.label=second.label ∧ first.name=second.name ∧ first.n=second.n ∧
      ∀ j, j<(w first.n).toNat →
        u32_at a (add (w first.a) (UInt64.ofNat j)) =
        u32_at b (add (w second.a) (UInt64.ofNat j)) := by
  simp [sameEff,Bool.and_eq_true,args_iff,and_assoc]

theorem row_all (t : Types) (row : RowNode) (effs : Array EffNode) (args : Array UInt32) (n : Nat) (i : UInt64) :
    rowModel t row effs args n i = true ↔ ∀ j, j<n →
      sameEff t.items args (storedEff t row (i+UInt64.ofNat j)) (newEff effs (i+UInt64.ofNat j)) = true := by
  induction n generalizing i with
  | zero => simp [rowModel]
  | succ n ih =>
    simp only [rowModel,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,ht⟩ j hj
      cases j with
      | zero => simpa using h
      | succ j => simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using ht j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro j hj
      simpa [Nat.succ_eq_add_one,UInt64.add_assoc,UInt64.add_comm] using h (j+1) (by omega)

theorem row_entry_iff (extra limit : Nat) (t : Types) (id : UInt32) (effs : Array EffNode) (args : Array UInt32) (tail : UInt32)
    (ha : rowArity t («Types::row» t id) effs.size.toUInt64 limit)
    (hs : effs.size < 18446744073709551616) :
    «Types::same_row$fuel» (m := Option) (extra+rowBudget limit effs.size.toUInt64.toNat+6)
      t id effs args tail = some true ↔
      («Types::row» t id).tail = tail ∧
      (w («Types::row» t id).n).toNat = effs.size ∧
      (∀ j, j<effs.size → sameEff t.items args (storedEff t («Types::row» t id) (UInt64.ofNat j))
        (newEff effs (UInt64.ofNat j)) = true) := by
  have hsize : effs.size.toUInt64.toNat = effs.size := by
    change effs.size % 18446744073709551616 = effs.size
    exact Nat.mod_eq_of_lt hs
  rw [row_entry extra limit t id effs args tail ha]
  simp [rowResult,Bool.and_eq_true,row_all,and_assoc,← UInt64.toNat_inj,hsize]

theorem node_entry_iff (extra : Nat) (t : Types) (i j : UInt64) :
    «same_node$fuel» (m := Option) (extra+10+5*(w («Types::effect_at» t i).n).toNat) t i j = some true ↔
      («Types::effect_at» t i).label = («Types::effect_at» t j).label ∧
      («Types::effect_at» t i).name = («Types::effect_at» t j).name ∧
      («Types::effect_at» t i).n = («Types::effect_at» t j).n ∧
      ∀ k, k<(w («Types::effect_at» t i).n).toNat →
        u32_at t.items (add (w («Types::effect_at» t i).a) (UInt64.ofNat k)) =
        u32_at t.items (add (w («Types::effect_at» t j).a) (UInt64.ofNat k)) := by
  rw [node_entry,Option.some.injEq,same_eff_iff]

#print axioms row_entry
#print axioms args_iff
#print axioms same_eff_iff
#print axioms row_all
#print axioms row_entry_iff
#print axioms node_entry_iff

def testTypes : Types :=
  { work := ⟨#[],#[],#[],#[]⟩, nodes := #[], items := #[99,7,8,9,7,8], passes := #[],
    hashes := #[], slots := #[], mask := 0, rows := #[⟨0,2,5⟩,⟨0,0,0⟩],
    effs := #[⟨1,10,1,2⟩,⟨2,11,3,1⟩,⟨1,10,4,2⟩,⟨9,10,4,2⟩,⟨1,10,3,2⟩],
    row_hashes := #[], row_slots := #[], row_mask := 0, s_dyn := 0, s_u64 := 0, s_i64 := 0,
    s_i128 := 0, s_unit := 0, s_row_var := 0, unit := 0, infer := 0, empty_row := 0,
    literal_kind := 0, literal_max := 0, literal_min := 0 }

def good : Array EffNode := #[⟨1,10,0,2⟩,⟨2,11,2,1⟩]
def rowObs (id tail : UInt32) (effs : Array EffNode) (args : Array UInt32) : Option Bool :=
  «Types::same_row$fuel» (m := Option) 300 testTypes id effs args tail
def nodeObs (i j : UInt64) : Option Bool :=
  «same_node$fuel» (m := Option) 300 testTypes i j

theorem row_equal_different_offsets : rowObs 0 5 good #[7,8,9] = some true := by decide
theorem row_tail_diff : rowObs 0 6 good #[7,8,9] = some false := by decide
theorem row_label_diff : rowObs 0 5 #[⟨9,10,0,2⟩,⟨2,11,2,1⟩] #[7,8,9] = some false := by decide
theorem row_name_diff : rowObs 0 5 #[⟨1,11,0,2⟩,⟨2,11,2,1⟩] #[7,8,9] = some false := by decide
theorem row_arity_diff : rowObs 0 5 #[⟨1,10,0,3⟩,⟨2,11,2,1⟩] #[7,8,9] = some false := by decide
theorem row_arg_diff : rowObs 0 5 good #[7,8,10] = some false := by decide
theorem row_count_diff : rowObs 0 5 #[⟨1,10,0,2⟩] #[7,8] = some false := by decide
theorem row_order_diff : rowObs 0 5 #[⟨2,11,2,1⟩,⟨1,10,0,2⟩] #[7,8,9] = some false := by decide
theorem row_empty : rowObs 1 0 #[] #[] = some true := by decide
theorem node_equal_offsets_differ : nodeObs 0 2 = some true := by decide
theorem node_label_diff : nodeObs 0 3 = some false := by decide
theorem node_arg_diff : nodeObs 0 4 = some false := by decide
#print axioms row_equal_different_offsets
#print axioms row_tail_diff
#print axioms row_label_diff
#print axioms row_name_diff
#print axioms row_arity_diff
#print axioms row_arg_diff
#print axioms row_count_diff
#print axioms row_order_diff
#print axioms row_empty
#print axioms node_equal_offsets_differ
#print axioms node_label_diff
#print axioms node_arg_diff

end Vesper

