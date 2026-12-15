import ForgeExtracted
import AnvilIntegrationSafety

namespace Vesper.ForgeCorrespondence
open AnvilIntegrationSafety

-- The same ABI function is invoked for transport and execution limits.
-- This checks the extracted decision on all bits of every input word.
theorem emitted_limits (fuel memory instances clock : Bool)
    (a ac b bc c cc d dc e ec f fc g gc : UInt64) :
    request_limits fuel memory instances clock a ac b bc c cc d dc e ec f fc g gc = 0 ↔
      resourceLimits [fuel, memory, instances, clock]
        [(a.toNat, ac.toNat), (b.toNat, bc.toNat), (c.toNat, cc.toNat),
         (d.toNat, dc.toNat), (e.toNat, ec.toNat), (f.toNat, fc.toNat),
         (g.toNat, gc.toNat)] = true := by
  simp [request_limits, Id.run, pure, resourceLimits, UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals simp_all <;> omega

-- Aggregate accounting over mathematical naturals. A rejected request
-- cannot become admissible by overflowing the machine-word total.
theorem emitted_growth (aggregate current desired cap next : UInt64) :
    policy_growth aggregate current desired cap = (true, next) ↔
      current.toNat ≤ aggregate.toNat ∧ current.toNat ≤ desired.toNat ∧
      next.toNat = aggregate.toNat - current.toNat + desired.toNat ∧
      next.toNat ≤ cap.toNat := by
  simp [policy_growth, Id.run, pure, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, «$block_policy_growth_1»,
    «$block_policy_growth_5», «$block_policy_growth_9»]
  split
  · simp; omega
  split
  · simp; omega
  have h : current ≤ aggregate := UInt64.le_iff_toNat_le.mpr (by omega)
  have bound := UInt64.toNat_lt next
  have initial := UInt64.toNat_lt aggregate
  have request := UInt64.toNat_lt desired
  simp only [UInt64.toNat_sub_of_le _ _ h]
  by_cases fits : aggregate.toNat - current.toNat + desired.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt fits, ite_eq_right (by omega)]
    simp only [Prod.mk.injEq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_add,
      UInt64.toNat_sub_of_le _ _ h, Nat.mod_eq_of_lt fits]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fits), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega)]
    simp
    omega

-- The ABI status is shared by the flat and typed quotation paths.
def finishedStatus : UInt64 := 2

theorem emitted_begin (known isMacro nested packageKnown : Bool)
    (parentSession hostSession status : UInt64) :
    fg_host_check_begin_expansion known isMacro nested packageKnown parentSession hostSession status = 0 ↔
      known = true ∧ isMacro = true ∧
      (if nested then parentSession = hostSession ∧ status = finishedStatus
       else packageKnown = true) := by
  simp [fg_host_check_begin_expansion, host_check_begin_expansion, Id.run, pure, finishedStatus]
  repeat' split
  all_goals simp_all <;> omega

open TableEquations

abbrev Words := Array UInt64
abbrev Resume := UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Words → Bool

-- Cut the one back edge at the loop test. Every other continuation
-- below is the executable successor checked by the extractor.
def grantLoop (resume : Resume) : Resume :=
  let advance := «open_$block_permitted_18» resume
  let skip := «open_$block_permitted_16» advance
  let miss := «open_$block_permitted_15» skip
  let anyArg := «open_$block_permitted_13» «open_$block_permitted_14» miss
  let effect := «open_$block_permitted_9» («open_$block_permitted_11» anyArg)
    («open_$block_permitted_12» anyArg)
  let exact := «open_$block_permitted_6» «open_$block_permitted_7» («open_$block_permitted_8» effect)
  let readGrant := «open_$block_permitted_2» («open_$block_permitted_4» exact)
    («open_$block_permitted_5» exact)
  «open_$block_permitted_1» readGrant «open_$block_permitted_3»

def grantWords : UInt64 := 2
abbrev grantWidth : Nat := grantWords.toNat
def exactGrant : UInt64 := 0
def anyArguments : UInt64 := 1
def authBase : UInt64 := 1

def grantMatches (x : Words) (base i a e : UInt64) : Bool :=
  let offset := base + 1 + i * grantWords
  let kind := wd x offset
  let index := wd x (offset + 1)
  (kind == exactGrant && index == a) || (kind == anyArguments && index == e)

theorem grant_loop_step (k : Resume) (i n e a base : UInt64) (x : Words) :
    grantLoop k i n e a base x =
      (if i < n then grantMatches x base i a e || k (i + 1) n e a base x else false) := by
  simp only [grantLoop, «open_$block_permitted_18»,
    «open_$block_permitted_16»,
    «open_$block_permitted_15»,
    «open_$block_permitted_14»,
    «open_$block_permitted_13»,
    «open_$block_permitted_12»,
    «open_$block_permitted_11»,
    «open_$block_permitted_9»,
    «open_$block_permitted_8»,
    «open_$block_permitted_7»,
    «open_$block_permitted_6»,
    «open_$block_permitted_5»,
    «open_$block_permitted_4»,
    «open_$block_permitted_2»,
    «open_$block_permitted_3»,
    «open_$block_permitted_1», Id.run, pure,
    grantMatches, grantWords, exactGrant, anyArguments, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [Bool.or_eq_true, Bool.and_eq_true]

-- A complete miss takes eleven block transitions before the next loop test.
abbrev grantStride : Nat := 11

theorem fuel_step (f : Nat) (i n e a base : UInt64) (x : Words) :
    «$block_permitted_1$fuel» (f + grantStride) i n e a base x =
      (if i < n then
         if grantMatches x base i a e then some true
         else «$block_permitted_1$fuel» f (i + 1) n e a base x
       else some false) := by
  simp only [«$block_permitted_18$fuel»,
    «$block_permitted_16$fuel»,
    «$block_permitted_15$fuel»,
    «$block_permitted_14$fuel»,
    «$block_permitted_13$fuel»,
    «$block_permitted_12$fuel»,
    «$block_permitted_11$fuel»,
    «$block_permitted_9$fuel»,
    «$block_permitted_8$fuel»,
    «$block_permitted_7$fuel»,
    «$block_permitted_6$fuel»,
    «$block_permitted_5$fuel»,
    «$block_permitted_4$fuel»,
    «$block_permitted_2$fuel»,
    «$block_permitted_3$fuel»,
    «$block_permitted_1$fuel», grantMatches, grantWords, exactGrant, anyArguments, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [Bool.or_eq_true, Bool.and_eq_true]

def grantScan : Nat → Resume
  | 0 => fun _ _ _ _ _ _ => false
  | rounds + 1 => grantLoop (grantScan rounds)

theorem index_next {i n : UInt64} (h : i < n) :
    (i + 1).toNat = i.toNat + 1 := by
  have bound := UInt64.toNat_lt n
  rw [UInt64.lt_iff_toNat_lt] at h
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem fuel_scan (rounds spare : Nat) (i n e a base : UInt64) (x : Words)
    (enough : n.toNat ≤ i.toNat + rounds) :
    «$block_permitted_1$fuel» (spare + grantStride * (rounds + 1)) i n e a base x =
      some (grantScan rounds i n e a base x) := by
  induction rounds generalizing i with
  | zero =>
    have h : ¬ i < n := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [Nat.mul_one, fuel_step, ite_eq_right h]
    rfl
  | succ r ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, fuel_step, grantScan, grant_loop_step]
    split
    · rename_i h
      rw [ih (i + 1) (by rw [index_next h]; omega)]
      cases grantMatches x base i a e <;> rfl
    · rfl

theorem scan_exact (rounds : Nat) (i n e a base : UInt64) (x : Words)
    (enough : n.toNat ≤ i.toNat + rounds) :
    grantScan rounds i n e a base x = true ↔
      ∃ j : UInt64, i ≤ j ∧ j < n ∧ grantMatches x base j a e = true := by
  induction rounds generalizing i with
  | zero =>
    simp only [grantScan, Bool.false_eq_true, false_iff, not_exists,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    intro j
    omega
  | succ r ih =>
    rw [grantScan, grant_loop_step]
    split
    · rename_i h
      rw [Bool.or_eq_true, ih (i + 1) (by rw [index_next h]; omega)]
      have step := index_next h
      simp only [UInt64.le_iff_toNat_le]
      constructor
      · rintro (hit | ⟨j, lo, hi, hit⟩)
        · exact ⟨i, Nat.le_refl _, h, hit⟩
        · exact ⟨j, by omega, hi, hit⟩
      · rintro ⟨j, lo, hi, hit⟩
        by_cases eq : j = i
        · exact .inl (eq ▸ hit)
        · rw [← UInt64.toNat_inj] at eq
          exact .inr ⟨j, by omega, hi, hit⟩
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      simp only [Bool.false_eq_true, false_iff, not_exists,
        UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      intro j
      omega

def grantDecision (x : Words) (base a : UInt64) : Bool :=
  open_permitted («open_$block_permitted_0» (grantScan (wd x base).toNat)) x base a

-- Entry and initialization precede the loop.
abbrev grantEntryCost : Nat := 2

def grantFuel (x : Words) (base : UInt64) : Nat :=
  grantStride * ((wd x base).toNat + 1) + grantEntryCost

theorem emitted_permitted (spare : Nat) (x : Words) (base a : UInt64) :
    «permitted$fuel» (spare + grantFuel x base) x base a =
      some (grantDecision x base a) := by
  unfold grantFuel
  rw [← Nat.add_assoc]
  exact fuel_scan (wd x base).toNat spare 0 (wd x base) (wd x (wd x authBase + a)) a base x
    (by simp)

theorem grant_exact (x : Words) (base a : UInt64) :
    grantDecision x base a = true ↔
      ∃ j : UInt64, j < wd x base ∧ grantMatches x base j a (wd x (wd x authBase + a)) = true := by
  have result := scan_exact (wd x base).toNat 0 (wd x base) (wd x (wd x authBase + a)) a base x
    (by simp)
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_zero, Nat.zero_le, true_and] at result
  exact result

-- The host writes a count followed by (tag, index) pairs. State the
-- layout using unbounded offsets, independently of the machine arithmetic.
structure GrantEncoding (x : Words) (base a effect : UInt64)
    (grants : Array (UInt64 × UInt64)) : Prop where
  fits : x.size ≤ 2 ^ 64
  count : x[base.toNat]? = some grants.size.toUInt64
  endBound : base.toNat + 1 + grants.size * grantWidth ≤ x.size
  effectRow : ∃ start : UInt64, x[authBase.toNat]? = some start ∧
    x[start.toNat + a.toNat]? = some effect
  rows : ∀ i g, grants[i]? = some g →
    x[base.toNat + 1 + i * grantWidth]? = some g.1 ∧
    x[base.toNat + 1 + i * grantWidth + 1]? = some g.2

theorem word_present {x : Words} {i w : UInt64} (h : x[i.toNat]? = some w) :
    wd x i = w := by
  simp [wd, h, Id.run, pure, «Option::unwrap_or»]

variable {x : Words} {base a effect : UInt64} {grants : Array (UInt64 × UInt64)}

theorem encoded_effect (enc : GrantEncoding x base a effect grants) :
    wd x (wd x authBase + a) = effect := by
  obtain ⟨start, head, row⟩ := enc.effectRow
  rw [word_present head]
  apply word_present
  have h := (Array.getElem?_eq_some_iff.mp row).choose
  have fits := enc.fits
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact row

theorem encoded_size (enc : GrantEncoding x base a effect grants) :
    (wd x base).toNat = grants.size := by
  have fits := enc.fits
  have last := enc.endBound
  rw [show grantWidth = 2 from rfl] at last
  rw [word_present enc.count]
  simpa [Nat.toUInt64_eq] using Nat.mod_eq_of_lt (show grants.size < 2 ^ 64 by omega)

theorem encoded_match (enc : GrantEncoding x base a effect grants)
    (j : UInt64) (g : UInt64 × UInt64) (atRow : grants[j.toNat]? = some g) :
    grantMatches x base j a effect = true ↔
      g = (exactGrant, a) ∨ g = (anyArguments, effect) := by
  have fits := enc.fits
  have last := enc.endBound
  rw [show grantWidth = 2 from rfl] at last
  have lt := (Array.getElem?_eq_some_iff.mp atRow).choose
  have off : (base + 1 + j * grantWords).toNat = base.toNat + 1 + j.toNat * 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_mul]
    have size : grantWords.toNat = 2 := rfl
    rw [size, Nat.mod_eq_of_lt (show base.toNat + 1 < 2^64 by omega),
      Nat.mod_eq_of_lt (show j.toNat * 2 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨kind, index⟩ := enc.rows _ _ atRow
  rw [show grantWidth = 2 from rfl, ← off] at kind index
  have next : (base + 1 + j * grantWords + 1).toNat =
      (base + 1 + j * grantWords).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  rw [← next] at index
  cases g
  simp [grantMatches, word_present kind, word_present index]

theorem packed_grants (enc : GrantEncoding x base a effect grants) (spare : Nat) :
    «permitted$fuel» (spare + grantFuel x base) x base a = some true ↔
      (exactGrant, a) ∈ grants ∨ (anyArguments, effect) ∈ grants := by
  rw [emitted_permitted, Option.some.injEq, grant_exact, encoded_effect enc]
  simp only [UInt64.lt_iff_toNat_lt, encoded_size enc]
  constructor
  · rintro ⟨j, lt, hit⟩
    have row : grants[j.toNat]? = some grants[j.toNat] := Array.getElem?_eq_getElem lt
    have mem := Array.mem_iff_getElem?.mpr ⟨_, row⟩
    rcases (encoded_match enc _ _ row).mp hit with eq | eq
    · exact .inl (eq ▸ mem)
    · exact .inr (eq ▸ mem)
  · intro hit
    have witness : ∃ g ∈ grants, g = (exactGrant, a) ∨ g = (anyArguments, effect) := by
      rcases hit with yes | yes
      · exact ⟨_, yes, .inl rfl⟩
      · exact ⟨_, yes, .inr rfl⟩
    obtain ⟨g, mem, ok⟩ := witness
    obtain ⟨i, row⟩ := Array.mem_iff_getElem?.mp mem
    have lt := (Array.getElem?_eq_some_iff.mp row).choose
    have fits := enc.fits
    have last := enc.endBound
    rw [show grantWidth = 2 from rfl] at last
    have cast : i.toUInt64.toNat = i := by
      simpa [Nat.toUInt64_eq] using Nat.mod_eq_of_lt (show i < 2^64 by omega)
    exact ⟨i.toUInt64, cast.symm ▸ lt, (encoded_match enc _ g (by rw [cast]; exact row)).mpr ok⟩

-- Link fields of the host's expansion table and its missing-row sentinel.
def chainCount : UInt64 := 6
def parentField : UInt64 := 2
def absentRow : UInt64 := 4294967295
abbrev ChainResume := UInt64 → UInt64 → Words → Words → Unit × Words

def chainBlock (resume : ChainResume) : ChainResume :=
  let stop := «open_$block_chain_6» «open_$block_chain_2»
  let advance := «open_$block_chain_7» («open_$block_chain_8» resume)
  let branch := «open_$block_chain_5» stop advance
  «open_$block_chain_1» («open_$block_chain_3» branch) («open_$block_chain_4» branch)

-- Both the stop and advance paths traverse five blocks.
abbrev chainStride : Nat := 5
def halt (n e : UInt64) (c : Words) : Bool :=
  e == absentRow || decide (n ≤ c.size.toUInt64)

theorem chain_step (resume : ChainResume) (f : Nat) (n e : UInt64) (c x : Words) :
    chainBlock resume n e c x =
      (if halt n e c then ((), c) else resume n (expansion x e parentField) (c.push e) x) ∧
    «$block_chain_1$fuel» (f + chainStride) n e c x =
      (if halt n e c then some ((), c)
       else «$block_chain_1$fuel» f n (expansion x e parentField) (c.push e) x) := by
  by_cases endOfPath : e = absentRow <;> by_cases exhausted : n ≤ c.size.toUInt64 <;>
    simp only [chainBlock, halt, «open_$block_chain_1», «open_$block_chain_2»,
      «open_$block_chain_3», «open_$block_chain_4», «open_$block_chain_5», «open_$block_chain_6»,
      «open_$block_chain_7», «open_$block_chain_8», Id.run, pure, «$block_chain_1$fuel»,
      «$block_chain_2$fuel», «$block_chain_3$fuel», «$block_chain_4$fuel», «$block_chain_5$fuel»,
      «$block_chain_6$fuel», «$block_chain_7$fuel», «$block_chain_8$fuel», parentField] <;>
    simp_all [absentRow]

def chainRun : Nat → ChainResume
  | 0 => fun _ _ c _ => ((), c)
  | k + 1 => chainBlock (chainRun k)

def ancestors (x : Words) : Nat → UInt64 → List UInt64
  | 0, _ => []
  | k + 1, e =>
    if e = absentRow then [] else e :: ancestors x k (expansion x e parentField)

theorem chain_loop (rounds spare : Nat) (n e : UInt64) (c x : Words)
    (room : c.size + rounds = n.toNat) :
    chainRun rounds n e c x = ((), c ++ (ancestors x rounds e).toArray) ∧
    «$block_chain_1$fuel» (spare + chainStride * (rounds + 1)) n e c x =
      some (chainRun rounds n e c x) := by
  induction rounds generalizing e c with
  | zero =>
    have full : n ≤ c.size.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have := UInt64.toNat_lt n; omega)]
      omega
    rw [Nat.mul_one, (chain_step (chainRun 0) spare n e c x).2]
    simp [chainRun, ancestors, halt, full]
  | succ k ih =>
    have remaining : ¬ n ≤ c.size.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have := UInt64.toNat_lt n; omega)]
      omega
    rw [Nat.mul_succ, ← Nat.add_assoc, chainRun]
    obtain ⟨unroll, emitted⟩ := chain_step (chainRun k) (spare + chainStride * (k + 1)) n e c x
    rw [unroll, emitted]
    by_cases stop : e = absentRow
    · simp [halt, stop, ancestors]
    · have next := ih (expansion x e parentField) (c.push e) (by simp; omega)
      simp [halt, stop, remaining, ancestors, next.1, next.2]

def ancestorChain (x : Words) (e : UInt64) (scratch : Words) : Unit × Words :=
  open_chain («open_$block_chain_0» (chainRun (wd x chainCount).toNat)) x e scratch

abbrev chainEntryCost : Nat := 2

def ancestorFuel (x : Words) : Nat :=
  chainStride * ((wd x chainCount).toNat + 1) + chainEntryCost

theorem emitted_chain (spare : Nat) (x : Words) (e : UInt64) (scratch : Words) :
    «chain$fuel» (spare + ancestorFuel x) x e scratch = some (ancestorChain x e scratch) ∧
    (ancestorChain x e scratch).2.toList = ancestors x (wd x chainCount).toNat e := by
  obtain ⟨run, fuel⟩ := chain_loop (wd x chainCount).toNat spare (wd x chainCount) e #[] x (by simp)
  constructor
  · unfold ancestorFuel
    rw [← Nat.add_assoc]
    exact fuel
  · change (chainRun (wd x chainCount).toNat (wd x chainCount) e #[] x).2.toList = _
    simp [run]

-- The expansion table contains a count, an offset and three words per
-- expansion. The layout is stated independently of the emitted arithmetic.
def chainBase : UInt64 := 7
def policyField : UInt64 := 0
def ceilingField : UInt64 := 1
abbrev rowWidth : Nat := 3

structure ExpansionRow where
  policy : UInt64
  ceiling : UInt64
  parent : UInt64

inductive Column where
  | policy
  | ceiling
  | parent

def Column.offset : Column → UInt64
  | .policy => policyField
  | .ceiling => ceilingField
  | .parent => parentField

def Column.read : Column → ExpansionRow → UInt64
  | .policy => ExpansionRow.policy
  | .ceiling => ExpansionRow.ceiling
  | .parent => ExpansionRow.parent

structure ExpansionTable (data : Words) (rows : Array ExpansionRow) : Prop where
  fits : data.size ≤ 2 ^ 64
  count : data[chainCount.toNat]? = some rows.size.toUInt64
  table : ∃ start : UInt64, data[chainBase.toNat]? = some start ∧
    start.toNat + rows.size * rowWidth ≤ data.size ∧
    ∀ i row, rows[i]? = some row → ∀ field : Column,
      data[start.toNat + i * rowWidth + field.offset.toNat]? = some (field.read row)

variable {rows : Array ExpansionRow} {id : UInt64} {row : ExpansionRow}

theorem expansion_size (tab : ExpansionTable x rows) : (wd x chainCount).toNat = rows.size := by
  obtain ⟨start, _, last, _⟩ := tab.table
  have fits := tab.fits
  unfold rowWidth at last
  rw [word_present tab.count]
  simpa [Nat.toUInt64_eq] using Nat.mod_eq_of_lt (show rows.size < 2^64 by omega)

theorem expansion_field (tab : ExpansionTable x rows) (present : rows[id.toNat]? = some row)
    (field : Column) : expansion x id field.offset = field.read row := by
  obtain ⟨start, head, last, read⟩ := tab.table
  have within := (Array.getElem?_eq_some_iff.mp present).choose
  have fits := tab.fits
  have fieldBound : field.offset.toNat < rowWidth := by cases field <;> decide
  unfold rowWidth at last fieldBound
  change wd x (wd x chainBase + id * 3 + field.offset) = _
  rw [word_present head]
  apply word_present
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, show (3:UInt64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (show id.toNat * 3 < 2^64 by omega),
      Nat.mod_eq_of_lt (show start.toNat + id.toNat * 3 < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact read _ _ present field

inductive ParentPath (rows : Array ExpansionRow) : UInt64 → List UInt64 → Prop where
  | stop : ParentPath rows absentRow []
  | link {id row tail} (real : id ≠ absentRow) (record : rows[id.toNat]? = some row)
      (rest : ParentPath rows row.parent tail) : ParentPath rows id (id :: tail)

theorem recorded_path (tab : ExpansionTable x rows) {path : List UInt64}
    (links : ParentPath rows id path) (room : path.length ≤ rows.size) (scratch : Words) :
    (ancestorChain x id scratch).2.toList = path := by
  rw [(emitted_chain 0 x id scratch).2, expansion_size tab]
  generalize rows.size = count at room ⊢
  induction links generalizing count with
  | stop => cases count <;> simp [ancestors]
  | link real record rest ih =>
    cases count with
    | zero => simp at room
    | succ n =>
      have next := expansion_field tab record .parent
      simp only [Column.offset, Column.read] at next
      rw [ancestors, ite_eq_right real, next, ih n (by simpa using room)]

-- The two directories are separate. An expansion indexes one row in
-- each, and the row contains the offset of the corresponding grant run.
inductive Directory where
  | macroPolicy
  | callerCeiling

def Directory.field : Directory → Column
  | .macroPolicy => .policy
  | .callerCeiling => .ceiling

def Directory.header : Directory → UInt64
  | .macroPolicy => 3
  | .callerCeiling => 5

abbrev Grants := Array (UInt64 × UInt64)

def selectedRun (x : Words) (d : Directory) (id : UInt64) : UInt64 :=
  Vesper.grants x d.header (expansion x id d.field.offset)

def Located (x : Words) (rows : Array ExpansionRow) (id a effect : UInt64)
    (d : Directory) (entries : Grants) : Prop :=
  ∃ row start base, id ≠ absentRow ∧ rows[id.toNat]? = some row ∧ d.field.read row ≠ absentRow ∧
    x[d.header.toNat]? = some (start : UInt64) ∧
    x[start.toNat + (d.field.read row).toNat]? = some base ∧
    GrantEncoding x base a effect entries

theorem selected_table (tab : ExpansionTable x rows) {d : Directory} {entries : Grants}
    (located : Located x rows id a effect d entries) :
    GrantEncoding x (selectedRun x d id) a effect entries := by
  obtain ⟨r, start, base, _, record, _, header, offset, enc⟩ := located
  unfold selectedRun
  rw [expansion_field tab record d.field]
  change GrantEncoding x (wd x (wd x d.header + d.field.read r)) a effect entries
  rw [word_present header]
  have fits := tab.fits
  have lt := (Array.getElem?_eq_some_iff.mp offset).choose
  have address : (start + d.field.read r).toNat = start.toNat + (d.field.read r).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [← address] at offset
  rw [word_present offset]
  exact enc

def matchesAuthority (entries : Grants) (a effect : UInt64) : Prop :=
  (exactGrant, a) ∈ entries ∨ (anyArguments, effect) ∈ entries

theorem chain_grants (tab : ExpansionTable x rows) {path : List UInt64}
    (links : ParentPath rows id path) (room : path.length ≤ rows.size)
    (scratch : Words) (spare : Nat) (policies : UInt64 → Grants) (ceiling : Grants)
    (macroRuns : ∀ p ∈ path, Located x rows p a effect .macroPolicy (policies p))
    (callerRun : Located x rows id a effect .callerCeiling ceiling) :
    let check := fun base => «permitted$fuel» (spare + grantFuel x base) x base a = some true
    ((∀ p ∈ (ancestorChain x id scratch).2.toList, check (selectedRun x .macroPolicy p)) ∧
      check (selectedRun x .callerCeiling id)) ↔
    ((∀ p ∈ path, matchesAuthority (policies p) a effect) ∧ matchesAuthority ceiling a effect) := by
  dsimp only
  rw [recorded_path tab links room, packed_grants (selected_table tab callerRun)]
  exact and_congr (forall_congr' fun p => forall_congr' fun member =>
    packed_grants (selected_table tab (macroRuns p member)) spare) Iff.rfl

end Vesper.ForgeCorrespondence
