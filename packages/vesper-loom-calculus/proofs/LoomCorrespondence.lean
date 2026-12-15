import LoomExtracted
import ReleaseContract

namespace Vesper.LoomCorrespondence

open LoomBlocks ReleaseContract

-- The live arguments at each loop header. A step runs one emitted region
-- up to the next header, or to the final return.
inductive PC where
  | entry (l : L)
  | init (i n nc : UInt64) (l : L)
  | pull (nc h : UInt64) (l : L)
  | edges (j stop nc h cb : UInt64) (l : L)
  | bits (c limit j stop pb : UInt64) (grew : Bool) (nc h cb p : UInt64) (l : L)

def execute : Nat → PC → Unit × L
  | 0, _ => default
  | f + 1, pc =>
    let init := fun i n nc l => execute f (.init i n nc l)
    let pull := fun nc h l => execute f (.pull nc h l)
    let edges := fun j stop nc h cb l => execute f (.edges j stop nc h cb l)
    let bits := fun c limit j stop pb grew nc h cb p l =>
      execute f (.bits c limit j stop pb grew nc h cb p l)
    match pc with
    | .entry l => openW init l
    | .init i n nc l => openW1 init pull i n nc l
    | .pull nc h l => openW8 edges nc h l
    | .edges j stop nc h cb l => openW14 pull bits j stop nc h cb l
    | .bits c limit j stop pb grew nc h cb p l =>
      openW17 edges bits c limit j stop pb grew nc h cb p l

noncomputable def fuel (f : Nat) : PC → Option (Unit × L)
  | .entry l => «propagate$fuel» f l
  | .init i n nc l => «$block_propagate_1$fuel» f i n nc l
  | .pull nc h l => «$block_propagate_8$fuel» f nc h l
  | .edges j stop nc h cb l => «$block_propagate_14$fuel» f j stop nc h cb l
  | .bits c limit j stop pb grew nc h cb p l =>
    «$block_propagate_17$fuel» f c limit j stop pb grew nc h cb p l

-- Each emitted region costs one open-block step and a path-dependent
-- number of ordinary fuel steps. Keep the two costs independent.
structure Step (a b : PC) : Prop where
  code : ∀ f, execute (f + 1) a = execute f b
  proof : ∃ cost, ∀ f, fuel (f + cost) a = fuel f b

structure Runs (a : PC) (out : L) : Prop where
  code : ∃ n, ∀ f, execute (f + n) a = ((), out)
  proof : ∃ n, ∀ f, fuel (f + n) a = some ((), out)

theorem Step.before {a b : PC} {out : L} (s : Step a b) (next : Runs b out) :
    Runs a out := by
  obtain ⟨n, code⟩ := next.code
  obtain ⟨m, proof⟩ := next.proof
  obtain ⟨k, shift⟩ := s.proof
  exact ⟨⟨n + 1, fun f => (s.code (f + n)).trans (code f)⟩,
    ⟨m + k, fun f => by rw [← Nat.add_assoc, shift, proof]⟩⟩

def enqueue (l : L) (p : UInt64) : L :=
  { l with queue := l.queue.push p, queued := (setb l.queued p true).2 }

def seed (l : L) (p : UInt64) : L :=
  if sbool l.hasn p then enqueue l p else l

def takeChild (l : L) (q : UInt64) : L :=
  { l with queued := (setb l.queued q false).2 }

def install (l : L) (pb c : UInt64) : L :=
  { l with rrow := (setb l.rrow (add pb c) true).2 }

abbrev entryCost : Nat := 2
abbrev initCost : Nat := 5
abbrev startCost : Nat := 2
abbrev popCost : Nat := 3
abbrev doneCost : Nat := 3
abbrev edgeCost : Nat := 2
abbrev backCost : Nat := 2
abbrev bitCost : Nat := 5
abbrev nextCost : Nat := 7

theorem enter (l : L) : Step (.entry l) (.init 0 l.np l.nc { l with queue := #[] }) := by
  refine ⟨fun _ => rfl, entryCost, fun f => ?_⟩
  simp only [fuel, «propagate$fuel», «$block_propagate_0$fuel»]
  rfl

theorem seed_step (i n nc : UInt64) (l : L) (go : i < n) :
    Step (.init i n nc l) (.init (i + 1) n nc (seed l i)) := by
  refine ⟨fun f => ?_, initCost, fun f => ?_⟩
  · rw [execute]
    cases hit : sbool l.hasn i <;> simp only [openW1, decide_eq_true go, hit, seed, enqueue] <;> rfl
  · simp only [fuel, «$block_propagate_1$fuel», «$block_propagate_2$fuel»,
      «$block_propagate_4$fuel», «$block_propagate_5$fuel», «$block_propagate_6$fuel»,
      «$block_propagate_7$fuel», decide_eq_true go]
    cases hit : sbool l.hasn i <;> simp only [hit, seed, enqueue] <;> rfl

theorem seeded (n nc : UInt64) (l : L) : Step (.init n n nc l) (.pull nc 0 l) := by
  refine ⟨fun f => ?_, startCost, fun f => ?_⟩
  · rw [execute]
    simp only [openW1, decide_eq_false (UInt64.lt_irrefl n)]
    rfl
  · simp only [fuel, «$block_propagate_1$fuel», «$block_propagate_3$fuel», decide_eq_false (UInt64.lt_irrefl n)]
    rfl

theorem done (nc h : UInt64) (l : L) (stop : h ≥ l.queue.size.toUInt64) :
    Runs (.pull nc h l) l := by
  refine ⟨⟨1, fun f => ?_⟩, doneCost, fun f => ?_⟩
  · rw [execute]
    simp only [openW8, decide_eq_true stop]
    rfl
  · simp only [fuel, «$block_propagate_8$fuel», «$block_propagate_10$fuel», «$block_propagate_9$fuel», decide_eq_true stop]
    rfl

theorem pop (nc h : UInt64) (l : L) (q : UInt64) (child : sw l.queue h = q)
    (go : h < l.queue.size.toUInt64) :
    Step (.pull nc h l)
      (.edges (sw l.pstart q) (sw l.pstart (inc q)) nc (inc h) (mul q nc) (takeChild l q)) := by
  have go' := decide_eq_false (UInt64.not_le.mpr go)
  refine ⟨fun f => ?_, popCost, fun f => ?_⟩
  · rw [execute]
    simp only [openW8, go', child]
    rfl
  · simp only [fuel, «$block_propagate_8$fuel», «$block_propagate_11$fuel», «$block_propagate_12$fuel», go', child]
    rfl

theorem visit (j stop nc h cb : UInt64) (l : L) (p : UInt64) (parent : sw l.plist j = p)
    (go : j < stop) :
    Step (.edges j stop nc h cb l) (.bits 0 nc j stop (mul p nc) false nc h cb p l) := by
  refine ⟨fun f => ?_, edgeCost, fun f => ?_⟩
  · rw [execute]
    simp only [openW14, decide_eq_true go, parent]
    rfl
  · simp only [fuel, «$block_propagate_14$fuel», «$block_propagate_15$fuel», decide_eq_true go, parent]
    rfl

theorem visited (stop nc h cb : UInt64) (l : L) :
    Step (.edges stop stop nc h cb l) (.pull nc h l) := by
  refine ⟨fun f => ?_, backCost, fun f => ?_⟩
  · rw [execute]
    simp only [openW14, decide_eq_false (UInt64.lt_irrefl stop)]
    rfl
  · simp only [fuel, «$block_propagate_14$fuel», «$block_propagate_16$fuel», decide_eq_false (UInt64.lt_irrefl stop)]
    rfl

def needs (l : L) (cb pb c : UInt64) : Bool :=
  missing_capability (sbool l.rrow (add cb c)) (sbool l.rrow (add pb c))

theorem bit_step (c nc j stop pb h cb p : UInt64) (l : L) (grew : Bool) (go : c < nc) :
    Step (.bits c nc j stop pb grew nc h cb p l)
      (.bits (c + 1) nc j stop pb (needs l cb pb c || grew) nc h cb p
        (if needs l cb pb c then install l pb c else l)) := by
  refine ⟨fun f => ?_, bitCost, fun f => ?_⟩
  · rw [execute]
    cases hit : needs l cb pb c <;> unfold needs at hit <;>
      simp only [openW17, decide_eq_true go, hit] <;> rfl
  · cases hit : needs l cb pb c <;> unfold needs at hit <;>
      simp only [fuel, «$block_propagate_17$fuel», «$block_propagate_18$fuel», «$block_propagate_20$fuel»,
        «$block_propagate_21$fuel», «$block_propagate_22$fuel»,
        «$block_propagate_23$fuel», decide_eq_true go, hit] <;> rfl

def schedule (l : L) (p : UInt64) (grew : Bool) : L :=
  if grew && !sbool l.queued p then enqueue l p else l

theorem next_parent (nc j stop pb h cb p : UInt64) (l : L) (grew : Bool) :
    Step (.bits nc nc j stop pb grew nc h cb p l)
      (.edges (j + 1) stop nc h cb (schedule l p grew)) := by
  refine ⟨fun f => ?_, nextCost, fun f => ?_⟩
  · rw [execute]
    cases grew <;> cases hit : sbool l.queued p <;>
      simp only [openW17, decide_eq_false (UInt64.lt_irrefl nc), hit, schedule] <;> rfl
  · cases grew <;> cases hit : sbool l.queued p <;>
      simp only [fuel, «$block_propagate_17$fuel», «$block_propagate_19$fuel», «$block_propagate_24$fuel»,
        «$block_propagate_25$fuel», «$block_propagate_26$fuel», «$block_propagate_27$fuel»,
        «$block_propagate_28$fuel», «$block_propagate_29$fuel», «$block_propagate_30$fuel»,
        decide_eq_false (UInt64.lt_irrefl nc), hit, schedule] <;> rfl

section

abbrev Network := Graph UInt64 UInt64

def active (b : L) (p : UInt64) : Prop := p < b.np ∧ sbool b.hasn p = true

def addr (b : L) (p c : UInt64) : UInt64 := add (mul p b.nc) c

def row (b l : L) (p c : UInt64) : Prop :=
  active b p ∧ c < b.nc ∧ sbool l.rrow (addr b p c) = true

def first (b : L) (q : UInt64) := sw b.pstart q
def limit (b : L) (q : UInt64) := sw b.pstart (inc q)

def range (b : L) (q j : UInt64) : Prop := first b q ≤ j ∧ j < limit b q

-- No ordering or uniqueness requirement on parents, no acyclicity
-- premise and no assumption about the length of the resulting queue.
structure Input (g : Network) (b : L) : Prop where
  capacity : b.np.toNat + b.np.toNat * b.nc.toNat < UInt64.size
  rows : b.rrow.size = b.np.toNat * b.nc.toNat
  flags : b.queued.size = b.np.toNat
  clear : ∀ p, active b p → sbool b.queued p = false
  direct : ∀ p c, g.direct p c ↔ row b b p c
  starts : ∀ q, active b q → (inc q).toNat < b.pstart.size
  ordered : ∀ q, active b q → first b q ≤ limit b q
  endBound : ∀ q, active b q → (limit b q).toNat ≤ b.plist.size
  valid : ∀ q j, active b q → range b q j → active b (sw b.plist j)
  edge : ∀ p q, g.edge p q ↔ active b q ∧ ∃ j, range b q j ∧ sw b.plist j = p

variable {g : Network} {b l : L} {p q c i n : UInt64}

theorem successor (lt : i < n) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (UInt64.lt_iff_toNat_lt.mp lt) (UInt64.toNat_lt n)

theorem bit_read (s : Array Bool) (x : UInt64) :
    sbool s x = s[x.toNat]?.getD false := by
  simp [sbool]
  cases s[x.toNat]? <;> rfl

theorem word_read (s : Array UInt64) (x : UInt64) :
    sw s x = s[x.toNat]?.getD 0 := by
  simp [sw]
  cases s[x.toNat]? <;> rfl

theorem set_read (s : Array Bool) (x y : UInt64) (v : Bool) (ok : x.toNat < s.size) :
    sbool (setb s x v).2 y = if x = y then v else sbool s y := by
  rw [bit_read, bit_read]
  change (s.setIfInBounds x.toNat v)[y.toNat]?.getD false = _
  simp only [Array.getElem?_setIfInBounds, ite_eq_left ok, UInt64.toNat_inj]
  split <;> rfl

theorem set_size (s : Array Bool) (x : UInt64) (v : Bool) :
    (setb s x v).2.size = s.size :=
  Array.size_setIfInBounds

theorem set_grows (s : Array Bool) (x : UInt64) (ok : x.toNat < s.size) (off : sbool s x = false) :
    (setb s x true).2.count true = s.count true + 1 := by
  rw [bit_read, Array.getElem?_eq_getElem ok] at off
  change s[x.toNat] = false at off
  change (s.setIfInBounds x.toNat true).count true = _
  simp [Array.setIfInBounds, ok, Array.count_set, off]

theorem cell_bound (ap : active b p) (ac : c < b.nc) :
    p.toNat * b.nc.toNat + c.toNat < b.np.toNat * b.nc.toNat := by
  have bound := Nat.mul_le_mul_right b.nc.toNat (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp ap.1))
  rw [Nat.succ_mul] at bound
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (UInt64.lt_iff_toNat_lt.mp ac) _) bound

theorem address (ok : Input g b) (ap : active b p) (ac : c < b.nc) :
    (addr b p c).toNat = p.toNat * b.nc.toNat + c.toNat := by
  have cap := ok.capacity
  unfold UInt64.size at cap
  have fit := cell_bound ap ac
  change (p * b.nc + c).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (show p.toNat * b.nc.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem distinct (ok : Input g b) {r d : UInt64}
    (ap : active b p) (ac : c < b.nc) (ar : active b r) (ad : d < b.nc)
    (eq : addr b p c = addr b r d) : p = r ∧ c = d := by
  have same := congrArg UInt64.toNat eq
  rw [address ok ap ac, address ok ar ad] at same
  have sep : ∀ x y z : UInt64, x < y → z < b.nc →
      x.toNat * b.nc.toNat + z.toNat < y.toNat * b.nc.toNat := by
    intro x y z xy zc
    have bound := Nat.mul_le_mul_right b.nc.toNat
      (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp xy))
    rw [Nat.succ_mul] at bound
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (UInt64.lt_iff_toNat_lt.mp zc) _) bound
  rcases Nat.lt_trichotomy p.toNat r.toNat with lt | eq | gt
  · have := sep p r c (UInt64.lt_iff_toNat_lt.mpr lt) ac
    omega
  · replace eq := UInt64.toNat_inj.mp eq
    subst r
    exact ⟨rfl, UInt64.toNat_inj.mp (Nat.add_left_cancel same)⟩
  · have := sep r p d (UInt64.lt_iff_toNat_lt.mpr gt) ad
    omega

end

section

-- One row union, including the flag passed to the queue update.
structure UnionAt (b before after : L) (p q i : UInt64) (grew : Bool) : Prop where
  frame : after = { before with rrow := after.rrow }
  size : after.rrow.size = before.rrow.size
  bits : ∀ r d, row b after r d ↔ row b before r d ∨
    (r = p ∧ d < i ∧ row b before q d)
  count : before.rrow.count true ≤ after.rrow.count true
  strict : grew = true → before.rrow.count true < after.rrow.count true
  changed : ∀ r d, row b after r d → ¬row b before r d → grew = true

variable {g : Network} {b l u : L} {p q i : UInt64} {grew : Bool}

theorem union_zero (b l : L) (p q : UInt64) : UnionAt b l l p q 0 false := by
  exact ⟨rfl, rfl, fun r d => by simp, Nat.le_refl _, by simp, fun _ _ h no => (no h).elim⟩

theorem missing (l : L) (x y c : UInt64) :
    needs l x y c = true ↔ sbool l.rrow (add x c) = true ∧ sbool l.rrow (add y c) = false := by
  unfold needs
  cases sbool l.rrow (add x c) <;> cases sbool l.rrow (add y c) <;> decide

theorem update_cell (ok : Input g b) (size : u.rrow.size = b.rrow.size)
    (ap : active b p) (lt : i < b.nc) (r d : UInt64) :
    row b (install u (mul p b.nc) i) r d ↔ row b u r d ∨ r = p ∧ d = i := by
  have h : (addr b p i).toNat < u.rrow.size := by
    rw [address ok ap lt, size, ok.rows]
    exact cell_bound ap lt
  change (active b r ∧ d < b.nc ∧ sbool (setb u.rrow (addr b p i) true).2 (addr b r d) = true) ↔ _
  rw [set_read _ _ _ _ h]
  constructor
  · rintro ⟨ar, ad, hit⟩
    split at hit
    · rename_i eq
      exact Or.inr (distinct ok ar ad ap lt eq.symm)
    · exact Or.inl ⟨ar, ad, hit⟩
  · rintro (⟨ar, ad, hit⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ar, ad, by split <;> simp [hit]⟩
    · exact ⟨ap, lt, by simp⟩

theorem union_step (ok : Input g b) (size : l.rrow.size = b.rrow.size)
    (ap : active b p) (aq : active b q) (lt : i < b.nc)
    (prev : UnionAt b l u p q i grew) :
    let changeBit := needs u (mul q b.nc) (mul p b.nc) i
    UnionAt b l (if changeBit then install u (mul p b.nc) i else u) p q (i + 1)
      (changeBit || grew) := by
  have bound := successor lt
  have atI : ∀ r, row b u r i ↔ row b l r i := by
    intro r
    rw [prev.bits]
    simp
  dsimp only
  by_cases hit : needs u (mul q b.nc) (mul p b.nc) i = true
  · rw [ite_eq_left hit, hit, Bool.true_or]
    obtain ⟨sourceBit, off⟩ := (missing _ _ _ _).mp hit
    have source := (atI q).mp ⟨aq, lt, sourceBit⟩
    have h : (addr b p i).toNat < u.rrow.size := by
      rw [address ok ap lt, prev.size, size, ok.rows]
      exact cell_bound ap lt
    have more : l.rrow.count true < (install u (mul p b.nc) i).rrow.count true := by
      change _ < (setb u.rrow (addr b p i) true).2.count true
      rw [set_grows _ _ h off]
      exact Nat.lt_succ_of_le prev.count
    refine ⟨?_, (set_size _ _ _).trans prev.size, ?_, Nat.le_of_lt more,
      fun _ => more, fun _ _ _ _ => rfl⟩
    · rw [prev.frame]
      rfl
    · intro r d
      rw [update_cell ok (prev.size.trans size) ap lt, prev.bits]
      have cut : d < i + 1 ↔ d < i ∨ d = i := by
        simp only [UInt64.lt_iff_toNat_lt, bound, ← UInt64.toNat_inj]
        omega
      rw [cut]
      constructor
      · rintro ((h | ⟨eq, earlier, used⟩) | ⟨eq, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨eq, Or.inl earlier, used⟩
        · exact Or.inr ⟨eq, Or.inr rfl, source⟩
      · rintro (h | ⟨eq, (earlier | same), used⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨eq, earlier, used⟩)
        · exact Or.inr ⟨eq, same⟩
  · rw [ite_eq_right hit, Bool.eq_false_iff.mpr hit, Bool.false_or]
    refine ⟨prev.frame, prev.size, ?_, prev.count, prev.strict, prev.changed⟩
    intro r d
    constructor
    · intro h
      rcases (prev.bits _ _).mp h with h | ⟨eq, earlier, used⟩
      · exact Or.inl h
      · exact Or.inr ⟨eq, by rw [UInt64.lt_iff_toNat_lt] at earlier ⊢; omega, used⟩
    · rintro (h | ⟨rfl, earlier, used⟩)
      · exact (prev.bits _ _).mpr (Or.inl h)
      by_cases eq : d = i
      · subst d
        refine ⟨ap, lt, ?_⟩
        apply Classical.byContradiction
        intro off
        exact hit ((missing _ _ _ _).mpr ⟨((atI q).mpr used).2.2, Bool.eq_false_iff.mpr off⟩)
      · exact (prev.bits _ _).mpr (Or.inr ⟨rfl, by
          rw [UInt64.lt_iff_toNat_lt] at earlier ⊢
          rw [← UInt64.toNat_inj] at eq
          omega, used⟩)

theorem union_run (ok : Input g b) (size : l.rrow.size = b.rrow.size)
    (ap : active b p) (aq : active b q) (j stop h : UInt64)
    (left : Nat) (endAt : i.toNat + left = b.nc.toNat)
    (prev : UnionAt b l u p q i grew) :
    ∃ v flag, UnionAt b l v p q b.nc flag ∧ ∀ out,
      Runs (.edges (j + 1) stop b.nc h (mul q b.nc) (schedule v p flag)) out →
      Runs (.bits i b.nc j stop (mul p b.nc) grew b.nc h (mul q b.nc) p u) out := by
  induction left generalizing i u grew with
  | zero =>
    have eq := UInt64.toNat_inj.mp endAt
    subst i
    exact ⟨u, grew, prev, fun _ => (next_parent _ _ _ _ _ _ _ _ _).before⟩
  | succ left ih =>
    have lt : i < b.nc := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have less : (i + 1).toNat + left = b.nc.toNat := by rw [successor lt]; omega
    obtain ⟨v, flag, result, run⟩ := ih less (union_step ok size ap aq lt prev)
    exact ⟨v, flag, result, fun out next =>
      (bit_step _ _ _ _ _ _ _ _ _ _ lt).before (run out next)⟩

end

section

-- Each queued flag implies a matching unprocessed entry. The converse
-- is unnecessary. This one-sided invariant tolerates duplicate work.
def pending (l : L) (h p : UInt64) : Prop :=
  ∃ k, h.toNat ≤ k ∧ l.queue[k]? = some p

def budget (b : L) := b.np.toNat + b.np.toNat * b.nc.toNat

structure Good (g : Network) (b l : L) (h : UInt64) : Prop where
  metadata : l.hasn = b.hasn ∧ l.pstart = b.pstart ∧ l.plist = b.plist
  rows : l.rrow.size = b.rrow.size
  flags : l.queued.size = b.queued.size
  bound : h.toNat ≤ l.queue.size
  charged : l.queue.size ≤ b.np.toNat + l.rrow.count true
  items : ∀ (k : Nat) r, l.queue[k]? = some r → active b r
  marked : ∀ r, active b r → sbool l.queued r = true → pending l h r
  direct : ∀ r d, g.direct r d → row b l r d
  sound : ∀ r d, row b l r d → Uses g r d

def Debt (g : Network) (b l : L) (h : UInt64) (unseen : UInt64 → UInt64 → Prop) : Prop :=
  ∀ r s d, g.edge r s → row b l s d → ¬row b l r d → pending l h s ∨ unseen r s

def Left (b : L) (q i r s : UInt64) : Prop :=
  s = q ∧ ∃ j, i ≤ j ∧ j < limit b q ∧ sw b.plist j = r

def quiet (_ _ : UInt64) : Prop := False

variable {g : Network} {b l u : L} {h p q i : UInt64} {flag : Bool}

theorem Good.length (inv : Good g b l h) (ok : Input g b) : l.queue.size ≤ budget b := by
  have count : l.rrow.count true ≤ l.rrow.size := Array.count_le_size
  rw [inv.rows, ok.rows] at count
  exact Nat.le_trans inv.charged (Nat.add_le_add_left count _)

theorem pending_push {l : L} (r p h : UInt64) :
    pending l h r → pending (enqueue l p) h r := by
  rintro ⟨k, after, hit⟩
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  exact ⟨k, after, by simp [enqueue, Array.getElem?_push, Nat.ne_of_lt lt, hit]⟩

theorem fresh_push (l : L) (p h : UInt64) (bound : h.toNat ≤ l.queue.size) :
    pending (enqueue l p) h p := by
  exact ⟨l.queue.size, bound, by simp [enqueue]⟩

theorem items_push (l b : L) (p : UInt64) (ap : active b p)
    (items : ∀ (k : Nat) r, l.queue[k]? = some r → active b r) :
    ∀ (k : Nat) r, (enqueue l p).queue[k]? = some r → active b r := by
  intro k r hit
  simp only [enqueue, Array.getElem?_push] at hit
  split at hit
  · cases hit
    exact ap
  · exact items k r hit

theorem pop_good (ok : Input g b) (inv : Good g b l h)
    (hit : l.queue[h.toNat]? = some q) :
    Good g b (takeChild l q) (inc h) ∧
    ∀ r, pending l h r → pending (takeChild l q) (inc h) r ∨ r = q := by
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  have aq := inv.items _ _ hit
  have fit : q.toNat < l.queued.size := by
    rw [inv.flags, ok.flags]
    exact UInt64.lt_iff_toNat_lt.mp aq.1
  have step : (inc h).toNat = h.toNat + 1 := by
    change (h + 1).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.le_trans lt (inv.length ok)) ok.capacity
  have rest : ∀ r, pending l h r → pending (takeChild l q) (inc h) r ∨ r = q := by
    rintro r ⟨k, after, mem⟩
    by_cases eq : k = h.toNat
    · subst k
      exact Or.inr (Option.some.inj (mem.symm.trans hit))
    · exact Or.inl ⟨k, by omega, mem⟩
  refine ⟨⟨inv.metadata, inv.rows, (set_size _ _ _).trans inv.flags,
    by rw [step]; exact lt, inv.charged, inv.items, ?_, inv.direct, inv.sound⟩, rest⟩
  intro r ar flag
  simp only [takeChild, set_read _ _ _ _ fit] at flag
  split at flag
  · contradiction
  · rename_i ne
    exact (rest r (inv.marked r ar flag)).resolve_right (Ne.symm ne)

theorem pop_debt (ok : Input g b) (inv : Good g b l h) (debt : Debt g b l h quiet)
    (hit : l.queue[h.toNat]? = some q) :
    Debt g b (takeChild l q) (inc h) (Left b q (first b q)) := by
  intro r s d edge used missing
  have owed := (debt r s d edge used missing).resolve_right id
  rcases (pop_good ok inv hit).2 s owed with pending | eq
  · exact Or.inl pending
  · subst s
    obtain ⟨j, range, found⟩ := ((ok.edge _ _).mp edge).2
    exact Or.inr ⟨rfl, j, range.1, range.2, found⟩

theorem schedule_bits (u b : L) (p r d : UInt64) (flag : Bool) :
    row b (schedule u p flag) r d ↔ row b u r d := by
  unfold schedule
  split <;> rfl

theorem preserved (union : UnionAt b l u p q b.nc flag) (r : UInt64)
    (pen : pending l h r) : pending (schedule u p flag) h r := by
  have same : pending u h r := by rw [union.frame]; exact pen
  unfold schedule
  split
  · exact pending_push _ _ _ same
  · exact same

theorem rescheduled (inv : Good g b l h) (union : UnionAt b l u p q b.nc flag)
    (r d : UInt64) (used : row b u r d) (old : ¬row b l r d) :
    pending (schedule u p flag) h r := by
  obtain ⟨eq, _, _⟩ := ((union.bits r d).mp used).resolve_left old
  subst r
  have changed := union.changed _ _ used old
  by_cases marked : sbool u.queued p = true
  · apply preserved union
    apply inv.marked _ used.1
    rw [union.frame] at marked
    exact marked
  · rw [schedule, changed, Bool.eq_false_iff.mpr marked]
    apply fresh_push
    rw [union.frame]
    exact inv.bound

theorem propagate_good (ok : Input g b) (inv : Good g b l h) (ap : active b p)
    (edge : g.edge p q) (union : UnionAt b l u p q b.nc flag) :
    Good g b (schedule u p flag) h := by
  have unchanged : u.hasn = l.hasn ∧ u.pstart = l.pstart ∧ u.plist = l.plist ∧
      u.queue = l.queue ∧ u.queued = l.queued := by
    rw [union.frame]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨nodes, starts, list, queue, flags⟩ := unchanged
  have upper := inv.charged
  have direct : ∀ r d, g.direct r d → row b (schedule u p flag) r d := by
    intro r d bit
    rw [schedule_bits, union.bits]
    exact Or.inl (inv.direct _ _ bit)
  have sound : ∀ r d, row b (schedule u p flag) r d → Uses g r d := by
    intro r d bit
    rw [schedule_bits, union.bits] at bit
    rcases bit with old | ⟨rfl, _, source⟩
    · exact inv.sound _ _ old
    · exact Uses.through edge (inv.sound _ _ source)
  have marked : ∀ r, active b r → sbool (schedule u p flag).queued r = true →
      pending (schedule u p flag) h r := by
    intro r ar on
    have fit : p.toNat < u.queued.size := by
      rw [flags, inv.flags, ok.flags]
      exact UInt64.lt_iff_toNat_lt.mp ap.1
    unfold schedule at on ⊢
    split at on
    · rename_i pushed
      rw [ite_eq_left pushed]
      simp only [enqueue, set_read _ _ _ _ fit] at on
      split at on
      · rename_i eq
        subst r
        exact fresh_push _ _ _ (queue.symm ▸ inv.bound)
      · apply pending_push
        rw [flags] at on
        unfold pending
        rw [queue]
        exact inv.marked _ ar on
    · rename_i notPushed
      rw [ite_eq_right notPushed]
      rw [flags] at on
      unfold pending
      rw [queue]
      exact inv.marked _ ar on
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, marked, direct, sound⟩
  · unfold schedule
    split <;> exact ⟨nodes.trans inv.metadata.1, starts.trans inv.metadata.2.1,
      list.trans inv.metadata.2.2⟩
  · unfold schedule
    split <;> exact union.size.trans inv.rows
  · unfold schedule
    split
    · exact (set_size _ _ _).trans ((congrArg Array.size flags).trans inv.flags)
    · exact (congrArg Array.size flags).trans inv.flags
  · unfold schedule
    split
    · simp only [enqueue, Array.size_push, queue]
      exact Nat.le_succ_of_le inv.bound
    · exact queue.symm ▸ inv.bound
  · unfold schedule
    split
    · rename_i pushed
      have more := union.strict (Bool.and_eq_true _ _ |>.mp pushed).1
      simp only [enqueue, Array.size_push, queue]
      omega
    · rw [queue]
      exact Nat.le_trans upper (Nat.add_le_add_left union.count _)
  · have items : ∀ (k : Nat) r, u.queue[k]? = some r → active b r := by
      rw [queue]
      exact inv.items
    unfold schedule
    split
    · exact items_push _ _ _ ap items
    · exact items

theorem propagate_debt (inv : Good g b l h) (debt : Debt g b l h (Left b q i))
    (lt : i < limit b q) (parent : sw b.plist i = p)
    (union : UnionAt b l u p q b.nc flag) :
    Debt g b (schedule u p flag) h (Left b q (i + 1)) := by
  intro r s d edge used missing
  rw [schedule_bits] at used
  rw [schedule_bits, union.bits] at missing
  by_cases old : row b l s d
  · rcases debt r s d edge old (fun yes => missing (Or.inl yes)) with pen | ⟨rfl, j, ge, before, eq⟩
    · exact Or.inl (preserved union _ pen)
    · by_cases same : j = i
      · subst j
        exact (missing (Or.inr ⟨eq.symm.trans parent, old.2.1, old⟩)).elim
      · refine Or.inr ⟨rfl, j, ?_, before, eq⟩
        rw [UInt64.le_iff_toNat_le, successor lt]
        rw [← UInt64.toNat_inj] at same
        rw [UInt64.le_iff_toNat_le] at ge
        omega
  · exact Or.inl (rescheduled inv union _ _ used old)

theorem parent_run (ok : Input g b) (aq : active b q) (inv : Good g b l h)
    (debt : Debt g b l h (Left b q i)) (beginAt : first b q ≤ i)
    (left : Nat) (endAt : i.toNat + left = (limit b q).toNat) :
    ∃ v, Good g b v h ∧ Debt g b v h quiet ∧ ∀ out,
      Runs (.pull b.nc h v) out →
      Runs (.edges i (limit b q) b.nc h (mul q b.nc) l) out := by
  induction left generalizing l i with
  | zero =>
    have eq := UInt64.toNat_inj.mp endAt
    subst i
    refine ⟨l, inv, ?_, fun _ => (visited _ _ _ _ _).before⟩
    intro r s d e bit missing
    rcases debt r s d e bit missing with pen | ⟨_, j, ge, lt, _⟩
    · exact Or.inl pen
    · exact (UInt64.not_le.mpr lt ge).elim
  | succ left ih =>
    have lt : i < limit b q := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have ap := ok.valid q i aq ⟨beginAt, lt⟩
    have edge := (ok.edge (sw b.plist i) q).mpr ⟨aq, i, ⟨beginAt, lt⟩, rfl⟩
    obtain ⟨u, flag, union, bits⟩ := union_run ok inv.rows ap aq i (limit b q) h
      b.nc.toNat (by simp) (union_zero b l _ _)
    have beginNext : first b q ≤ i + 1 := by
      rw [UInt64.le_iff_toNat_le, successor lt]
      exact Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp beginAt)
    have endNext : (i + 1).toNat + left = (limit b q).toNat := by rw [successor lt]; omega
    obtain ⟨v, good, paid, run⟩ := ih (propagate_good ok inv ap edge union)
      (propagate_debt inv debt lt rfl union) beginNext endNext
    exact ⟨v, good, paid, fun out next =>
      (visit _ _ _ _ _ _ _ (by rw [inv.metadata.2.2]) lt).before (bits out (run out next))⟩

end

section

variable {g : Network} {b l : L} {h p q i : UInt64}

theorem queue_length (ok : Input g b) (inv : Good g b l h) :
    l.queue.size.toUInt64.toNat = l.queue.size := by
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (inv.length ok) ok.capacity)

def Settled (g : Network) (b l : L) (h : UInt64) : Prop :=
  ∃ v, Runs (.pull b.nc h l) v ∧ Good g b v v.queue.size.toUInt64 ∧ Closed g (row b v)

theorem exhausted (ok : Input g b) (inv : Good g b l h) (debt : Debt g b l h quiet)
    (stop : h ≥ l.queue.size.toUInt64) : Settled g b l h := by
  have size := queue_length ok inv
  have atEnd := UInt64.le_iff_toNat_le.mp stop
  rw [size] at atEnd
  have eq : h = l.queue.size.toUInt64 := by
    rw [← UInt64.toNat_inj, size]
    exact Nat.le_antisymm inv.bound atEnd
  refine ⟨l, done _ _ _ stop, eq ▸ inv, inv.direct, ?_⟩
  intro r s d e bit
  apply Classical.byContradiction
  intro missing
  obtain ⟨k, after, hit⟩ := (debt _ _ _ e bit missing).resolve_right id
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  omega

-- Each initial package accounts for at most one queue entry. Every
-- requeue is charged to at least one new bit. Thus the head can advance
-- at most np + np * nc times even around a dependency cycle.
theorem worklist (ok : Input g b) (inv : Good g b l h) (debt : Debt g b l h quiet)
    (left : Nat) (endAt : h.toNat + left = budget b) :
    Settled g b l h := by
  induction left generalizing l h with
  | zero =>
    apply exhausted ok inv debt
    apply UInt64.le_iff_toNat_le.mpr
    rw [queue_length ok inv]
    exact Nat.le_trans (inv.length ok) (Nat.le_of_eq endAt.symm)
  | succ left ih =>
    by_cases stop : h ≥ l.queue.size.toUInt64
    · exact exhausted ok inv debt stop
    have size := queue_length ok inv
    have go := UInt64.not_le.mp stop
    have head := UInt64.lt_iff_toNat_lt.mp go
    rw [size] at head
    have atHead := Array.getElem?_eq_getElem head
    have aq := inv.items _ _ atHead
    have hit : sw l.queue h = l.queue[h.toNat] := by rw [word_read, atHead]; rfl
    obtain ⟨u, stable, paid, resume⟩ := parent_run ok aq (pop_good ok inv atHead).1
      (pop_debt ok inv debt atHead) (UInt64.le_refl _) _
      (Nat.add_sub_of_le (UInt64.le_iff_toNat_le.mp (ok.ordered _ aq)))
    have step : (inc h).toNat = h.toNat + 1 := successor go
    obtain ⟨v, run, good, closed⟩ := ih stable paid (by omega)
    refine ⟨v, (pop _ _ _ _ hit go).before ?_, good, closed⟩
    rw [inv.metadata.2.1]
    exact resume v run

structure Initial (g : Network) (b l : L) (i : UInt64) : Prop where
  good : Good g b l 0
  size : l.queue.size ≤ i.toNat
  pendingBelow : ∀ r, active b r → r < i → pending l 0 r

theorem begin_queue (ok : Input g b) : Initial g b { b with queue := #[] } 0 := by
  refine ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, Nat.le_refl _, Nat.zero_le _, ?_, ?_, ?_, ?_⟩,
    Nat.le_refl _, ?_⟩
  · simp
  · intro r ar set
    simp [ok.clear _ ar] at set
  · exact fun r d => (ok.direct r d).mp
  · exact fun r d hit => Uses.localUse ((ok.direct r d).mpr hit)
  · simp

theorem extend_queue (ok : Input g b) (init : Initial g b l i) (go : i < b.np) :
    Initial g b (seed l i) (i + 1) := by
  have inv := init.good
  have step := successor go
  have bound := init.size
  have lt := UInt64.lt_iff_toNat_lt.mp go
  have fit : i.toNat < l.queued.size := by rw [inv.flags, ok.flags]; exact lt
  have below : ∀ r, r < i + 1 → r = i ∨ r < i := by
    intro r before
    simp only [UInt64.lt_iff_toNat_lt, step] at before
    rw [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]
    omega
  rw [seed, inv.metadata.1]
  split
  · rename_i included
    have ai : active b i := ⟨go, included⟩
    refine ⟨⟨inv.metadata, inv.rows, (set_size _ _ _).trans inv.flags, Nat.zero_le _, ?_,
      items_push _ _ _ ai inv.items, ?_, inv.direct, inv.sound⟩, ?_, ?_⟩
    · simp only [enqueue, Array.size_push]
      omega
    · intro r ar flag
      simp only [enqueue, set_read _ _ _ _ fit] at flag
      split at flag
      · rename_i eq
        subst r
        exact fresh_push _ _ _ (Nat.zero_le _)
      · exact pending_push _ _ _ (inv.marked _ ar flag)
    · simp only [enqueue, Array.size_push, step]
      omega
    · intro r ar before
      rcases below r before with rfl | earlier
      · exact fresh_push _ _ _ (Nat.zero_le _)
      · exact pending_push _ _ _ (init.pendingBelow r ar earlier)
  · rename_i inactive
    refine ⟨inv, by omega, ?_⟩
    intro r ar before
    rcases below r before with rfl | earlier
    · exact (inactive ar.2).elim
    · exact init.pendingBelow r ar earlier

theorem init_run (ok : Input g b) (init : Initial g b l i)
    (left : Nat) (endAt : i.toNat + left = b.np.toNat) :
    ∃ v, Runs (.init i b.np b.nc l) v ∧ Good g b v v.queue.size.toUInt64 ∧ Closed g (row b v) := by
  induction left generalizing l i with
  | zero =>
    have eq := UInt64.toNat_inj.mp endAt
    subst i
    have debt : Debt g b l 0 quiet := by
      intro r s _ e _ _
      have activeChild := ((ok.edge r s).mp e).1
      exact Or.inl (init.pendingBelow _ activeChild activeChild.1)
    obtain ⟨v, run, good, closed⟩ := worklist ok init.good debt (budget b) (by simp)
    exact ⟨v, (seeded _ _ _).before run, good, closed⟩
  | succ left ih =>
    have lt := UInt64.lt_iff_toNat_lt.mpr (show i.toNat < b.np.toNat by omega)
    obtain ⟨v, run, good, closed⟩ := ih (extend_queue ok init lt) (by rw [successor lt]; omega)
    exact ⟨v, (seed_step _ _ _ _ lt).before run, good, closed⟩

-- Both emitted paths terminate, exhaust the queue and compute precisely
-- the inductive uses. No closed-row assumption is made.
theorem emitted_closure (ok : Input g b) :
    ∃ v, Runs (.entry b) v ∧ v.queue.size ≤ budget b ∧
      ∀ r d, row b v r d ↔ Uses g r d := by
  obtain ⟨v, run, good, closed⟩ := init_run ok (begin_queue ok) b.np.toNat (by simp)
  exact ⟨v, (enter b).before run, good.length ok,
    fun r d => ⟨good.sound r d, fun used => least_closed g _ closed used⟩⟩

end

section

-- The actual bit predicate is shared by propagation, package ceilings
-- and edge budgets. The latter two loops read precomputed masks.
structure Masks (g : Network) where
  node : UInt64 → UInt64 → Bool
  edge : UInt64 → UInt64 → UInt64 → Bool
  nodes : ∀ p c, node p c = true ↔ g.ceiling p c
  edges : ∀ p q c, edge p q c = true ↔ g.budget p q c

def allowed (b v : L) (p : UInt64) (mask : UInt64 → Bool) : Prop :=
  ∀ c, c < b.nc → missing_capability (sbool v.rrow (addr b p c)) (mask c) = false

def Within {g : Network} (m : Masks g) (b v : L) : Prop :=
  (∀ p, active b p → allowed b v p (m.node p)) ∧
    ∀ p q, g.edge p q → allowed b v q (m.edge p q)

theorem bit_allowed (required present : Bool) :
    missing_capability required present = false ↔ (required = true → present = true) := by
  cases required <;> cases present <;> decide

theorem allowed_iff {b : L} {p : UInt64} (ap : active b p) (v : L) (mask : UInt64 → Bool) :
    allowed b v p mask ↔ ∀ c, row b v p c → mask c = true := by
  constructor
  · intro h c bit
    exact (bit_allowed _ _).mp (h _ bit.2.1) bit.2.2
  · intro h c lt
    exact (bit_allowed _ _).mpr (fun bit => h c ⟨ap, lt, bit⟩)

theorem worklist_ceiling {g : Network} {b : L} (ok : Input g b) (m : Masks g) :
    ∃ v, (∃ n, ∀ f, execute (f + n) (.entry b) = ((), v)) ∧
      (∃ n, ∀ f, «propagate$fuel» (f + n) b = some ((), v)) ∧
      (Within m b v ↔ ∃ solution, Checked g solution) := by
  obtain ⟨v, run, _, exactRows⟩ := emitted_closure ok
  refine ⟨v, run.code, run.proof, ?_⟩
  rw [ceiling_exact]
  constructor
  · rintro ⟨nodes, edges⟩
    constructor
    · intro p c used
      have bit := (exactRows _ _).mpr used
      exact (m.nodes _ _).mp ((allowed_iff bit.1 _ _).mp (nodes p bit.1) c bit)
    · intro p q c e used
      have bit := (exactRows _ _).mpr used
      exact (m.edges _ _ _).mp ((allowed_iff bit.1 _ _).mp (edges p q e) c bit)
  · rintro ⟨nodes, edges⟩
    constructor
    · intro p ap
      exact (allowed_iff ap _ _).mpr (fun c bit => (m.nodes _ _).mpr (nodes p c ((exactRows _ _).mp bit)))
    · intro p q e
      have aq := ((ok.edge p q).mp e).1
      exact (allowed_iff aq _ _).mpr (fun c bit =>
        (m.edges _ _ _).mpr (edges p q c e ((exactRows _ _).mp bit)))

end

end Vesper.LoomCorrespondence
