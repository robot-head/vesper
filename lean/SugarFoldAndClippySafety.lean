-- §19.7. Model the evidence required to publish a fold. The checker supplies
-- canonical helper identities, lexical provenance and the ordered typed trace.
-- This model does not certify the parser or the production trace extractor.
noncomputable section
namespace Vesper.SugarFoldSafety

abbrev SymId := Nat
abbrev Cost := Nat

inductive PassMode where
  | sharedIn | exclInout | writeOut | consumeSink

inductive VisibilityTier where
  | lexScope | directDep | currentPkg | stdPrelude | transitiveExcluded

def VisibilityTier.rank : VisibilityTier → Nat
  | .lexScope => 4
  | .directDep => 3
  | .currentPkg => 2
  | .stdPrelude => 1
  | .transitiveExcluded => 0

def VisibilityTier.admissible (t : VisibilityTier) : Prop := 0 < t.rank

-- A normalized node records the resolved definition and ordered operands.
-- Branches and sequencing are distinct operators. Repeated occurrences of a
-- hole look up the same capture, including its evaluation position.
inductive Core where
  | atom (id : SymId)
  | node (op : SymId) (left right : Core)

inductive Template where
  | hole (slot : Nat)
  | atom (id : SymId)
  | node (op : SymId) (left right : Template)

def enforest (args : Nat → Core) : Template → Core
  | .hole i => args i
  | .atom id => .atom id
  | .node op l r => .node op (enforest args l) (enforest args r)

inductive Matches (args : Nat → Core) : Template → Core → Prop where
  | hole (i : Nat) : Matches args (.hole i) (args i)
  | atom (id : SymId) : Matches args (.atom id) (.atom id)
  | node {op : SymId} {l r : Template} {a b : Core} :
      Matches args l a → Matches args r b →
      Matches args (.node op l r) (.node op a b)

theorem inversion_roundtrip {args : Nat → Core} {rhs : Template} {src : Core}
    (matched : Matches args rhs src) : enforest args rhs = src := by
  induction matched with
  | hole => rfl
  | atom => rfl
  | node _ _ left right =>
    unfold enforest
    rw [left, right]

structure Loan where
  mode : PassMode
  root : SymId
  fields : List SymId

structure SugarRule where
  kw : SymId
  tier : VisibilityTier
  rhs : Template
  loans : List Loan
  emitsEffs : List SymId
  foldedCost : Cost

structure Site where
  expr : Core
  loans : List Loan
  effects : List SymId
  cost : Cost
  rootScope : Prop
  temporaryEscapes : Prop

structure Admitted (rule : SugarRule) (args : Nat → Core) (site : Site) : Prop where
  visible : rule.tier.admissible
  authored : site.rootScope
  closed : ¬ site.temporaryEscapes
  matched : Matches args rule.rhs site.expr
  modes : rule.loans = site.loans
  effects : ∀ e ∈ rule.emitsEffs, e ∈ site.effects
  cheaper : rule.foldedCost < site.cost

-- The observation may include the entire effect, evaluation and drop trace.
theorem sugar_fold_roundtrip_preserves_eval {Val : Type} (eval : Core → Val)
    {rule : SugarRule} {args : Nat → Core} {site : Site}
    (h : Admitted rule args site) :
    eval (enforest args rule.rhs) = eval site.expr ∧
    rule.loans = site.loans ∧ (∀ e ∈ rule.emitsEffs, e ∈ site.effects) ∧
    rule.foldedCost < site.cost :=
  ⟨congrArg eval (inversion_roundtrip h.matched), h.modes, h.effects, h.cheaper⟩

-- All contenders cover the same span, so minimizing replacement cost
-- maximizes savings. A winner must strictly beat every other contender.
def Beats (x y : SugarRule) : Prop :=
  y.tier.rank < x.tier.rank ∨
    (y.tier.rank = x.tier.rank ∧ x.foldedCost < y.foldedCost)

def Eligible (graph : List SugarRule) (s : Site) (r : SugarRule) : Prop :=
  r ∈ graph ∧ ∃ args, Admitted r args s

structure Selected (graph : List SugarRule) (s : Site) (winner : SugarRule) : Prop where
  eligible : Eligible graph s winner
  best : ∀ other, Eligible graph s other → winner = other ∨ Beats winner other

theorem transitive_sugar_never_selected {g : List SugarRule} {s : Site}
    {r : SugarRule} (excluded : r.tier = .transitiveExcluded) : ¬ Selected g s r := by
  intro h
  obtain ⟨_, fold⟩ := h.eligible.2
  have visible := fold.visible
  rw [excluded] at visible
  exact Nat.lt_irrefl 0 visible

theorem selected_unique_and_cheaper {g : List SugarRule} {s : Site} {x y : SugarRule}
    (hx : Selected g s x) (hy : Selected g s y) :
    x = y ∧ x.foldedCost < s.cost := by
  obtain ⟨_, fold⟩ := hx.eligible.2
  refine ⟨?_, fold.cheaper⟩
  rcases hx.best y hy.eligible with eq | xy
  · exact eq
  rcases hy.best x hx.eligible with eq | yx
  · exact eq.symm
  rcases xy with higher | ⟨rank, cheaper⟩
  · rcases yx with lower | ⟨same, _⟩
    · exact (Nat.lt_asymm higher lower).elim
    · exact (Nat.ne_of_lt higher same.symm).elim
  · rcases yx with higher | ⟨_, dearer⟩
    · exact (Nat.ne_of_lt higher rank.symm).elim
    · exact (Nat.lt_asymm cheaper dearer).elim

theorem equal_savings_tie_blocks_fix {g : List SugarRule} {s : Site} {x y : SugarRule}
    (other : Eligible g s y) (distinct : x ≠ y)
    (rank : y.tier.rank = x.tier.rank) (cost : x.foldedCost = y.foldedCost) :
    ¬ Selected g s x := by
  intro winner
  rcases winner.best y other with eq | higher | ⟨_, cheaper⟩
  · exact distinct eq
  · exact Nat.ne_of_lt higher rank
  · exact Nat.ne_of_lt cheaper cost

def synthUse (env : SymId → Option SymId) (kw targetDef : SymId) : SymId → Option SymId :=
  fun x => if x = kw then some targetDef else env x

theorem import_synth_preserves_existing_resolution
    (env : SymId → Option SymId) (kw targetDef : SymId) (fresh : env kw = none) :
    synthUse env kw targetDef kw = some targetDef ∧
    ∀ x defId, env x = some defId → synthUse env kw targetDef x = some defId := by
  refine ⟨by simp [synthUse], ?_⟩
  intro x defId bound
  have distinct : x ≠ kw := by
    intro eq
    rw [eq, fresh] at bound
    cases bound
  simp [synthUse, distinct, bound]

end Vesper.SugarFoldSafety
