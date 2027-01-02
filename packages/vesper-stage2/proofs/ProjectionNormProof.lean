import ProjectionNormExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace ProjectionNorm

def replayFuel : Nat := 256

def truncateName (x : UInt64) : UInt32 := UInt32.ofInt (↑x.toNat : Int)

def unknown (absent : UInt64) : LoanStep := ⟨2,0,0,absent,absent⟩
def interval (lo hi absent : UInt64) : LoanStep := ⟨1,lo,hi,absent,absent⟩
def admissible (view step : LoanStep) : Prop :=
  view.kind = 1 ∧ (step.kind = 4 ∨ step.kind = 1) ∧
  view.start < view.end ∧ step.start < step.end ∧ step.end ≤ view.end - view.start

theorem literal_present (rows : Array Ex) (i absent : UInt64) (x : Ex)
    (row : rows[i.toNat]? = some x) (kind : x.kind = 1) (tag : x.a = 0) (sign : x.c = 0) :
    literal_index rows i absent = x.b := by
  simp [literal_index, Id.run, pure, row,kind,tag,sign]

theorem literal_missing (rows : Array Ex) (i absent : UInt64) (row : rows[i.toNat]? = none) :
    literal_index rows i absent = absent := by
  simp [literal_index, Id.run, pure, row]

theorem literal_refused (rows : Array Ex) (i absent : UInt64) (x : Ex)
    (row : rows[i.toNat]? = some x) (bad : ¬ (x.kind = 1 ∧ x.a = 0 ∧ x.c = 0)) :
    literal_index rows i absent = absent := by
  by_cases k : x.kind = 1 <;> by_cases a : x.a = 0 <;> by_cases c : x.c = 0 <;>
    simp [literal_index, Id.run, pure, row,k,a,c,bad] at *

theorem index_position (rows : Array Ex) (i lower upper absent : UInt64) (range : Bool) (x : Ex)
    (row : rows[i.toNat]? = some x) (notRange : ¬ (x.kind = 8 ∧ range = true))
    (value : literal_index rows i absent ≠ absent) :
    loan_position rows i range lower upper absent =
      ⟨4,literal_index rows i absent,literal_index rows i absent+1,absent,absent⟩ := by
  cases range <;> by_cases k : x.kind = 8 <;>
    simp [loan_position, Id.run, pure,row,k,notRange,value] at *

theorem index_unknown (rows : Array Ex) (i lower upper absent : UInt64) (range : Bool) (x : Ex)
    (row : rows[i.toNat]? = some x) (notRange : ¬ (x.kind = 8 ∧ range = true))
    (value : literal_index rows i absent = absent) :
    loan_position rows i range lower upper absent = unknown absent := by
  cases range <;> by_cases k : x.kind = 8 <;>
    simp [loan_position, Id.run, pure,row,k,notRange,value,unknown] at *

theorem literal_range (rows : Array Ex) (i lower upper absent : UInt64) (x : Ex)
    (row : rows[i.toNat]? = some x) (kind : x.kind = 8)
    (nonempty : literal_index rows x.b absent < literal_index rows x.c absent)
    (present : literal_index rows x.c absent ≠ absent) :
    loan_position rows i true lower upper absent =
      interval (literal_index rows x.b absent) (literal_index rows x.c absent) absent := by
  simp [loan_position, Id.run, pure,row,kind,nonempty,present,interval]

theorem named_range (rows : Array Ex) (i lower upper absent : UInt64) (x : Ex)
    (row : rows[i.toNat]? = some x) (kind : x.kind = 8)
    (invalid : ¬ (literal_index rows x.b absent < literal_index rows x.c absent ∧ literal_index rows x.c absent ≠ absent))
    (named : lower ≠ absent ∨ upper ≠ absent) :
    loan_position rows i true lower upper absent =
      ⟨3,literal_index rows x.b absent,literal_index rows x.c absent,lower,upper⟩ := by
  by_cases lt : literal_index rows x.b absent < literal_index rows x.c absent <;>
    by_cases present : literal_index rows x.c absent = absent <;>
    by_cases low : lower = absent <;> by_cases up : upper = absent <;>
    simp [loan_position, Id.run, pure,row,kind,lt,present,low,up,invalid,named] at *

theorem unnamed_invalid_range (rows : Array Ex) (i absent : UInt64) (x : Ex)
    (row : rows[i.toNat]? = some x) (kind : x.kind = 8)
    (invalid : ¬ (literal_index rows x.b absent < literal_index rows x.c absent ∧ literal_index rows x.c absent ≠ absent)) :
    loan_position rows i true absent absent absent = unknown absent := by
  by_cases lt : literal_index rows x.b absent < literal_index rows x.c absent <;>
    by_cases present : literal_index rows x.c absent = absent <;>
    simp [loan_position, Id.run, pure,row,kind,lt,present,invalid,unknown] at *

theorem missing_position (rows : Array Ex) (i lower upper absent : UInt64) (range : Bool)
    (row : rows[i.toNat]? = none) :
    loan_position rows i range lower upper absent = unknown absent := by
  simp [loan_position, Id.run, pure,row,unknown]

theorem index_link_range (rows : Array Ex) (i lower upper absent : UInt64) (x : Ex)
    (row : rows[i.toNat]? = some x) (kind : x.kind = 8) :
    index_link rows true lower upper i absent = loan_position rows i true lower upper absent := by
  simp [index_link, Id.run, pure,row,kind]

theorem index_link_nonrange (rows : Array Ex) (i lower upper absent : UInt64) :
    index_link rows false lower upper i absent = loan_position rows i false absent absent absent := by
  cases row : rows[i.toNat]? <;> simp [index_link, Id.run, pure,row]

theorem compose_admitted (view step : LoanStep) (ok : admissible view step) :
    compose_projection view step =
      some { step with start := view.start + step.start, «end» := view.start + step.end } := by
  rcases ok with ⟨v, k, vlt, slt, within⟩
  rcases k with k | k <;>
    simp [compose_projection, Id.run, pure,v,k,vlt,slt,within]

theorem compose_refused (view step : LoanStep) (no : ¬ admissible view step) :
    compose_projection view step = none := by
  by_cases v : view.kind = 1
  · by_cases k4 : step.kind = 4
    · by_cases vlt : view.start < view.end <;> by_cases slt : step.start < step.end <;>
        by_cases within : step.end ≤ view.end-view.start <;>
        simp [compose_projection, Id.run, pure,v,k4,vlt,slt,within,admissible] at *
    · by_cases k1 : step.kind = 1
      · by_cases vlt : view.start < view.end <;> by_cases slt : step.start < step.end <;>
          by_cases within : step.end ≤ view.end-view.start <;>
          simp [compose_projection, Id.run, pure,v,k4,k1,vlt,slt,within,admissible] at *
      · simp [compose_projection, Id.run, pure,v,k4,k1]
  · simp [compose_projection, Id.run, pure,v]

theorem compose_footprint (view step out : LoanStep) (ok : admissible view step)
    (result : compose_projection view step = some out) :
    out.start.toNat = view.start.toNat + step.start.toNat ∧
    out.end.toNat = view.start.toNat + step.end.toNat ∧
    view.start.toNat ≤ out.start.toNat ∧
    out.start.toNat < out.end.toNat ∧
    out.end.toNat ≤ view.end.toNat := by
  rw [compose_admitted view step ok] at result
  cases result
  rcases ok with ⟨v,k,vlt,slt,within⟩
  have vle : view.start ≤ view.end := by
    rw [UInt64.le_iff_toNat_le]
    have h := UInt64.lt_iff_toNat_lt.mp vlt
    omega
  have h1 := UInt64.lt_iff_toNat_lt.mp slt
  have h2 := UInt64.le_iff_toNat_le.mp within
  have sub : (view.end-view.start).toNat = view.end.toNat-view.start.toNat := by
    simp [UInt64.toNat_sub_of_le view.end view.start vle]
  rw [sub] at h2
  have h3 := UInt64.lt_iff_toNat_lt.mp vlt
  have fit := UInt64.toNat_lt view.end
  have a : view.start.toNat + step.start.toNat < 2^64 := by omega
  have b : view.start.toNat + step.end.toNat < 2^64 := by omega
  simp [UInt64.toNat_add, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
  omega

theorem compose_preserves_extent (view step out : LoanStep) (ok : admissible view step)
    (result : compose_projection view step = some out) :
    out.end.toNat-out.start.toNat = step.end.toNat-step.start.toNat := by
  have h := compose_footprint view step out ok result
  omega

theorem push_empty (path : Array LoanStep) (step : LoanStep) (empty : path.back? = none) :
    push_projection path step = ((),path.push step) := by
  simp [push_projection, Id.run, pure,empty] <;> rfl

theorem push_uncomposable (path : Array LoanStep) (step view : LoanStep) (back : path.back? = some view)
    (no : ¬ admissible view step) :
    push_projection path step = ((),path.push step) := by
  simp [push_projection, Id.run, pure,back,compose_refused view step no] <;> rfl

theorem push_composed (path : Array LoanStep) (step view joined : LoanStep) (back : path.back? = some view)
    (yes : compose_projection view step = some joined) :
    push_projection path step = ((),path.setIfInBounds (path.size.toUInt64-1).toNat joined) := by
  simp [push_projection, Id.run, pure,back,yes] <;> rfl

theorem place_name (rows : Array Ex) (i absent : UInt64) (r : Ex) (row : rows[i.toNat]? = some r) (kind : r.kind = 2) :
    place_link rows i absent = ⟨absent,absent,truncateName r.a,false⟩ := by
  simp [place_link, Id.run, pure, truncateName,row,kind]

theorem place_field (rows : Array Ex) (i absent : UInt64) (r : Ex) (row : rows[i.toNat]? = some r) (kind : r.kind = 5) :
    place_link rows i absent = ⟨r.a,r.b,truncateName absent,true⟩ := by
  simp [place_link, Id.run, pure, truncateName,row,kind]

theorem place_index (rows : Array Ex) (i absent : UInt64) (r : Ex) (row : rows[i.toNat]? = some r) (kind : r.kind = 6) :
    place_link rows i absent = ⟨r.a,r.b,truncateName absent,false⟩ := by
  simp [place_link, Id.run, pure, truncateName,row,kind]

theorem place_missing (rows : Array Ex) (i absent : UInt64) (row : rows[i.toNat]? = none) :
    place_link rows i absent = ⟨absent,absent,truncateName absent,false⟩ := by
  simp [place_link, Id.run, pure, truncateName,row]

theorem place_other (rows : Array Ex) (i absent : UInt64) (r : Ex) (row : rows[i.toNat]? = some r)
    (field : r.kind ≠ 5) (index : r.kind ≠ 6) (name : r.kind ≠ 2) :
    place_link rows i absent = ⟨absent,absent,truncateName absent,false⟩ := by
  simp [place_link, Id.run, pure, truncateName,row,field,index,name]

abbrev chainLoop (f : Nat) (cur budget absent : UInt64) (links : Array PlaceLink) (rows : Array Ex) :=
  «$block_loan_chain_1$fuel» (m := Option) f cur budget absent links rows

theorem chain_start (f : Nat) (rows : Array Ex) (i absent : UInt64) (links : Array PlaceLink) :
    «loan_chain$fuel» (m := Option) (f+2) rows i absent links =
      chainLoop f i rows.size.toUInt64 absent links rows := by
  simp [«loan_chain$fuel»,chainLoop]

theorem chain_budget (f : Nat) (rows : Array Ex) (i budget absent : UInt64) (links : Array PlaceLink)
    (h : ¬ budget > 0) :
    chainLoop (f+3) i budget absent links rows = some (truncateName absent,links) := by
  simp [chainLoop, «$block_loan_chain_1$fuel», «$block_loan_chain_2$fuel», «$block_loan_chain_3$fuel», «$block_loan_chain_4$fuel», «$block_loan_chain_5$fuel», «$block_loan_chain_6$fuel», «$block_loan_chain_7$fuel», «$block_loan_chain_8$fuel»,h,truncateName]

theorem chain_root (f : Nat) (rows : Array Ex) (i budget absent : UInt64) (links : Array PlaceLink) (l : PlaceLink)
    (h : budget > 0) (link : place_link rows i absent = l) (endLink : l.parent = absent) :
    chainLoop (f+3) i budget absent links rows = some (l.root,links) := by
  simp [chainLoop, «$block_loan_chain_1$fuel», «$block_loan_chain_2$fuel», «$block_loan_chain_3$fuel», «$block_loan_chain_4$fuel», «$block_loan_chain_5$fuel», «$block_loan_chain_6$fuel», «$block_loan_chain_7$fuel», «$block_loan_chain_8$fuel»,h,link,endLink]

theorem chain_next (f : Nat) (rows : Array Ex) (i budget absent : UInt64) (links : Array PlaceLink) (l : PlaceLink)
    (h : budget > 0) (link : place_link rows i absent = l) (next : l.parent ≠ absent) :
    chainLoop (f+5) i budget absent links rows = chainLoop f l.parent (budget-1) absent (links.push l) rows := by
  simp [chainLoop, «$block_loan_chain_1$fuel», «$block_loan_chain_2$fuel», «$block_loan_chain_3$fuel», «$block_loan_chain_4$fuel», «$block_loan_chain_5$fuel», «$block_loan_chain_6$fuel», «$block_loan_chain_7$fuel», «$block_loan_chain_8$fuel»,h,link,next]

inductive ChainTrace (rows : Array Ex) (absent : UInt64) : UInt64 → UInt64 → Array PlaceLink → UInt32 → Array PlaceLink → Nat → Prop where
  | budget (i budget : UInt64) (links : Array PlaceLink) (h : ¬ budget > 0) :
      ChainTrace rows absent i budget links (truncateName absent) links 3
  | root (i budget : UInt64) (links : Array PlaceLink) (l : PlaceLink) (h : budget > 0)
      (link : place_link rows i absent = l) (endLink : l.parent = absent) :
      ChainTrace rows absent i budget links l.root links 3
  | next (i budget : UInt64) (links : Array PlaceLink) (l : PlaceLink) (h : budget > 0)
      (link : place_link rows i absent = l) (hasParent : l.parent ≠ absent)
      {root : UInt32} {out : Array PlaceLink} {cost : Nat}
      (t : ChainTrace rows absent l.parent (budget-1) (links.push l) root out cost) :
      ChainTrace rows absent i budget links root out (cost+5)

theorem chain_trace {rows absent i budget links root out cost} (t : ChainTrace rows absent i budget links root out cost) :
    chainLoop cost i budget absent links rows = some (root,out) := by
  induction t with
  | budget i budget links h => exact chain_budget 0 rows i budget absent links h
  | root i budget links l h link endLink => exact chain_root 0 rows i budget absent links l h link endLink
  | next i budget links l h link next t ih => exact (chain_next _ rows i budget absent links l h link next).trans ih

theorem chain_entry_trace {rows absent i links root out cost}
    (t : ChainTrace rows absent i rows.size.toUInt64 links root out cost) :
    «loan_chain$fuel» (m := Option) (cost+2) rows i absent links = some (root,out) := by
  exact (chain_start cost rows i absent links).trans (chain_trace t)

theorem read_field (position : Array LoanStep) (l : PlaceLink) (i absent : UInt64) (h : l.field = true) :
    read_link position l i absent = loan_field (truncateName l.operand) absent := by
  simp [read_link, Id.run, pure,h,truncateName]

theorem read_index (position : Array LoanStep) (l : PlaceLink) (i absent : UInt64) (s : LoanStep)
    (h : l.field = false) (row : position[i.toNat]? = some s) :
    read_link position l i absent = s := by
  simp [read_link, Id.run, pure,h,row]

theorem read_missing_index (position : Array LoanStep) (l : PlaceLink) (i absent : UInt64)
    (h : l.field = false) (row : position[i.toNat]? = none) :
    read_link position l i absent = unknown absent := by
  simp [read_link, Id.run, pure,h,row,unknown]

abbrev applyLoop (f : Nat) (i absent : UInt64) (links : Array PlaceLink) (path position : Array LoanStep) :=
  «$block_apply_chain_1$fuel» (m := Option) f i absent links path position

theorem apply_start (f : Nat) (links : Array PlaceLink) (position path : Array LoanStep) (absent : UInt64) :
    «apply_chain$fuel» (m := Option) (f+2) links position absent path =
      applyLoop f links.size.toUInt64 absent links path position := by
  simp [«apply_chain$fuel»,applyLoop]

theorem apply_done (f : Nat) (links : Array PlaceLink) (position path : Array LoanStep) (i absent : UInt64) (h : ¬ i > 0) :
    applyLoop (f+3) i absent links path position = some ((),path) := by
  simp [applyLoop, «$block_apply_chain_1$fuel», «$block_apply_chain_2$fuel», «$block_apply_chain_3$fuel», «$block_apply_chain_4$fuel», «$block_apply_chain_5$fuel», «$block_apply_chain_6$fuel», «$block_apply_chain_7$fuel», «$block_apply_chain_8$fuel»,h]

theorem apply_step (f : Nat) (links : Array PlaceLink) (position path : Array LoanStep) (i absent : UInt64) (l : PlaceLink)
    (h : i > 0) (row : links[(i-1).toNat]? = some l) :
    applyLoop (f+5) i absent links path position =
      applyLoop f (i-1) absent links (push_projection path (read_link position l (i-1) absent)).2 position := by
  simp [applyLoop, «$block_apply_chain_1$fuel», «$block_apply_chain_2$fuel», «$block_apply_chain_3$fuel», «$block_apply_chain_4$fuel», «$block_apply_chain_5$fuel», «$block_apply_chain_6$fuel», «$block_apply_chain_7$fuel», «$block_apply_chain_8$fuel»,h,row]

theorem apply_hole (f : Nat) (links : Array PlaceLink) (position path : Array LoanStep) (i absent : UInt64)
    (h : i > 0) (row : links[(i-1).toNat]? = none) :
    applyLoop (f+5) i absent links path position = applyLoop f (i-1) absent links path position := by
  simp [applyLoop, «$block_apply_chain_1$fuel», «$block_apply_chain_2$fuel», «$block_apply_chain_3$fuel», «$block_apply_chain_4$fuel», «$block_apply_chain_5$fuel», «$block_apply_chain_6$fuel», «$block_apply_chain_7$fuel», «$block_apply_chain_8$fuel»,h,row]

inductive ApplyTrace (links : Array PlaceLink) (position : Array LoanStep) (absent : UInt64) :
    UInt64 → Array LoanStep → Array LoanStep → Nat → Prop where
  | done (i : UInt64) (path : Array LoanStep) (h : ¬ i > 0) : ApplyTrace links position absent i path path 3
  | step (i : UInt64) (path : Array LoanStep) (l : PlaceLink) (h : i > 0)
      (row : links[(i-1).toNat]? = some l) {out : Array LoanStep} {cost : Nat}
      (t : ApplyTrace links position absent (i-1) (push_projection path (read_link position l (i-1) absent)).2 out cost) :
      ApplyTrace links position absent i path out (cost+5)
  | hole (i : UInt64) (path : Array LoanStep) (h : i > 0) (row : links[(i-1).toNat]? = none)
      {out : Array LoanStep} {cost : Nat} (t : ApplyTrace links position absent (i-1) path out cost) :
      ApplyTrace links position absent i path out (cost+5)

theorem apply_trace {links position absent i path out cost}
    (t : ApplyTrace links position absent i path out cost) :
    applyLoop cost i absent links path position = some ((),out) := by
  induction t with
  | done i path h => exact apply_done 0 links position path i absent h
  | step i path l h row t ih => exact (apply_step _ links position path i absent l h row).trans ih
  | hole i path h row t ih => exact (apply_hole _ links position path i absent h row).trans ih

theorem apply_entry_trace {links position absent path out cost}
    (t : ApplyTrace links position absent links.size.toUInt64 path out cost) :
    «apply_chain$fuel» (m := Option) (cost+2) links position absent path = some ((),out) := by
  exact (apply_start cost links position path absent).trans (apply_trace t)

theorem store_exact (stored : Array LoanStep) (loans : Array ArgumentLoan) (index : UInt64)
    (path : Array LoanStep) (exclusive : Bool) (kind : UInt8) :
    store_loan stored loans index path exclusive kind =
      ((),stored ++ path,loans.push ⟨index,stored.size.toUInt64,path.size.toUInt64,exclusive,kind⟩) := by
  simp [store_loan, Id.run, pure]

theorem observed_literal_observe_0 : literal_observe 0 = true := by decide +kernel
theorem observed_literal_observe_1 : literal_observe 1 = true := by decide +kernel
theorem observed_literal_observe_2 : literal_observe 2 = true := by decide +kernel
theorem observed_literal_observe_3 : literal_observe 3 = true := by decide +kernel
theorem observed_literal_observe_4 : literal_observe 4 = true := by decide +kernel
theorem observed_literal_observe_5 : literal_observe 5 = true := by decide +kernel
theorem observed_literal_observe_6 : literal_observe 6 = true := by decide +kernel
theorem observed_literal_observe_7 : literal_observe 7 = true := by decide +kernel
theorem observed_literal_observe_8 : literal_observe 8 = true := by decide +kernel
theorem observed_literal_observe_9 : literal_observe 9 = true := by decide +kernel
theorem observed_literal_observe_10 : literal_observe 10 = true := by decide +kernel
theorem observed_literal_observe_11 : literal_observe 11 = true := by decide +kernel
theorem observed_compose_observe_0 : compose_observe 0 = true := by decide +kernel
theorem observed_compose_observe_1 : compose_observe 1 = true := by decide +kernel
theorem observed_compose_observe_2 : compose_observe 2 = true := by decide +kernel
theorem observed_compose_observe_3 : compose_observe 3 = true := by decide +kernel
theorem observed_compose_observe_4 : compose_observe 4 = true := by decide +kernel
theorem observed_compose_observe_5 : compose_observe 5 = true := by decide +kernel
theorem observed_compose_observe_6 : compose_observe 6 = true := by decide +kernel
theorem observed_compose_observe_7 : compose_observe 7 = true := by decide +kernel
theorem observed_compose_observe_8 : compose_observe 8 = true := by decide +kernel
theorem observed_compose_observe_9 : compose_observe 9 = true := by decide +kernel
theorem observed_chain_observe_0 : «chain_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_chain_observe_1 : «chain_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_chain_observe_2 : «chain_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_chain_observe_3 : «chain_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_chain_observe_4 : «chain_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_chain_observe_5 : «chain_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_chain_observe_6 : «chain_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_chain_observe_7 : «chain_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel


end ProjectionNorm

#print axioms ProjectionNorm.literal_present
#print axioms ProjectionNorm.literal_missing
#print axioms ProjectionNorm.literal_refused
#print axioms ProjectionNorm.index_position
#print axioms ProjectionNorm.index_unknown
#print axioms ProjectionNorm.literal_range
#print axioms ProjectionNorm.named_range
#print axioms ProjectionNorm.unnamed_invalid_range
#print axioms ProjectionNorm.missing_position
#print axioms ProjectionNorm.index_link_range
#print axioms ProjectionNorm.index_link_nonrange
#print axioms ProjectionNorm.compose_admitted
#print axioms ProjectionNorm.compose_refused
#print axioms ProjectionNorm.compose_footprint
#print axioms ProjectionNorm.compose_preserves_extent
#print axioms ProjectionNorm.push_empty
#print axioms ProjectionNorm.push_uncomposable
#print axioms ProjectionNorm.push_composed
#print axioms ProjectionNorm.place_name
#print axioms ProjectionNorm.place_field
#print axioms ProjectionNorm.place_index
#print axioms ProjectionNorm.place_missing
#print axioms ProjectionNorm.place_other
#print axioms ProjectionNorm.chain_start
#print axioms ProjectionNorm.chain_budget
#print axioms ProjectionNorm.chain_root
#print axioms ProjectionNorm.chain_next
#print axioms ProjectionNorm.chain_trace
#print axioms ProjectionNorm.chain_entry_trace
#print axioms ProjectionNorm.read_field
#print axioms ProjectionNorm.read_index
#print axioms ProjectionNorm.read_missing_index
#print axioms ProjectionNorm.apply_start
#print axioms ProjectionNorm.apply_done
#print axioms ProjectionNorm.apply_step
#print axioms ProjectionNorm.apply_hole
#print axioms ProjectionNorm.apply_trace
#print axioms ProjectionNorm.apply_entry_trace
#print axioms ProjectionNorm.store_exact
#print axioms ProjectionNorm.observed_literal_observe_0
#print axioms ProjectionNorm.observed_literal_observe_1
#print axioms ProjectionNorm.observed_literal_observe_2
#print axioms ProjectionNorm.observed_literal_observe_3
#print axioms ProjectionNorm.observed_literal_observe_4
#print axioms ProjectionNorm.observed_literal_observe_5
#print axioms ProjectionNorm.observed_literal_observe_6
#print axioms ProjectionNorm.observed_literal_observe_7
#print axioms ProjectionNorm.observed_literal_observe_8
#print axioms ProjectionNorm.observed_literal_observe_9
#print axioms ProjectionNorm.observed_literal_observe_10
#print axioms ProjectionNorm.observed_literal_observe_11
#print axioms ProjectionNorm.observed_compose_observe_0
#print axioms ProjectionNorm.observed_compose_observe_1
#print axioms ProjectionNorm.observed_compose_observe_2
#print axioms ProjectionNorm.observed_compose_observe_3
#print axioms ProjectionNorm.observed_compose_observe_4
#print axioms ProjectionNorm.observed_compose_observe_5
#print axioms ProjectionNorm.observed_compose_observe_6
#print axioms ProjectionNorm.observed_compose_observe_7
#print axioms ProjectionNorm.observed_compose_observe_8
#print axioms ProjectionNorm.observed_compose_observe_9
#print axioms ProjectionNorm.observed_chain_observe_0
#print axioms ProjectionNorm.observed_chain_observe_1
#print axioms ProjectionNorm.observed_chain_observe_2
#print axioms ProjectionNorm.observed_chain_observe_3
#print axioms ProjectionNorm.observed_chain_observe_4
#print axioms ProjectionNorm.observed_chain_observe_5
#print axioms ProjectionNorm.observed_chain_observe_6
#print axioms ProjectionNorm.observed_chain_observe_7
