import Std
namespace Vesper.OrdinalPlaces

-- Direct ordinal products, not a binary encoding. This is a local
-- initialized-value and capability model, not a complete machine.
abbrev Path := List Nat

inductive Ty where
  | nat | buf | hdl
  | prod (count : Nat) (field : Fin count → Ty)

inductive Val where
  | nat (n : Nat) | buf | hdl (r : Nat)
  | prod (count : Nat) (field : Fin count → Val)
  | undef

def Ty.at (t : Ty) : Path → Option Ty
  | [] => some t
  | i::rest =>
    match t with
    | .prod n fields => if h : i<n then (fields ⟨i,h⟩).at rest else none
    | _ => none

def Val.at (v : Val) : Path → Val
  | [] => v
  | i::rest =>
    match v with
    | .prod n fields => if h : i<n then (fields ⟨i,h⟩).at rest else .undef
    | _ => .undef

-- Only initialized ordinary fields are updated here. A moved root
-- expansion uses the explicit capability tree below; no implicit type
-- reconstruction from undef is assumed.
def Val.set (v : Val) (path : Path) (w : Val) : Val :=
  match path with
  | [] => w
  | i::rest =>
    match v with
    | .prod n fields =>
      if h : i<n then
        .prod n (fun j => if j.val=i then (fields j).set rest w else fields j)
      else v
    | _ => v
termination_by path.length

def Pre : Path → Path → Prop
  | [], _ => True
  | _::_, [] => False
  | i::p,j::q => i=j ∧ Pre p q

def Ovl (p q : Path) : Prop := Pre p q ∨ Pre q p

inductive VT : Val → Ty → Prop where
  | nat (n) : VT (.nat n) .nat
  | buf : VT .buf .buf
  | hdl (r) : VT (.hdl r) .hdl
  | prod {n vs ts} (h : ∀ i : Fin n, VT (vs i) (ts i)) :
      VT (.prod n vs) (.prod n ts)

theorem typed_read {v t p leaf} (hv : VT v t) (ht : t.at p=some leaf) :
    VT (v.at p) leaf := by
  induction p generalizing v t with
  | nil =>
    have e : t=leaf := Option.some.inj (by simpa [Ty.at] using ht)
    subst t
    simpa [Val.at] using hv
  | cons i rest ih =>
    cases hv with
    | nat n => simp [Ty.at] at ht
    | buf => simp [Ty.at] at ht
    | hdl r => simp [Ty.at] at ht
    | @prod n vs ts h =>
      by_cases hi : i<n
      · simp only [Ty.at,dif_pos hi] at ht
        simpa [Val.at,hi] using ih (h ⟨i,hi⟩) ht
      · simp [Ty.at,hi] at ht
#print axioms typed_read

theorem typed_leaf_write {v t p leaf w}
    (hv : VT v t) (ht : t.at p=some leaf) (hw : VT w leaf) :
    VT (v.set p w) t := by
  induction p generalizing v t with
  | nil =>
    have e : t=leaf := Option.some.inj (by simpa [Ty.at] using ht)
    subst t
    simpa [Val.set] using hw
  | cons i rest ih =>
    cases hv with
    | nat n => simp [Ty.at] at ht
    | buf => simp [Ty.at] at ht
    | hdl r => simp [Ty.at] at ht
    | @prod n vs ts h =>
      by_cases hi : i<n
      · simp only [Ty.at,dif_pos hi] at ht
        rw [Val.set,dif_pos hi]
        apply VT.prod
        intro j
        by_cases hji : j.val=i
        · have e : j=⟨i,hi⟩ := Fin.ext hji
          subst j
          simp only [ite_true]
          exact ih (h ⟨i,hi⟩) ht
        · simp only [hji,ite_false]
          exact h j
      · simp [Ty.at,hi] at ht
#print axioms typed_leaf_write

theorem typed_read_after_write {v t p leaf w}
    (hv : VT v t) (ht : t.at p=some leaf) :
    (v.set p w).at p=w := by
  induction p generalizing v t with
  | nil => simp [Val.set,Val.at]
  | cons i rest ih =>
    cases hv with
    | nat n => simp [Ty.at] at ht
    | buf => simp [Ty.at] at ht
    | hdl r => simp [Ty.at] at ht
    | @prod n vs ts h =>
      by_cases hi : i<n
      · simp only [Ty.at,dif_pos hi] at ht
        simp only [Val.set,dif_pos hi,Val.at,ite_true]
        exact ih (h ⟨i,hi⟩) ht
      · simp [Ty.at,hi] at ht
#print axioms typed_read_after_write

theorem disjoint_tails {i : Nat} {p q : Path}
    (h : ¬ Ovl (i::p) (i::q)) : ¬ Ovl p q := by
  simpa [Ovl,Pre] using h
#print axioms disjoint_tails

theorem ordinal_disjoint_read (v w : Val) (p q : Path) (h : ¬ Ovl p q) :
    (v.set p w).at q=v.at q := by
  induction p generalizing v q with
  | nil => simp [Ovl,Pre] at h
  | cons i rest ih =>
    cases q with
    | nil => simp [Ovl,Pre] at h
    | cons j qs =>
      cases v with
      | nat n => simp [Val.at,Val.set]
      | buf => simp [Val.at,Val.set]
      | hdl r => simp [Val.at,Val.set]
      | undef => simp [Val.at,Val.set]
      | prod n fields =>
        by_cases hi : i<n
        · by_cases hj : j<n
          · by_cases he : j=i
            · subst j
              simp only [Val.set,dif_pos hi,Val.at,ite_true]
              exact ih (fields ⟨i,hi⟩) qs (disjoint_tails h)
            · simp [Val.set,Val.at,hi,hj,he]
          · simp [Val.set,Val.at,hi,hj]
        · simp [Val.set,hi]
#print axioms ordinal_disjoint_read

-- Direct per-field PCG capability nodes. Replacing an initialized or
-- moved product field expands actual arity, not virtual binary suffix.
inductive Sh where
  | full (t : Ty)
  | moved (t : Ty)
  | prod (n : Nat) (child : Fin n → Sh)

def Sh.children : Sh → Option ((n : Nat) × (Fin n → Sh))
  | .full (.prod n fs) => some ⟨n,fun i => .full (fs i)⟩
  | .moved (.prod n fs) => some ⟨n,fun i => .moved (fs i)⟩
  | .prod n fs => some ⟨n,fs⟩
  | _ => none

def Sh.at (s : Sh) : Path → Option Sh
  | [] => some s
  | i::rest =>
    match s.children with
    | none => none
    | some ⟨n,fs⟩ =>
      if h : i<n then (fs ⟨i,h⟩).at rest else none

def Sh.set (s : Sh) (path : Path) (w : Sh) : Sh :=
  match path with
  | [] => w
  | i::rest =>
    match s.children with
    | none => s
    | some ⟨n,fs⟩ =>
      if h : i<n then .prod n (fun j => if j.val=i then (fs j).set rest w else fs j)
      else s
termination_by path.length

theorem cap_disjoint_read (s w : Sh) (p q : Path) (h : ¬ Ovl p q) :
    (s.set p w).at q=s.at q := by
  induction p generalizing s q with
  | nil => simp [Ovl,Pre] at h
  | cons i rest ih =>
    cases q with
    | nil => simp [Ovl,Pre] at h
    | cons j qs =>
      cases hc : s.children with
      | none => simp [Sh.set,hc]
      | some children =>
        obtain ⟨n,fs⟩ := children
        by_cases hi : i<n
        · rw [Sh.set,hc]
          change (if h : i<n then Sh.prod n (fun j => if j.val=i then (fs j).set rest w else fs j) else s).at (j::qs) = _
          rw [dif_pos hi]
          have hchildren : (Sh.prod n (fun j => if j.val=i then (fs j).set rest w else fs j)).children =
            some ⟨n,fun j => if j.val=i then (fs j).set rest w else fs j⟩ := rfl
          by_cases hj : j<n
          · by_cases he : j=i
            · subst j
              simp only [Sh.at,hchildren,hc,dif_pos hi,ite_true]
              exact ih (fs ⟨i,hi⟩) qs (disjoint_tails h)
            · simp only [Sh.at,hchildren,hc,dif_pos hj,he,ite_false]
          · simp only [Sh.at,hchildren,hc,dif_neg hj]
        · simp [Sh.set,hc,hi]
#print axioms cap_disjoint_read

inductive VS : Val → Sh → Prop where
  | full {v t} (h : VT v t) : VS v (.full t)
  | moved {t} : VS .undef (.moved t)
  | prod {n vs fs} (h : ∀ i : Fin n, VS (vs i) (fs i)) : VS (.prod n vs) (.prod n fs)

-- Mapping to a direct physical owner graph and arbitrary moved-product
-- value reconstruction are distinct obligations. No virtual suffix or
-- dummy nodes are introduced by this local fragment.
end Vesper.OrdinalPlaces
