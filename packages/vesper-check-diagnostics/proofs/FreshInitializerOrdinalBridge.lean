import OrdinalPlaces
import OrdNary
namespace Vesper

-- A deliberately small scalar abstraction: typed ordinary symbolic
-- integers/bools are model nat leaves, not concrete decoded values or
-- model resource handles. The actual wire descriptor relation is retained.
def ordinalModelTy : OrdInitTree → Vesper.OrdinalPlaces.Ty
  | .atom _ _ => .nat
  | .product n _ children => .prod n (fun i => ordinalModelTy (children i))

def ordinalTreeAt (tree : OrdInitTree) : List Nat → Option OrdInitTree
  | [] => some tree
  | i::rest =>
    match tree with
    | .product n _ children =>
      if h : i<n then ordinalTreeAt (children ⟨i,h⟩) rest else Option.none
    | .atom _ _ => Option.none

-- Each supplied step is an already-resolved source ordinal. The actual
-- kid function is the normal emitted source at every descent; this does
-- not assert named source lookup, AST/type parsing or path normalization.
def actualOrdinalRead (p : Prover) (v : Val) : List Nat → Val
  | [] => v
  | i::rest => actualOrdinalRead p (kid p v i.toUInt64) rest

theorem actual_ordinal_path_shape {p v tree path sub}
    (h : OrdInitShape p v tree) (ht : ordinalTreeAt tree path=some sub) :
    OrdInitShape p (actualOrdinalRead p v path) sub := by
  induction path generalizing v tree with
  | nil =>
    have he : tree=sub := Option.some.inj (by simpa [ordinalTreeAt] using ht)
    subst tree
    simpa [actualOrdinalRead] using h
  | cons i rest ih =>
    cases h with
    | atom h => simp [ordinalTreeAt] at ht
    | @prod v count labels children ks ls hpack hcount hl hs =>
      by_cases hi : i<count
      · simp only [ordinalTreeAt,dif_pos hi] at ht
        have hk := hpack.child i (by omega)
        simp only [actualOrdinalRead,hk]
        exact ih (hs ⟨i,hi⟩) ht
      · simp [ordinalTreeAt,hi] at ht
#print axioms actual_ordinal_path_shape

theorem ordinal_model_lookup (tree : OrdInitTree) (path : List Nat) :
    (ordinalModelTy tree).at path=(ordinalTreeAt tree path).map ordinalModelTy := by
  induction path generalizing tree with
  | nil => simp [Vesper.OrdinalPlaces.Ty.at,ordinalTreeAt]
  | cons i rest ih =>
    cases tree with
    | atom kind width => simp [ordinalModelTy,Vesper.OrdinalPlaces.Ty.at,ordinalTreeAt]
    | product n labels children =>
      by_cases hi : i<n
      · simp only [ordinalModelTy,Vesper.OrdinalPlaces.Ty.at,ordinalTreeAt,dif_pos hi]
        exact ih (children ⟨i,hi⟩)
      · simp [ordinalModelTy,Vesper.OrdinalPlaces.Ty.at,ordinalTreeAt,hi]
#print axioms ordinal_model_lookup

theorem actual_ordinal_typed_projection {p v tree path modelTy}
    (h : OrdInitShape p v tree)
    (ht : (ordinalModelTy tree).at path=some modelTy) :
    ∃ sub, ordinalModelTy sub=modelTy ∧ OrdInitShape p (actualOrdinalRead p v path) sub := by
  rw [ordinal_model_lookup] at ht
  cases hsub : ordinalTreeAt tree path with
  | none => simp [hsub] at ht
  | some sub =>
    exact ⟨sub,by simpa [hsub] using ht,actual_ordinal_path_shape h hsub⟩
#print axioms actual_ordinal_typed_projection
end Vesper
