import ProjectionExtracted
import MetatheoryPlaces

/-!
Kernel replay of the production field-path overlap loop. This module imports
the freshly emitted source, not a separate executable model.

From the repository root, using the repository-pinned CLI and Lean:

    vesper emit --emit lean packages/vesper-check-diagnostics/src/projection_transfer.ves > "$work/ProjectionExtracted.lean"
    lean --root="$work" -o "$work/ProjectionExtracted.olean" "$work/ProjectionExtracted.lean"
    lean --root=lean -o "$work/MetatheoryPlaces.olean" lean/MetatheoryPlaces.lean
    LEAN_PATH="$work" lean packages/vesper-check-diagnostics/ProjectionCorrespondence.lean

The emitted executable uses opaque partial definitions; the checked theorem
uses the separately emitted total fuel replay. The fuel bound counts the
actual emitted blocks (four before the loop and five per shared symbol).
This replay is separate from the manuscript gate.
-/

namespace Vesper.ProjectionCorrespondence
open Vesper

private theorem symbol_eq (a : Array UInt32) (i : UInt64) :
    projection_symbol a i = a[i.toNat]?.getD 0 := by
  simp [projection_symbol, Id.run, pure]
  cases a[i.toNat]? <;> simp [«Option::unwrap_or»]

open scoped Classical in
private theorem scan_correct (a b : Array UInt32) (i n : Nat)
    (fit : i + n < 2^64) :
    Vesper.«$block_projection_paths_overlap_4$fuel» (m := Option) (5*n+2)
      i.toUInt64 (i+n).toUInt64 a b =
    some (decide (∀ k : Nat, i ≤ k → k < i+n →
      a[k]?.getD 0 = b[k]?.getD 0)) := by
  induction n generalizing i with
  | zero =>
    simp [Vesper.«$block_projection_paths_overlap_4$fuel», Nat.add_zero]; omega
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i + 1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
    have step : i.toUInt64 + 1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hs]
    have next : i + (n+1) = i + 1 + n := by omega
    have hf : i+1+n < 2^64 := by omega
    have fuel : 5*(n+1)+2 = (5*n+2)+5 := by omega
    rw [fuel]
    rw [Vesper.«$block_projection_paths_overlap_4$fuel»]
    simp only [hlt, decide_true, ite_true]
    rw [Vesper.«$block_projection_paths_overlap_5$fuel»]
    change (if projection_symbol a i.toUInt64 != projection_symbol b i.toUInt64 then
      Vesper.«$block_projection_paths_overlap_7$fuel» (m := Option) (5*n+5) a
      else Vesper.«$block_projection_paths_overlap_8$fuel» (m := Option) (5*n+5)
        i.toUInt64 (i+(n+1)).toUInt64 a b) = _
    have hi' : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt hi
    simp only [symbol_eq, hi']
    split
    · rename_i h
      have hn : ¬ (∀ k : Nat, i ≤ k → k < i+(n+1) → a[k]?.getD 0 = b[k]?.getD 0) := by
        intro all
        have eq := all i (by omega) (by omega)
        simp [eq] at h
      simp [Vesper.«$block_projection_paths_overlap_7$fuel», hn]
    · rename_i h
      have eq : a[i]?.getD 0 = b[i]?.getD 0 := by simpa using h
      rw [Vesper.«$block_projection_paths_overlap_8$fuel»,
        Vesper.«$block_projection_paths_overlap_9$fuel»,
        Vesper.«$block_projection_paths_overlap_11$fuel»]
      change Vesper.«$block_projection_paths_overlap_4$fuel» (m := Option) (5*n+2)
        (i.toUInt64+1) (i+(n+1)).toUInt64 a b = _
      rw [step, next, ih (i+1) hf]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro rest k low high
        by_cases hk : k = i
        · simpa [hk] using eq
        · exact rest k (by omega) high
      · intro all k low high
        exact all k (by omega) high

open scoped Classical in
theorem replay_scan (a b : Array UInt32)
    (ha : a.size < 2^64) (hb : b.size < 2^64) :
    «projection_paths_overlap$fuel» (m := Option) (5 * min a.size b.size + 6) a b =
      some (decide (∀ k : Nat, k < min a.size b.size →
        a[k]?.getD 0 = b[k]?.getD 0)) := by
  have lt : a.size.toUInt64 < b.size.toUInt64 ↔ a.size < b.size := by
    simp [UInt64.lt_iff_toNat_lt, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a.size < b.size
  · rw [Nat.min_eq_left (by omega)]
    have h' := lt.mpr h
    rw [«projection_paths_overlap$fuel», Vesper.«$block_projection_paths_overlap_0$fuel»]
    simp only [h', decide_true, ite_true]
    rw [Vesper.«$block_projection_paths_overlap_1$fuel»,
      Vesper.«$block_projection_paths_overlap_3$fuel»]
    simpa using scan_correct a b 0 a.size (by simpa using ha)
  · rw [Nat.min_eq_right (by omega)]
    have h' : ¬ a.size.toUInt64 < b.size.toUInt64 := fun x => h (lt.mp x)
    rw [«projection_paths_overlap$fuel», Vesper.«$block_projection_paths_overlap_0$fuel»]
    simp only [h', decide_false]
    rw [Vesper.«$block_projection_paths_overlap_2$fuel»,
      Vesper.«$block_projection_paths_overlap_3$fuel»]
    simpa using scan_correct a b 0 b.size (by simpa using hb)

private theorem prefix_of_scan (a b : Array UInt32) (hsize : a.size ≤ b.size) :
    (∀ k : Nat, k < a.size → a[k]?.getD 0 = b[k]?.getD 0) ↔
    a.toList <+: b.toList := by
  rw [List.prefix_iff_getElem?]
  constructor
  · intro scan i hi
    have hia : i < a.size := by simpa using hi
    have hib : i < b.size := by omega
    have eq := scan i hia
    rw [Array.getElem?_eq_getElem hia, Array.getElem?_eq_getElem hib] at eq
    simpa [Array.getElem?_eq_getElem hib] using eq.symm
  · intro h i hi
    have hia : i < a.toList.length := by simpa using hi
    have eq := h i hia
    rw [Array.getElem?_toList] at eq
    simp [eq, Array.getElem?_eq_getElem hi]

open scoped Classical in
theorem replay_prefix (a b : Array UInt32) (ha : a.size < 2^64) (hb : b.size < 2^64) :
    «projection_paths_overlap$fuel» (m := Option) (5 * min a.size b.size + 6) a b = some true ↔
    a.toList <+: b.toList ∨ b.toList <+: a.toList := by
  rw [replay_scan a b ha hb]
  simp only [Option.some.injEq, decide_eq_true_eq]
  constructor
  · intro h
    by_cases hab : a.size ≤ b.size
    · rw [Nat.min_eq_left hab] at h
      exact Or.inl ((prefix_of_scan a b hab).mp h)
    · have hba : b.size ≤ a.size := by omega
      rw [Nat.min_eq_right hba] at h
      apply Or.inr ((prefix_of_scan b a hba).mp _)
      intro i hi
      exact (h i hi).symm
  · rintro (h | h)
    · have hab : a.size ≤ b.size := by
        simpa using List.IsPrefix.length_le h
      rw [Nat.min_eq_left hab]
      exact (prefix_of_scan a b hab).mpr h
    · have hba : b.size ≤ a.size := by
        simpa using List.IsPrefix.length_le h
      rw [Nat.min_eq_right hba]
      intro i hi
      exact ((prefix_of_scan b a hba).mpr h i hi).symm


open Vesper.Metatheory.Places

-- A schema labels each product's children with their actual resolved symbols.
-- Different children of the same parent must have different labels; reuse at
-- unrelated parents is allowed.
def encodeFrom (symbol : Path → Bool → UInt32) (parent : Path) : Path → List UInt32
  | [] => []
  | child :: rest => symbol parent child :: encodeFrom symbol (parent ++ [child]) rest

private theorem prefix_encode (symbol : Path → Bool → UInt32)
    (unique : ∀ parent, Function.Injective (symbol parent)) (parent p q : Path) :
    encodeFrom symbol parent p <+: encodeFrom symbol parent q ↔ Pre p q := by
  induction p generalizing parent q with
  | nil => simp [encodeFrom, Pre]
  | cons x xs ih =>
    cases q with
    | nil => simp [encodeFrom, Pre]
    | cons y ys =>
      simp only [encodeFrom, List.cons_prefix_cons, Pre]
      constructor
      · rintro ⟨eq, hp⟩
        have xy := unique parent eq
        subst y
        exact ⟨rfl, (ih _ _).mp hp⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨rfl, (ih _ _).mpr hp⟩

-- These are explicit premises linking the compiler's resolved full argument
-- paths to model paths. The extraction does not prove name resolution.
theorem replay_model_overlap (a b : Array UInt32)
    (ha : a.size < 2^64) (hb : b.size < 2^64)
    (symbol : Path → Bool → UInt32)
    (unique : ∀ parent, Function.Injective (symbol parent))
    (p q : Path)
    (resolveA : a.toList = encodeFrom symbol [] p)
    (resolveB : b.toList = encodeFrom symbol [] q) :
    «projection_paths_overlap$fuel» (m := Option) (5 * min a.size b.size + 6) a b = some true ↔
      Ovl p q := by
  rw [replay_prefix a b ha hb, resolveA, resolveB,
    prefix_encode symbol unique, prefix_encode symbol unique]
  rfl

-- Same-root unprojected, initialized writable arguments (no sinks).
-- The returned typing judgment is the actual T-CallProj rule, not a separate
-- permission model. Type, identity and initialization premises are supplied by
-- the caller; no claims about source-to-PCG elaboration or backend publication.
theorem resolved_mut_call (a b : Array UInt32)
    (ha : a.size < 2^64) (hb : b.size < 2^64)
    (symbol : Path → Bool → UInt32)
    (unique : ∀ parent, Function.Injective (symbol parent))
    (p q : Path)
    (resolveA : a.toList = encodeFrom symbol [] p)
    (resolveB : b.toList = encodeFrom symbol [] q)
    (separate : «projection_paths_overlap$fuel» (m := Option)
      (5 * min a.size b.size + 6) a b = some false)
    (P : Prog) (G : Pcg) (x f : Nat) (F : Fn) (t u : Ty)
    (callee : P[f]? = some F) (sinks : F.sinks = [])
    (bors : F.bors = [(.mut, t), (.mut, u)])
    (readA : G.read ⟨.own x, p⟩ = some t)
    (readB : G.read ⟨.own x, q⟩ = some u)
    (writeA : G.Writable ⟨.own x, p⟩)
    (writeB : G.Writable ⟨.own x, q⟩) :
    TyS P G (.call f [] [⟨.own x, p⟩, ⟨.own x, q⟩]) G := by
  have disjoint : ¬ Ovl p q := by
    intro h
    have overlap := (replay_model_overlap a b ha hb symbol unique p q resolveA resolveB).mpr h
    rw [separate] at overlap
    contradiction
  have judged := TyS.call (G := G) (ss := [])
    (bs := [⟨.own x, p⟩, ⟨.own x, q⟩]) callee
    (by simp [sinks, SinksOK])
    (by simp [bors, BorsOK, readA, readB, writeA, writeB])
    (by simp [argList, bors, AllCompat, Compat, Place.Disj, disjoint])
  simpa [moveSinks] using judged

-- Concrete kernel evaluations (including the zero symbol, which is also the
-- default for an invalid index). A proper prefix overlaps regardless of order.
example : «projection_paths_overlap$fuel» (m := Option) 11 #[0] #[0, 1] = some true := by
  decide

example : «projection_paths_overlap$fuel» (m := Option) 11 #[0, 1] #[0] = some true := by
  decide

example : «projection_paths_overlap$fuel» (m := Option) 16 #[0, 4294967295] #[0, 1] =
    some false := by
  decide

example : «projection_paths_overlap$fuel» (m := Option) 6 #[] #[0] = some true := by
  decide

end Vesper.ProjectionCorrespondence

#print axioms Vesper.ProjectionCorrespondence.replay_prefix
#print axioms Vesper.ProjectionCorrespondence.resolved_mut_call
