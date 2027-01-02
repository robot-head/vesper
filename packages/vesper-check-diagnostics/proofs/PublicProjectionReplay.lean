import MetatheoryPlaces

/-!
Concrete public source/IR replay for Chapter 1 item 7. Inputs below are
the source declaration modes and raw Place IR paths observed on the pinned
compiler; the replay checks their span/root/SSA joins externally. This is
not the checker’s hidden packed mode stream. The translation is only for
the stated binary record layouts. A full owned PCG root and resolved
callee signature remain explicit premises, not claims about arbitrary
compiler heap state.
-/
namespace Vesper.Item7.Public
open Vesper.Metatheory.Places

def copyTy : Ty := .pair .nat (.pair .nat .nat)
def holderTy : Ty := .pair copyTy .hdl
def linearTy : Ty := .pair .nat (.pair .nat (.pair .nat .hdl))
def equalTy : Ty := .pair (.pair .nat .nat) (.pair .nat .nat)

def declaredCopy : List (List String × String) :=
  [(["first"], "Inout"), (["nested", "second"], "Inout"), (["nested", "guard"], "In")]

def writtenCopy : List (List String × String) :=
  [(["nested", "guard"], "In"), (["nested", "second"], "Inout"), (["first"], "Inout")]

def rawCopyPaths : List (List String) :=
  [["first"], ["nested", "second"], ["nested", "guard"]]

def declaredLinear : List (List String × String) :=
  [(["first"], "Inout"), (["nested", "payload", "second"], "Inout"),
   (["nested", "guard"], "Inout")]

def rawLinearPaths : List (List String) :=
  [["first"], ["nested", "payload", "second"], ["nested", "guard"]]

def rawEqualPaths : List (List String) := [["left", "a"], ["right", "a"]]

def copyPath : List String → Option Path
  | ["first"] => some [false]
  | ["nested", "second"] => some [true,true]
  | ["nested", "guard"] => some [true,false]
  | _ => none

def linearPath : List String → Option Path
  | ["first"] => some [false]
  | ["nested", "payload", "second"] => some [true,true,false]
  | ["nested", "guard"] => some [true,false]
  | _ => none

def equalPath : List String → Option Path
  | ["left", "a"] => some [false,false]
  | ["right", "a"] => some [true,false]
  | _ => none

def holderPath (p : List String) : Option Path :=
  match p with
  | "pair" :: ps => (copyPath ps).map (false :: ·)
  | _ => none

def modeOf : String → Option Mu
  | "Inout" => some .mut
  | "In" => some .shr
  | _ => none

def copyBors : List (Mu × Ty) := [(.mut,.nat),(.mut,.nat),(.shr,.nat)]
def linearBors : List (Mu × Ty) := [(.mut,.nat),(.mut,.nat),(.mut,.nat)]
def equalBors : List (Mu × Ty) := [(.mut,.nat),(.mut,.nat)]

def copyPlaces (x : Nat) : List Place :=
  [⟨.own x,[false]⟩,⟨.own x,[true,true]⟩,⟨.own x,[true,false]⟩]
def holderPlaces (x : Nat) : List Place :=
  [⟨.own x,[false,false]⟩,⟨.own x,[false,true,true]⟩,⟨.own x,[false,true,false]⟩]
def linearPlaces (x : Nat) : List Place :=
  [⟨.own x,[false]⟩,⟨.own x,[true,true,false]⟩,⟨.own x,[true,false]⟩]
def equalPlaces (x : Nat) : List Place :=
  [⟨.own x,[false,false]⟩,⟨.own x,[true,false]⟩]

theorem observed_copy_permutation : writtenCopy.Perm declaredCopy := by decide
theorem observed_copy_names : declaredCopy.map Prod.fst = rawCopyPaths := by decide
theorem observed_copy_modes :
    declaredCopy.map (modeOf ∘ Prod.snd) = copyBors.map (some ∘ Prod.fst) := by decide
theorem observed_copy_paths (x : Nat) :
    rawCopyPaths.map copyPath = (copyPlaces x).map (some ∘ Place.path) := by rfl
theorem observed_holder_paths (x : Nat) :
    (rawCopyPaths.map (fun p => "pair" :: p)).map holderPath =
      (holderPlaces x).map (some ∘ Place.path) := by rfl
theorem observed_linear_names : declaredLinear.map Prod.fst = rawLinearPaths := by decide
theorem observed_linear_modes :
    declaredLinear.map (modeOf ∘ Prod.snd) = linearBors.map (some ∘ Prod.fst) := by decide
theorem observed_linear_paths (x : Nat) :
    rawLinearPaths.map linearPath = (linearPlaces x).map (some ∘ Place.path) := by rfl
theorem observed_equal_paths (x : Nat) :
    rawEqualPaths.map equalPath = (equalPlaces x).map (some ∘ Place.path) := by rfl

-- Raw emitted labels in the consume-before-rebinding Holder control are
-- translated to two distinct abstract local indices, not physical addresses.
def observedShadowSlot : String → Option Nat
  | "$slot8_h" => some 0
  | "$slot24_h" => some 1
  | _ => none

theorem observed_shadow_slots :
    observedShadowSlot "$slot8_h" = some 0 ∧
    observedShadowSlot "$slot24_h" = some 1 ∧
    observedShadowSlot "$slot8_h" ≠ observedShadowSlot "$slot24_h" := by decide

theorem copy_compat (x : Nat) : AllCompat (argList [] (copyPlaces x) copyBors) := by
  simp [copyPlaces, copyBors, argList, AllCompat, Compat, Place.Disj, Ovl, Pre]
theorem holder_compat (x : Nat) : AllCompat (argList [] (holderPlaces x) copyBors) := by
  simp [holderPlaces, copyBors, argList, AllCompat, Compat, Place.Disj, Ovl, Pre]
theorem linear_compat (x : Nat) : AllCompat (argList [] (linearPlaces x) linearBors) := by
  simp [linearPlaces, linearBors, argList, AllCompat, Compat, Place.Disj, Ovl, Pre]
theorem equal_compat (x : Nat) : AllCompat (argList [] (equalPlaces x) equalBors) := by
  simp [equalPlaces, equalBors, argList, AllCompat, Compat, Place.Disj, Ovl, Pre]

theorem copy_resolved (G : Pcg) (x : Nat) (h : G.own[x]? = some (.full copyTy)) :
    BorsOK G (copyPlaces x) copyBors := by
  simp [copyPlaces, copyBors, BorsOK, Pcg.read, Pcg.Writable, h, copyTy, Sh.at, Sh.full?]
theorem holder_resolved (G : Pcg) (x : Nat) (h : G.own[x]? = some (.full holderTy)) :
    BorsOK G (holderPlaces x) copyBors := by
  simp [holderPlaces, copyBors, BorsOK, Pcg.read, Pcg.Writable, h, holderTy, copyTy, Sh.at, Sh.full?]
theorem linear_resolved (G : Pcg) (x : Nat) (h : G.own[x]? = some (.full linearTy)) :
    BorsOK G (linearPlaces x) linearBors := by
  simp [linearPlaces, linearBors, BorsOK, Pcg.read, Pcg.Writable, h, linearTy, Sh.at, Sh.full?]
theorem equal_resolved (G : Pcg) (x : Nat) (h : G.own[x]? = some (.full equalTy)) :
    BorsOK G (equalPlaces x) equalBors := by
  simp [equalPlaces, equalBors, BorsOK, Pcg.read, Pcg.Writable, h, equalTy, Sh.at, Sh.full?]

theorem call_from_observed_args (P : Prog) (G : Pcg) (f : Nat) (F : Fn)
    (ps : List Place) (bs : List (Mu × Ty))
    (hf : P[f]? = some F) (hs : F.sinks = []) (hb : F.bors = bs)
    (ready : BorsOK G ps bs) (compatible : AllCompat (argList [] ps bs)) :
    TyS P G (.call f [] ps) G := by
  have hS : SinksOK G [] F.sinks := by simp [hs,SinksOK]
  have hB : BorsOK G ps F.bors := by simpa [hb] using ready
  have hA : AllCompat (argList [] ps F.bors) := by simpa [hb] using compatible
  simpa [hs,moveSinks] using TyS.call hf hS hB hA

theorem observed_copy_call (P : Prog) (G : Pcg) (x f : Nat) (F : Fn)
    (hf : P[f]? = some F) (hs : F.sinks = []) (hb : F.bors = copyBors)
    (h : G.own[x]? = some (.full copyTy)) :
    TyS P G (.call f [] (copyPlaces x)) G :=
  call_from_observed_args P G f F _ _ hf hs hb (copy_resolved G x h) (copy_compat x)

theorem observed_holder_call (P : Prog) (G : Pcg) (x f : Nat) (F : Fn)
    (hf : P[f]? = some F) (hs : F.sinks = []) (hb : F.bors = copyBors)
    (h : G.own[x]? = some (.full holderTy)) :
    TyS P G (.call f [] (holderPlaces x)) G :=
  call_from_observed_args P G f F _ _ hf hs hb (holder_resolved G x h) (holder_compat x)

theorem observed_linear_call (P : Prog) (G : Pcg) (x f : Nat) (F : Fn)
    (hf : P[f]? = some F) (hs : F.sinks = []) (hb : F.bors = linearBors)
    (h : G.own[x]? = some (.full linearTy)) :
    TyS P G (.call f [] (linearPlaces x)) G :=
  call_from_observed_args P G f F _ _ hf hs hb (linear_resolved G x h) (linear_compat x)

theorem observed_equal_call (P : Prog) (G : Pcg) (x f : Nat) (F : Fn)
    (hf : P[f]? = some F) (hs : F.sinks = []) (hb : F.bors = equalBors)
    (h : G.own[x]? = some (.full equalTy)) :
    TyS P G (.call f [] (equalPlaces x)) G :=
  call_from_observed_args P G f F _ _ hf hs hb (equal_resolved G x h) (equal_compat x)

theorem observed_holder_token_not_borrowed (x : Nat) :
    ∀ p ∈ holderPlaces x, p.Disj ⟨.own x,[true]⟩ := by
  simp [holderPlaces, Place.Disj, Ovl, Pre]

theorem observed_linear_token_not_borrowed (x : Nat) :
    ∀ p ∈ linearPlaces x, p.Disj ⟨.own x,[true,true,true]⟩ := by
  simp [linearPlaces, Place.Disj, Ovl, Pre]

theorem observed_equal_leaves_disjoint (x : Nat) :
    (⟨.own x,[false,false]⟩ : Place).Disj ⟨.own x,[true,false]⟩ := by
  simp [Place.Disj,Ovl,Pre]

theorem observed_whole_sink (P : Prog) (G : Pcg) (x f : Nat) (F : Fn) (ty : Ty)
    (hf : P[f]? = some F) (hs : F.sinks = [ty]) (hb : F.bors = [])
    (h : G.own[x]? = some (.full ty)) :
    TyS P G (.call f [⟨.own x,[]⟩] []) (G.setOwn x [] (.moved ty)) := by
  have hS : SinksOK G [⟨.own x,[]⟩] F.sinks := by
    simp [hs,SinksOK,Pcg.read,h,Sh.at,Sh.full?]
  have hB : BorsOK G [] F.bors := by simp [hb,BorsOK]
  have hA : AllCompat (argList [⟨.own x,[]⟩] [] F.bors) := by
    simp [hb,argList,AllCompat]
  simpa [hs,moveSinks] using TyS.call hf hS hB hA

end Vesper.Item7.Public

#print axioms Vesper.Item7.Public.observed_copy_permutation
#print axioms Vesper.Item7.Public.observed_copy_names
#print axioms Vesper.Item7.Public.observed_copy_modes
#print axioms Vesper.Item7.Public.observed_copy_paths
#print axioms Vesper.Item7.Public.observed_holder_paths
#print axioms Vesper.Item7.Public.observed_linear_names
#print axioms Vesper.Item7.Public.observed_linear_modes
#print axioms Vesper.Item7.Public.observed_linear_paths
#print axioms Vesper.Item7.Public.observed_equal_paths
#print axioms Vesper.Item7.Public.observed_shadow_slots
#print axioms Vesper.Item7.Public.copy_compat
#print axioms Vesper.Item7.Public.holder_compat
#print axioms Vesper.Item7.Public.linear_compat
#print axioms Vesper.Item7.Public.equal_compat
#print axioms Vesper.Item7.Public.copy_resolved
#print axioms Vesper.Item7.Public.holder_resolved
#print axioms Vesper.Item7.Public.linear_resolved
#print axioms Vesper.Item7.Public.equal_resolved
#print axioms Vesper.Item7.Public.call_from_observed_args
#print axioms Vesper.Item7.Public.observed_copy_call
#print axioms Vesper.Item7.Public.observed_holder_call
#print axioms Vesper.Item7.Public.observed_linear_call
#print axioms Vesper.Item7.Public.observed_equal_call
#print axioms Vesper.Item7.Public.observed_holder_token_not_borrowed
#print axioms Vesper.Item7.Public.observed_linear_token_not_borrowed
#print axioms Vesper.Item7.Public.observed_equal_leaves_disjoint
#print axioms Vesper.Item7.Public.observed_whole_sink
