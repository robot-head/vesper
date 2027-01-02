import UpdateCorrespondence

/-! Flatten source-model borrow arguments onto their actual physical
owners before checking graph loans. Different borrow slots are not
independent owned roots. All root IDs used by the call are assumed to
come from one injective physical-owner table. -/

namespace Vesper.PhysicalCallPermissions
open Vesper.Metatheory.Places
open Vesper.UpdateCorrespondence (Loan Version Allowed SharesLeaf checked check_iff pathWords path_prefix Fresh)

abbrev RootId := Nat → Nat → UInt64

/-- Source model has unbounded frame and local indices; a representable
call carries a bounded injective root-ID table on its actual owner set. -/
def RootIdsAgree (ids : RootId) (locs : List Loc) : Prop :=
  ∀ l ∈ locs, ∀ m ∈ locs, ids l.pos l.x = ids m.pos m.x →
    l.pos = m.pos ∧ l.x = m.x

def resolvedLocs (pre : List Frame) (fr : Frame) (bs : List Vesper.Metatheory.Places.Place)
    (ms : List (Mu × Ty)) : List Loc :=
  (bs.zip ms).map (resolve pre.length fr)

def physicalLoan (ids : RootId) (version : Loc → Version) (l : Loc) : Loan :=
  ⟨⟨ids l.pos l.x, pathWords l.path⟩, !(l.mu == .shr), version l, version l⟩

theorem slots_same_physical_root (ids : RootId) (version : Loc → Version)
    {l m : Loc} (samePos : l.pos = m.pos) (sameLocal : l.x = m.x) :
    (physicalLoan ids version l).place.slot = (physicalLoan ids version m).place.slot := by
  simp [physicalLoan, samePos, sameLocal]

/-- If two actual flattened places have overlapping physical paths, and at
least one is mutable, the actual model's new_new theorem excludes distinct
callee arguments. This works across two different source borrow slots. -/
theorem physical_allowed_at {P : Prog} {pre : List Frame} {fr : Frame} {G : Pcg}
    {bs : List Vesper.Metatheory.Places.Place} {ms : List (Mu × Ty)}
    (stack : StackOK P (pre ++ [fr])) (typed : FrameOK P pre pre.length fr G)
    (reads : BorsOK G bs ms)
    (compat : AllCompat ((bs.zip ms).map (fun a => (a.2.1 == .shr, a.1))))
    (ids : RootId) (version : Loc → Version)
    (encoding : RootIdsAgree ids (resolvedLocs pre fr bs ms))
    {i j : Nat} {l m : Loc} (distinct : i ≠ j)
    (first : (resolvedLocs pre fr bs ms)[i]? = some l)
    (second : (resolvedLocs pre fr bs ms)[j]? = some m) :
    Allowed (physicalLoan ids version l) (physicalLoan ids version m) := by
  rintro ⟨same, leaf, left, right⟩
  have sameRoot := encoding l (List.mem_of_getElem? first) m (List.mem_of_getElem? second) same
  have overlap : Ovl l.path m.path := by
    rcases List.prefix_or_prefix_of_prefix left right with h | h
    · exact .inl ((path_prefix l.path m.path).mp h)
    · exact .inr ((path_prefix m.path l.path).mp h)
  have noMut : ¬ (l.mu = .mut ∨ m.mu = .mut) :=
    fun h => new_new stack typed reads compat distinct first second
      ⟨sameRoot.1, sameRoot.2, overlap⟩ h
  constructor
  · have shared : l.mu = .shr := by
      cases h : l.mu with
      | shr => rfl
      | «mut» => exact False.elim (noMut (.inl h))
    simp [physicalLoan, shared]
  · have shared : m.mu = .shr := by
      cases h : m.mu with
      | shr => rfl
      | «mut» => exact False.elim (noMut (.inr h))
    simp [physicalLoan, shared]

private theorem pairwise_of_indices {α : Type} {R : α → α → Prop} :
    ∀ xs : List α,
      (∀ (i j : Nat) (a b : α), i < j → xs[i]? = some a → xs[j]? = some b → R a b) →
      xs.Pairwise R
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.pairwise_cons]
    refine ⟨?_, pairwise_of_indices xs ?_⟩
    · intro y mem
      obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp mem
      exact h 0 (j+1) x y (Nat.zero_lt_succ j) rfl (by simpa using hit)
    · intro i j a b lt first second
      exact h (i+1) (j+1) a b (Nat.succ_lt_succ lt)
        (by simpa using first) (by simpa using second)

theorem physical_pairwise {P : Prog} {pre : List Frame} {fr : Frame} {G : Pcg}
    {bs : List Vesper.Metatheory.Places.Place} {ms : List (Mu × Ty)}
    (stack : StackOK P (pre ++ [fr])) (typed : FrameOK P pre pre.length fr G)
    (reads : BorsOK G bs ms)
    (compat : AllCompat ((bs.zip ms).map (fun a => (a.2.1 == .shr, a.1))))
    (ids : RootId) (version : Loc → Version)
    (encoding : RootIdsAgree ids (resolvedLocs pre fr bs ms)) :
    ((resolvedLocs pre fr bs ms).map (physicalLoan ids version)).Pairwise Allowed := by
  apply pairwise_of_indices
  intro i j a b lt first second
  rw [List.getElem?_map] at first second
  cases hi : (resolvedLocs pre fr bs ms)[i]? with
  | none => simp [hi] at first
  | some l =>
    simp [hi] at first
    subst a
    cases hj : (resolvedLocs pre fr bs ms)[j]? with
    | none => simp [hj] at second
    | some m =>
      simp [hj] at second
      subst b
      exact physical_allowed_at stack typed reads compat ids version encoding (Nat.ne_of_lt lt) hi hj

/-- The actual extracted scalar checker accepts the initial loan rows
derived from a typed source-model call. The rows carry one version per
resolved location as both saved/current; arbitrary later version equality
and heap path verification are separate obligations. Sink extraction is
separate from these borrow-only rows. -/
theorem checked_physical_call {P : Prog} {pre : List Frame} {fr : Frame} {G G' : Pcg}
    {f : Nat} {F : Fn} {ss bs : List Vesper.Metatheory.Places.Place}
    (stack : StackOK P (pre ++ [fr])) (frame : FrameOK P pre pre.length fr G)
    (lookup : P[f]? = some F)
    (typed : TyS P G (.call f ss bs) G')
    (ids : RootId) (version : Loc → Version)
    (encoding : RootIdsAgree ids (resolvedLocs pre fr bs F.bors)) :
    checked ((resolvedLocs pre fr bs F.bors).map (physicalLoan ids version)) = true := by
  cases typed with
  | @call _ _ F' _ _ found sinks reads compat =>
    rw [lookup] at found
    cases found
    obtain ⟨_, borrowCompat, _⟩ := args_split (borsOK_len reads) compat
    apply (check_iff _).mpr
    refine ⟨?_, physical_pairwise stack frame reads borrowCompat ids version encoding⟩
    intro loan mem
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp mem
    exact fun _ => rfl


-- The controls use two actual source borrow-slot indices and the actual
-- flattened resolve function. The mixed-mode and ancestor cases are
-- deliberately incompatible inputs, not asserted well-typed stacks.
def exampleIds : RootId := fun pos x => UInt64.ofNat (pos * 2 + x)
def exampleVersion (_ : Loc) : Version := ⟨0,0,0⟩

def examplePre : List Frame := [⟨[.pair (.nat 11) (.nat 28)],[],[]⟩]
def exampleFrame (left right : Path) : Frame :=
  ⟨[], [⟨.mut,0,0,left⟩, ⟨.mut,0,0,right⟩], []⟩
def exampleArgs : List Vesper.Metatheory.Places.Place :=
  [⟨.bor 0,[]⟩, ⟨.bor 1,[]⟩]

def exampleLoans (left right : Path) (mu nu : Mu) : List Loan :=
  (resolvedLocs examplePre (exampleFrame left right) exampleArgs
    [(mu,.nat),(nu,.nat)]).map (physicalLoan exampleIds exampleVersion)

theorem distinct_borrow_slots_same_root :
    (exampleLoans [false] [true] .mut .mut).map (fun a => a.place.slot) =
      [0,0] := by rfl

theorem sibling_mutable_accepted :
    checked (exampleLoans [false] [true] .mut .mut) = true := by decide

theorem repeated_shared_accepted :
    checked (exampleLoans [true] [true] .shr .shr) = true := by decide

theorem repeated_mixed_rejected :
    checked (exampleLoans [true] [true] .shr .mut) = false := by decide

theorem ancestor_mixed_rejected :
    checked (exampleLoans [] [true] .mut .shr) = false := by decide


/-- Using the two source-slot indices as if they were independent owning
roots would falsely accept the overlapping mutable reborrow. -/
theorem source_slot_id_mutation_false_accepts :
    let loans := exampleLoans [true] [true] .shr .mut
    let mutant := loans.zipIdx |>.map fun (a, i) =>
      { a with place := { a.place with slot := UInt64.ofNat i } }
    checked loans = false ∧ checked mutant = true := by decide

theorem distinct_physical_owners_cannot_collide {ids : RootId} {locs : List Loc}
    (ok : RootIdsAgree ids locs) {l m : Loc}
    (first : l ∈ locs) (second : m ∈ locs)
    (different : l.pos ≠ m.pos ∨ l.x ≠ m.x) :
    ids l.pos l.x ≠ ids m.pos m.x := by
  intro same
  have hit := ok l first m second same
  rcases different with ne | ne
  · exact ne hit.1
  · exact ne hit.2

end Vesper.PhysicalCallPermissions

#print axioms Vesper.PhysicalCallPermissions.slots_same_physical_root
#print axioms Vesper.PhysicalCallPermissions.physical_allowed_at
#print axioms Vesper.PhysicalCallPermissions.physical_pairwise
#print axioms Vesper.PhysicalCallPermissions.checked_physical_call

#print axioms Vesper.PhysicalCallPermissions.distinct_borrow_slots_same_root
#print axioms Vesper.PhysicalCallPermissions.sibling_mutable_accepted
#print axioms Vesper.PhysicalCallPermissions.repeated_shared_accepted
#print axioms Vesper.PhysicalCallPermissions.repeated_mixed_rejected
#print axioms Vesper.PhysicalCallPermissions.ancestor_mixed_rejected

#print axioms Vesper.PhysicalCallPermissions.source_slot_id_mutation_false_accepts
#print axioms Vesper.PhysicalCallPermissions.distinct_physical_owners_cannot_collide
