import MetatheoryPlaces

/-! The physical owner capability of a resolved source place. This bridge
uses the actual stack invariant and flattened locations, including split
capability trees. It does not allocate ownership roots for borrow slots. -/

namespace Vesper.ResolvedPlaceCapabilities
open Vesper.Metatheory.Places

/-- Runtime initialization of a value agreeing with a capability tree
implies that the tree is fully initialized, even if its form is split. -/
theorem full_of_agrees : ∀ {s : Sh} {v : Val} {t : Ty},
    VS v s → VT v t → s.full? = some t
  | .full u, v, t, agree, initialized => by
    have eq := vt_unique (show VT v u from by simpa using agree) initialized
    subst t
    rfl
  | .moved _, v, t, agree, initialized => by
    simp at agree
    subst v
    exact False.elim (vt_not_undef initialized)
  | .pair a b, v, t, agree, initialized => by
    cases v <;> simp [VS] at agree
    cases t <;> simp [VT] at initialized
    simp [Sh.full?, full_of_agrees agree.1 initialized.1, full_of_agrees agree.2 initialized.2]

/-- A typed runtime subvalue also determines the actual capability at its
path. No conversion of a split local to a full owned root is needed. -/
theorem path_full_of_agrees : ∀ {p : Path} {s : Sh} {v : Val} {t : Ty},
    VS v s → VT (v.at p) t →
    ∃ sub, s.at p = some sub ∧ sub.full? = some t
  | [], s, v, t, agree, initialized => by
    exact ⟨s, Sh.at_nil s, full_of_agrees agree (by simpa using initialized)⟩
  | bit :: p, s, v, t, agree, initialized => by
    match s, bit with
    | .full (.pair t1 t2), false =>
      cases v <;> simp [VS, VT] at agree
      obtain ⟨sub, atSub, full⟩ :=
        path_full_of_agrees (p := p) (s := .full t1)
          (by simpa using agree.1) (by simpa [Val.at] using initialized)
      exact ⟨sub, by simpa [Sh.at] using atSub, full⟩
    | .full (.pair t1 t2), true =>
      cases v <;> simp [VS, VT] at agree
      obtain ⟨sub, atSub, full⟩ :=
        path_full_of_agrees (p := p) (s := .full t2)
          (by simpa using agree.2) (by simpa [Val.at] using initialized)
      exact ⟨sub, by simpa [Sh.at] using atSub, full⟩
    | .moved _, bit =>
      simp at agree
      subst v
      exact False.elim (vt_not_undef (by simpa [undef_at] using initialized))
    | .pair a b, false =>
      cases v <;> simp [VS] at agree
      obtain ⟨sub, atSub, full⟩ := path_full_of_agrees agree.1 (by simpa [Val.at] using initialized)
      exact ⟨sub, by simpa [Sh.at] using atSub, full⟩
    | .pair a b, true =>
      cases v <;> simp [VS] at agree
      obtain ⟨sub, atSub, full⟩ := path_full_of_agrees agree.2 (by simpa [Val.at] using initialized)
      exact ⟨sub, by simpa [Sh.at] using atSub, full⟩
    | .full .nat, bit =>
      cases v <;> simp [VS, VT] at agree
      cases bit <;> exact False.elim (vt_not_undef (by simpa [Val.at] using initialized))
    | .full .buf, bit =>
      cases v <;> simp [VS, VT] at agree
      cases bit <;> exact False.elim (vt_not_undef (by simpa [Val.at] using initialized))
    | .full .hdl, bit =>
      cases v <;> simp [VS, VT] at agree
      cases bit <;> exact False.elim (vt_not_undef (by simpa [Val.at] using initialized))

theorem owned_read_iff {fr : Frame} {G : Pcg} {x : Nat} {p : Path} {t : Ty}
    (agree : VSL fr.own G.own) :
    G.read ⟨.own x, p⟩ = some t ↔ VT ((fr.get x).at p) t := by
  refine ⟨fun read => (read_own agree read).1, ?_⟩
  intro initialized
  have inOwn := get_lt initialized
  have inPcg : x < G.own.length := by rw [← vsl_len agree]; exact inOwn
  let s := G.own[x]
  have slot : G.own[x]? = some s := List.getElem?_eq_getElem inPcg
  obtain ⟨v, hit, valAgree⟩ := vsl_get agree slot
  have vt : VT (v.at p) t := by rwa [frame_get_of hit] at initialized
  obtain ⟨sub, subHit, full⟩ := path_full_of_agrees valAgree vt
  simp [Pcg.read, slot, subHit, full]

/-- A flattened location with an initialized target has a real owning frame
and the actual PCG of that frame admits the exact owned field. -/
theorem physical_owner {P : Prog} {st : List Frame} {loc : Loc} {t : Ty}
    (stack : PreOK P st) (initialized : VT ((stGet st loc.pos loc.x).at loc.path) t) :
    ∃ owner G, st[loc.pos]? = some owner ∧ FrameOK P st loc.pos owner G ∧
      G.read ⟨.own loc.x, loc.path⟩ = some t ∧
      (owner.get loc.x).at loc.path = (stGet st loc.pos loc.x).at loc.path := by
  have inside := stGet_lt initialized
  let owner := st[loc.pos]
  have hit : st[loc.pos]? = some owner := List.getElem?_eq_getElem inside
  obtain ⟨G, typed⟩ := stack loc.pos owner hit
  have same : stGet st loc.pos loc.x = owner.get loc.x := by simp [stGet, hit]
  refine ⟨owner, G, hit, typed, (owned_read_iff typed.vals).mpr ?_, ?_⟩
  · rw [same] at initialized
    exact initialized
  · rw [same]

/-- The actual callee location resolves on the caller stack. Its source
read is unchanged and its mutability cannot be amplified. -/
theorem resolved_read {P : Prog} {pre : List Frame} {fr : Frame} {G : Pcg}
    {q : Place} {mu : Mu} {t : Ty}
    (typed : FrameOK P pre pre.length fr G)
    (read : G.read q = some t) (write : mu = .mut → G.Writable q) :
    let loc := resolve pre.length fr (q, (mu, t))
    loc.mu = mu ∧
    VT ((stGet (pre ++ [fr]) loc.pos loc.x).at loc.path) t ∧
    (stGet (pre ++ [fr]) loc.pos loc.x).at loc.path = rd pre fr q ∧
    (match q.root with
      | .own _ => loc.pos = pre.length
      | .bor b => ∃ original, fr.slots[b]? = some original ∧
          loc.pos = original.pos ∧ loc.x = original.x ∧
          loc.path = original.path ++ q.path ∧
          (mu = .mut → original.mu = .mut)) := by
  rcases q with ⟨x | b, p⟩
  · simp [resolve, stGet, rd]
    exact (read_own typed.vals read).1
  · obtain ⟨original, t0, slot, mode, older, vt, sub⟩ := read_bor typed.slots read
    have value : stGet (pre ++ [fr]) original.pos original.x =
        stGet pre original.pos original.x :=
      stGet_congr (getElem_opt_append_lt older)
    have initialized := vt_at vt sub
    have sameMode : mu = .mut → original.mu = .mut := by
      intro hmut
      obtain ⟨t1, hit⟩ := write hmut
      rw [mode] at hit
      simp at hit
      exact hit.1
    refine ⟨resolve_mu _ _ _, ?_, ?_, ?_⟩
    · simpa [resolve, slot, value, at_append] using initialized
    · simp [resolve, slot, rd, value]
    · simpa [resolve, slot] using sameMode

theorem resolved_owner {P : Prog} {pre : List Frame} {fr : Frame} {G : Pcg}
    {q : Place} {mu : Mu} {t : Ty}
    (stack : StackOK P (pre ++ [fr]))
    (typed : FrameOK P pre pre.length fr G)
    (read : G.read q = some t) (write : mu = .mut → G.Writable q) :
    let loc := resolve pre.length fr (q, (mu, t))
    ∃ owner H, (pre ++ [fr])[loc.pos]? = some owner ∧
      FrameOK P (pre ++ [fr]) loc.pos owner H ∧
      H.read ⟨.own loc.x, loc.path⟩ = some t ∧
      (owner.get loc.x).at loc.path = rd pre fr q := by
  have info := resolved_read typed read write
  obtain ⟨owner, H, hit, ok, cap, value⟩ := physical_owner stack.frames info.2.1
  exact ⟨owner, H, hit, ok, cap, value.trans info.2.2.1⟩

/-- Each actual new callee slot after a call, including a flattened reborrow,
points to a still-initialized owner capability in the post-move stack.
This is a consequence of actual call_ok, not an extra full-root premise. -/
theorem call_owner_after_sinks {P : Prog} {pre : List Frame} {fr : Frame}
    {g : Nat} {F : Fn} {ss bs : List Place} {rest : List Stmt} {S : Store}
    (program : ProgOK P) (stack : StackOK P (pre ++ [fr]))
    (code : fr.code = .call g ss bs :: rest) (callee : P[g]? = some F)
    {b : Nat} {loc : Loc} {mu : Mu} {t : Ty}
    (slot : (calleeFrame pre fr F ss bs).slots[b]? = some loc)
    (param : F.bors[b]? = some (mu,t)) :
    let after := pre ++ [{ clearSinks fr ss with code := rest }, calleeFrame pre fr F ss bs]
    ∃ owner H, after[loc.pos]? = some owner ∧ FrameOK P after loc.pos owner H ∧
      loc.pos < pre.length + 1 ∧ loc.mu = mu ∧
      H.read ⟨.own loc.x, loc.path⟩ = some t := by
  let fr1 : Frame := { clearSinks fr ss with code := rest }
  let new := calleeFrame pre fr F ss bs
  let after := pre ++ [fr1, new]
  have post : StackOK P after := (call_ok (S := S) program stack code callee).stack
  -- Recover the callee's parameter type from its actual declared init PCG,
  -- rather than assuming the existential frame PCG is definitionally F.init.
  obtain ⟨G, G1, G', caller, callTyped, tail, done⟩ := top_inv stack code
  cases callTyped with
  | @call _ _ F' _ _ found sinks bors compat =>
    rw [callee] at found
    cases found
    obtain ⟨disjoint, borrowCompat, cross⟩ := args_split (borsOK_len bors) compat
    obtain ⟨vals, _, _, unchanged, _⟩ := sinks_ok (pre := pre) caller.vals caller.slots sinks disjoint
    have slots : SlotsOK (pre ++ [fr1]) (pre.length + 1) new.slots F.bors :=
      callee_slots_ok caller.vals caller.slots (fr1 := fr1) rfl
        (fun q hq ho => unchanged q hq ho) bors cross
    obtain ⟨actual, actualHit, sameMode, older, initialized⟩ := slotsOK_get slots param
    change new.slots[b]? = some loc at slot
    rw [slot] at actualHit
    cases actualHit
    have sameFrame : after[loc.pos]? = (pre ++ [fr1])[loc.pos]? := by
      have e : after = (pre ++ [fr1]) ++ [new] := by simp [after]
      rw [e, getElem_opt_append_lt (by simpa using older)]
    have vt : VT ((stGet after loc.pos loc.x).at loc.path) t := by
      rw [stGet_congr sameFrame]
      exact initialized
    obtain ⟨owner, H', hit, ownerOk, cap, _⟩ := physical_owner post.frames vt
    exact ⟨owner, H', hit, ownerOk, older, sameMode, cap⟩


def splitPcg : Pcg := ⟨[.pair (.moved .nat) (.full .nat)], []⟩
def splitFrame : Frame := ⟨[.pair .undef (.nat 28)], [], []⟩

theorem split_frame_ok : FrameOK [] [] 0 splitFrame splitPcg := by
  refine ⟨?_, trivial, splitPcg, .nil _, ?_⟩
  · simp [splitFrame, splitPcg, VSL, VS, VT]
  · intro s mem
    simp [splitPcg] at mem
    subst s
    simp [Sh.dropOK, Ty.kind, Mode.Le]

theorem split_cannot_read_root :
    splitPcg.read ⟨.own 0, []⟩ = none := by rfl

theorem split_cannot_read_moved :
    splitPcg.read ⟨.own 0, [false]⟩ = none := by rfl

theorem split_surviving_read :
    splitPcg.read ⟨.own 0, [true]⟩ = some .nat ∧
    (splitFrame.get 0).at [true] = .nat 28 := by
  exact ⟨rfl, rfl⟩

def borrowPcg : Pcg := ⟨[], [(.mut,.nat)]⟩
def borrowLoc : Loc := ⟨.mut, 0, 0, [true]⟩
def borrowFrame : Frame := ⟨[], [borrowLoc], []⟩

theorem borrow_frame_ok : FrameOK [] [splitFrame] 1 borrowFrame borrowPcg := by
  refine ⟨trivial, ?_, borrowPcg, .nil _, ?_⟩
  · simp [borrowFrame, borrowPcg, SlotsOK, SlotOK, borrowLoc, stGet, splitFrame, Frame.get, Val.at, VT]
  · simp [borrowPcg, Done]

theorem reborrow_surviving_path :
    let loc := resolve 1 borrowFrame (⟨.bor 0, []⟩, (.mut, .nat))
    loc = borrowLoc ∧
    VT ((stGet [splitFrame, borrowFrame] loc.pos loc.x).at loc.path) .nat ∧
    (stGet [splitFrame, borrowFrame] loc.pos loc.x).at loc.path = .nat 28 := by
  have facts := resolved_read (pre := [splitFrame]) (fr := borrowFrame) (G := borrowPcg)
    (q := ⟨.bor 0, []⟩) (mu := .mut) (t := .nat) borrow_frame_ok rfl
    (fun _ => ⟨.nat, rfl⟩)
  exact ⟨rfl, facts.2.1, rfl⟩

theorem shared_reborrow_cannot_amplify :
    ¬ (⟨[], [(.shr,.nat)]⟩ : Pcg).Writable ⟨.bor 0, []⟩ := by
  simp [Pcg.Writable]


def callFn : Fn := ⟨[.nat], [(.mut,.nat)], [], []⟩
def sinkPath : Place := ⟨.own 0, [false]⟩
def loanPath : Place := ⟨.own 0, [true]⟩
def callerPcg : Pcg := ⟨[.full (.pair .nat .nat)], []⟩
def callerFrame : Frame := ⟨[.pair (.nat 11) (.nat 28)], [],
  [.call 0 [sinkPath] [loanPath]]⟩
def exampleStore : Store := ⟨fun _ => false, 0⟩

theorem example_call_typed :
    TyS [callFn] callerPcg (.call 0 [sinkPath] [loanPath]) splitPcg := by
  apply TyS.call (F := callFn)
  · rfl
  · exact ⟨⟨0,rfl⟩,rfl,trivial⟩
  · exact ⟨rfl,fun _ => trivial,trivial⟩
  · simp [argList, AllCompat, Compat, Place.Disj, Ovl, Pre, sinkPath, loanPath, callFn]

theorem example_program_ok : ProgOK [callFn] := by
  intro f member
  simp at member
  subst f
  refine ⟨callFn.init, .nil _, ?_⟩
  simp [callFn, Fn.init, Done, Sh.dropOK, Ty.kind, Mode.Le]

theorem example_caller_ok : FrameOK [callFn] [] 0 callerFrame callerPcg := by
  refine ⟨?_, trivial, splitPcg, .cons example_call_typed (.nil _), ?_⟩
  · simp [callerFrame, callerPcg, VSL, VS, VT]
  · simp [splitPcg, Done, Sh.dropOK, Ty.kind, Mode.Le]

theorem example_stack_ok : StackOK [callFn] [callerFrame] := by
  refine ⟨?_, ?_⟩
  · intro i fr found
    cases i with
    | zero =>
      simp at found
      subst fr
      exact ⟨callerPcg, frameOK_congr (fun p hp => absurd hp (Nat.not_lt_zero _)) example_caller_ok⟩
    | succ i => simp at found
  · intro i a j b la lb first _ _ _ _
    cases i with
    | zero => simp [slotAt, callerFrame] at first
    | succ i => simp [slotAt] at first

theorem concrete_sink_and_borrow_owner :
    let new := calleeFrame [] callerFrame callFn [sinkPath] [loanPath]
    let after := [splitFrame, new]
    new.own = [.nat 11] ∧ new.slots = [borrowLoc] ∧
    (clearSinks callerFrame [sinkPath]).own = splitFrame.own ∧
    ∃ owner H, after[0]? = some owner ∧ FrameOK [callFn] after 0 owner H ∧
      H.read ⟨.own 0, [true]⟩ = some .nat := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have witness := call_owner_after_sinks (S := exampleStore) (pre := [])
    (fr := callerFrame) (g := 0) (F := callFn) (ss := [sinkPath]) (bs := [loanPath])
    (rest := []) example_program_ok example_stack_ok rfl rfl
    (b := 0) (loc := borrowLoc) (mu := .mut) (t := .nat) rfl rfl
  obtain ⟨owner, H, hit, ok, _, _, cap⟩ := witness
  exact ⟨owner, H, hit, ok, cap⟩

end Vesper.ResolvedPlaceCapabilities

#print axioms Vesper.ResolvedPlaceCapabilities.full_of_agrees
#print axioms Vesper.ResolvedPlaceCapabilities.path_full_of_agrees
#print axioms Vesper.ResolvedPlaceCapabilities.owned_read_iff
#print axioms Vesper.ResolvedPlaceCapabilities.physical_owner
#print axioms Vesper.ResolvedPlaceCapabilities.resolved_read
#print axioms Vesper.ResolvedPlaceCapabilities.resolved_owner
#print axioms Vesper.ResolvedPlaceCapabilities.call_owner_after_sinks
#print axioms Vesper.ResolvedPlaceCapabilities.split_frame_ok
#print axioms Vesper.ResolvedPlaceCapabilities.split_cannot_read_root
#print axioms Vesper.ResolvedPlaceCapabilities.split_cannot_read_moved
#print axioms Vesper.ResolvedPlaceCapabilities.split_surviving_read
#print axioms Vesper.ResolvedPlaceCapabilities.borrow_frame_ok
#print axioms Vesper.ResolvedPlaceCapabilities.reborrow_surviving_path
#print axioms Vesper.ResolvedPlaceCapabilities.shared_reborrow_cannot_amplify

#print axioms Vesper.ResolvedPlaceCapabilities.example_call_typed
#print axioms Vesper.ResolvedPlaceCapabilities.example_program_ok
#print axioms Vesper.ResolvedPlaceCapabilities.example_caller_ok
#print axioms Vesper.ResolvedPlaceCapabilities.example_stack_ok
#print axioms Vesper.ResolvedPlaceCapabilities.concrete_sink_and_borrow_owner
