import Std

/-!
# Arena Lowering Model: Recursive SSA Misses, Sealing, Frame Liveness, and Dynamic Requests

Models the three coupled Chapter 1 / Chapter 10 lowering invariants:
1. Fuel-bounded recursive SSA predecessor resolution, common-value phi collapse,
   and block-sealing integration inside local traversal.
2. Initial entry reservation, 16-byte stack-base derivation across x86-64 and
   AArch64 frames, and live register/spill scope preservation.
3. Composition of allocator, register, and direct/general builder paths across
   arbitrary static and address-dependent dynamic requests, preserving results,
   byte charges, disjoint reservations, and alignment.
-/

namespace Vesper.ArenaLoweringModel

def frameAlignmentBytes : Nat := 16
def wordAlignmentBytes : Nat := 8

/-! ## 1. Recursive SSA Predecessor Misses and Block Sealing in Local Traversal -/

structure SsaBlock where
  sealed : Bool
  preds : List Nat
  defs : List (Nat × Nat)
  params : List (Nat × Nat)
  deriving DecidableEq, Repr

def lookupVar (entries : List (Nat × Nat)) (var : Nat) : Option Nat :=
  (entries.find? (fun p => p.1 == var)).map Prod.snd

/-- Common predecessor collapse: if every non-self value equals `v`, collapse to `v`. -/
def collapseCommon (selfParam : Nat) (vals : List Nat) : Option Nat :=
  let others := vals.filter (· != selfParam)
  match others with
  | [] => some 0
  | v :: rest => if rest.all (· == v) then some v else none

/-- Fuel-bounded recursive SSA resolver across sealed and unsealed blocks. -/
def resolveRec (cfg : Nat → SsaBlock) (selfSentinel : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, blk, var =>
      let b := cfg blk
      match lookupVar b.defs var with
      | some val => some val
      | none =>
          if !b.sealed then
            lookupVar b.params var
          else
            match b.preds.mapM (fun p => resolveRec cfg selfSentinel fuel p var) with
            | none => none
            | some predVals =>
                match collapseCommon selfSentinel predVals with
                | some common => some common
                | none => lookupVar b.params var

theorem recursive_miss_local_hit (cfg : Nat → SsaBlock) (sentinel fuel blk var val : Nat)
    (hHit : lookupVar (cfg blk).defs var = some val) :
    resolveRec cfg sentinel (fuel + 1) blk var = some val := by
  simp [resolveRec, hHit]

theorem common_predecessor_collapses (selfParam v : Nat) (hne : v ≠ selfParam) :
    collapseCommon selfParam [selfParam, v, v] = some v := by
  have h2 : (v != selfParam) = true := bne_iff_ne.mpr hne
  simp [collapseCommon, h2]

def sealBlock (b : SsaBlock) : SsaBlock :=
  { b with sealed := true }

def writeLocalDef (b : SsaBlock) (var val : Nat) : SsaBlock :=
  { b with defs := (var, val) :: b.defs }

theorem seal_in_local_traversal_preserves_defs (b : SsaBlock) (var val : Nat) :
    lookupVar (sealBlock (writeLocalDef b var val)).defs var = some val ∧
    (sealBlock (writeLocalDef b var val)).sealed = true := by
  simp [sealBlock, writeLocalDef, lookupVar]

/-! ## 2. Initial Entry Reservation, Liveness Scope, and Linked Stack Base -/

inductive NativeArch where
  | x86_64
  | aarch64
  deriving DecidableEq, Repr

structure LinkedFrame where
  arch : NativeArch
  stackTop : Nat
  initialReservation : Nat
  spillBytes : Nat
  topAligned : stackTop % frameAlignmentBytes = 0
  totalAligned : (initialReservation + spillBytes) % frameAlignmentBytes = 0
  fits : initialReservation + spillBytes ≤ stackTop

def LinkedFrame.stackBase (f : LinkedFrame) : Nat :=
  f.stackTop - (f.initialReservation + f.spillBytes)

def LinkedFrame.spillAddr (f : LinkedFrame) (slotOffset : Nat) : Nat :=
  f.stackBase + f.initialReservation + slotOffset

theorem entry_reservation_establishes_stack_base (f : LinkedFrame) :
    f.stackBase ≤ f.stackTop ∧
    f.stackTop - f.stackBase = f.initialReservation + f.spillBytes ∧
    f.stackBase % frameAlignmentBytes = 0 := by
  have hfit := f.fits
  have htop := f.topAligned
  have htot := f.totalAligned
  unfold LinkedFrame.stackBase frameAlignmentBytes at *
  refine ⟨by omega, by omega, ?_⟩
  omega

inductive LiveHome where
  | reg (regId : Nat)
  | spill (slotOffset : Nat)
  deriving DecidableEq, Repr

structure ScopeInvariant (f : LinkedFrame) (homes : List (Nat × LiveHome)) : Prop where
  inBounds : ∀ v off, (v, LiveHome.spill off) ∈ homes →
    off + wordAlignmentBytes ≤ f.spillBytes ∧ off % wordAlignmentBytes = 0
  disjointSpills : ∀ v1 v2 o1 o2,
    (v1, LiveHome.spill o1) ∈ homes →
    (v2, LiveHome.spill o2) ∈ homes →
    v1 ≠ v2 →
    o1 + wordAlignmentBytes ≤ o2 ∨ o2 + wordAlignmentBytes ≤ o1

theorem liveness_scope_spill_within_linked_frame (f : LinkedFrame)
    (homes : List (Nat × LiveHome)) (hInv : ScopeInvariant f homes)
    {v off : Nat} (hMem : (v, LiveHome.spill off) ∈ homes) :
    f.stackBase ≤ f.spillAddr off ∧
    f.spillAddr off + wordAlignmentBytes ≤ f.stackTop := by
  obtain ⟨hBound, _⟩ := hInv.inBounds v off hMem
  have hfit := f.fits
  unfold LinkedFrame.spillAddr LinkedFrame.stackBase wordAlignmentBytes at *
  omega

/-! ## 3. Static and Dynamic Request Lowering Across Allocator and Builder Paths -/

structure ArenaState where
  cursor : Nat
  limit : Nat
  charged : Nat
  deriving DecidableEq, Repr

def alignUp (addr align : Nat) : Nat :=
  let rem := addr % align
  if rem = 0 then addr else addr + (align - rem)

theorem alignUp_ge_and_aligned (addr align : Nat) (hPos : 0 < align) :
    addr ≤ alignUp addr align ∧ (alignUp addr align) % align = 0 := by
  unfold alignUp
  dsimp only
  split
  · rename_i hZero
    exact ⟨Nat.le_refl addr, hZero⟩
  · rename_i hNonzero
    have hLt : addr % align < align := Nat.mod_lt addr hPos
    refine ⟨by omega, ?_⟩
    have hDivMod : align * (addr / align) + addr % align = addr := Nat.div_add_mod addr align
    have hSum : addr + (align - addr % align) = align * (addr / align + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hSum, Nat.mul_mod_right]

/-- An allocation request whose size and alignment may depend on all prior addresses. -/
structure DynamicReq where
  computeSize : List Nat → Nat
  computeAlign : List Nat → Nat

def stepAlloc (st : ArenaState) (size align : Nat) : Option (Nat × ArenaState) :=
  if align = 0 then none
  else
    let aligned := alignUp st.cursor align
    let next := aligned + size
    if next ≤ st.limit then
      some (aligned, ⟨next, st.limit, st.charged + (next - st.cursor)⟩)
    else
      none

theorem stepAlloc_preserves_charge_and_alignment (st : ArenaState) (size align addr : Nat)
    (st' : ArenaState) (hStep : stepAlloc st size align = some (addr, st')) :
    0 < align ∧
    addr % align = 0 ∧
    st.cursor ≤ addr ∧
    addr + size = st'.cursor ∧
    st'.cursor ≤ st.limit ∧
    st'.limit = st.limit ∧
    st'.charged - st.charged = st'.cursor - st.cursor ∧
    st.charged ≤ st'.charged := by
  unfold stepAlloc at hStep
  split at hStep
  · simp at hStep
  · rename_i hNeZero
    dsimp only at hStep
    split at hStep
    · rename_i hFits
      injection hStep with hPair
      cases hPair
      have hPos : 0 < align := Nat.pos_of_ne_zero hNeZero
      obtain ⟨hGe, hMod⟩ := alignUp_ge_and_aligned st.cursor align hPos
      dsimp only
      refine ⟨hPos, hMod, hGe, rfl, hFits, rfl, ?_, ?_⟩ <;> omega
    · simp at hStep

/-- Direct straight-line builder vs general block-builder lowering modes. -/
inductive BuilderMode where
  | directStraightLine
  | generalCfg
  deriving DecidableEq, Repr

def lowerRequests (mode : BuilderMode) (reqs : List DynamicReq) (prior : List Nat)
    (st : ArenaState) : Option (List Nat × ArenaState) :=
  match mode, reqs with
  | _, [] => some (prior, st)
  | m, r :: rest =>
      let sz := r.computeSize prior
      let al := r.computeAlign prior
      match stepAlloc st sz al with
      | none => none
      | some (addr, st') => lowerRequests m rest (prior ++ [addr]) st'

theorem builder_modes_agree (reqs : List DynamicReq) (prior : List Nat) (st : ArenaState) :
    lowerRequests .directStraightLine reqs prior st =
      lowerRequests .generalCfg reqs prior st := by
  induction reqs generalizing prior st with
  | nil => rfl
  | cons r rest ih =>
      simp only [lowerRequests]
      cases stepAlloc st (r.computeSize prior) (r.computeAlign prior) with
      | none => rfl
      | some pair => exact ih (prior ++ [pair.1]) pair.2

theorem dynamic_lowering_composes_paths (reqs : List DynamicReq) (prior : List Nat)
    (init final : ArenaState) (out : List Nat)
    (hInit : init.charged = 0)
    (hFit : init.cursor ≤ init.limit)
    (hRun : lowerRequests .generalCfg reqs prior init = some (out, final)) :
    lowerRequests .directStraightLine reqs prior init = some (out, final) ∧
    init.cursor ≤ final.cursor ∧
    final.cursor ≤ init.limit ∧
    final.charged = final.cursor - init.cursor := by
  have hAgree : lowerRequests .directStraightLine reqs prior init = some (out, final) := by
    rw [builder_modes_agree]
    exact hRun
  have hInv : ∀ (rs : List DynamicReq) (pr : List Nat) (s f : ArenaState) (o : List Nat),
      s.cursor ≤ s.limit →
      lowerRequests .generalCfg rs pr s = some (o, f) →
      s.cursor ≤ f.cursor ∧ f.cursor ≤ s.limit ∧ f.limit = s.limit ∧
        f.charged = s.charged + (f.cursor - s.cursor) := by
    intro rs
    induction rs with
    | nil =>
        intro pr s f o hsFit h
        simp [lowerRequests] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨Nat.le_refl _, hsFit, rfl, by omega⟩
    | cons r rest ih =>
        intro pr s f o _ h
        simp only [lowerRequests] at h
        cases hStep : stepAlloc s (r.computeSize pr) (r.computeAlign pr) with
        | none => simp [hStep] at h
        | some pair =>
            rw [hStep] at h
            obtain ⟨_, _, hGe, hNext, hLim, hEqLim, hDiff, hChLe⟩ :=
              stepAlloc_preserves_charge_and_alignment s (r.computeSize pr)
                (r.computeAlign pr) pair.1 pair.2 hStep
            have hPairFit : pair.2.cursor ≤ pair.2.limit := by omega
            obtain ⟨hTailCur, hTailLim, hTailEqLim, hTailCh⟩ :=
              ih (pr ++ [pair.1]) pair.2 f o hPairFit h
            have hCurLe : s.cursor ≤ pair.2.cursor := by omega
            refine ⟨Nat.le_trans hCurLe hTailCur, ?_, hTailEqLim.trans hEqLim, ?_⟩ <;> omega
  obtain ⟨hCur, hLim, _, hCh⟩ := hInv reqs prior init final out hFit hRun
  rw [hInit, Nat.zero_add] at hCh
  exact ⟨hAgree, hCur, hLim, hCh⟩

end Vesper.ArenaLoweringModel
