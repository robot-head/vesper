import DeclValidity
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def noRoot : UInt32 := 4294967295

def rootIndex (e : UInt32) : UInt64 := UInt64.ofInt (Int.ofNat e.toNat)

def rootInBounds (ck : Ck) (e : UInt32) : Bool :=
  decide (rootIndex e < ck.exs.size.toUInt64)

def namedRoot (ck : Ck) (e : UInt32) : Bool :=
  let ex := «Ck::ex» ck e
  ex.kind == 5 && ex.y == 0 && ex_site ck e != absent

def rootWalk (ck : Ck) : Nat → UInt32 → UInt32
  | 0,_ => noRoot
  | n+1,e =>
    if !rootInBounds ck e then noRoot
    else if namedRoot ck e then e
    else if («Ck::ex» ck e).kind == 10 then rootWalk ck n («Ck::ex» ck e).x
    else noRoot

def fieldRootModel (ck : Ck) (e : UInt32) : UInt32 :=
  rootWalk ck ck.exs.size e

theorem field_root_scan (ck : Ck) (i n extra : Nat) (e : UInt32) (fit : i+n < 2^64) :
    «$block_field_root_1$fuel» (m := Option) (extra+13*n+2)
      i.toUInt64 (i+n).toUInt64 e ck = some (rootWalk ck n e) := by
  induction n generalizing i e with
  | zero => simp [rootWalk,noRoot,«$block_field_root_1$fuel»,«$block_field_root_3$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    let tail := extra+13*n+2
    let ex := «Ck::ex» ck e
    have fe : extra+13*(n+1)+2 = tail+13 := by dsimp [tail]; omega
    rw [fe,«$block_field_root_1$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_field_root_2$fuel»]
    change (if decide (rootIndex e ≥ ck.exs.size.toUInt64) then _ else _) = _
    by_cases hb : rootIndex e ≥ ck.exs.size.toUInt64
    · simp only [hb,decide_true,ite_true]
      rw [«$block_field_root_4$fuel»]
      have hno : rootInBounds ck e = false := by
        unfold rootInBounds
        have hh : ¬rootIndex e < ck.exs.size.toUInt64 := by
          intro h
          have a := UInt64.le_iff_toNat_le.mp hb
          have b := UInt64.lt_iff_toNat_lt.mp h
          omega
        simp [hh]
      simp [rootWalk,hno,noRoot]
    · simp only [hb,decide_false,Bool.false_eq_true,ite_false]
      rw [«$block_field_root_5$fuel»,«$block_field_root_6$fuel»]
      have yes : rootInBounds ck e = true := by
        unfold rootInBounds
        have h : rootIndex e < ck.exs.size.toUInt64 := by
          rw [UInt64.lt_iff_toNat_lt]
          have hnot : ¬ck.exs.size.toUInt64.toNat ≤ (rootIndex e).toNat := by
            intro hh
            exact hb (UInt64.le_iff_toNat_le.mpr hh)
          omega
        simp [h]
      change (if ex.kind == 5 then _ else _) = _
      have g : (if ex.kind == 5 then
          «$block_field_root_8$fuel» (m := Option) (tail+9) i.toUInt64 (i+(n+1)).toUInt64 e ex ck
        else «$block_field_root_9$fuel» (m := Option) (tail+9) i.toUInt64 (i+(n+1)).toUInt64 e ex ck) =
        «$block_field_root_10$fuel» (m := Option) (tail+8) i.toUInt64 (i+(n+1)).toUInt64 e ex ck
          (ex.kind == 5 && ex.y == 0) := by
        by_cases hk : ex.kind = 5
        · simp only [hk,beq_self_eq_true,ite_true,Bool.true_and]
          rw [«$block_field_root_8$fuel»]
        · simp only [show (ex.kind == 5) = false from beq_eq_false_iff_ne.mpr hk,Bool.false_eq_true,ite_false,Bool.false_and]
          rw [«$block_field_root_9$fuel»]
      change (if ex.kind == 5 then
          «$block_field_root_8$fuel» (m := Option) (tail+9) i.toUInt64 (i+(n+1)).toUInt64 e ex ck
        else «$block_field_root_9$fuel» (m := Option) (tail+9) i.toUInt64 (i+(n+1)).toUInt64 e ex ck) = _
      rw [g,«$block_field_root_10$fuel»]
      have g2 : (if ex.kind == 5 && ex.y == 0 then
          «$block_field_root_11$fuel» (m := Option) (tail+7) i.toUInt64 (i+(n+1)).toUInt64 e ex ck
        else «$block_field_root_12$fuel» (m := Option) (tail+7) i.toUInt64 (i+(n+1)).toUInt64 e ex ck) =
          «$block_field_root_13$fuel» (m := Option) (tail+6) i.toUInt64 (i+(n+1)).toUInt64 e ex ck (namedRoot ck e) := by
        cases h : (ex.kind == 5 && ex.y == 0)
        · simp only [Bool.false_eq_true,ite_false]
          rw [«$block_field_root_12$fuel»]
          simp [namedRoot,ex,show ((«Ck::ex» ck e).kind == 5 && («Ck::ex» ck e).y == 0) = false from h]
        · simp only [ite_true]
          rw [«$block_field_root_11$fuel»]
          simp [namedRoot,ex,show ((«Ck::ex» ck e).kind == 5 && («Ck::ex» ck e).y == 0) = true from h,absent]
      rw [g2]
      cases hr : namedRoot ck e
      · rw [«$block_field_root_13$fuel»,«$block_field_root_15$fuel»,«$block_field_root_16$fuel»]
        change (if ex.kind != 10 then _ else _) = _
        by_cases hfld : ex.kind = 10
        · simp only [hfld,bne_self_eq_false]
          rw [«$block_field_root_19$fuel»,«$block_field_root_20$fuel»,«$block_field_root_22$fuel»]
          change «$block_field_root_1$fuel» (m := Option) tail (i.toUInt64+1) (i+(n+1)).toUInt64 ex.x ck = _
          rw [step,next,show tail = extra+13*n+2 from rfl,ih (i+1) ex.x hf]
          simp [rootWalk,yes,hr,ex,hfld]
        · simp only [bne_iff_ne.mpr hfld,ite_true]
          rw [«$block_field_root_18$fuel»]
          simp [rootWalk,yes,hr,ex,hfld,noRoot]
      · rw [«$block_field_root_13$fuel»,«$block_field_root_14$fuel»]
        simp [rootWalk,yes,hr]

theorem field_root_replay (ck : Ck) (e : UInt32) (fuel : Nat)
    (fit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ fuel) :
    «field_root$fuel» (m := Option) fuel ck e = some (fieldRootModel ck e) := by
  have fe : fuel = ((fuel-(13*ck.exs.size+4))+13*ck.exs.size+2)+2 := by omega
  rw [fe,«field_root$fuel»,«$block_field_root_0$fuel»]
  simpa [fieldRootModel] using field_root_scan ck 0 ck.exs.size (fuel-(13*ck.exs.size+4)) e (by simpa using fit)

-- Root witness retains the field-chain names from leaf to root. It certifies
-- the supplied checker name/path rows, not compiler root slot identity.
inductive ResolvedFieldChain (ck : Ck) : UInt32 → UInt32 → List UInt32 → Prop
  | base (e : UInt32) : rootInBounds ck e = true → namedRoot ck e = true →
      ResolvedFieldChain ck e e []
  | field (e root : UInt32) (names : List UInt32) :
      rootInBounds ck e = true → («Ck::ex» ck e).kind = 10 →
      ResolvedFieldChain ck («Ck::ex» ck e).x root names →
      ResolvedFieldChain ck e root ((«Ck::ex» ck e).y :: names)

theorem root_walk_witness (ck : Ck) (n : Nat) (e : UInt32)
    (h : rootWalk ck n e ≠ noRoot) :
    ∃ names, ResolvedFieldChain ck e (rootWalk ck n e) names ∧ names.length < n := by
  induction n generalizing e with
  | zero => simp [rootWalk] at h
  | succ n ih =>
    cases hb : rootInBounds ck e
    · simp [rootWalk,hb] at h
    · cases hr : namedRoot ck e
      · by_cases hk : («Ck::ex» ck e).kind = 10
        · have h' : rootWalk ck n («Ck::ex» ck e).x ≠ noRoot := by
            simpa [rootWalk,hb,hr,hk] using h
          obtain ⟨names,chain,fit⟩ := ih («Ck::ex» ck e).x h'
          refine ⟨(«Ck::ex» ck e).y :: names,?_,by simp; omega⟩
          simpa [rootWalk,hb,hr,hk] using ResolvedFieldChain.field e (rootWalk ck n («Ck::ex» ck e).x) names hb hk chain
        · simp [rootWalk,hb,hr,hk] at h
      · exact ⟨[],by simpa [rootWalk,hb,hr] using ResolvedFieldChain.base e hb hr,by simp⟩

theorem field_root_binding (ck : Ck) (e root : UInt32) (fuel : Nat)
    (fit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ fuel)
    (accepted : «field_root$fuel» (m := Option) fuel ck e = some root)
    (present : root ≠ noRoot) :
    ∃ names, ResolvedFieldChain ck e root names ∧ names.length < ck.exs.size := by
  rw [field_root_replay ck e fuel fit enough] at accepted
  have hr := Option.some.inj accepted
  change rootWalk ck ck.exs.size e = root at hr
  have h : rootWalk ck ck.exs.size e ≠ noRoot := by rw [hr]; exact present
  rw [←hr]
  exact root_walk_witness ck ck.exs.size e h

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.field_root_scan
#print axioms Vesper.CanonicalProjection.field_root_replay
#print axioms Vesper.CanonicalProjection.root_walk_witness
#print axioms Vesper.CanonicalProjection.field_root_binding
