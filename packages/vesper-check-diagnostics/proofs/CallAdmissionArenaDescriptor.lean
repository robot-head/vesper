import ArenaOrigin
namespace VesperAdmissionBridge
open VesperActualAdmission
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

abbrev RuntimeVal := Vesper.Metatheory.Places.Val
abbrev RuntimeFrame := Vesper.Metatheory.Places.Frame

-- An initial ordinary binary product descriptor tree, with an explicit
-- interpretation of scalar words. This relation does not treat a source
-- wire identifier as a numeric value, or deduplicate equal occurrences.
inductive DescriptorTree (base : Prover) (scalar : Val→Nat→Prop) : Val→RuntimeVal→Prop
  | atom {v : Val} {n : Nat} (known : v.kind≠5) (notProduct : v.kind≠7)
      (value : scalar v n) : DescriptorTree base scalar v (.nat n)
  | pair {v : Val} {left right : RuntimeVal} (product : v.kind=7) (width : v.width=2)
      (first : DescriptorTree base scalar (kid base v 0) left)
      (second : DescriptorTree base scalar (kid base v 1) right) :
      DescriptorTree base scalar v (.pair left right)

theorem kid_arena_stable {base p : Prover} (same : ArenaEq base p) (v : Val) (i : UInt64) :
    kid p v i=kid base v i := by
  simp [kid,same.1]

theorem kid_nonproduct (p : Prover) (v : Val) (i : UInt64) (h : v.kind≠7) :
    (kid p v i).kind=5 := by
  simp [kid,h,unknown]

theorem kid_outside (p : Prover) (v : Val) (i : UInt64) (h : i≥v.width) :
    (kid p v i).kind=5 := by
  by_cases kind : v.kind=7 <;> simp [kid,kind,h,unknown]

-- A successful actual source path over the immutable entry arena
-- selects the corresponding model field. Binary ordinals are derived
-- from the represented binary shape and actual successful kid read.
theorem resolved_descriptor_tree {steps bound j p v words q w}
    (path : ResolvedPath steps bound j p v words q w)
    {base : Prover} {scalar : Val→Nat→Prop} {value : RuntimeVal}
    (stable : ArenaEq base p) (representation : DescriptorTree base scalar v value) :
    (∀ word∈words, word=0 ∨ word=1) ∧
    DescriptorTree base scalar w (value.at (binaryPath words)) := by
  induction path generalizing value with
  | done => exact ⟨by simp,by simpa [binaryPath,Vesper.Metatheory.Places.Val.at] using representation⟩
  | @more j p v step idx f rest q w h hs hi hk tail ih =>
    cases representation with
    | atom known notProduct value =>
      exact False.elim (hk (kid_nonproduct p v idx notProduct))
    | pair product width first second =>
      have inside : idx<v.width := by
        by_cases h : idx<v.width
        · exact h
        · have hn : ¬idx.toNat<v.width.toNat := fun l => h (UInt64.lt_iff_toNat_lt.mpr l)
          exact False.elim (hk (kid_outside p v idx (UInt64.le_iff_toNat_le.mpr (by omega))))
      have ord : idx=0 ∨ idx=1 := by
        have n:=UInt64.lt_iff_toNat_lt.mp inside
        rw [width] at n
        change idx.toNat<2 at n
        have n' : idx.toNat=0 ∨ idx.toNat=1 := by omega
        rcases n' with z|o
        · exact Or.inl (UInt64.toNat_inj.mp z)
        · exact Or.inr (UInt64.toNat_inj.mp o)
      have stableNext:=arena_trans stable (ordinal_arena p idx)
      rcases ord with rfl|rfl
      · have same:=kid_arena_stable stable v 0
        obtain ⟨binary,result⟩:=ih stableNext (same.symm ▸ first)
        refine ⟨?_,?_⟩
        · intro word mem
          rcases List.mem_cons.mp mem with rfl|restMem
          · exact Or.inl rfl
          · exact binary word restMem
        · simpa [binaryPath,Vesper.Metatheory.Places.Val.at] using result
      · have same:=kid_arena_stable stable v 1
        obtain ⟨binary,result⟩:=ih stableNext (same.symm ▸ second)
        refine ⟨?_,?_⟩
        · intro word mem
          rcases List.mem_cons.mp mem with rfl|restMem
          · exact Or.inr rfl
          · exact binary word restMem
        · simpa [binaryPath,Vesper.Metatheory.Places.Val.at] using result

-- An initial local mapping is stated once per source slot. No
-- individual resolved argument/current descriptor is supplied.
def InitialDescriptorFrame (c : CallInput) (base : Prover) (scalar : Val→Nat→Prop)
    (frame : RuntimeFrame) : Prop :=
  ∀ slot : UInt64, ∀ binding : Local,
    c.frame.locals[slot.toNat]?=some binding →
    DescriptorTree base scalar binding.val (frame.get slot.toNat)

theorem decoded_current_model {c base after r d}
    (hd : ArenaDecodeEvidence c base after r d)
    {scalar : Val→Nat→Prop} {frame : RuntimeFrame}
    (initial : InitialDescriptorFrame c base scalar frame) :
    (∀ word∈d.words, word=0 ∨ word=1) ∧
    DescriptorTree base scalar d.current ((frame.get r.slot.toNat).at (binaryPath d.words)) := by
  obtain ⟨p,pathState,steps,binding,stable,localRead,path⟩:=hd.2
  exact resolved_descriptor_tree path stable (initial r.slot binding localRead)

theorem decoded_exclusive_saved_model {c base after r d}
    (hd : ArenaDecodeEvidence c base after r d)
    {scalar : Val→Nat→Prop} {frame : RuntimeFrame}
    (initial : InitialDescriptorFrame c base scalar frame) (writes : r.writes=true) :
    DescriptorTree base scalar d.saved ((frame.get r.slot.toNat).at (binaryPath d.words)) := by
  rw [hd.1.2.2.2 writes]
  exact (decoded_current_model hd initial).2

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.kid_arena_stable
#print axioms VesperAdmissionBridge.kid_nonproduct
#print axioms VesperAdmissionBridge.kid_outside
#print axioms VesperAdmissionBridge.resolved_descriptor_tree
#print axioms VesperAdmissionBridge.decoded_current_model
#print axioms VesperAdmissionBridge.decoded_exclusive_saved_model
