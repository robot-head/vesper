import ArenaPhysical
import PhysicalCallPermissions
namespace VesperAdmissionBridge
open VesperActualAdmission
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

-- Moved provenance is an explicit input, not an inference that every
-- symbolic unknown descriptor represents a real move. A partial model
-- root can have a vacant sibling while an admitted path reaches a live
-- ordinary scalar or product.
inductive PartialDescriptorTree (base : Prover) (scalar : Val→Nat→Prop)
    (vacant : Val→Prop) : Val→RuntimeVal→Prop
  | atom {v : Val} {n : Nat} (known : v.kind≠5) (notProduct : v.kind≠7)
      (value : scalar v n) : PartialDescriptorTree base scalar vacant v (.nat n)
  | moved {v : Val} (unknown : v.kind=5) (evidence : vacant v) :
      PartialDescriptorTree base scalar vacant v .undef
  | pair {v : Val} {left right : RuntimeVal} (product : v.kind=7) (width : v.width=2)
      (first : PartialDescriptorTree base scalar vacant (kid base v 0) left)
      (second : PartialDescriptorTree base scalar vacant (kid base v 1) right) :
      PartialDescriptorTree base scalar vacant v (.pair left right)

theorem full_descriptor_partial {base scalar v value} {vacant : Val→Prop}
    (full : DescriptorTree base scalar v value) : PartialDescriptorTree base scalar vacant v value := by
  induction full with
  | atom known notProduct value => exact .atom known notProduct value
  | pair product width left right ihL ihR => exact .pair product width ihL ihR

theorem resolved_partial_descriptor_tree {steps bound j p v words q w}
    (path : ResolvedPath steps bound j p v words q w)
    {base : Prover} {scalar : Val→Nat→Prop} {vacant : Val→Prop} {value : RuntimeVal}
    (stable : ArenaEq base p) (representation : PartialDescriptorTree base scalar vacant v value) :
    (∀ word∈words, word=0 ∨ word=1) ∧
    PartialDescriptorTree base scalar vacant w (value.at (binaryPath words)) := by
  induction path generalizing value with
  | done => exact ⟨by simp,by simpa [binaryPath,Vesper.Metatheory.Places.Val.at] using representation⟩
  | @more j p v step idx f rest q w h hs hi hk tail ih =>
    cases representation with
    | atom known notProduct value =>
      exact False.elim (hk (kid_nonproduct p v idx notProduct))
    | moved unknown evidence =>
      have notProduct : v.kind≠7 := by rw [unknown]; decide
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


-- A selected root/path is an actual source descriptor, even if a
-- different part of the original model root was moved.
theorem decoded_partial_value {c base after r d}
    (hd : ArenaDecodeEvidence c base after r d)
    {scalar : Val→Nat→Prop} {vacant : Val→Prop}
    (modelValue : RuntimeVal)
    (initial : ∀ binding : Local, c.frame.locals[r.slot.toNat]?=some binding →
      PartialDescriptorTree base scalar vacant binding.val modelValue) :
    (∀ word∈d.words, word=0 ∨ word=1) ∧
    PartialDescriptorTree base scalar vacant d.current (modelValue.at (binaryPath d.words)) ∧
    (r.writes=true → PartialDescriptorTree base scalar vacant d.saved (modelValue.at (binaryPath d.words))) := by
  obtain ⟨p,pathState,steps,binding,stable,localRead,path⟩:=hd.2
  obtain ⟨binary,selected⟩:=resolved_partial_descriptor_tree path stable (initial binding localRead)
  exact ⟨binary,selected,fun writes=>by rw [hd.1.2.2.2 writes]; exact selected⟩

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.full_descriptor_partial
#print axioms VesperAdmissionBridge.resolved_partial_descriptor_tree
#print axioms VesperAdmissionBridge.decoded_partial_value
