-- Slot creation is common to the graph builder and the machine frame.
-- Its proof needs only the extracted builder and the narrowing bound.
namespace Resumption.Vesper.Scalar
open ResumeEquations Transfer

abbrev spillAlignShift : UInt32 := 3
abbrev spillWordBytes : UInt32 := 8
abbrev spillWideBytes : UInt32 := 16

def spillWidth (ty : Ty) :=
  if ty.code == ty_i128.code then spillWideBytes else spillWordBytes

def savedSlot (b : SessionBuilder) (size shift : UInt32) :=
  let old := b.raw.f
  (Slot.mk (n32 old.slots.size.toUInt64),
    { b with raw := { b.raw with f := { old with slots := old.slots.push ⟨size,shift⟩ } } })

theorem slot_create (b : SessionBuilder) (size shift : UInt32) :
    create_stack_slot b size shift =
      if «Builder::ok» b.raw then savedSlot b size shift else (⟨invalid⟩, b) := by
  cases ready : «Builder::ok» b.raw <;>
    simp only [create_stack_slot,«$block_create_stack_slot_0»,«Builder::stack_slot»,
      «$block_Builder::stack_slot_0»,ready] <;> rfl

theorem spill_allocation (b : SessionBuilder) (ty : Ty) (ok : «Builder::ok» b.raw = true)
    (space : b.raw.f.slots.size < invalid.toNat) :
    let (slot,out) := create_stack_slot b (spillWidth ty) spillAlignShift
    slot.id ≠ invalid ∧ slot.id.toNat = b.raw.f.slots.size ∧
      out.raw.f.slots[slot.id.toNat]? = some ⟨spillWidth ty,spillAlignShift⟩ ∧
      out.raw.f.slots.size = b.raw.f.slots.size + 1 ∧
      (∀ j, j < b.raw.f.slots.size → out.raw.f.slots[j]? = b.raw.f.slots[j]?) ∧
      (spillWidth ty).toNat % (2 ^ spillAlignShift.toNat) = 0 := by
  have fits := narrow b.raw.f.slots.size (Nat.lt_trans space invalid.toNat_lt)
  rw [slot_create,ok,ite_eq_left rfl]
  dsimp only [savedSlot]
  rw [fits,Array.getElem?_push_size,Array.size_push]
  refine ⟨fun equal => ?_,rfl,rfl,rfl,?_,?_⟩
  · rw [equal] at fits
    exact (Nat.ne_of_lt space) fits.symm
  · intro j hj
    rw [Array.getElem?_push_lt hj,Array.getElem?_eq_getElem hj]
  · unfold spillWidth
    split <;> decide

end Resumption.Vesper.Scalar

namespace Resumption.Vesper.Session
open Scalar

def localDescriptor (ty : Ty) : SlotData := ⟨spillWidth ty,spillAlignShift⟩

def SlotGrowth (b : SessionBuilder) (n : Nat) (last : SessionBuilder) : Prop :=
  ∃ types : Array Ty, types.size ≤ n ∧
    last.raw.f.slots = b.raw.f.slots ++ types.map localDescriptor

end Resumption.Vesper.Session
