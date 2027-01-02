import DeclarationData

namespace Vesper.DeclarationUnit
open Vesper

set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- The selected raw result row is kept distinct from any synthetic
-- type-table slot in a later proof adapter.
theorem result_0 :
    let m := MetadataReplay.selected0
    let a := MetadataReplay.decl0.core
    let t := type_at a m.site.target.f.result
    m.site.target.f.result=14 ∧
    t=⟨2,0,0,0,0⟩ ∧ list_len a t.a=0 ∧
    unit_type a m.site.target.f.result=true ∧ unit_type a m.site.pm0.ty=false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms result_0

theorem result_1 :
    let m := MetadataReplay.selected1
    let a := MetadataReplay.decl1.core
    let t := type_at a m.site.target.f.result
    m.site.target.f.result=12 ∧
    t=⟨2,0,0,0,0⟩ ∧ list_len a t.a=0 ∧
    unit_type a m.site.target.f.result=true ∧ unit_type a m.site.pm0.ty=false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms result_1

theorem result_2 :
    let m := MetadataReplay.selected2
    let a := MetadataReplay.decl2.core
    let t := type_at a m.site.target.f.result
    m.site.target.f.result=12 ∧
    t=⟨2,0,0,0,0⟩ ∧ list_len a t.a=0 ∧
    unit_type a m.site.target.f.result=true ∧ unit_type a m.site.pm0.ty=false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms result_2

theorem result_3 :
    let m := MetadataReplay.selected3
    let a := MetadataReplay.decl3.core
    let t := type_at a m.site.target.f.result
    m.site.target.f.result=13 ∧
    t=⟨2,0,0,0,0⟩ ∧ list_len a t.a=0 ∧
    unit_type a m.site.target.f.result=true ∧ unit_type a m.site.pm0.ty=false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms result_3

end Vesper.DeclarationUnit
