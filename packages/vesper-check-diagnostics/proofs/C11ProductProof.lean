import C11ProductData
import ProductDeclarationCuts
open Vesper C11ProductReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C11ProductReplay
theorem site11_exact : «direct_site$fuel» (m:=Option) 998 decl11=some (some site11) := by rfl
#print axioms site11_exact
theorem selected11_first : «project_metadata$fuel» (m:=Option) 996 decl11.core 0 site11.pm0 site11.pm1=some (some view11_0) := by rfl
#print axioms selected11_first
theorem selected11_second : «project_metadata$fuel» (m:=Option) 994 decl11.core 1 site11.pm1 site11.pm0=some (some view11_1) := by rfl
#print axioms selected11_second
theorem selected11_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl11=some (some selected11) := by
  exact DeclarationCuts.actual_selected_metadata decl11 site11 view11_0 view11_1 992 site11_exact selected11_first selected11_second
#print axioms selected11_exact
theorem unit11_exact : selected11.site.target.f.result=14 ∧ type_at ast11 14=⟨2,0,0,0,0⟩ ∧ list_len ast11 0=0 ∧ unit_type ast11 14=true := by exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms unit11_exact
theorem guards11_exact : «refined_update$fuel» (m:=Option) 1001 ast11 selected11.site.pm0.ty=some false ∧ «refined_update$fuel» (m:=Option) 1001 ast11 selected11.site.pm1.ty=some false := by exact ⟨rfl,rfl⟩
#print axioms guards11_exact
theorem product11_shape : «element_count$fuel» (m:=Option) 1000 ast11 20=some 2 ∧ «element_label$fuel» (m:=Option) 1000 ast11 20 0=some 22 ∧ «element_label$fuel» (m:=Option) 1000 ast11 20 1=some 24 ∧ «element_type$fuel» (m:=Option) 1000 ast11 20 0=some 0 ∧ «element_type$fuel» (m:=Option) 1000 ast11 20 1=some 1 := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms product11_shape
theorem route11_0 : «place_root$fuel» (m:=Option) 1000 ast11 selected11.site.ar0.expr #[]=some (33,#[⟨22,0⟩]) ∧ «element_label$fuel» (m:=Option) 1000 ast11 20 0=some 22 ∧ «element_type$fuel» (m:=Option) 1000 ast11 20 0=some 0 ∧ «field_decl$fuel» (m:=Option) 1000 ast11 22=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast11 0=some false := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms route11_0
theorem route11_1 : «place_root$fuel» (m:=Option) 1000 ast11 selected11.site.ar1.expr #[]=some (33,#[⟨24,0⟩]) ∧ «element_label$fuel» (m:=Option) 1000 ast11 20 1=some 24 ∧ «element_type$fuel» (m:=Option) 1000 ast11 20 1=some 1 ∧ «field_decl$fuel» (m:=Option) 1000 ast11 24=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast11 1=some false := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms route11_1
theorem site14_exact : «direct_site$fuel» (m:=Option) 998 decl14=some (some site14) := by rfl
#print axioms site14_exact
theorem selected14_first : «project_metadata$fuel» (m:=Option) 996 decl14.core 0 site14.pm0 site14.pm1=some (some view14_0) := by rfl
#print axioms selected14_first
theorem selected14_second : «project_metadata$fuel» (m:=Option) 994 decl14.core 1 site14.pm1 site14.pm0=some (some view14_1) := by rfl
#print axioms selected14_second
theorem selected14_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl14=some (some selected14) := by
  exact DeclarationCuts.actual_selected_metadata decl14 site14 view14_0 view14_1 992 site14_exact selected14_first selected14_second
#print axioms selected14_exact
theorem unit14_exact : selected14.site.target.f.result=14 ∧ type_at ast14 14=⟨2,0,0,0,0⟩ ∧ list_len ast14 0=0 ∧ unit_type ast14 14=true := by exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms unit14_exact
theorem guards14_exact : «refined_update$fuel» (m:=Option) 1001 ast14 selected14.site.pm0.ty=some false ∧ «refined_update$fuel» (m:=Option) 1001 ast14 selected14.site.pm1.ty=some false := by exact ⟨rfl,rfl⟩
#print axioms guards14_exact
theorem product14_shape : «element_count$fuel» (m:=Option) 1000 ast14 20=some 2 ∧ «element_label$fuel» (m:=Option) 1000 ast14 20 0=some 22 ∧ «element_label$fuel» (m:=Option) 1000 ast14 20 1=some 24 ∧ «element_type$fuel» (m:=Option) 1000 ast14 20 0=some 0 ∧ «element_type$fuel» (m:=Option) 1000 ast14 20 1=some 1 := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms product14_shape
theorem route14_0 : «place_root$fuel» (m:=Option) 1000 ast14 selected14.site.ar0.expr #[]=some (33,#[⟨22,0⟩]) ∧ «element_label$fuel» (m:=Option) 1000 ast14 20 0=some 22 ∧ «element_type$fuel» (m:=Option) 1000 ast14 20 0=some 0 ∧ «field_decl$fuel» (m:=Option) 1000 ast14 22=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast14 0=some false := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms route14_0
theorem route14_1 : «place_root$fuel» (m:=Option) 1000 ast14 selected14.site.ar1.expr #[]=some (33,#[⟨22,0⟩]) ∧ «element_label$fuel» (m:=Option) 1000 ast14 20 0=some 22 ∧ «element_type$fuel» (m:=Option) 1000 ast14 20 0=some 0 ∧ «field_decl$fuel» (m:=Option) 1000 ast14 22=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast14 0=some false := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms route14_1
end C11ProductReplay
