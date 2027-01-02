import NestedDeclarationData
open Vesper NestedDeclarationReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NestedDeclarationReplay
theorem actual_pointer102 : decl102.fns[1]?=some site102.target.f ∧ decl102.fns[2]?=some site102.caller ∧
  site102.target.f.params=15 ∧ site102.target.f.generics=0 ∧ list_at ast102 site102.target.f.params 0=2 ∧ list_at ast102 site102.target.f.params 1=3 ∧
  decl102.params[2]?=some site102.pm0 ∧ decl102.params[3]?=some site102.pm1 ∧
  expr_at ast102 42=site102.call ∧ expr_at ast102 site102.call.a=site102.callee ∧ site102.callee.a=site102.target.f.name ∧
  site102.call.c=22 ∧ list_at ast102 site102.call.c 0=2 ∧ list_at ast102 site102.call.c 1=3 ∧
  decl102.args[2]?=some site102.ar0 ∧ decl102.args[3]?=some site102.ar1 ∧
  site102.caller.body=68 ∧ (expr_at ast102 site102.caller.body).a=23 ∧ list_at ast102 23 1=5 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_pointer102
theorem actual_posts102 : «project_metadata$fuel» (m:=Option) 996 ast102 0 site102.pm0 site102.pm1=some (some view102_0) ∧ «project_metadata$fuel» (m:=Option) 994 ast102 1 site102.pm1 site102.pm0=some (some view102_1) := ⟨rfl,rfl⟩
#print axioms actual_posts102
theorem actual_guards102 : «refined_update$fuel» (m:=Option) 1001 ast102 site102.pm0.ty=some false ∧ «refined_update$fuel» (m:=Option) 1001 ast102 site102.pm1.ty=some false ∧ unit_type ast102 site102.target.f.result=true := ⟨rfl,rfl,rfl⟩
#print axioms actual_guards102
theorem actual_route102_0 : «place_root$fuel» (m:=Option) 1000 ast102 site102.ar0.expr #[]=some (34,#[⟨26,0⟩,⟨22,0⟩]) ∧ «element_count$fuel» (m:=Option) 1000 ast102 35=some 2 ∧ «element_label$fuel» (m:=Option) 1000 ast102 35 0=some 26 ∧ «element_type$fuel» (m:=Option) 1000 ast102 35 0=some 2 ∧ «field_decl$fuel» (m:=Option) 1000 ast102 26=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast102 2=some false ∧ «element_count$fuel» (m:=Option) 1000 ast102 2=some 2 ∧ «element_label$fuel» (m:=Option) 1000 ast102 2 0=some 22 ∧ «element_type$fuel» (m:=Option) 1000 ast102 2 0=some 0 ∧ «field_decl$fuel» (m:=Option) 1000 ast102 22=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast102 0=some false := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_route102_0
theorem actual_route102_1 : «place_root$fuel» (m:=Option) 1000 ast102 site102.ar1.expr #[]=some (34,#[⟨26,0⟩,⟨24,0⟩]) ∧ «element_count$fuel» (m:=Option) 1000 ast102 35=some 2 ∧ «element_label$fuel» (m:=Option) 1000 ast102 35 0=some 26 ∧ «element_type$fuel» (m:=Option) 1000 ast102 35 0=some 2 ∧ «field_decl$fuel» (m:=Option) 1000 ast102 26=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast102 2=some false ∧ «element_count$fuel» (m:=Option) 1000 ast102 2=some 2 ∧ «element_label$fuel» (m:=Option) 1000 ast102 2 1=some 24 ∧ «element_type$fuel» (m:=Option) 1000 ast102 2 1=some 1 ∧ «field_decl$fuel» (m:=Option) 1000 ast102 24=some .FieldPlain ∧ «refined_update$fuel» (m:=Option) 1001 ast102 1=some false := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_route102_1
theorem actual_pointer103 : decl102.fns[0]?=some site103.target.f ∧ decl102.fns[1]?=some site103.caller ∧
  site103.target.f.params=9 ∧ site103.target.f.generics=0 ∧ list_at ast102 site103.target.f.params 0=0 ∧ list_at ast102 site103.target.f.params 1=1 ∧
  decl102.params[0]?=some site103.pm0 ∧ decl102.params[1]?=some site103.pm1 ∧
  expr_at ast102 23=site103.call ∧ expr_at ast102 site103.call.a=site103.callee ∧ site103.callee.a=site103.target.f.name ∧
  site103.call.c=16 ∧ list_at ast102 site103.call.c 0=0 ∧ list_at ast102 site103.call.c 1=1 ∧
  decl102.args[0]?=some site103.ar0 ∧ decl102.args[1]?=some site103.ar1 ∧
  site103.caller.body=24 ∧ (expr_at ast102 site103.caller.body).a=17 ∧ list_at ast102 17 0=3 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_pointer103
theorem actual_posts103 : «project_metadata$fuel» (m:=Option) 996 ast102 0 site103.pm0 site103.pm1=some (some view103_0) ∧ «project_metadata$fuel» (m:=Option) 994 ast102 1 site103.pm1 site103.pm0=some (some view103_1) := ⟨rfl,rfl⟩
#print axioms actual_posts103
theorem actual_guards103 : «refined_update$fuel» (m:=Option) 1001 ast102 site103.pm0.ty=some false ∧ «refined_update$fuel» (m:=Option) 1001 ast102 site103.pm1.ty=some false ∧ unit_type ast102 site103.target.f.result=true := ⟨rfl,rfl,rfl⟩
#print axioms actual_guards103
theorem actual_inner_site103 : «direct_site$fuel» (m:=Option) 998 decl102=some (some site103) := by rfl
#print axioms actual_inner_site103
theorem actual_route103_0 : «place_root$fuel» (m:=Option) 1000 ast102 site103.ar0.expr #[]=some (22,#[]) ∧ list_at ast102 site103.caller.params 0=2 ∧ decl102.params[2]?=some ⟨22,1,0,0,23,186,219⟩ ∧ «before$fuel» (m:=Option) 1000 ast102 23=some 18 := ⟨rfl,rfl,rfl,rfl⟩
#print axioms actual_route103_0
theorem actual_route103_1 : «place_root$fuel» (m:=Option) 1000 ast102 site103.ar1.expr #[]=some (24,#[]) ∧ list_at ast102 site103.caller.params 1=3 ∧ decl102.params[3]?=some ⟨24,1,0,0,29,221,254⟩ ∧ «before$fuel» (m:=Option) 1000 ast102 29=some 24 := ⟨rfl,rfl,rfl,rfl⟩
#print axioms actual_route103_1
theorem actual_pointer104 : decl104.fns[0]?=some site104.target.f ∧ decl104.fns[1]?=some site104.caller ∧
  site104.target.f.params=7 ∧ site104.target.f.generics=0 ∧ list_at ast104 site104.target.f.params 0=0 ∧ list_at ast104 site104.target.f.params 1=1 ∧
  decl104.params[0]?=some site104.pm0 ∧ decl104.params[1]?=some site104.pm1 ∧
  expr_at ast104 23=site104.call ∧ expr_at ast104 site104.call.a=site104.callee ∧ site104.callee.a=site104.target.f.name ∧
  site104.call.c=14 ∧ list_at ast104 site104.call.c 0=0 ∧ list_at ast104 site104.call.c 1=1 ∧
  decl104.args[0]?=some site104.ar0 ∧ decl104.args[1]?=some site104.ar1 ∧
  site104.caller.body=24 ∧ (expr_at ast104 site104.caller.body).a=15 ∧ list_at ast104 15 0=3 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_pointer104
theorem actual_posts104 : «project_metadata$fuel» (m:=Option) 996 ast104 0 site104.pm0 site104.pm1=some (some view104_0) ∧ «project_metadata$fuel» (m:=Option) 994 ast104 1 site104.pm1 site104.pm0=some (some view104_1) := ⟨rfl,rfl⟩
#print axioms actual_posts104
theorem actual_guards104 : «refined_update$fuel» (m:=Option) 1001 ast104 site104.pm0.ty=some false ∧ «refined_update$fuel» (m:=Option) 1001 ast104 site104.pm1.ty=some false ∧ unit_type ast104 site104.target.f.result=true := ⟨rfl,rfl,rfl⟩
#print axioms actual_guards104
theorem actual_inner_site104 : «direct_site$fuel» (m:=Option) 998 decl104=some (some site104) := by rfl
#print axioms actual_inner_site104
theorem actual_route104_0 : «place_root$fuel» (m:=Option) 1000 ast104 site104.ar0.expr #[]=some (22,#[]) ∧ list_at ast104 site104.caller.params 0=2 ∧ decl104.params[2]?=some ⟨22,1,0,0,21,145,178⟩ ∧ «before$fuel» (m:=Option) 1000 ast104 21=some 16 := ⟨rfl,rfl,rfl,rfl⟩
#print axioms actual_route104_0
theorem actual_route104_1 : «place_root$fuel» (m:=Option) 1000 ast104 site104.ar1.expr #[]=some (22,#[]) ∧ list_at ast104 site104.caller.params 0=2 ∧ decl104.params[2]?=some ⟨22,1,0,0,21,145,178⟩ ∧ «before$fuel» (m:=Option) 1000 ast104 21=some 16 := ⟨rfl,rfl,rfl,rfl⟩
#print axioms actual_route104_1
theorem actual_relay_association : site102.target.f=site103.caller ∧ list_at ast102 site103.caller.params 0=site102.pm0id ∧ list_at ast102 site103.caller.params 1=site102.pm1id ∧ decl102.params[site102.pm0id.toNat]?=some site102.pm0 ∧ decl102.params[site102.pm1id.toNat]?=some site102.pm1 := ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_relay_association
theorem duplicate_actual_name : «place_root$fuel» (m:=Option) 1000 ast104 site104.ar0.expr #[]=some (22,#[]) ∧ «place_root$fuel» (m:=Option) 1000 ast104 site104.ar1.expr #[]=some (22,#[]) := ⟨rfl,rfl⟩
#print axioms duplicate_actual_name
theorem actual_typed_outer_root :
  list_at ast102 site102.stmt_list 0=4 ∧ decl102.stmts[4]?=some ⟨1,1,35,34,true⟩ ∧
  decl102.pats[1]?=some ⟨2,327,328,34,4294967295,4294967295⟩ ∧
  type_at ast102 35=⟨1,25,0,0,0⟩ := ⟨rfl,rfl,rfl,rfl⟩
#print axioms actual_typed_outer_root
end NestedDeclarationReplay
