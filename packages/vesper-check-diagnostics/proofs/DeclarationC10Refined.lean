import DeclarationC10Data
namespace C10RefinedActual
open Vesper DeclarationC10Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c10_left_actual_guard :
    «before$fuel» (m:=Option) 1000 ast14 pm14_0.ty=some 0 ∧
    «after$fuel» (m:=Option) 1000 ast14 pm14_0.ty=some 4 ∧
    «refined_option$fuel» (m:=Option) 1000 ast14 pm14_0.ty=some false ∧
    «refined_option$fuel» (m:=Option) 1000 ast14 0=some false ∧
    «refined_option$fuel» (m:=Option) 1000 ast14 4=some false ∧
    «refined_update$fuel» (m:=Option) 1001 ast14 pm14_0.ty=some false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms c10_left_actual_guard

theorem c10_right_actual_guard :
    «before$fuel» (m:=Option) 1000 ast14 pm14_1.ty=some 6 ∧
    «after$fuel» (m:=Option) 1000 ast14 pm14_1.ty=some 10 ∧
    «refined_option$fuel» (m:=Option) 1000 ast14 pm14_1.ty=some false ∧
    «refined_option$fuel» (m:=Option) 1000 ast14 6=some false ∧
    «refined_option$fuel» (m:=Option) 1000 ast14 10=some false ∧
    «refined_update$fuel» (m:=Option) 1001 ast14 pm14_1.ty=some false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms c10_right_actual_guard
end C10RefinedActual

namespace C10RefinedActual
open Vesper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Each finite arena is the full parsed name/type/list/expression projection
-- captured by the actual native observer. The selected type is the original
-- parameter row; the table is not a hand-built refined flag.
def actualGuardAst0 : Ast := ⟨#[⟨0,7⟩,⟨7,0⟩,⟨7,6⟩,⟨13,6⟩,⟨19,7⟩,⟨26,9⟩,⟨35,8⟩,⟨43,3⟩,⟨46,2⟩,⟨48,1⟩,⟨49,11⟩,⟨60,4⟩,⟨64,6⟩,⟨70,3⟩,⟨73,2⟩,⟨75,5⟩,⟨80,6⟩,⟨86,5⟩,⟨91,8⟩,⟨99,3⟩,⟨102,1⟩,⟨103,5⟩,⟨108,1⟩,⟨109,2⟩,⟨111,4⟩,⟨115,3⟩],#[60,101,114,114,111,114,62,114,101,116,117,114,110,82,101,103,105,111,110,36,114,101,103,105,111,110,119,105,100,101,110,95,117,51,50,119,105,100,101,110,95,117,56,100,121,110,91,93,42,36,112,114,111,106,101,99,116,105,111,110,36,97,110,121,36,115,112,108,97,116,108,101,110,70,110,70,110,77,117,116,70,110,79,110,99,101,98,114,101,97,107,99,111,110,116,105,110,117,101,102,111,114,45,103,117,97,114,100,120,117,56,109,97,105,110,105,51,50],#[⟨1,23,0,0,0⟩,⟨2,0,0,0,0⟩,⟨1,25,0,0,0⟩],#[⟨5,22,24,0,4294967295,4294967295,4294967295,4294967295⟩,⟨1,40,42,0,4294967295,4294967295,4294967295,4294967295⟩,⟨5,39,43,0,1,4294967295,4294967295,4294967295⟩],#[],#[],#[⟨0,0⟩,⟨0,1⟩],#[0],#[4294967295,4294967295,4294967295]⟩
theorem actual_guard_0 :
    «before$fuel» (m:=Option) 1000 actualGuardAst0 0=some 0 ∧
    «after$fuel» (m:=Option) 1000 actualGuardAst0 0=some 0 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst0 0=some 4294967295 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst0 0=some 4294967295 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst0 0=some 4294967295 ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst0 0=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst0 0=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst0 0=some false ∧
    «refined_update$fuel» (m:=Option) 1001 actualGuardAst0 0=some false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_guard_0
def actualGuardAst1 : Ast := ⟨#[⟨0,7⟩,⟨7,0⟩,⟨7,6⟩,⟨13,6⟩,⟨19,7⟩,⟨26,9⟩,⟨35,8⟩,⟨43,3⟩,⟨46,2⟩,⟨48,1⟩,⟨49,11⟩,⟨60,4⟩,⟨64,6⟩,⟨70,3⟩,⟨73,2⟩,⟨75,5⟩,⟨80,6⟩,⟨86,5⟩,⟨91,8⟩,⟨99,3⟩,⟨102,1⟩,⟨103,5⟩,⟨108,1⟩,⟨109,1⟩,⟨110,2⟩,⟨112,4⟩,⟨116,3⟩,⟨119,2⟩,⟨121,18⟩],#[60,101,114,114,111,114,62,114,101,116,117,114,110,82,101,103,105,111,110,36,114,101,103,105,111,110,119,105,100,101,110,95,117,51,50,119,105,100,101,110,95,117,56,100,121,110,91,93,42,36,112,114,111,106,101,99,116,105,111,110,36,97,110,121,36,115,112,108,97,116,108,101,110,70,110,70,110,77,117,116,70,110,79,110,99,101,98,114,101,97,107,99,111,110,116,105,110,117,101,102,111,114,45,103,117,97,114,100,120,110,117,56,109,97,105,110,105,51,50,61,61,36,115,117,98,115,101,116,95,114,101,102,105,110,101,109,101,110,116],#[⟨1,24,0,0,0⟩,⟨1,23,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,28,1,0,0⟩,⟨2,0,0,0,0⟩,⟨1,26,0,0,0⟩],#[⟨2,28,29,23,4294967295,4294967295,4294967295,4294967295⟩,⟨1,33,34,0,4294967295,4294967295,4294967295,4294967295⟩,⟨11,28,34,27,0,1,4294967295,4294967295⟩,⟨5,38,40,0,4294967295,4294967295,4294967295,4294967295⟩,⟨1,56,58,1,4294967295,4294967295,4294967295,4294967295⟩,⟨5,55,59,0,4,4294967295,4294967295,4294967295⟩],#[],#[],#[⟨0,0⟩,⟨0,3⟩,⟨3,1⟩],#[0,1,2,0],#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]⟩
theorem actual_guard_1 :
    «before$fuel» (m:=Option) 1000 actualGuardAst1 3=some 3 ∧
    «after$fuel» (m:=Option) 1000 actualGuardAst1 3=some 3 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst1 3=some 4294967295 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst1 3=some 4294967295 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst1 3=some 4294967295 ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst1 3=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst1 3=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst1 3=some false ∧
    «refined_update$fuel» (m:=Option) 1001 actualGuardAst1 3=some false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_guard_1
def actualGuardAst2 : Ast := ⟨#[⟨0,7⟩,⟨7,0⟩,⟨7,6⟩,⟨13,6⟩,⟨19,7⟩,⟨26,9⟩,⟨35,8⟩,⟨43,3⟩,⟨46,2⟩,⟨48,1⟩,⟨49,11⟩,⟨60,4⟩,⟨64,6⟩,⟨70,3⟩,⟨73,2⟩,⟨75,5⟩,⟨80,6⟩,⟨86,5⟩,⟨91,8⟩,⟨99,3⟩,⟨102,1⟩,⟨103,5⟩,⟨108,1⟩,⟨109,6⟩,⟨115,2⟩,⟨117,4⟩,⟨121,3⟩],#[60,101,114,114,111,114,62,114,101,116,117,114,110,82,101,103,105,111,110,36,114,101,103,105,111,110,119,105,100,101,110,95,117,51,50,119,105,100,101,110,95,117,56,100,121,110,91,93,42,36,112,114,111,106,101,99,116,105,111,110,36,97,110,121,36,115,112,108,97,116,108,101,110,70,110,70,110,77,117,116,70,110,79,110,99,101,98,114,101,97,107,99,111,110,116,105,110,117,101,102,111,114,45,103,117,97,114,100,120,79,112,116,105,111,110,117,56,109,97,105,110,105,51,50],#[⟨1,24,0,0,0⟩,⟨1,23,1,0,0⟩,⟨2,0,0,0,0⟩,⟨1,26,0,0,0⟩],#[⟨5,30,32,0,4294967295,4294967295,4294967295,4294967295⟩,⟨1,48,50,0,4294967295,4294967295,4294967295,4294967295⟩,⟨5,47,51,0,1,4294967295,4294967295,4294967295⟩],#[],#[],#[⟨0,0⟩,⟨0,1⟩,⟨1,1⟩],#[0,0],#[4294967295,4294967295,4294967295]⟩
theorem actual_guard_2 :
    «before$fuel» (m:=Option) 1000 actualGuardAst2 1=some 1 ∧
    «after$fuel» (m:=Option) 1000 actualGuardAst2 1=some 1 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst2 1=some 0 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst2 1=some 0 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst2 1=some 0 ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst2 1=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst2 1=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst2 1=some false ∧
    «refined_update$fuel» (m:=Option) 1001 actualGuardAst2 1=some false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_guard_2
def actualGuardAst3 : Ast := ⟨#[⟨0,7⟩,⟨7,0⟩,⟨7,6⟩,⟨13,6⟩,⟨19,7⟩,⟨26,9⟩,⟨35,8⟩,⟨43,3⟩,⟨46,2⟩,⟨48,1⟩,⟨49,11⟩,⟨60,4⟩,⟨64,6⟩,⟨70,3⟩,⟨73,2⟩,⟨75,5⟩,⟨80,6⟩,⟨86,5⟩,⟨91,8⟩,⟨99,3⟩,⟨102,1⟩,⟨103,5⟩,⟨108,1⟩,⟨109,6⟩,⟨115,1⟩,⟨116,2⟩,⟨118,4⟩,⟨122,3⟩,⟨125,2⟩,⟨127,18⟩],#[60,101,114,114,111,114,62,114,101,116,117,114,110,82,101,103,105,111,110,36,114,101,103,105,111,110,119,105,100,101,110,95,117,51,50,119,105,100,101,110,95,117,56,100,121,110,91,93,42,36,112,114,111,106,101,99,116,105,111,110,36,97,110,121,36,115,112,108,97,116,108,101,110,70,110,70,110,77,117,116,70,110,79,110,99,101,98,114,101,97,107,99,111,110,116,105,110,117,101,102,111,114,45,103,117,97,114,100,120,79,112,116,105,111,110,110,117,56,109,97,105,110,105,51,50,61,61,36,115,117,98,115,101,116,95,114,101,102,105,110,101,109,101,110,116],#[⟨1,25,0,0,0⟩,⟨1,24,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,29,1,0,0⟩,⟨1,23,2,0,0⟩,⟨2,0,0,0,0⟩,⟨1,27,0,0,0⟩],#[⟨2,35,36,24,4294967295,4294967295,4294967295,4294967295⟩,⟨1,40,41,0,4294967295,4294967295,4294967295,4294967295⟩,⟨11,35,41,28,0,1,4294967295,4294967295⟩,⟨5,46,48,0,4294967295,4294967295,4294967295,4294967295⟩,⟨1,64,66,1,4294967295,4294967295,4294967295,4294967295⟩,⟨5,63,67,0,4,4294967295,4294967295,4294967295⟩],#[],#[],#[⟨0,0⟩,⟨0,3⟩,⟨3,1⟩,⟨4,1⟩],#[0,1,2,3,0],#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]⟩
theorem actual_guard_3 :
    «before$fuel» (m:=Option) 1000 actualGuardAst3 4=some 4 ∧
    «after$fuel» (m:=Option) 1000 actualGuardAst3 4=some 4 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst3 4=some 3 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst3 4=some 3 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst3 4=some 3 ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst3 4=some true ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst3 4=some true ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst3 4=some true ∧
    «refined_update$fuel» (m:=Option) 1001 actualGuardAst3 4=some true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_guard_3
def actualGuardAst4 : Ast := ⟨#[⟨0,7⟩,⟨7,0⟩,⟨7,6⟩,⟨13,6⟩,⟨19,7⟩,⟨26,9⟩,⟨35,8⟩,⟨43,3⟩,⟨46,2⟩,⟨48,1⟩,⟨49,11⟩,⟨60,4⟩,⟨64,6⟩,⟨70,3⟩,⟨73,2⟩,⟨75,5⟩,⟨80,6⟩,⟨86,5⟩,⟨91,8⟩,⟨99,3⟩,⟨102,1⟩,⟨103,5⟩,⟨108,1⟩,⟨109,6⟩,⟨115,2⟩,⟨117,1⟩,⟨118,4⟩,⟨122,3⟩,⟨125,2⟩,⟨127,18⟩,⟨145,14⟩],#[60,101,114,114,111,114,62,114,101,116,117,114,110,82,101,103,105,111,110,36,114,101,103,105,111,110,119,105,100,101,110,95,117,51,50,119,105,100,101,110,95,117,56,100,121,110,91,93,42,36,112,114,111,106,101,99,116,105,111,110,36,97,110,121,36,115,112,108,97,116,108,101,110,70,110,70,110,77,117,116,70,110,79,110,99,101,98,114,101,97,107,99,111,110,116,105,110,117,101,102,111,114,45,103,117,97,114,100,120,79,112,116,105,111,110,117,56,110,109,97,105,110,105,51,50,61,61,36,115,117,98,115,101,116,95,114,101,102,105,110,101,109,101,110,116,36,115,116,114,111,110,103,95,117,112,100,97,116,101],#[⟨1,24,0,0,0⟩,⟨1,23,1,0,0⟩,⟨1,24,0,0,0⟩,⟨1,25,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,29,2,0,0⟩,⟨1,23,3,0,0⟩,⟨1,30,4,0,0⟩,⟨2,0,0,0,0⟩,⟨1,27,0,0,0⟩],#[⟨2,49,50,25,4294967295,4294967295,4294967295,4294967295⟩,⟨1,54,55,0,4294967295,4294967295,4294967295,4294967295⟩,⟨11,49,55,28,0,1,4294967295,4294967295⟩,⟨5,60,62,0,4294967295,4294967295,4294967295,4294967295⟩,⟨1,78,80,1,4294967295,4294967295,4294967295,4294967295⟩,⟨5,77,81,0,4,4294967295,4294967295,4294967295⟩],#[],#[],#[⟨0,0⟩,⟨0,1⟩,⟨1,3⟩,⟨4,1⟩,⟨5,2⟩,⟨7,1⟩],#[0,2,3,4,5,1,6,0],#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295]⟩
theorem actual_guard_4 :
    «before$fuel» (m:=Option) 1000 actualGuardAst4 7=some 1 ∧
    «after$fuel» (m:=Option) 1000 actualGuardAst4 7=some 6 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst4 7=some 4294967295 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst4 1=some 0 ∧
    «option_payload$fuel» (m:=Option) 1000 actualGuardAst4 6=some 5 ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst4 7=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst4 1=some false ∧
    «refined_option$fuel» (m:=Option) 1000 actualGuardAst4 6=some true ∧
    «refined_update$fuel» (m:=Option) 1001 actualGuardAst4 7=some true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms actual_guard_4
end C10RefinedActual
