import Atom
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem ordinary_from_special_zero (a : Ast) (ty : UInt32)
    (hs : (type_meta a ty).special=0)
    (hop : option_payload a ty=none) (hseq : sequence_element a ty=none)
    (hres : result_type a ty=false) (hc : cell_type a ty=false) (hb : box_type a ty=false) :
    ordinary a ty := by
  refine ⟨hop,?_,hseq,hres,hc,hb⟩
  intro depth
  simp [enum_of_type_at,hs]

-- Use the identical emitted row builders, constructing only the five rows
-- needed by this concrete schedule.
private def smallFixture : Ast :=
  let (_,a) := fixture_scalar fixture_empty_ast 1 8
  let (_,a) := fixture_scalar a 0 1
  let (_,a) := fixture_scalar a 1 16
  let (_,a) := fixture_struct a 0 2 101 102
  let (_,a) := fixture_struct a 3 1 201 202
  a

private theorem ordinary_fixture (ty : UInt32) (h :
    (type_meta smallFixture (resolvedType smallFixture ty)).special=0)
    (hop : option_payload smallFixture (resolvedType smallFixture ty)=none)
    (hseq : sequence_element smallFixture (resolvedType smallFixture ty)=none)
    (hres : result_type smallFixture (resolvedType smallFixture ty)=false)
    (hc : cell_type smallFixture (resolvedType smallFixture ty)=false)
    (hb : box_type smallFixture (resolvedType smallFixture ty)=false) :
    ordinary smallFixture (resolvedType smallFixture ty) :=
  ordinary_from_special_zero _ _ h hop hseq hres hc hb

private def initial : Prover := fixture_prover 4096 7 true true
private def firstAtom := atomOutput initial 1 8
private def secondBase := appendPending firstAtom.2 firstAtom.1 101
private def secondAtom := atomOutput secondBase 1 16
private def leftPair := pairOutput initial secondAtom.2 firstAtom.1 secondAtom.1 101 102
private def rightBase := appendPending leftPair.2 leftPair.1 201
private def thirdAtom := atomOutput rightBase 0 1
private def finalPair := pairOutput initial thirdAtom.2 leftPair.1 thirdAtom.1 201 202

private theorem left_u8_meta : InitMetadata smallFixture 0 (.scalar 1 8) := by
  refine .atom (ordinary_fixture 0 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> first | decide +kernel | rfl
private theorem right_u16_meta : InitMetadata smallFixture 2 (.scalar 1 16) := by
  refine .atom (ordinary_fixture 2 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> first | decide +kernel | rfl
private theorem flag_meta : InitMetadata smallFixture 1 (.scalar 0 1) := by
  refine .atom (ordinary_fixture 1 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> first | decide +kernel | rfl

private theorem first_plan :
    InitSchedule concreteAtomFuel smallFixture 0 (.scalar 1 8) 2 1964 initial firstAtom.1 firstAtom.2 := by
  exact .atom (n:=1953) left_u8_meta (by unfold AtomCapacity; decide +kernel) (by unfold concreteAtomFuel; decide +kernel)
private theorem second_plan :
    InitSchedule concreteAtomFuel smallFixture 2 (.scalar 1 16) 2 1959 secondBase secondAtom.1 secondAtom.2 := by
  exact .atom (n:=1948) right_u16_meta (by unfold AtomCapacity; decide +kernel) (by unfold concreteAtomFuel; decide +kernel)
private theorem third_plan :
    InitSchedule concreteAtomFuel smallFixture 1 (.scalar 0 1) 1 1977 rightBase thirdAtom.1 thirdAtom.2 := by
  exact .atom (n:=1966) flag_meta (by unfold AtomCapacity; decide +kernel) (by unfold concreteAtomFuel; decide +kernel)

private theorem nested_left_plan :
    InitSchedule concreteAtomFuel smallFixture 3 (.pair 101 102 (.scalar 1 8) (.scalar 1 16)) 1
      1982 initial leftPair.1 leftPair.2 := by
  refine .pair (n:=1954) (leftTy:=0) (rightTy:=2) (p1:=firstAtom.2) (p2:=secondAtom.2)
    (left:=firstAtom.1) (right:=secondAtom.1)
    (ordinary_fixture 3 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    first_plan second_plan ?_ ?_ ?_ ?_ <;> first | decide +kernel | rfl

theorem nested_initializer_plan :
    InitSchedule concreteAtomFuel smallFixture 4 (.pair 201 202 (.pair 101 102 (.scalar 1 8) (.scalar 1 16)) (.scalar 0 1))
      0 2000 initial finalPair.1 finalPair.2 := by
  refine .pair (n:=1972) (leftTy:=3) (rightTy:=1) (p1:=leftPair.2) (p2:=thirdAtom.2)
    (left:=leftPair.1) (right:=thirdAtom.1)
    (ordinary_fixture 4 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    nested_left_plan third_plan ?_ ?_ ?_ ?_ <;> first | decide +kernel | rfl
#print axioms nested_initializer_plan

theorem nested_initializer_shape :
    «fresh_typed$fuel» (m:=Option) 2000 smallFixture initial 4 0=some finalPair ∧
    InitShape finalPair.2 finalPair.1 (.pair 201 202 (.pair 101 102 (.scalar 1 8) (.scalar 1 16)) (.scalar 0 1)) ∧
    InitPrefix initial finalPair.2 :=
  ordinary_recursive_initialization nested_initializer_plan
#print axioms nested_initializer_shape

theorem nested_initializer_exact :
    finalPair.1=⟨7,2,2⟩ ∧ finalPair.2.ctx.next=32 ∧
    finalPair.2.wires = #[100,102,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64] ∧
    finalPair.2.labels = #[101,102,201,202] ∧ finalPair.2.pending_labels=#[90] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
#print axioms nested_initializer_exact
end Vesper
