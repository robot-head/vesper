import EntryProjectionCuts
import ActualScalarObserved10
import ActualScalarObserved11
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

-- Actual observed raw param names/pass/ty/span and before/after IDs.
-- Unused projection-list fields are explicit parameters rather than
-- guessed source observations. Actual reached original fresh call
-- records the nonerased source branch.
def entryObserved10Row0 (pr pp : UInt32) : Item7ParamRow :=
  ⟨⟨22,1,pr,pp,5,8,58⟩,0,4,false⟩
def entryObserved10Row1 (pr pp : UInt32) : Item7ParamRow :=
  ⟨⟨25,1,pr,pp,11,60,110⟩,6,10,false⟩
def entryObserved11Row0 (pr pp : UInt32) : Item7ParamRow :=
  ⟨⟨26,1,pr,pp,7,37,87⟩,2,6,false⟩
def entryObserved11Row1 (pr pp : UInt32) : Item7ParamRow :=
  ⟨⟨28,1,pr,pp,13,89,139⟩,8,12,false⟩
def entryObserved10Frame : Item7Frame := ⟨#[],truth scalarObserved10_0_before.ctx⟩
def entryObserved11Frame : Item7Frame := ⟨#[],truth scalarObserved11_0_before.ctx⟩

theorem entryObserved10_guard0 :
    «item7_refined_update$fuel» (m:=Option) 166 sourceAst10 5 0 4=some false := rfl
theorem entryObserved10_guard1 :
    «item7_refined_update$fuel» (m:=Option) 159 sourceAst10 11 6 10=some false := rfl
theorem entryObserved11_guard0 :
    «item7_refined_update$fuel» (m:=Option) 166 sourceAst11 7 2 6=some false := rfl
theorem entryObserved11_guard1 :
    «item7_refined_update$fuel» (m:=Option) 159 sourceAst11 13 8 12=some false := rfl

theorem entryObserved10_initial :
    scalarObserved10_0_before.wires=item7_initial_arena.wires ∧
    scalarObserved10_0_before.kids=item7_initial_arena.kids ∧
    scalarObserved10_0_before.labels=item7_initial_arena.labels ∧
    scalarObserved10_0_before.pending_kids=item7_initial_arena.pending_kids ∧
    scalarObserved10_0_before.pending_labels=item7_initial_arena.pending_labels :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem entryObserved11_initial :
    scalarObserved11_0_before.wires=item7_initial_arena.wires ∧
    scalarObserved11_0_before.kids=item7_initial_arena.kids ∧
    scalarObserved11_0_before.labels=item7_initial_arena.labels ∧
    scalarObserved11_0_before.pending_kids=item7_initial_arena.pending_kids ∧
    scalarObserved11_0_before.pending_labels=item7_initial_arena.pending_labels :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem entryObserved10_fresh0 :
    «fresh_typed$fuel» (m:=Option) 162 sourceAst10 scalarObserved10_0_before 0 0=
      some (scalarObserved10_0_value,scalarObserved10_0_after) := by
  change «fresh_typed$fuel» (m:=Option) (103+35+3*(8:UInt64).toNat) sourceAst10 scalarObserved10_0_before 0 0=_
  rw [ordinary_unsigned_forward 103 sourceAst10 scalarObserved10_0_before 0 0 8 rfl rfl rfl rfl rfl (by unfold FreshAllowed freshWires;decide +kernel)]
  rfl
theorem entryObserved11_fresh0 :
    «fresh_typed$fuel» (m:=Option) 162 sourceAst11 scalarObserved11_0_before 2 0=
      some (scalarObserved11_0_value,scalarObserved11_0_after) := by
  change «fresh_typed$fuel» (m:=Option) (103+35+3*(8:UInt64).toNat) sourceAst11 scalarObserved11_0_before 2 0=_
  rw [ordinary_unsigned_forward 103 sourceAst11 scalarObserved11_0_before 2 0 8 rfl rfl rfl rfl rfl (by unfold FreshAllowed freshWires;decide +kernel)]
  rfl

theorem entryObserved10_pair (pr0 pp0 pr1 pp1 : UInt32) :
    «item7_entry_prepare$fuel» (m:=Option) 184 sourceAst10 scalarObserved10_0_before
      #[entryObserved10Row0 pr0 pp0,entryObserved10Row1 pr1 pp1] #[] entryObserved10Frame =
      some (true,scalarObserved10_1_after,
        #[⟨22,scalarObserved10_0_value⟩,⟨25,scalarObserved10_1_value⟩],
        {entryObserved10Frame with locals:=#[⟨22,scalarObserved10_0_value⟩,⟨25,scalarObserved10_1_value⟩]}) := by
  have step0 := entry_inout_step 160 sourceAst10 scalarObserved10_0_before scalarObserved10_0_after
    (entryObserved10Row0 pr0 pp0) #[] entryObserved10Frame scalarObserved10_0_value
    rfl rfl rfl entryObserved10_guard0 entryObserved10_fresh0 (by decide +kernel)
  have step1 := entry_inout_step 153 sourceAst10 scalarObserved10_1_before scalarObserved10_1_after
    (entryObserved10Row1 pr1 pp1) (#[].push (entryLocal (entryObserved10Row0 pr0 pp0) scalarObserved10_0_value))
    (entryPushFrame entryObserved10Frame (entryObserved10Row0 pr0 pp0) scalarObserved10_0_value) scalarObserved10_1_value
    rfl rfl rfl entryObserved10_guard1 scalarObserved10_1_fresh (by decide +kernel)
  have joint := entry_two 168 sourceAst10 scalarObserved10_0_before scalarObserved10_0_after scalarObserved10_1_after
    (entryObserved10Row0 pr0 pp0) (entryObserved10Row1 pr1 pp1)
    scalarObserved10_0_value scalarObserved10_1_value #[] entryObserved10Frame step0
    (show _ from step1) ⟨166,rfl⟩
  exact joint

theorem entryObserved11_pair (pr0 pp0 pr1 pp1 : UInt32) :
    «item7_entry_prepare$fuel» (m:=Option) 184 sourceAst11 scalarObserved11_0_before
      #[entryObserved11Row0 pr0 pp0,entryObserved11Row1 pr1 pp1] #[] entryObserved11Frame =
      some (true,scalarObserved11_1_after,
        #[⟨26,scalarObserved11_0_value⟩,⟨28,scalarObserved11_1_value⟩],
        {entryObserved11Frame with locals:=#[⟨26,scalarObserved11_0_value⟩,⟨28,scalarObserved11_1_value⟩]}) := by
  have step0 := entry_inout_step 160 sourceAst11 scalarObserved11_0_before scalarObserved11_0_after
    (entryObserved11Row0 pr0 pp0) #[] entryObserved11Frame scalarObserved11_0_value
    rfl rfl rfl entryObserved11_guard0 entryObserved11_fresh0 (by decide +kernel)
  have step1 := entry_inout_step 153 sourceAst11 scalarObserved11_1_before scalarObserved11_1_after
    (entryObserved11Row1 pr1 pp1) (#[].push (entryLocal (entryObserved11Row0 pr0 pp0) scalarObserved11_0_value))
    (entryPushFrame entryObserved11Frame (entryObserved11Row0 pr0 pp0) scalarObserved11_0_value) scalarObserved11_1_value
    rfl rfl rfl entryObserved11_guard1 scalarObserved11_1_fresh (by decide +kernel)
  have joint := entry_two 168 sourceAst11 scalarObserved11_0_before scalarObserved11_0_after scalarObserved11_1_after
    (entryObserved11Row0 pr0 pp0) (entryObserved11Row1 pr1 pp1)
    scalarObserved11_0_value scalarObserved11_1_value #[] entryObserved11Frame step0
    (show _ from step1) ⟨166,rfl⟩
  exact joint
end Vesper
#print axioms Vesper.entryObserved10_guard0
#print axioms Vesper.entryObserved10_guard1
#print axioms Vesper.entryObserved11_guard0
#print axioms Vesper.entryObserved11_guard1
#print axioms Vesper.entryObserved10_initial
#print axioms Vesper.entryObserved11_initial
#print axioms Vesper.entryObserved10_fresh0
#print axioms Vesper.entryObserved11_fresh0
#print axioms Vesper.entryObserved10_pair
#print axioms Vesper.entryObserved11_pair
