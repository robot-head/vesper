namespace Resumption.Vesper.Session
open Transfer ResumeEquations Scalar Temporaries

theorem read_input (b : SessionBuilder) (x : Value) (n : Nat)
    (ok : SpillInput x n (x,b)) :
    let read := commitRaw b (afterUse b)
    SpillInput x n (x,read) ∧ read.raw.f.slots = b.raw.f.slots ∧
      (value_type read x).1 = (value_type b x).1 := by
  intro read
  have cap : Capacity b.raw x.id n := ok.space
  obtain ⟨ready,write,ssa,results⟩ := ensure_ready b.raw cap.writable cap.ready
  obtain ⟨saved,insts,pos⟩ := ensured b.raw
  have space : Capacity (ensure b.raw) x.id n := by
    refine ⟨ready,write,?_,?_,?_,?_,?_,?_⟩
    · rw [pos,saved.blocks]; exact cap.inside
    · rw [saved.vals]; exact cap.context
    · rw [insts]; exact cap.insts
    · rw [saved.args]; exact cap.args
    · rw [saved.vals]; exact cap.vals
    · rw [results]; exact cap.results
  have same : «Func::value_type» (ensure b.raw).f x.id = «Func::value_type» b.raw.f x.id := by
    simp only [«Func::value_type»,«$block_Func::value_type_0»,«Func::val»,«$block_Func::val_0»,saved.vals]
  have slots : (ensure b.raw).f.slots = b.raw.f.slots := by
    unfold ensure
    split
    · rw [markAt,(mark_fields _ _ _ _).1]
      unfold inserted
      split
      · rfl
      · generalize b.raw = raw
        cases linked : («Func::blk» raw.f raw.position).inserted <;>
          cases empty : raw.f.llast == invalid <;>
          simp only [invalid,«$block_invalid_0»,Id.run,pure] at empty <;>
          simp only [«Func::append_block»,«$block_Func::append_block_0»,«$block_Func::append_block_2»,
            «$block_Func::append_block_3»,linked,empty] <;> rfl
    · rfl
  have table : ReadyTable (cleared (ensure b.raw).ssa) := by
    rw [ssa]
    have t : ReadyTable b.raw.ssa := ok.table
    exact ⟨⟨t.shape.aligned,t.shape.power,t.shape.spare⟩,same_index (s := b.raw.ssa) rfl t.indexed,t.growth⟩
  have now : SpillInput x n (x,read) := by
    have typed : «Func::value_type» (ensure b.raw).f x.id ≠ invalid := by rw [same]; exact ok.value.type
    refine ⟨⟨⟨ready.1,ready.2⟩,⟨write.position,write.openBlock,write.fits⟩,space.inside,
      space.context,space.insts,space.args,space.vals,space.results⟩,
      typed,⟨space.context,typed⟩,table,?_⟩
    change (ensure b.raw).var_types.size < invalid.toNat
    rw [(ensured_types b.raw).1]; exact ok.names
  refine ⟨now,slots,?_⟩
  rw [spill_type read x x n now,spill_type b x x n ok]
  exact congrArg Ty.mk same

structure LocalWidths (body : Body) (n : Nat) : Prop where
  vars : body.locals.size = n
  addresses : body.addresses.size = n
  kinds : body.kinds.size = n

theorem finish_widths (body : Body) (n : Nat) (r : NestedLocalRow) (slot : UInt64)
    (fresh : Bool) (widths : LocalWidths body n) :
    LocalWidths (finishLocal body r slot fresh) n := by
  have tree (count : Nat) (i : UInt64) (state : Body) (ok : LocalWidths state n) :
      LocalWidths (copyTree r.rest r.treeStart count i state) n := by
    induction count generalizing i state with
    | zero => exact ok
    | succ count ih =>
      rw [copyTree]
      exact ih _ _ ⟨ok.vars,ok.addresses,ok.kinds⟩
  unfold finishLocal
  split
  · split
    · exact tree _ _ _ ⟨widths.vars,widths.addresses,widths.kinds⟩
    · exact ⟨widths.vars,widths.addresses,widths.kinds⟩
  · exact widths

-- Each emitted graph starts with fresh local arrays. A row requiring a
-- spill reads the variable of the chosen slot at the just-appended index.
def RowResources (r : NestedLocalRow) (answer : BindingResult) : Prop :=
  needsSpill answer.body r answer.slot = true →
    r.ptr.code ≠ invalid ∧ answer.builder.raw.f.slots.size < invalid.toNat ∧
    ∃ x : Value, LocalName answer.builder.raw (at32 answer.body.svar answer.slot) x.id ∧
      SpillInput x (spillCost answer.builder x) (x,answer.builder)

theorem row_ready (s : ParkSeeds) (seed : Scalar.Seeds) (r : NestedLocalRow)
    (answer : BindingResult) (widths : LocalWidths answer.body r.key.toNat)
    (ok : RowResources r answer) :
    ∃ out : SpillResult, LocalWidths out.2.1 (r.key.toNat+1) ∧
      ∃ bound, ∀ k ≥ bound, spillFuel k r answer.slot answer.body answer.builder = some out := by
  let ext := appendLocal answer.body r answer.slot
  have pos := widths.vars.symm
  have idx := widths.addresses.symm
  have pushed : LocalWidths ext (r.key.toNat+1) := by
    constructor <;> simp only [ext,appendLocal,Array.size_push,widths.vars,widths.addresses,widths.kinds]
  by_cases need : needsSpill answer.body r answer.slot = true
  · obtain ⟨typed,slots,x,source,input⟩ := ok need
    have variableAt : (var_at ext.locals r.key).id = at32 answer.body.svar answer.slot := by
      change at32 (answer.body.locals.push (at32 answer.body.svar answer.slot)) r.key = _
      simp only [at32,«$block_at32_0»,pos,Array.getElem?_push_size]
      rfl
    have valid : r.key.toNat < ext.addresses.size := by
      simp only [ext,appendLocal,Array.size_push,idx,Nat.lt_succ_self]
    rw [← variableAt] at source
    obtain ⟨ready,count,ty⟩ := read_input answer.builder x _ input
    let next := commitRaw answer.builder (afterUse answer.builder)
    have cost : spillCost next x = spillCost answer.builder x := by
      unfold spillCost spillWords
      rw [ty]
    obtain ⟨state,address,_,_,bound,run⟩ :=
      local_spill_ready s seed ext answer.builder r.ptr r.key x valid source typed
        (by rw [cost]; exact ready) (by rw [count]; exact slots)
    refine ⟨commitSpill ext answer.builder r answer.slot ((),spillAddress ext r.key address,state),
      ⟨pushed.vars,?_,pushed.kinds⟩,bound,?_⟩
    · simp only [commitSpill,spillAddress,Array.size_setIfInBounds,pushed.addresses]
    intro k hk
    simp only [spillFuel,need,ite_true,show appendLocal answer.body r answer.slot = ext from rfl,run k hk]
    rfl
  · refine ⟨((),ext,answer.builder),pushed,0,?_⟩
    intro k _
    simp only [spillFuel,need,Bool.false_eq_true,ite_false,ext]

-- The tail needs resources for each reachable state. No row is assumed
-- to return a result, even for the first spill of a fresh variable.
def GraphResources (search : LocalSearch) (seed : Scalar.Seeds) (ptr : Ty) (stop : UInt64) :
    Nat → UInt64 → U → Words → Body → SessionBuilder → Prop
  | 0, _, _, _, _, _ => True
  | n+1, i, names, w, body, b =>
    let r := decodedLocal i stop ptr names w
    ∃ lanes,
      ((∀ j : Nat, j < body.snames.size → body.snames[j]? ≠ some («Words::next» w).1) →
        RegisterRoom b (lanes+1)) ∧
      ∀ answer, InstalledBinding search seed r body b lanes answer →
        RowResources r answer ∧
        ∀ out k, spillFuel k r answer.slot answer.body answer.builder = some out →
          GraphResources search seed ptr stop n (i+1) r.names r.rest
            (finishLocal out.2.1 r answer.slot answer.fresh) out.2.2

theorem graph_resources (s : ParkSeeds) (search : LocalSearch) (seed : Scalar.Seeds)
    (ptr : Ty) (stop : UInt64) (n : Nat) (i : UInt64) (names : U) (w : Words)
    (body : Body) (b : SessionBuilder)
    (widths : LocalWidths body i.toNat) (count : i.toNat + n = stop.toNat)
    (room : GraphResources search seed ptr stop n i names w body b) :
    LocalResources search seed ptr stop n i names w body b := by
  induction n generalizing i names w body b with
  | zero => trivial
  | succ n ih =>
    rw [GraphResources] at room
    obtain ⟨lanes,space,step⟩ := room
    rw [LocalResources]
    refine ⟨lanes,space,?_⟩
    intro answer installed
    obtain ⟨input,tail⟩ := step answer installed
    let r := decodedLocal i stop ptr names w
    have key : r.key = i := by unfold r decodedLocal; dsimp only; split <;> rfl
    have aligned : LocalWidths answer.body r.key.toNat := by
      rw [key]
      have binding := installed.binding
      split at binding
      · rw [binding.1]
        exact ⟨widths.vars,widths.addresses,widths.kinds⟩
      · rw [binding.1]
        unfold reusedBinding
        split
        · exact ⟨widths.vars,widths.addresses,widths.kinds⟩
        · exact widths
    obtain ⟨out,next,q,run⟩ := row_ready s seed r answer aligned input
    have inc : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by have := stop.toNat_lt; omega)]
    rw [key,← inc] at next
    exact ⟨out,q,run,ih _ _ _ _ _ (finish_widths _ _ r answer.slot answer.fresh next)
      (by rw [inc]; omega) (tail out q (run q (Nat.le_refl _)))⟩

theorem graph_locals_ready (s : ParkSeeds) (search : LocalSearch) (seed : Scalar.Seeds) (ptr : Ty) (names : U)
    (w : Words) (body : Body) (b : SessionBuilder) (scope : Scoped body)
    (empty : LocalWidths body 0)
    (small : body.snames.size + («Words::next» w).1.toNat < 2^64)
    (width : body.svar.size + («Words::next» w).1.toNat < 2^64)
    (room : GraphResources search seed ptr («Words::next» w).1 («Words::next» w).1.toNat
      0 names («Words::next» w).2 body b) :
    let stop := («Words::next» w).1
    ∃ state builder, Scoped state ∧ state.svar.size ≤ body.svar.size + stop.toNat ∧
      state.snames.size ≤ body.snames.size + stop.toNat ∧
      ∃ bound, ∀ k ≥ bound, «Body::graph_locals$fuel» (m := Option) k body b ptr w names =
        some ((),state,builder,localPacket ptr stop stop.toNat 0 names («Words::next» w).2) := by
  exact graph_locals search seed ptr names w body b scope small width
    (graph_resources s search seed ptr _ _ _ _ _ _ _ empty (by simp) room)

end Resumption.Vesper.Session
