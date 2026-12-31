namespace Resumption.Vesper.Temporaries
open ResumeEquations Transfer

/-! A predecessor read can itself schedule predecessor reads. The existing
call stack stays beneath the nested work. A derivation follows the actual
state after each lookup, including changes to parameters, aliases, the
definition table and the pending list. -/

def scheduled (s : Ssa) (sentinel dest : UInt32) :=
  pendingCalls (pushCall s finishCall sentinel dest) dest (predCount s dest).toNat

def afterMiss (s t : Ssa) (var b x : UInt32) :=
  if «Ssa::is_sealed» s b then scheduled t x b else deferRead t b var x

/-- The sealed arm publishes the parameter before it queues the recursive
calls. In particular a later self-edge can find this same definition. -/
theorem sealed_step (s t : Ssa) (f g : Func) (v ty b x : UInt32)
    (absent : parent s b = invalid) (closed : «Ssa::is_sealed» s b = true)
    (stored : Defined s t v b x) (k : Nat)
    (param : «Func::append_param$fuel» (m := Option) (k+deferTail) f b ty = some (x,g))
    (assign : «Ssa::def_var$fuel» (m := Option) (k+deferTail) s v x b = some ((),t))
    (queue : «Ssa::begin_predecessors_lookup$fuel» (m := Option) (k+1) t x b =
      some ((),scheduled t x b)) :
    «$block_Ssa::find_var_1$fuel» (m := Option) (k+deferDepth+deferTail) b f s ty v =
      some ((x,b),scheduled t x b,g) := by
  have same : «Ssa::is_sealed» t b = true := by
    rw [← stored.frame]
    exact closed
  unfold parent at absent
  simp only [«$block_Ssa::find_var_1$fuel»,«$block_Ssa::find_var_3$fuel»,
    «$block_Ssa::find_var_2$fuel»,«$block_Ssa::find_var_15$fuel»,«$block_Ssa::find_var_17$fuel»,
    missing_word,absent,beq_self_eq_true,ite_true,param,assign,stored.frame,same,queue,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem fresh_search (table : TableSeeds) (move : MovePreds) (s : Ssa) (f : Func)
    (v ty b : UInt32) (absent : parent s b = invalid) (valid : b ≠ invalid)
    (ready : ReadyTable (nextSearch s)) :
    ∃ t, Defined (nextSearch s) t v b (answerId f) ∧
      ∃ q, ∀ k ≥ q, «Ssa::find_var$fuel» (m := Option) k s f v ty b =
        some ((answerId f,b),afterMiss s t v b (answerId f),growParams f b ty) := by
  cases sealedBlock : «Ssa::is_sealed» s b with
  | false =>
    simp only [afterMiss,sealedBlock,Bool.false_eq_true,ite_false]
    exact deferred_search table move s f _ v ty b _ absent sealedBlock valid ready
      (append_params f b ty)
  | true =>
    obtain ⟨qp,append⟩ := append_params f b ty
    obtain ⟨t,stored,qd,assign⟩ := define_read table (nextSearch s) ready v (answerId f) b valid
    obtain ⟨ql,queue⟩ := queue_begin t (answerId f) b
    refine ⟨t,stored,max qp (max qd ql)+deferSearchDepth,?_⟩
    intro k enough
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show deferSearchDepth ≤ k by omega)
    simp only [afterMiss,sealedBlock,ite_true,«Ssa::find_var$fuel»,«$block_Ssa::find_var_0$fuel»]
    exact sealed_step (nextSearch s) t f _ v ty b _ absent sealedBlock stored m
      (append _ (by omega)) (assign _ (by omega)).2 (queue (m+1) (by omega))

/-- The cache walk is empty when this block supplies the new parameter. -/
theorem fresh_lookup (r : Remote) (move : MovePreds) (s : Ssa) (f : Func)
    (v ty b : UInt32) (absent : parent s b = invalid) (valid : b ≠ invalid)
    (ready : ReadyTable (nextSearch s)) (miss : valueAt s (key v b) = invalid) :
    ∃ t, Defined (nextSearch s) t v b (answerId f) ∧
      ∃ q, ∀ k ≥ q, «Ssa::use_var_nonlocal$fuel» (m := Option) k s f v ty b =
        some ((),afterMiss s t v b (answerId f),growParams f b ty) := by
  obtain ⟨p,get⟩ := lookup_exact r.resolver.read s v b
  unfold valueAt at miss
  rw [miss] at get
  obtain ⟨t,stored,q,find⟩ := fresh_search r.table move s f v ty b absent valid ready
  obtain ⟨u,cache⟩ := cache_done r.resolver.trace r.table
    (afterMiss s t v b (answerId f)) (growParams f b ty) v (answerId f) b
  refine ⟨t,stored,p+q+u+remoteDepth,?_⟩
  intro k enough
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show remoteDepth ≤ k by omega)
  rw [remote_path _ _ _ _ _ _ (get _ (by omega)).2]
  simp only [find m (by omega),Option.bind_eq_bind,Option.bind_some]
  exact (cache m (by omega)).2

/-- Resume the machine after a nonlocal lookup. Its next state can have
more pending calls than the state from which this call was popped. -/
theorem machine_nonlocal (s t : Ssa) (f g : Func) (branch var ty : UInt32)
    (out : UInt32 × Ssa × Func) (room : CallRoom s)
    (read : ∃ q, ∀ k ≥ q, «Ssa::use_var_nonlocal$fuel» (m := Option)
      k s f var ty («Func::inst_block» f branch) = some ((),t,g))
    (rest : Machine t g var ty out) :
    Machine (pushCall s lookupCall branch 0) f var ty out := by
  obtain ⟨q,fetch⟩ := read
  obtain ⟨p,run⟩ := rest
  refine ⟨max p q + machineStepDepth,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show machineStepDepth ≤ k by omega)
  rw [show m+machineStepDepth = m+resumeCallDepth+popCallDepth from rfl,
    pop_call s f lookupCall branch 0 var ty room (m+resumeCallDepth)]
  simp only [beq_self_eq_true,ite_true,«$block_Ssa::run_state_machine_13$fuel»,
    fetch (m+1) (by omega),Option.bind_eq_bind,Option.bind_some,
    «$block_Ssa::run_state_machine_15$fuel»]
  exact run m (by omega)

/-- For a missing definition in a sealed block, direct predecessor reads
can also use the parameter just installed for a self-edge. -/
theorem fresh_readable (s t : Ssa) (f : Func) (var b x : UInt32)
    (stored : Defined (nextSearch s) t var b x) (live : x ≠ invalid)
    (idle : s.call_kind.size = 0) (a : s.call_a.size = 0) (args : s.call_b.size = 0)
    (space : s.results.size + (predCount s b).toNat < 2^64)
    (known : ∀ i < (predCount s b).toNat,
      edgeKey s f b var i = key var b ∨ incoming s f b var i ≠ invalid) :
    Readable t f b var := by
  have n : predCount t b = predCount s b := by rw [← stored.frame]; rfl
  refine ⟨by rw [← stored.frame]; exact idle,by rw [← stored.frame]; exact a,
    by rw [← stored.frame]; exact args,by rw [n,← stored.frame]; exact space,?_⟩
  intro i lt
  rw [n] at lt
  have edge : edgeKey t f b var i = edgeKey s f b var i := by rw [← stored.frame]; rfl
  rw [incoming,edge]
  by_cases self : edgeKey s f b var i = key var b
  · rw [self,stored.read]
    exact live
  · have hit := (known i lt).resolve_left self
    unfold incoming at hit
    rw [← stack_read (nextSearch s) s _ rfl rfl] at hit
    unfold edgeKey at hit ⊢
    have diff : «Func::inst_block» f («Ssa::pred» s b (n32 i.toUInt64)) ≠ b := by
      intro same
      exact self (by rw [edgeKey,same])
    rw [stored.keeps var _ (Or.inr diff) hit]
    exact hit

/-- No hypothesis about the result of the generated queue is needed.
The predecessor test is on the original table, before allocating a row. -/
theorem sealed_read (r : Remote) (move : MovePreds) (s : Ssa) (f : Func)
    (v ty b : UInt32) (absent : parent s b = invalid) (valid : b ≠ invalid)
    (closed : «Ssa::is_sealed» s b = true) (ready : ReadyTable (nextSearch s))
    (miss : valueAt s (key v b) = invalid) (live : answerId f ≠ invalid)
    (idle : s.call_kind.size = 0) (a : s.call_a.size = 0) (args : s.call_b.size = 0)
    (space : s.results.size + (predCount s b).toNat < 2^64)
    (known : ∀ i < (predCount s b).toNat, edgeKey s (growParams f b ty) b v i = key v b ∨
      incoming s (growParams f b ty) b v i ≠ invalid) :
    ∃ t, Defined (nextSearch s) t v b (answerId f) ∧
      ∃ q, ∀ k ≥ q, «Ssa::use_var$fuel» (m := Option) k s f v ty b =
        some (runIncoming t (growParams f b ty) b (answerId f) v) := by
  obtain ⟨t,stored,p,first⟩ := fresh_lookup r move s f v ty b absent valid ready miss
  have read := fresh_readable s t _ v b _ stored live idle a args space known
  obtain ⟨q,resolve⟩ := resolve_incoming r.resolver t _ b (answerId f) v ty read
  obtain ⟨u,start⟩ := queue_begin t (answerId f) b
  refine ⟨t,stored,max p (max q u)+1,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have run := resolve m (by omega)
  rw [start m (by omega)] at run
  change «Ssa::run_state_machine$fuel» (m := Option) m (scheduled t (answerId f) b)
    (growParams f b ty) v ty = some (runIncoming t (growParams f b ty) b (answerId f) v) at run
  simp only [«Ssa::use_var$fuel»,first m (by omega),afterMiss,closed,ite_true,
    Option.bind_eq_bind,Option.bind_some,run]
  rfl

/-- A sealed source with no predecessors takes the emitted zero branch,
links the alias and records the block for a builder update. -/
theorem sealed_source_read (r : Remote) (move : MovePreds) (s : Ssa) (f : Func)
    (v ty b : UInt32) (absent : parent s b = invalid) (valid : b ≠ invalid)
    (closed : «Ssa::is_sealed» s b = true) (ready : ReadyTable (nextSearch s))
    (miss : valueAt s (key v b) = invalid) (live : answerId f ≠ invalid)
    (idle : s.call_kind.size = 0) (a : s.call_a.size = 0) (args : s.call_b.size = 0)
    (space : s.results.size < 2^64) (none : predCount s b = 0) :
    let x := answerId f
    let zero := missingValue (growParams f b ty) x b
    ∃ t, Defined (nextSearch s) t v b x ∧
      ∃ q, ∀ k ≥ q, «Ssa::use_var$fuel» (m := Option) k s f v ty b =
        some (zero.1,{t with added := s.added.push b},linkAlias (removedParam zero.2 x) x zero.1) := by
  obtain ⟨t,stored,q,run⟩ := sealed_read r move s f v ty b absent valid closed ready miss live
    idle a args (by simpa [none] using space) (fun i hi => by simp [none] at hi)
  refine ⟨t,stored,q,?_⟩
  have stop : predCount t b = 0 := by rw [← stored.frame]; exact none
  have room : t.results.size < 2^64 := by rw [← stored.frame]; exact space
  have same : t.added = s.added := by rw [← stored.frame]; rfl
  intro k hk
  rw [run k hk,no_incoming _ _ _ _ _ stop room,same]

/-- Finite read trees describe the stack, the current function and a
condition on the final result. A read node carries a local table test,
a witnessed path to an existing definition, or the premises to allocate a
new parameter. In the last case the subtree starts on the extended queue.
No constructor assumes termination of the emitted state machine. -/
inductive Resolution (r : Remote) (v ty : UInt32) (post : UInt32 × Ssa × Func → Prop) :
    Ssa → Func → Prop
  | done {s : Ssa} {f : Func} {x : UInt32} (idle : s.call_kind.size = 0) (room : s.results.size < 2^64)
      (ok : post (x,s,f)) : Resolution r v ty post (pushed s x) f
  | hit {s f branch x} (space : CallRoom s)
      (found : valueAt s (key v («Func::inst_block» f branch)) = x) (live : x ≠ invalid)
      (rest : Resolution r v ty post (pushed s x) f) :
      Resolution r v ty post (pushCall s lookupCall branch 0) f
  | walk {s f branch x origin t distance} (space : CallRoom s)
      (valid : «Func::inst_block» f branch ≠ invalid)
      (miss : valueAt s (key v («Func::inst_block» f branch)) = invalid)
      (path : Reaches v x origin (nextSearch s) («Func::inst_block» f branch) t distance)
      (cache : CacheSpace s distance)
      (rest : ∀ next, Cached (pushed s x) next →
        (∃ bound, ∀ k ≥ bound, checkHere (r.atDepth k) k s f v ty («Func::inst_block» f branch) =
          ((),next,f)) → Resolution r v ty post next f) :
      Resolution r v ty post (pushCall s lookupCall branch 0) f
  | fresh {s f branch b} (space : CallRoom s) (atBlock : «Func::inst_block» f branch = b)
      (absent : parent s b = invalid) (valid : b ≠ invalid)
      (ready : ReadyTable (nextSearch s)) (miss : valueAt s (key v b) = invalid)
      (rest : ∀ t, Defined (nextSearch s) t v b (answerId f) →
        Resolution r v ty post (afterMiss s t v b (answerId f)) (growParams f b ty)) :
      Resolution r v ty post (pushCall s lookupCall branch 0) f
  | finish {s f sentinel dest} (space : CallRoom s)
      (rest : Resolution r v ty post
        (pushed (lookupResult s f sentinel dest).2.1 (lookupResult s f sentinel dest).1)
        (lookupResult s f sentinel dest).2.2) :
      Resolution r v ty post (pushCall s finishCall sentinel dest) f

theorem resolution_run (r : Remote) (move : MovePreds) {v ty : UInt32}
    {post : UInt32 × Ssa × Func → Prop} {s : Ssa} {f : Func}
    (tree : Resolution r v ty post s f) :
    ∃ out, post out ∧ Machine s f v ty out := by
  induction tree with
  | @done s f x idle room ok =>
    refine ⟨(x,s,f),ok,machineExitDepth,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (pop_local r.resolver s f v ty x idle room m).2
  | @hit s f branch x space found live _ ih =>
    obtain ⟨out,ok,rest⟩ := ih
    exact ⟨out,ok,machine_read r.resolver s f branch v ty x out space found live rest⟩
  | @walk s f branch x origin t distance space valid miss path cache _ ih =>
    obtain ⟨next,kept,q,read⟩ := remote_lookup r s f v ty _ x origin valid miss path cache
    obtain ⟨out,ok,rest⟩ := ih next kept ⟨q,fun k hk => (read k hk).1⟩
    exact ⟨out,ok,machine_nonlocal s next f f branch v ty out space
      ⟨q,fun k hk => (read k hk).2⟩ rest⟩
  | @fresh s f branch b space atBlock absent valid ready miss _ ih =>
    obtain ⟨t,stored,q,read⟩ := fresh_lookup r move s f v ty b absent valid ready miss
    obtain ⟨out,ok,rest⟩ := ih t stored
    exact ⟨out,ok,machine_nonlocal s _ f _ branch v ty out space (by rw [atBlock]; exact ⟨q,read⟩) rest⟩
  | @finish s f sentinel dest space _ ih =>
    obtain ⟨out,ok,rest⟩ := ih
    exact ⟨out,ok,machine_finish s f sentinel dest v ty _ _ _ out space
      (lookup_result s f sentinel dest) rest⟩

/-- Starting from the emitted scheduling operation, a finite resolution
derivation gives one result for every sufficiently large fuel budget. -/
theorem resolve_nested (r : Remote) (move : MovePreds) (s : Ssa) (f : Func)
    (dest sentinel v ty : UInt32) (post : UInt32 × Ssa × Func → Prop)
    (tree : Resolution r v ty post (scheduled s sentinel dest) f) :
    ∃ out, post out ∧ ∃ q, ∀ k ≥ q, (do
      let (_,queued) ← «Ssa::begin_predecessors_lookup$fuel» (m := Option) k s sentinel dest
      «Ssa::run_state_machine$fuel» (m := Option) k queued f v ty) = some out := by
  obtain ⟨out,ok,p,run⟩ := resolution_run r move tree
  obtain ⟨q,beginRun⟩ := queue_begin s sentinel dest
  refine ⟨out,ok,max p q + machineEntryDepth,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show machineEntryDepth ≤ k by omega)
  rw [beginRun _ (by omega)]
  exact run m (by omega)

/-- The row stays fixed for the duration of sealing. The parameter index
and the next resolution tree depend on the preceding removal or alias. -/
def PendingReads (r : Remote) (dest : UInt32) (row : Vesper.List) (post : Ssa → Func → Prop) :
    Nat → UInt64 → Ssa → Func → Prop
  | 0, _, s, f => post (Session.finishedSeal s dest) f
  | n+1, i, s, f =>
    let val := pendingParam f dest row i
    Resolution r (pendingVar s row i) («Func::value_type» f val)
      (fun out => PendingReads r dest row post n (i+1) out.2.1 out.2.2)
      (scheduled s val dest) f

theorem pending_reads (r : Remote) (move : MovePreds) (s : Ssa) (f : Func)
    (dest : UInt32) (row : Vesper.List) (post : Ssa → Func → Prop) (i : UInt64)
    (n : Nat) (left : (w row.ln).toNat - i.toNat = n)
    (trees : PendingReads r dest row post n i s f) :
    ∃ t g, post t g ∧ ∃ q, ∀ k ≥ q, «$block_Ssa::seal_one_block_8$fuel» (m := Option)
      k i (w row.ln) row row.ln dest f s = some ((),t,g) := by
  induction n generalizing i s f with
  | zero =>
    have done : ¬i < w row.ln := by rw [UInt64.lt_iff_toNat_lt]; omega
    refine ⟨Session.finishedSeal s dest,f,trees,sealStopDepth,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [«$block_Ssa::seal_one_block_8$fuel»,decide_eq_false done,Bool.false_eq_true,ite_false]
    rfl
  | succ n ih =>
    obtain ⟨more,step⟩ := pool_index i (w row.ln) n left
    let val := pendingParam f dest row i
    let var := pendingVar s row i
    rw [PendingReads] at trees
    obtain ⟨next,rest,p,read⟩ := resolve_nested r move s f dest val var («Func::value_type» f val) _ trees
    obtain ⟨t,g,ok,q,run⟩ := ih next.2.1 next.2.2 (i+1) step rest
    refine ⟨t,g,ok,max p q+sealReadDepth,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show sealReadDepth ≤ k by omega)
    have joined := read (m+1) (by omega)
    simp only [«$block_Ssa::seal_one_block_8$fuel»,«$block_Ssa::seal_one_block_9$fuel»,
      decide_eq_true more,ite_true]
    cases queued : «Ssa::begin_predecessors_lookup$fuel» (m := Option) (m+1) s val dest with
    | none =>
      simp only [queued,Option.bind_eq_bind,Option.bind_none] at joined
      contradiction
    | some pair =>
      obtain ⟨_,queue⟩ := pair
      simp only [queued,Option.bind_eq_bind,Option.bind_some] at joined
      unfold val pendingParam at queued
      simp only [val,var,pendingParam,pendingVar] at joined
      simp only [queued,Option.bind_eq_bind,Option.bind_some,joined,«$block_Ssa::seal_one_block_11$fuel»]
      exact run m (by omega)

/-- Transfer an arbitrary postcondition on the resolved function and table
to the public SSA operation for an initially unsealed block. -/
theorem seal_nested (r : Remote) (move : MovePreds) (s : Ssa) (f : Func) (dest : UInt32)
    (post : Ssa → Func → Prop) (openBlock : «Ssa::is_sealed» s dest = false)
    (trees : PendingReads r dest (undefRow s dest) post (w (undefRow s dest).ln).toNat
      0 (startSeal s f dest) f) :
    ∃ t g, post t g ∧ ∃ q, ∀ k ≥ q,
      «Ssa::seal_block$fuel» (m := Option) k s f dest = some ((),t,g) := by
  let row := undefRow s dest
  obtain ⟨t,g,ok,q,run⟩ := pending_reads r move (startSeal s f dest) f dest row post
    0 (w row.ln).toNat rfl trees
  refine ⟨t,g,ok,q+sealPrefixDepth+1,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show sealPrefixDepth+1 ≤ k by omega)
  have one : «Ssa::seal_one_block$fuel» (m := Option) (m+sealPrefixDepth) s f dest =
      some ((),t,g) := by
    cases single : «Ssa::npreds» (Session.marked s dest) dest == 1 <;>
      simp only [Session.marked] at single <;>
      simp only [«Ssa::seal_one_block$fuel»,«$block_Ssa::seal_one_block_0$fuel»,
        «$block_Ssa::seal_one_block_2$fuel»,«$block_Ssa::seal_one_block_3$fuel»,
        «$block_Ssa::seal_one_block_5$fuel»,«$block_Ssa::seal_one_block_6$fuel»,
        «$block_Ssa::seal_one_block_7$fuel»,startSeal,Session.marked,openBlock,single,
        Bool.false_eq_true,ite_false,ite_true] at run ⊢ <;>
      exact run m (by omega)
  simp only [«Ssa::seal_block$fuel»,one]
  rfl

theorem builder_nested (r : Remote) (move : MovePreds) (b : Builder) (dest : UInt32)
    (post : Ssa → Func → Prop) (ok : «Builder::ok» b = true)
    (valid : («Builder::valid_block» b dest).1 = true)
    (fits : b.status.size < 2^64) (openBlock : «Ssa::is_sealed» (cleared b.ssa) dest = false)
    (trees : let s := cleared b.ssa
             let f := (checkedDest b dest).f
             let row := undefRow s dest
             PendingReads r dest row post (w row.ln).toNat 0 (startSeal s f dest) f) :
    ∃ t g, post t g ∧ ∃ q, ∀ k ≥ q,
      «Builder::seal_block$fuel» (m := Option) k b dest =
        some ((),afterAdded {(checkedDest b dest) with ssa := t, f := g}) := by
  obtain ⟨t,g,holds,q,run⟩ := seal_nested r move (cleared b.ssa) (checkedDest b dest).f
    dest post openBlock trees
  obtain ⟨p,update⟩ := after_added r.resolver {(checkedDest b dest) with ssa := t, f := g} fits
  refine ⟨t,g,holds,max p q+sealBuilderDepth,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show sealBuilderDepth ≤ k by omega)
  have made := run m (by omega)
  have done := update m (by omega)
  simp only [«Builder::seal_block$fuel»,«$block_Builder::seal_block_0$fuel»,
    «$block_Builder::seal_block_2$fuel»,«$block_Builder::seal_block_3$fuel»,
    «$block_Builder::seal_block_5$fuel»,«$block_Builder::seal_block_6$fuel»,
    ok,valid,Bool.not_true,Bool.false_eq_true,ite_false]
  simp only [checkedDest,cleared] at made done ⊢
  simp only [made,Option.bind_eq_bind,Option.bind_some,done]
  rfl

end Resumption.Vesper.Temporaries
