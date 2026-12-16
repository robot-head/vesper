namespace Resumption.Vesper.Scalar
open ResumeEquations Transfer Temporaries


abbrev LocalSearch := UInt64 → UInt64 → Body → UInt64

def searchPass (seed : LocalSearch) : Nat → LocalSearch
  | 0 => seed
  | n+1 => openLookupLocal1 (searchPass seed n)

def lookupLocalAt (seed : LocalSearch) (k : Nat) := openLookupLocal (searchPass seed k)

-- The newest binding shadows every earlier occurrence of its name.
def recentSlot (body : Body) (name : UInt64) : Nat → UInt64
  | 0 => absentOffset
  | n+1 =>
    if body.snames[n]? = some name then body.sslots[n]?.getD 0 else recentSlot body name n

theorem lookup_loop (seed : LocalSearch) (body : Body) (name : UInt64) (n : Nat)
    (bound : n ≤ body.snames.size) (fits : n < 2^64) :
    Stable (fun k => searchPass seed k n.toUInt64 name body)
      (fun k => «$block_Body::lookup_1$fuel» k n.toUInt64 name body)
      (recentSlot body name n) := by
  induction n with
  | zero =>
    refine ⟨3,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
    dsimp only
    rw [searchPass,«$block_Body::lookup_1$fuel»]
    simp only [openLookupLocal1,«$block_Body::lookup_3$fuel»,«$block_Body::lookup_2$fuel»,
      show Nat.toUInt64 0 = 0 from rfl,beq_self_eq_true,ite_true]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨q,later⟩ := ih (by omega) (by omega)
    refine ⟨q+5,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ : ∃ m, k = m+5 := ⟨k-5,by omega⟩
    have size : (n+1).toUInt64.toNat = n+1 := Nat.mod_eq_of_lt fits
    have neq : (n+1).toUInt64 ≠ 0 := by
      intro h
      rw [h,UInt64.toNat_zero] at size
      omega
    have sub : (n+1).toUInt64 - 1 = n.toUInt64 := by
      rw [show (n+1).toUInt64 = n.toUInt64+1 from UInt64.ofNat_add n 1,UInt64.add_sub_cancel]
    have index : n.toUInt64.toNat = n := Nat.mod_eq_of_lt (by omega)
    have address : at64 body.sslots n.toUInt64 = body.sslots[n]?.getD 0 := by
      simp only [at64,«$block_at64_0»,index]
      cases body.sslots[n]? <;> rfl
    have guard : (at64 body.snames n.toUInt64 == name) = true ↔ body.snames[n]? = some name := by
      simp only [at64,«$block_at64_0»,index,Array.getElem?_eq_getElem bound,Option.some.injEq]
      rw [beq_iff_eq]
      rfl
    dsimp only
    rw [searchPass,«$block_Body::lookup_1$fuel»]
    by_cases hit : body.snames[n]? = some name
    · simp only [openLookupLocal1,«$block_Body::lookup_4$fuel»,«$block_Body::lookup_5$fuel»,
        «$block_Body::lookup_7$fuel»,beq_eq_false_iff_ne.mpr neq,Bool.false_eq_true,ite_false,
        sub,guard,address,recentSlot,ite_eq_left hit]
      exact ⟨rfl,rfl⟩
    · simp only [openLookupLocal1,«$block_Body::lookup_4$fuel»,«$block_Body::lookup_5$fuel»,
        «$block_Body::lookup_8$fuel»,«$block_Body::lookup_9$fuel»,beq_eq_false_iff_ne.mpr neq,
        Bool.false_eq_true,ite_false,sub,guard,recentSlot,ite_eq_right hit]
      exact ⟨(later (m+4) (by omega)).1,(later m (by omega)).2⟩

def boundSlot (body : Body) (name : UInt64) := recentSlot body name body.snames.size

theorem lookup_local_exact (seed : LocalSearch) (body : Body) (name : UInt64)
    (fits : body.snames.size < 2^64) :
    Stable (fun k => lookupLocalAt seed k body name)
      (fun k => «Body::lookup$fuel» k body name) (boundSlot body name) := by
  obtain ⟨q,run⟩ := lookup_loop seed body name _ (Nat.le_refl _) fits
  refine ⟨q+2,?_⟩
  intro k hk
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  simp only [lookupLocalAt,openLookupLocal,«Body::lookup$fuel»,«$block_Body::lookup_0$fuel»]
  exact ⟨(run (m+2) (by omega)).1,(run m (by omega)).2⟩

structure Scoped (body : Body) : Prop where
  names : body.sslots.size = body.snames.size
  slots : body.saddr.size = body.svar.size
  registers : body.sreg.size = body.svar.size
  captures : body.scapture_size.size = body.svar.size
  bound : body.sbound.size = body.svar.size
  indices : ∀ j : Nat, j < body.snames.size →
    (body.sslots[j]?.getD 0).toNat < body.svar.size
  width : body.svar.size < 2^64

theorem slot_origin (body : Body) (name : UInt64) (n : Nat) (bound : n ≤ body.snames.size) :
    (recentSlot body name n = absentOffset ∧ ∀ j : Nat, j < n → body.snames[j]? ≠ some name) ∨
    ∃ j : Nat, j < n ∧ body.snames[j]? = some name ∧
      recentSlot body name n = body.sslots[j]?.getD 0 ∧
      ∀ k : Nat, j < k → k < n → body.snames[k]? ≠ some name := by
  induction n with
  | zero => exact .inl ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    rw [recentSlot]
    by_cases hit : body.snames[n]? = some name
    · rw [ite_eq_left hit]
      exact .inr ⟨n,Nat.lt_succ_self _,hit,rfl,fun _ h k => by omega⟩
    rw [ite_eq_right hit]
    rcases ih (by omega) with absent | present
    · left
      refine ⟨absent.1,?_⟩
      intro j h
      by_cases eq : j = n
      · exact eq ▸ hit
      · exact absent.2 j (by omega)
    · obtain ⟨j,old,found,value,last⟩ := present
      right
      refine ⟨j,by omega,found,value,?_⟩
      intro k lt h
      by_cases eq : k = n
      · exact eq ▸ hit
      · exact last k lt (by omega)


theorem slot_presence (body : Body) (name : UInt64) (ready : Scoped body) :
    (boundSlot body name = absentOffset ↔ ∀ j : Nat, j < body.snames.size →
      body.snames[j]? ≠ some name) ∧
    (boundSlot body name ≠ absentOffset → (boundSlot body name).toNat < body.svar.size) := by
  unfold boundSlot
  rcases slot_origin body name body.snames.size (Nat.le_refl _) with missing | present
  · exact ⟨⟨fun _ => missing.2,fun _ => missing.1⟩,fun h => (h missing.1).elim⟩
  obtain ⟨j,inside,hit,slot,_⟩ := present
  have bound := ready.indices j inside
  have valid : (body.sslots[j]?.getD 0) ≠ absentOffset := by
    have width := ready.width
    intro bad
    rw [bad] at bound
    have last : absentOffset.toNat+1 = 2^64 := by decide
    omega
  rw [slot]
  exact ⟨⟨fun h => (valid h).elim,fun miss => (miss j inside hit).elim⟩,fun _ => bound⟩

def slotBody (body : Body) (var : UInt32) (size : UInt64) (addr : UInt32) (reg : Bool) :=
  {body with
    svar := body.svar.push var
    scapture_size := body.scapture_size.push size
    saddr := body.saddr.push addr
    sreg := body.sreg.push (if reg then 1 else 0)
    sbound := body.sbound.push 0}

theorem new_slot_exact (body : Body) (var : UInt32) (size : UInt64) (addr : UInt32) (reg : Bool) :
    «Body::new_slot» body var size addr reg =
      (body.svar.size.toUInt64,slotBody body var size addr reg) := by
  cases reg <;> rfl

def localBinding (body : Body) (name : UInt64) (var : UInt32) (reg : Bool) :=
  {slotBody body var 0 invalid reg with
    snames := body.snames.push name
    sslots := body.sslots.push body.svar.size.toUInt64}

theorem slot_installed (body : Body) (name : UInt64) (var : UInt32) (reg : Bool)
    (ready : Scoped body) (fits : body.svar.size+1 < 2^64) :
    Scoped (localBinding body name var reg) := by
  constructor
  · simp only [localBinding,Array.size_push,ready.names]
  · simp only [localBinding,slotBody,Array.size_push,ready.slots]
  · simp only [localBinding,slotBody,Array.size_push,ready.registers]
  · simp only [localBinding,slotBody,Array.size_push,ready.captures]
  · simp only [localBinding,slotBody,Array.size_push,ready.bound]
  · intro j inside
    simp only [localBinding,slotBody,Array.size_push] at inside ⊢
    by_cases eq : j = body.snames.size
    · rw [eq,← ready.names,Array.getElem?_push_size]
      have size : body.svar.size.toUInt64.toNat = body.svar.size := Nat.mod_eq_of_lt ready.width
      exact Nat.lt_succ_of_le (Nat.le_of_eq size)
    · have old : j < body.snames.size := by omega
      have bound : j < body.sslots.size := by rw [ready.names]; exact old
      rw [Array.getElem?_push_lt bound,← Array.getElem?_eq_getElem bound]
      exact Nat.lt_succ_of_lt (ready.indices j old)
  · simpa only [localBinding,slotBody,Array.size_push] using fits

theorem slot_prefix (body : Body) (name key : UInt64) (var : UInt32) (reg : Bool)
    (ready : Scoped body) (n : Nat) (inside : n ≤ body.snames.size) :
    recentSlot (localBinding body name var reg) key n = recentSlot body key n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have slot : n < body.sslots.size := by rw [ready.names]; exact inside
    have index : n < body.snames.size := inside
    rw [recentSlot,recentSlot,ih (by omega)]
    simp only [localBinding,Array.getElem?_push_lt slot,Array.getElem?_push_lt index,
      Array.getElem?_eq_getElem index,Array.getElem?_eq_getElem slot]

theorem slot_resolves (body : Body) (name key : UInt64) (var : UInt32) (reg : Bool)
    (ready : Scoped body) :
    boundSlot (localBinding body name var reg) key =
      if name = key then body.svar.size.toUInt64 else boundSlot body key := by
  unfold boundSlot
  rw [show (localBinding body name var reg).snames.size = body.snames.size+1 from
    Array.size_push (xs := body.snames) name,recentSlot,slot_prefix _ _ _ _ _ ready _ (Nat.le_refl _)]
  have slot : (body.sslots.push body.svar.size.toUInt64)[body.snames.size]? =
      some body.svar.size.toUInt64 := by rw [← ready.names,Array.getElem?_push_size]
  simp only [localBinding,Array.getElem?_push_size,slot,Option.some.injEq,Option.getD_some]


-- The extracted loop carries the iteration variable and its source index
-- separately. Preserve both across binding, including the spill continuation.
structure NestedLocalRow where
  index : UInt64
  stop : UInt64
  key : UInt64
  name : UInt64
  lane : UInt64
  kind : UInt64
  size : UInt64
  tree : U
  ptr : Ty
  names : U
  rest : Words

abbrev LocalAnswer := Unit × Body × SessionBuilder × Words × U
abbrev SlotTail := UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → U → UInt64 →
  Bool → Ty → SessionBuilder → U → Body → Words → LocalAnswer

def throughBinding (search : LocalSearch) (seed : Seeds) (tail : SlotTail) (k : Nat)
    (r : NestedLocalRow) (body : Body) (b : SessionBuilder) :=
  openGraphLocals6 (lookupLocalAt search k) (initializedAt seed k) tail r.index r.stop r.key
    r.name r.lane r.kind r.size r.tree r.ptr b r.names body r.rest

noncomputable def bindingFuel (k : Nat) (r : NestedLocalRow) (body : Body) (b : SessionBuilder) :
    Option LocalAnswer :=
  «$block_Body::graph_locals_6$fuel» k r.index r.stop r.key r.name r.lane r.kind r.size
    r.tree r.ptr b r.names body r.rest

def throughSlot (tail : SlotTail) (r : NestedLocalRow) (slot : UInt64) (fresh : Bool)
    (body : Body) (b : SessionBuilder) :=
  tail r.index r.stop r.key r.lane r.kind r.size r.tree slot fresh r.ptr b r.names body r.rest

noncomputable def slotFuel (k : Nat) (r : NestedLocalRow) (slot : UInt64) (fresh : Bool)
    (body : Body) (b : SessionBuilder) : Option LocalAnswer :=
  «$block_Body::graph_locals_13$fuel» k r.index r.stop r.key r.lane r.kind r.size
    r.tree slot fresh r.ptr b r.names body r.rest

abbrev nestedFlag : UInt64 := 65536

def localRegister (body : Body) (r : NestedLocalRow) := body.optimize && (r.kind &&& nestedFlag != 0)

def zeroBinding (body : Body) (b : SessionBuilder) (r : NestedLocalRow) :=
  localBinding body r.name (nextVar b.raw) (localRegister body r)

theorem bind_new (body : Body) (b next : SessionBuilder) (r : NestedLocalRow) (n : Nat)
    (search : LocalSearch) (seed : Seeds) (step : RegisterStep seed b next r.lane n)
    (small : body.snames.size < 2^64) (missing : boundSlot body r.name = absentOffset) :
    ∃ bound, ∀ k ≥ bound,
      (∀ tail, throughBinding search seed tail k r body b =
        throughSlot tail r body.svar.size.toUInt64 true (zeroBinding body b r) next) ∧
      bindingFuel (k+4) r body b =
        slotFuel k r body.svar.size.toUInt64 true (zeroBinding body b r) next := by
  obtain ⟨q,find⟩ := lookup_local_exact search body r.name small
  obtain ⟨p,zero⟩ := step.run
  dsimp only at find zero
  rw [missing] at find
  refine ⟨q+p,?_⟩
  intro k hk
  have hit := (find k (by omega)).1
  have actual := (find (k+3) (by omega)).2
  have initial := (zero k (by omega)).1
  have raw := (zero (k+2) (by omega)).2
  constructor
  · intro tail
    cases enabled : body.optimize <;>
      simp only [throughBinding,openGraphLocals6,hit,absentOffset,beq_self_eq_true,ite_true,
        initial,enabled,Bool.false_eq_true,ite_false,new_slot_exact,throughSlot,zeroBinding,
        localRegister,Bool.false_and,Bool.true_and] <;> rfl
  · cases enabled : body.optimize <;>
      simp only [bindingFuel,«$block_Body::graph_locals_6$fuel»,actual,absentOffset,
        Option.bind_eq_bind,Option.bind_some,beq_self_eq_true,ite_true,
        «$block_Body::graph_locals_11$fuel»,raw,enabled,Bool.false_eq_true,ite_false,
        «$block_Body::graph_locals_14$fuel»,«$block_Body::graph_locals_15$fuel»,
        «$block_Body::graph_locals_16$fuel»,new_slot_exact,slotFuel,zeroBinding,
        localRegister,Bool.false_and,Bool.true_and] <;> rfl


def promoteRegister (body : Body) (r : NestedLocalRow) (slot : UInt64) :=
  (at64 body.sbound slot != 0) && body.optimize && (r.kind &&& nestedFlag != 0) &&
    (at32 body.saddr slot == invalid)

def reusedBinding (body : Body) (r : NestedLocalRow) (slot : UInt64) :=
  if promoteRegister body r slot then
    {body with sreg := body.sreg.setIfInBounds slot.toNat 1}
  else body

theorem bind_existing (body : Body) (b : SessionBuilder) (r : NestedLocalRow)
    (search : LocalSearch) (seed : Seeds) (slot : UInt64)
    (small : body.snames.size < 2^64) (binding : boundSlot body r.name = slot)
    (existsSlot : slot ≠ absentOffset) :
    ∃ bound, ∀ k ≥ bound,
      (∀ tail, throughBinding search seed tail k r body b =
        throughSlot tail r slot false (reusedBinding body r slot) b) ∧
      bindingFuel (k+10) r body b =
        slotFuel k r slot false (reusedBinding body r slot) b := by
  obtain ⟨q,find⟩ := lookup_local_exact search body r.name small
  dsimp only at find
  rw [binding] at find
  refine ⟨q,?_⟩
  intro k hk
  have hit := (find k hk).1
  have actual := (find (k+9) (by omega)).2
  have neq := beq_eq_false_iff_ne.mpr existsSlot
  unfold absentOffset at neq
  have flag : nestedFlag = 65536 := rfl
  simp only [throughBinding,openGraphLocals6,bindingFuel,«$block_Body::graph_locals_6$fuel»,
    hit,actual,Option.bind_eq_bind,Option.bind_some,neq,Bool.false_eq_true,ite_false,
    «$block_Body::graph_locals_12$fuel»,«$block_Body::graph_locals_17$fuel»,
    «$block_Body::graph_locals_18$fuel»,«$block_Body::graph_locals_19$fuel»,
    «$block_Body::graph_locals_20$fuel»,«$block_Body::graph_locals_21$fuel»,
    «$block_Body::graph_locals_22$fuel»,«$block_Body::graph_locals_23$fuel»,
    «$block_Body::graph_locals_24$fuel»,«$block_Body::graph_locals_25$fuel»,
    «$block_Body::graph_locals_26$fuel»,«$block_Body::graph_locals_27$fuel»,
    «$block_Body::graph_locals_28$fuel»,throughSlot,slotFuel,reusedBinding,promoteRegister,flag]
  cases bind : (at64 body.sbound slot != 0) <;>
    simp only [Bool.false_eq_true,ite_false,Bool.false_and,ite_true,Bool.true_and] <;>
    try exact ⟨fun _ => rfl,trivial⟩
  cases flag : body.optimize <;>
    simp only [Bool.false_eq_true,ite_false,Bool.false_and,ite_true,Bool.true_and] <;>
    try exact ⟨fun _ => rfl,trivial⟩
  cases reg : (r.kind &&& 65536 != 0) <;>
    simp only [Bool.false_eq_true,ite_false,Bool.false_and,ite_true,Bool.true_and] <;>
    try exact ⟨fun _ => rfl,trivial⟩
  cases ptr : (at32 body.saddr slot == invalid) <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨fun _ => rfl,trivial⟩


structure BindingResult where
  slot : UInt64
  fresh : Bool
  body : Body
  builder : SessionBuilder

structure InstalledBinding (search : LocalSearch) (seed : Seeds) (r : NestedLocalRow)
    (body : Body) (b : SessionBuilder) (lanes : Nat) (answer : BindingResult) : Prop where
  scope : Scoped answer.body
  live : answer.slot.toNat < answer.body.svar.size
  found : ∀ key, boundSlot answer.body key =
    if key = r.name then answer.slot else boundSlot body key
  fresh : answer.fresh = true ↔ ∀ j : Nat, j < body.snames.size → body.snames[j]? ≠ some r.name
  binding : if answer.fresh then
      answer.body = zeroBinding body b r ∧ RegisterStep seed b answer.builder r.lane lanes
    else answer.body = reusedBinding body r answer.slot ∧ answer.builder = b
  equations : ∃ depth bound, ∀ k ≥ bound,
    (∀ tail, throughBinding search seed tail k r body b =
      throughSlot tail r answer.slot answer.fresh answer.body answer.builder) ∧
    bindingFuel (k+depth) r body b =
      slotFuel k r answer.slot answer.fresh answer.body answer.builder

theorem reused_scope (body : Body) (r : NestedLocalRow) (slot : UInt64) (ready : Scoped body) :
    Scoped (reusedBinding body r slot) ∧ (reusedBinding body r slot).svar = body.svar ∧
      ∀ key, boundSlot (reusedBinding body r slot) key = boundSlot body key := by
  unfold reusedBinding
  split
  · have same (key : UInt64) (n : Nat) :
        recentSlot {body with sreg := body.sreg.setIfInBounds slot.toNat 1} key n =
          recentSlot body key n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [recentSlot,recentSlot,ih]
    refine ⟨⟨ready.names,ready.slots,?_,ready.captures,ready.bound,ready.indices,ready.width⟩,
      rfl,fun key => same key _⟩
    exact Array.size_setIfInBounds.trans ready.registers
  · exact ⟨ready,rfl,fun _ => rfl⟩

theorem graph_binding (search : LocalSearch) (seed : Seeds) (r : NestedLocalRow)
    (body : Body) (b : SessionBuilder) (lanes : Nat) (scope : Scoped body)
    (small : body.snames.size < 2^64)
    (space : (∀ j : Nat, j < body.snames.size → body.snames[j]? ≠ some r.name) →
      body.svar.size+1 < 2^64 ∧ RegisterRoom b (lanes+1)) :
    ∃ answer, InstalledBinding search seed r body b lanes answer := by
  obtain ⟨missing,present⟩ := slot_presence body r.name scope
  by_cases fresh : boundSlot body r.name = absentOffset
  · obtain ⟨width,room⟩ := space (missing.mp fresh)
    obtain ⟨next,step⟩ := initialize_register seed b r.lane lanes room
    refine ⟨⟨body.svar.size.toUInt64,true,zeroBinding body b r,next⟩,
      slot_installed _ _ _ _ scope width,?_,?_,⟨fun _ => missing.mp fresh,fun _ => rfl⟩,
      ⟨rfl,step⟩,4,bind_new body b next r lanes search seed step small fresh⟩
    · have size : body.svar.size.toUInt64.toNat = body.svar.size := Nat.mod_eq_of_lt scope.width
      simp only [zeroBinding,localBinding,slotBody,Array.size_push,size,Nat.lt_succ_self]
    · intro key
      exact (slot_resolves body r.name key _ _ scope).trans (by simp only [eq_comm (a := r.name)])
  · let slot := boundSlot body r.name
    obtain ⟨valid,same,lookup⟩ := reused_scope body r slot scope
    refine ⟨⟨slot,false,reusedBinding body r slot,b⟩,valid,?_,?_,
      ⟨fun h => by contradiction,fun h => (fresh (missing.mpr h)).elim⟩,
      ⟨rfl,rfl⟩,10,bind_existing body b r search seed slot small rfl fresh⟩
    · change slot.toNat < (reusedBinding body r slot).svar.size
      rw [same]
      exact present fresh
    · intro key
      change boundSlot (reusedBinding body r slot) key = _
      rw [lookup]
      split
      · subst key
        rfl
      · rfl

end Resumption.Vesper.Scalar
