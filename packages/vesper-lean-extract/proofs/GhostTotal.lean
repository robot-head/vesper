import GhostTotalExtract
open Vesper
namespace GhostTotal
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def index (id : UInt32) : Nat := (UInt64.ofInt (Int.ofNat id.toNat)).toNat

def terminal (a : Ast) (call : ProofCall) (state : Array Visit) : Option Bool :=
  match call.kind with
  | .CheckedIntrinsic => some true
  | .UnprovedCall => some false
  | .CheckedCallee =>
    match state[index call.target]? with
    | none => some false
    | some v =>
      if v.checked then some true
      else if v.active || !pure_signature a call.target then some false
      else none

theorem proof_step_exact (active pure : Bool) : proof_step active pure = (!active && pure) := by
  cases active <;> cases pure <;> rfl

theorem index_exact (id : UInt32) : index id = id.toNat := by
  have hi := id.toNat_lt
  simp [index, UInt64.ofInt]
  omega

theorem immediate (extra : Nat) (a : Ast) (call : ProofCall)
    (calls : Array ProofCall) (unproved : Array Bool) (state : Array Visit) (ok : Bool)
    (h : terminal a call state = some ok) :
    Vesper.«total$fuel» (m:=Option) (extra+10) a call calls unproved state = some (ok,state) := by
  cases hk : call.kind <;>
    simp only [terminal, hk] at h
  all_goals rw [Vesper.«total$fuel», Vesper.«$block_total_0$fuel»]
  all_goals simp only [hk, Vesper.«$block_total_2$fuel», Vesper.«$block_total_3$fuel»,
    Vesper.«$block_total_4$fuel», Vesper.«$block_total_1$fuel»]
  all_goals try { cases h; rfl }
  rw [← show index call.target = (UInt64.ofInt (Int.ofNat call.target.toNat)).toNat by rfl]
  cases hV : state[index call.target]? with
  | none => simp [hV] at h; subst ok; rfl
  | some v =>
    simp only [hV] at h
    cases hC : v.checked
    · cases hA : v.active <;> cases hP : pure_signature a call.target <;>
        simp only [hC,hA,hP,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,
          Bool.not_true,Bool.false_or,Bool.true_or,Option.some.injEq] at h
      all_goals try { contradiction }
      all_goals subst ok
      all_goals simp only [Vesper.«$block_total_8$fuel», Vesper.«$block_total_7$fuel»,
        Vesper.«$block_total_12$fuel», Vesper.«$block_total_13$fuel», Vesper.«$block_total_15$fuel»,
        proof_step_exact,hC,hA,hP,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
        Bool.true_and,Bool.false_and]
      all_goals rfl
    · simp [hC] at h; subst ok
      simp only [Vesper.«$block_total_8$fuel», Vesper.«$block_total_7$fuel»,
        Vesper.«$block_total_11$fuel», hC, ite_true]
      rfl

def finish (index : UInt64) (unproved : Array Bool) (state : Array Visit) : Bool × Array Visit :=
  if unproved[index.toNat]? == some true then (false,state)
  else (decide (index.toNat < state.size), state.setIfInBounds index.toNat ⟨false,true⟩)

def rowDecision (a : Ast) (id : UInt32) (state : Array Visit) (row : Option ProofCall) : Option Bool :=
  match row with
  | none => some true
  | some c => if c.owner == id then terminal a c state else some true

def allRows (a : Ast) (id : UInt32) (state : Array Visit) (calls : Array ProofCall) (i : UInt64) : Nat → Bool
  | 0 => true
  | n+1 => (rowDecision a id state calls[i.toNat]? == some true) &&
      allRows a id state calls (i+1) n

theorem scan_exact (n extra : Nat) (a : Ast) (id : UInt32) (slot i bound : UInt64)
    (calls : Array ProofCall) (unproved : Array Bool) (state : Array Visit)
    (hRange : i.toNat+n = bound.toNat)
    (hTerminal : ∀ j : UInt64, ∃ r, rowDecision a id state calls[j.toNat]? = some r) :
    Vesper.«$block_total_23$fuel» (m:=Option) (extra+15+12*n)
      i bound id slot a calls state unproved =
      some (if allRows a id state calls i n then finish slot unproved state else (false,state)) := by
  induction n generalizing i extra with
  | zero =>
    have hlt : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+15+12*0 = extra+15 by omega]
    rw [Vesper.«$block_total_23$fuel»]
    simp only [hlt, decide_false, Bool.false_eq_true, ite_false, allRows, ite_true,
      Vesper.«$block_total_25$fuel», Vesper.«$block_total_37$fuel»,
      Vesper.«$block_total_38$fuel», Vesper.«$block_total_39$fuel», finish]
    by_cases hU : (unproved[slot.toNat]? == some true) = true <;> simp [hU]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb := bound.toNat_lt
    have hnext : (i+1).toNat+n = bound.toNat := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat+1 < 2^64)]
      omega
    rw [show extra+15+12*(n+1) = (extra+15+12*n)+12 by omega]
    rw [Vesper.«$block_total_23$fuel»]
    simp only [hlt, decide_true, ite_true, Vesper.«$block_total_24$fuel»]
    obtain ⟨r, hr⟩ := hTerminal i
    rw [allRows,hr]
    cases hC : calls[i.toNat]? with
    | none =>
      simp only [hC,rowDecision,Option.some.injEq] at hr
      subst r
      simp only [hC,Vesper.«$block_total_28$fuel»,Vesper.«$block_total_26$fuel»,
        Vesper.«$block_total_36$fuel», Bool.true_and]
      rw [show extra+15+12*n+7 = (extra+7)+15+12*n by omega]
      simpa using ih (extra+7) (i+1) hnext
    | some c =>
      simp only [hC,rowDecision] at hr
      cases hO : (c.owner == id)
      · simp only [hO, Bool.false_eq_true, ite_false, Option.some.injEq] at hr
        subst r
        simp only [hC,hO,Bool.false_eq_true,ite_false,
          Vesper.«$block_total_27$fuel»,Vesper.«$block_total_30$fuel»,Vesper.«$block_total_31$fuel»,Vesper.«$block_total_33$fuel»,Vesper.«$block_total_34$fuel»,Vesper.«$block_total_26$fuel»,Vesper.«$block_total_36$fuel», Bool.true_and]
        rw [show extra+15+12*n+3 = (extra+3)+15+12*n by omega]
        simpa using ih (extra+3) (i+1) hnext
      · simp only [hO,ite_true] at hr
        simp only [hC,hO,ite_true,Vesper.«$block_total_27$fuel»,Vesper.«$block_total_29$fuel»]
        rw [show extra+15+12*n+8 = (extra+13+12*n)+10 by omega, immediate _ a c calls unproved state r hr]
        cases r <;>
          simp only [bind,Option.bind,Prod.fst,Prod.snd,
            Vesper.«$block_total_31$fuel»,Vesper.«$block_total_32$fuel»,Vesper.«$block_total_33$fuel»,Vesper.«$block_total_34$fuel»,Vesper.«$block_total_26$fuel»,Vesper.«$block_total_36$fuel»,
            Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
            show (some false == some true) = false by decide,
            show (some true == some true) = true by decide,
            Bool.false_and,Bool.true_and] <;> try rfl
        rw [show extra+13+12*n+5 = (extra+3)+15+12*n by omega]
        exact ih (extra+3) (i+1) hnext

def enteredState (state : Array Visit) (id : UInt32) : Array Visit :=
  state.setIfInBounds (index id) ⟨true,false⟩

theorem fresh_entry (extra : Nat) (a : Ast) (call : ProofCall)
    (calls : Array ProofCall) (unproved : Array Bool) (state : Array Visit) (v : Visit)
    (hk : call.kind = .CheckedCallee) (hV : state[index call.target]? = some v)
    (hC : v.checked = false) (hA : v.active = false) (hP : pure_signature a call.target = true)
    (hIndex : index call.target < state.size) (hSize : calls.size < 2^64)
    (hTerminal : ∀ j : UInt64, ∃ r,
      rowDecision a call.target (enteredState state call.target) calls[j.toNat]? = some r) :
    Vesper.«total$fuel» (m:=Option) (extra+30+12*calls.size) a call calls unproved state =
      some (if allRows a call.target (enteredState state call.target) calls 0 calls.size
        then finish (UInt64.ofInt (Int.ofNat call.target.toNat)) unproved (enteredState state call.target)
        else (false,enteredState state call.target)) := by
  rw [show extra+30+12*calls.size = (extra+12*calls.size)+30 by omega]
  rw [Vesper.«total$fuel», Vesper.«$block_total_0$fuel»]
  simp only [hk,Vesper.«$block_total_4$fuel»,Vesper.«$block_total_1$fuel»]
  rw [← show index call.target = (UInt64.ofInt (Int.ofNat call.target.toNat)).toNat by rfl,hV]
  simp only [Vesper.«$block_total_8$fuel»,Vesper.«$block_total_7$fuel»,Vesper.«$block_total_12$fuel»,Vesper.«$block_total_13$fuel»,Vesper.«$block_total_16$fuel»,Vesper.«$block_total_17$fuel»,Vesper.«$block_total_20$fuel»,Vesper.«$block_total_21$fuel»,
    hC,hA,hP,proof_step_exact,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
    Bool.true_and, Bool.false_and]
  rw [← show index call.target = (UInt64.ofInt (Int.ofNat call.target.toNat)).toNat by rfl]
  simp only [hIndex,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,
    Vesper.«$block_total_20$fuel», Vesper.«$block_total_21$fuel»]
  rw [show extra+12*calls.size+18 = (extra+3)+15+12*calls.size by omega]
  change Vesper.«$block_total_23$fuel» (m:=Option) _ _ _ _ _ _ _ (enteredState state call.target) _ = _
  apply scan_exact _ _ _ _ _ _ _ _ _ _
  · simp [Nat.toUInt64,Nat.mod_eq_of_lt hSize]
  · exact hTerminal

theorem rows_iff (n : Nat) (a : Ast) (id : UInt32) (state : Array Visit)
    (calls : Array ProofCall) (i : UInt64) :
    allRows a id state calls i n = true ↔
      ∀ k, k < n → rowDecision a id state calls[(i + UInt64.ofNat k).toNat]? = some true := by
  induction n generalizing i with
  | zero => simp [allRows]
  | succ n ih =>
    simp only [allRows, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨h0, hs⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        have he : i+UInt64.ofNat (k+1) = i+1+UInt64.ofNat k := by
          rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat k)]
          simp only [UInt64.add_assoc]
          rfl
        rw [he]
        exact hs k (by omega)
    · intro h
      constructor
      · simpa using h 0 (by omega)
      · intro k hk
        have he : i+UInt64.ofNat (k+1) = i+1+UInt64.ofNat k := by
          rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat k)]
          simp only [UInt64.add_assoc]
          rfl
        rw [← he]
        exact h (k+1) (by omega)

theorem fresh_checked_iff (extra : Nat) (a : Ast) (call : ProofCall)
    (calls : Array ProofCall) (unproved : Array Bool) (state : Array Visit) (v : Visit)
    (hk : call.kind = .CheckedCallee) (hV : state[index call.target]? = some v)
    (hC : v.checked = false) (hA : v.active = false) (hP : pure_signature a call.target = true)
    (hIndex : index call.target < state.size) (hSize : calls.size < 2^64)
    (hTerminal : ∀ j : UInt64, ∃ r,
      rowDecision a call.target (enteredState state call.target) calls[j.toNat]? = some r) :
    Vesper.«total$fuel» (m:=Option) (extra+30+12*calls.size) a call calls unproved state =
      some (true,state.setIfInBounds (index call.target) ⟨false,true⟩) ↔
      unproved[index call.target]? ≠ some true ∧
      ∀ k, k < calls.size →
        rowDecision a call.target (enteredState state call.target) calls[k]? = some true := by
  rw [fresh_entry _ _ _ _ _ _ _ hk hV hC hA hP hIndex hSize hTerminal]
  have hrows : allRows a call.target (enteredState state call.target) calls 0 calls.size = true ↔
      ∀ k, k < calls.size →
        rowDecision a call.target (enteredState state call.target) calls[k]? = some true := by
    rw [rows_iff]
    constructor <;> intro h k hk
    · have hh := h k hk
      simpa [UInt64.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)] using hh
    · have hh := h k hk
      simpa [UInt64.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)] using hh
  rw [← hrows]
  change some (if _ then finish _ _ _ else _) = _ ↔ _
  unfold finish
  rw [← show index call.target = (UInt64.ofInt (Int.ofNat call.target.toNat)).toNat by rfl]
  have hEntered : index call.target < (enteredState state call.target).size := by
    simpa [enteredState,Array.size_setIfInBounds] using hIndex
  by_cases hR : allRows a call.target (enteredState state call.target) calls 0 calls.size = true <;>
    by_cases hU : unproved[index call.target]? = some true <;>
    simp only [hR,hU,hEntered,beq_iff_eq,ite_true,ite_false,decide_true,not_true_eq_false,not_false_eq_true, false_and,true_and] <;>
    simp [enteredState,Array.setIfInBounds_setIfInBounds,hIndex,hU]

theorem direct_cycle_row (a : Ast) (id : UInt32) (state : Array Visit) (c : ProofCall)
    (hIndex : index id < state.size) (hOwner : c.owner = id) (hTarget : c.target = id)
    (hKind : c.kind = .CheckedCallee) :
    rowDecision a id (enteredState state id) (some c) = some false := by
  simp [rowDecision,hOwner,terminal,hTarget,hKind,enteredState,Array.getElem?_setIfInBounds,hIndex]


theorem direct_cycle_rejected (extra : Nat) (a : Ast) (call : ProofCall)
    (calls : Array ProofCall) (unproved : Array Bool) (state : Array Visit) (v : Visit)
    (hk : call.kind = .CheckedCallee) (hV : state[index call.target]? = some v)
    (hC : v.checked = false) (hA : v.active = false) (hP : pure_signature a call.target = true)
    (hIndex : index call.target < state.size) (hSize : calls.size < 2^64)
    (hTerminal : ∀ j : UInt64, ∃ r,
      rowDecision a call.target (enteredState state call.target) calls[j.toNat]? = some r)
    (k : Nat) (c : ProofCall) (hK : k < calls.size) (hRow : calls[k]? = some c)
    (hOwner : c.owner = call.target) (hTarget : c.target = call.target)
    (hKind : c.kind = .CheckedCallee) :
    Vesper.«total$fuel» (m:=Option) (extra+30+12*calls.size) a call calls unproved state =
      some (false,enteredState state call.target) := by
  rw [fresh_entry _ _ _ _ _ _ _ hk hV hC hA hP hIndex hSize hTerminal]
  have hR : ¬allRows a call.target (enteredState state call.target) calls 0 calls.size = true := by
    intro h
    have h' := (rows_iff _ _ _ _ _ _).mp h k hK
    have hw : k < 2^64 := by omega
    simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hw,hRow] at h'
    have hFalse := direct_cycle_row a call.target state c hIndex hOwner hTarget hKind
    rw [hFalse] at h'
    contradiction
  simp [hR]

#print axioms proof_step_exact
#print axioms index_exact
#print axioms immediate
#print axioms scan_exact
#print axioms fresh_entry
#print axioms rows_iff
#print axioms fresh_checked_iff
#print axioms direct_cycle_row
#print axioms direct_cycle_rejected
end GhostTotal

open Vesper
namespace GhostTotalControls

def idle : Visit := ⟨false,false⟩
def active : Visit := ⟨true,false⟩
def checked : Visit := ⟨false,true⟩
def callee (owner target : UInt32) : ProofCall := ⟨owner,0,target,.CheckedCallee,false⟩
def intrinsic (owner : UInt32) : ProofCall := ⟨owner,0,0,.CheckedIntrinsic,false⟩
def unknown (owner : UInt32) : ProofCall := ⟨owner,0,0,.UnprovedCall,false⟩
def run (c : ProofCall) (calls : Array ProofCall) (signatures unproved : Array Bool) (state : Array Visit) :
    Option (Bool × Nat × Option (Bool × Bool) × Option (Bool × Bool)) :=
  (Vesper.«total$fuel» (m:=Option) 300 ⟨signatures⟩ c calls unproved state).map
    (fun p => (p.1,p.2.size,p.2[0]?.map (fun v => (v.active,v.checked)),p.2[1]?.map (fun v => (v.active,v.checked))))

theorem leaf : run (callee 9 0) #[] #[true] #[false] #[idle] = some (true,1,some (false,true),none) := by decide
theorem active_cycle : run (callee 9 0) #[callee 0 0] #[true] #[false] #[idle] = some (false,1,some (true,false),none) := by decide
theorem unproved_body : run (callee 9 0) #[] #[true] #[true] #[idle] = some (false,1,some (true,false),none) := by decide
theorem unknown_child : run (callee 9 0) #[unknown 0] #[true] #[false] #[idle] = some (false,1,some (true,false),none) := by decide
theorem other_owner : run (callee 9 0) #[unknown 1] #[true] #[false] #[idle] = some (true,1,some (false,true),none) := by decide
theorem intrinsic_child : run (callee 9 0) #[intrinsic 0] #[true] #[false] #[idle] = some (true,1,some (false,true),none) := by decide
theorem impure : run (callee 9 0) #[] #[false] #[false] #[idle] = some (false,1,some (false,false),none) := by decide
theorem memoized : run (callee 9 0) #[unknown 0] #[false] #[true] #[checked] = some (true,1,some (false,true),none) := by decide
theorem memo_child : run (callee 9 0) #[callee 0 1] #[true,false] #[false,true] #[idle,checked] = some (true,2,some (false,true),some (false,true)) := by decide
theorem nested_fresh : run (callee 9 0) #[callee 0 1] #[true,true] #[false,false] #[idle,idle] = some (true,2,some (false,true),some (false,true)) := by decide
theorem mutual_cycle : run (callee 9 0) #[callee 0 1,callee 1 0] #[true,true] #[false,false] #[idle,idle] = some (false,2,some (true,false),some (true,false)) := by decide
theorem missing_target : run (callee 9 1) #[] #[true] #[false] #[idle] = some (false,1,some (false,false),none) := by decide
#print axioms leaf
#print axioms active_cycle
#print axioms unproved_body
#print axioms unknown_child
#print axioms other_owner
#print axioms intrinsic_child
#print axioms impure
#print axioms memoized
#print axioms memo_child
#print axioms nested_fresh
#print axioms mutual_cycle
#print axioms missing_target
end GhostTotalControls

