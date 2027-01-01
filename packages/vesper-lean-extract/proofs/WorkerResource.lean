import WorkerResourceExtract
open Vesper
namespace WorkerResource
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def pairMatch (values : Array UInt64) (i : UInt64) (id member : UInt64) : Bool :=
  (values[i.toNat]? == some id) && (member == (18446744073709551615 : UInt64) || values[(i+1).toNat]? == some member)

def anyPairs (values : Array UInt64) (i id member : UInt64) : Nat → Bool
  | 0 => false
  | n+1 => pairMatch values i id member || anyPairs values (i+1+1) id member n

theorem inc_exact (i : UInt64) : Vesper.inc i = i+1 := by rfl

theorem scan_pairs (n extra : Nat) (values : Array UInt64) (i id member : UInt64)
    (hlen : i.toNat + 2*n = values.size)
    (hbound : values.size < 2^64) :
    Vesper.«$block_has_value_1$fuel» (m := Option) (extra + 3 + 12*n) i id member values =
      some (anyPairs values i id member n) := by
  have hsize : (values.size.toUInt64).toNat = values.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hbound]
  induction n generalizing i extra with
  | zero =>
    have hlt : ¬ i < values.size.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, hsize]; omega
    simp [Vesper.«$block_has_value_1$fuel», hlt, anyPairs]
  | succ n ih =>
    have hlt : i < values.size.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, hsize]; omega
    have hnext : (i+1+1).toNat + 2*n = values.size := by
      rw [UInt64.toNat_add, UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      simp only [show 1 % 2^64 = 1 by decide]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat+1 < 2^64), Nat.mod_eq_of_lt (by omega : i.toNat+1+1 < 2^64)]
      omega
    rw [show extra + 3 + 12*(n+1) = (extra + 3 + 12*n)+12 by omega]
    rw [Vesper.«$block_has_value_1$fuel»]
    simp only [hlt, decide_true, ite_true]
    rw [Vesper.«$block_has_value_3$fuel»]
    dsimp
    cases hId : (values[i.toNat]? == some id) <;>
      cases hMember : (member == (18446744073709551615 : UInt64)) <;>
      cases hField : (values[(i+1).toNat]? == some member) <;>
      simp only [hId, hMember, hField, Bool.false_eq_true, ite_false, ite_true,
        Vesper.«$block_has_value_6$fuel», Vesper.«$block_has_value_7$fuel»,
        Vesper.«$block_has_value_8$fuel», Vesper.«$block_has_value_9$fuel»,
        Vesper.«$block_has_value_10$fuel», Vesper.«$block_has_value_11$fuel»,
        Vesper.«$block_has_value_12$fuel», Vesper.«$block_has_value_13$fuel»,
        Vesper.«$block_has_value_14$fuel», Vesper.«$block_has_value_5$fuel»,
        inc_exact, anyPairs, pairMatch, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true] <;> try rfl
    all_goals first
      | rw [show extra+3+12*n+5 = (extra+5)+3+12*n by omega]; exact ih (extra+5) (i+1+1) hnext
      | rw [show extra+3+12*n+3 = (extra+3)+3+12*n by omega]; exact ih (extra+3) (i+1+1) hnext

theorem has_value_exact (n extra : Nat) (values : Array UInt64) (id member : UInt64)
    (hlen : 2*n = values.size) (hbound : values.size < 2^64) :
    Vesper.«has_value$fuel» (m := Option) (extra + 5 + 12*n) values id member =
      some (anyPairs values 0 id member n) := by
  rw [show extra+5+12*n = (extra+3+12*n)+2 by omega]
  rw [Vesper.«has_value$fuel», Vesper.«$block_has_value_0$fuel»]
  exact scan_pairs n extra values 0 id member (by simpa using hlen) hbound

theorem anyPairs_iff (n : Nat) (values : Array UInt64) (i id member : UInt64) :
    anyPairs values i id member n = true ↔
      ∃ k, k < n ∧ pairMatch values (i + UInt64.ofNat (2*k)) id member = true := by
  induction n generalizing i with
  | zero => simp [anyPairs]
  | succ n ih =>
    simp only [anyPairs, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with h | ⟨k, hk, h⟩
      · exact ⟨0, by omega, by simpa using h⟩
      · refine ⟨k+1, by omega, ?_⟩
        have he : i + UInt64.ofNat (2*(k+1)) = i+1+1+UInt64.ofNat (2*k) := by
          rw [show 2*(k+1) = 2*k+2 by omega, UInt64.ofNat_add]
          rw [ show UInt64.ofNat 2 = (1:UInt64)+1 by decide, UInt64.add_comm (UInt64.ofNat (2*k)) ]; simp only [UInt64.add_assoc]
        rwa [he]
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => left; simpa using h
      | succ k =>
        right
        refine ⟨k, by omega, ?_⟩
        have he : i + UInt64.ofNat (2*(k+1)) = i+1+1+UInt64.ofNat (2*k) := by
          rw [show 2*(k+1) = 2*k+2 by omega, UInt64.ofNat_add]
          rw [ show UInt64.ofNat 2 = (1:UInt64)+1 by decide, UInt64.add_comm (UInt64.ofNat (2*k)) ]; simp only [UInt64.add_assoc]
        rwa [← he]



def rowSafe (low : L) (root : UInt32) (values : Array UInt64) (pairs : Nat)
    (i owner value : UInt64) (ok : Bool) : Bool :=
  (!references_owner low i root || (ok && i == owner)) &&
  (!(«Program::tag» low.program i == 6 && anyPairs values 0 («Program::op» low.program i) 18446744073709551615 pairs)
    || (ok && i == value))

def allSafe (low : L) (root : UInt32) (values : Array UInt64) (pairs : Nat)
    (i owner value : UInt64) (ok : Bool) : Nat → Bool
  | 0 => true
  | n+1 => rowSafe low root values pairs i owner value ok &&
      allSafe low root values pairs (i+1) owner value ok n

theorem screen_scan (n extra pairs : Nat) (low : L) (root : UInt32)
    (values : Array UInt64) (i bound owner value : UInt64) (ok : Bool)
    (hlen : 2*pairs = values.size) (hvBound : values.size < 2^64)
    (hrange : i.toNat + n = bound.toNat) :
    Vesper.«$block_resource_uses_19$fuel» (m:=Option)
      (extra+5+12*pairs+20*n) i bound owner ok value low root values =
      some (allSafe low root values pairs i owner value ok n) := by
  induction n generalizing i extra with
  | zero =>
    have hlt : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+5+12*pairs+20*0 = (extra+12*pairs)+5 by omega]
    simp only [Vesper.«$block_resource_uses_19$fuel», Vesper.«$block_resource_uses_21$fuel», hlt, decide_false, ite_false, allSafe]
    rfl
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb := bound.toNat_lt
    have hnext : (i+1).toNat+n = bound.toNat := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat = 1 by decide]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat+1 < 2^64)]
      omega
    rw [show extra+5+12*pairs+20*(n+1) = (extra+5+12*pairs+20*n)+20 by omega]
    rw [Vesper.«$block_resource_uses_19$fuel»]
    simp only [hlt, decide_true, ite_true]
    rw [Vesper.«$block_resource_uses_20$fuel»]
    dsimp
    cases hOwner : references_owner low i root <;> cases ok <;>
      cases hO : (i == owner) <;> cases hT : («Program::tag» low.program i == 6) <;>
      simp only [hOwner, hO, hT, Bool.false_eq_true, ite_false, ite_true,
        Vesper.«$block_resource_uses_22$fuel», Vesper.«$block_resource_uses_23$fuel», Vesper.«$block_resource_uses_24$fuel», Vesper.«$block_resource_uses_25$fuel», Vesper.«$block_resource_uses_26$fuel», Vesper.«$block_resource_uses_27$fuel», Vesper.«$block_resource_uses_28$fuel», Vesper.«$block_resource_uses_29$fuel», Vesper.«$block_resource_uses_30$fuel», Vesper.«$block_resource_uses_33$fuel», Vesper.«$block_resource_uses_34$fuel», Vesper.«$block_resource_uses_45$fuel»,
        allSafe, rowSafe, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] <;> try rfl
    all_goals first
      | rw [show extra+5+12*pairs+20*n+11 = (extra+11)+5+12*pairs+20*n by omega]; exact ih _ _ hnext
      | rw [show extra+5+12*pairs+20*n+9 = (extra+9)+5+12*pairs+20*n by omega]; exact ih _ _ hnext
      | skip
    all_goals rw [Vesper.«$block_resource_uses_32$fuel»]
    all_goals dsimp
    all_goals first
      | rw [show extra+5+12*pairs+20*n+13 = (extra+20*n+13)+5+12*pairs by omega, has_value_exact pairs _ _ _ _ hlen hvBound]
      | rw [show extra+5+12*pairs+20*n+11 = (extra+20*n+11)+5+12*pairs by omega, has_value_exact pairs _ _ _ _ hlen hvBound]
    all_goals first
      | rw [show extra+20*n+13+5+12*pairs = extra+5+12*pairs+20*n+13 by omega]
      | rw [show extra+20*n+11+5+12*pairs = extra+5+12*pairs+20*n+11 by omega]
    all_goals cases hM : anyPairs values 0 («Program::op» low.program i) 18446744073709551615 pairs <;>
      cases hV : (i == value) <;>
      simp only [hM, hV, Option.bind, Bool.false_eq_true, ite_false, ite_true,
        Vesper.«$block_resource_uses_35$fuel», Vesper.«$block_resource_uses_36$fuel», Vesper.«$block_resource_uses_37$fuel», Vesper.«$block_resource_uses_38$fuel», Vesper.«$block_resource_uses_39$fuel», Vesper.«$block_resource_uses_40$fuel», Vesper.«$block_resource_uses_41$fuel», Vesper.«$block_resource_uses_42$fuel», Vesper.«$block_resource_uses_43$fuel», Vesper.«$block_resource_uses_34$fuel», Vesper.«$block_resource_uses_45$fuel»,
        Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] <;> try rfl
    all_goals first
      | rw [show extra+5+12*pairs+20*n+3 = (extra+3)+5+12*pairs+20*n by omega]; exact ih _ _ hnext
      | rw [show extra+5+12*pairs+20*n+5 = (extra+5)+5+12*pairs+20*n by omega]; exact ih _ _ hnext
      | rw [show extra+5+12*pairs+20*n+7 = (extra+7)+5+12*pairs+20*n by omega]; exact ih _ _ hnext
      | rw [show extra+5+12*pairs+20*n+9 = (extra+9)+5+12*pairs+20*n by omega]; exact ih _ _ hnext


theorem has_value_enough (fuel pairs : Nat) (values : Array UInt64) (id member : UInt64)
    (hlen : 2*pairs = values.size) (hvBound : values.size < 2^64)
    (hf : 5+12*pairs ≤ fuel) :
    Vesper.«has_value$fuel» (m:=Option) fuel values id member = some (anyPairs values 0 id member pairs) := by
  rw [show fuel = (fuel-(5+12*pairs))+5+12*pairs by omega]
  exact has_value_exact _ _ _ _ _ hlen hvBound

theorem screen_enough (fuel n pairs : Nat) (low : L) (root : UInt32)
    (values : Array UInt64) (i bound owner value : UInt64) (ok : Bool)
    (hlen : 2*pairs = values.size) (hvBound : values.size < 2^64)
    (hrange : i.toNat+n = bound.toNat)
    (hf : 5+12*pairs+20*n ≤ fuel) :
    Vesper.«$block_resource_uses_19$fuel» (m:=Option) fuel i bound owner ok value low root values =
      some (allSafe low root values pairs i owner value ok n) := by
  rw [show fuel = (fuel-(5+12*pairs+20*n))+5+12*pairs+20*n by omega]
  exact screen_scan _ _ _ _ _ _ _ _ _ _ _ hlen hvBound hrange

def receiverAllowed (low : L) (inst : InstRow) (root : UInt32)
    (values : Array UInt64) (pairs : Nat) (plan : WorkerSequencePlan) : Bool :=
  let receiver := call_argument inst.a 0
  let value := add receiver 1
  let owner := add receiver 2
  (((low.sequence_class == some 13) &&
      anyPairs values 0 («Program::op» low.program value) plan.sequence_field pairs) ||
    (((low.atomic_class == 2) || (low.atomic_class == 3)) &&
      anyPairs values 0 («Program::op» low.program value) plan.atomic_field pairs)) &&
    («Program::op» low.program receiver == 0) &&
    («Program::op» low.program owner == inc (w root))

theorem entry_exact (extra pairs n : Nat) (low : L) (inst : InstRow) (root : UInt32)
    (values : Array UInt64) (plan : WorkerSequencePlan)
    (hlen : 2*pairs = values.size) (hvBound : values.size < 2^64)
    (hN : n = inst.n.toNat) (hNoWrap : inst.a.toNat+n < 2^64) :
    Vesper.«resource_uses$fuel» (m:=Option) (extra+30+12*pairs+20*n) low inst root values plan =
      some (allSafe low root values pairs inst.a (add (call_argument inst.a 0) 2)
        (add (call_argument inst.a 0) 1) (receiverAllowed low inst root values pairs plan) n) := by
  have hrange : inst.a.toNat+n = (add inst.a inst.n).toNat := by
    change inst.a.toNat+n = (inst.a+inst.n).toNat
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : inst.a.toNat+inst.n.toNat < 2^64)]
    omega
  rw [show extra+30+12*pairs+20*n = (extra+12*pairs+20*n)+30 by omega]
  rw [Vesper.«resource_uses$fuel», Vesper.«$block_resource_uses_0$fuel»]
  change (if (low.sequence_class == some 13) then _ else _) = _
  cases hS : (low.sequence_class == some 13) <;>
    simp only [hS, Bool.false_eq_true, ite_false, ite_true, Vesper.«$block_resource_uses_1$fuel»,
      Vesper.«$block_resource_uses_2$fuel», receiverAllowed, Bool.false_and, Bool.true_and]
  all_goals try rw [has_value_enough _ pairs _ _ _ hlen hvBound (by omega)]
  all_goals simp only [bind, Option.bind, Vesper.«$block_resource_uses_3$fuel»,
      atomic_operation, Vesper.«$block_atomic_operation_0», Id.run, pure]
  all_goals by_cases hA : (low.atomic_class == 2) = true <;> by_cases hF : (low.atomic_class == 3) = true <;>
    simp only [hA, hF, Bool.eq_false_iff.mpr, Bool.false_eq_true, ite_false, ite_true,
      Vesper.«$block_resource_uses_4$fuel», Vesper.«$block_resource_uses_5$fuel», Vesper.«$block_resource_uses_6$fuel», Vesper.«$block_resource_uses_7$fuel», Vesper.«$block_resource_uses_8$fuel», Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and]
  all_goals try rw [has_value_enough _ pairs _ _ _ hlen hvBound (by omega)]
  all_goals simp only [bind, Option.bind, Vesper.«$block_resource_uses_9$fuel»]
  all_goals by_cases hSQ : anyPairs values 0 («Program::op» low.program (add (call_argument inst.a 0) 1)) plan.sequence_field pairs = true <;>
    by_cases hAT : anyPairs values 0 («Program::op» low.program (add (call_argument inst.a 0) 1)) plan.atomic_field pairs = true <;>
    by_cases hP : («Program::op» low.program (call_argument inst.a 0) == 0) = true <;>
    by_cases hR : («Program::op» low.program (add (call_argument inst.a 0) 2) == inc (w root)) = true <;>
    simp only [hSQ, hAT, hP, hR, Bool.eq_false_iff.mpr, Bool.false_eq_true, ite_false, ite_true,
      Vesper.«$block_resource_uses_10$fuel», Vesper.«$block_resource_uses_11$fuel», Vesper.«$block_resource_uses_12$fuel», Vesper.«$block_resource_uses_13$fuel», Vesper.«$block_resource_uses_14$fuel», Vesper.«$block_resource_uses_15$fuel», Vesper.«$block_resource_uses_16$fuel», Vesper.«$block_resource_uses_17$fuel», Vesper.«$block_resource_uses_18$fuel»,
      Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and]
  all_goals rw [screen_enough _ n pairs low root values _ _ _ _ _ hlen hvBound hrange (by omega)]



theorem owner_reference_exact (low : L) (i : UInt64) (root : UInt32) :
    references_owner low i root =
      ((«Program::tag» low.program i == 1 && «Program::op» low.program i == w root) ||
       («Program::tag» low.program i == 2 && «Program::op» low.program i == inc (w root))) := by
  unfold references_owner
  simp only [Vesper.«$block_references_owner_0», Vesper.«$block_references_owner_1», Vesper.«$block_references_owner_2», Vesper.«$block_references_owner_3», Vesper.«$block_references_owner_4», Vesper.«$block_references_owner_5», Vesper.«$block_references_owner_6», Vesper.«$block_references_owner_7», Vesper.«$block_references_owner_8», Vesper.«$block_references_owner_9», Id.run, pure]
  cases h1 : («Program::tag» low.program i == 1) <;>
    cases h2 : («Program::tag» low.program i == 2) <;>
    cases h3 : («Program::op» low.program i == w root) <;>
    simp only [h1,h2,h3,Bool.false_eq_true,ite_false,ite_true,
      Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or]

theorem allSafe_iff (n : Nat) (low : L) (root : UInt32) (values : Array UInt64) (pairs : Nat)
    (i owner value : UInt64) (ok : Bool) :
    allSafe low root values pairs i owner value ok n = true ↔
      ∀ k, k < n → rowSafe low root values pairs (i + UInt64.ofNat k) owner value ok = true := by
  induction n generalizing i with
  | zero => simp [allSafe]
  | succ n ih =>
    simp only [allSafe, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h0, hs⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        have h := hs k (by omega)
        have he : i+UInt64.ofNat (k+1) = i+1+UInt64.ofNat k := by
          rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat k)]
          simp only [UInt64.add_assoc]
          rfl
        rwa [he]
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

theorem screen_accepted_iff (extra pairs n : Nat) (low : L) (inst : InstRow) (root : UInt32)
    (values : Array UInt64) (plan : WorkerSequencePlan)
    (hlen : 2*pairs = values.size) (hvBound : values.size < 2^64)
    (hN : n = inst.n.toNat) (hNoWrap : inst.a.toNat+n < 2^64) :
    Vesper.«resource_uses$fuel» (m:=Option) (extra+30+12*pairs+20*n) low inst root values plan = some true ↔
      ∀ k, k < n →
        rowSafe low root values pairs (inst.a + UInt64.ofNat k)
          (add (call_argument inst.a 0) 2) (add (call_argument inst.a 0) 1)
          (receiverAllowed low inst root values pairs plan) = true := by
  rw [entry_exact _ _ _ _ _ _ _ _ hlen hvBound hN hNoWrap, Option.some.injEq]
  exact allSafe_iff _ _ _ _ _ _ _ _ _

#print axioms scan_pairs
#print axioms has_value_exact
#print axioms anyPairs_iff
#print axioms screen_scan
#print axioms has_value_enough
#print axioms screen_enough
#print axioms entry_exact
#print axioms owner_reference_exact
#print axioms allSafe_iff
#print axioms screen_accepted_iff
end WorkerResource

open Vesper
namespace WorkerResourceControls
def plan : WorkerSequencePlan := ⟨0,0,0,0,0,0,0,17,19,0,0,0,0,0,0,0⟩
def inst : InstRow := ⟨0,0,0,0,0,0,0,0,0,0,6⟩
def low (mode owner extra : UInt64) (extraTag : UInt8) (atomic : UInt8) (seq : Option UInt8) : L :=
  ⟨⟨#[0,0,mode,12,owner,extra],#[0,0,0,6,2,extraTag]⟩,atomic,seq⟩
def run (mode owner extra : UInt64) (extraTag : UInt8) (atomic : UInt8) (seq : Option UInt8) (pairs : Array UInt64) :=
  Vesper.«resource_uses$fuel» (m:=Option) 200 (low mode owner extra extraTag atomic seq) inst 7 pairs plan

theorem pair_second : Vesper.«has_value$fuel» (m:=Option) 100 #[99,3,12,17] 12 17 = some true := by decide
theorem pair_wrong_field : Vesper.«has_value$fuel» (m:=Option) 100 #[99,3,12,17] 12 19 = some false := by decide
theorem pair_wildcard : Vesper.«has_value$fuel» (m:=Option) 100 #[99,3,12,17] 12 18446744073709551615 = some true := by decide
theorem sequence_read : run 0 8 0 0 0 (some 13) #[99,3,12,17] = some true := by decide
theorem atomic_load : run 0 8 0 0 2 none #[12,19] = some true := by decide
theorem atomic_fetch_add : run 0 8 0 0 3 none #[12,19] = some true := by decide
theorem extra_owner : run 0 8 8 2 0 (some 13) #[12,17] = some false := by decide
theorem extra_value : run 0 8 12 6 0 (some 13) #[12,17] = some false := by decide
theorem wrong_mode : run 1 8 0 0 0 (some 13) #[12,17] = some false := by decide
theorem wrong_root : run 0 9 0 0 0 (some 13) #[12,17] = some false := by decide
theorem wrong_class : run 0 8 0 0 1 (some 12) #[12,17] = some false := by decide
theorem unknown_resource : run 0 8 0 0 0 (some 13) #[12,19] = some false := by decide
#print axioms pair_second
#print axioms pair_wrong_field
#print axioms pair_wildcard
#print axioms sequence_read
#print axioms atomic_load
#print axioms atomic_fetch_add
#print axioms extra_owner
#print axioms extra_value
#print axioms wrong_mode
#print axioms wrong_root
#print axioms wrong_class
#print axioms unknown_resource
end WorkerResourceControls

