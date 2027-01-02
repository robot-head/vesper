import ComponentNameExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

-- The two pure scans stop on their first positive test. For named this
-- means a mismatch; for contains it means a matching symbol.
inductive First (test : UInt64 → Prop) (bound : UInt64) : UInt64 → Nat → Bool → Prop
  | done (j : UInt64) (h : ¬ j < bound) : First test bound j 0 false
  | hit (j : UInt64) (h : j < bound) (yes : test j) : First test bound j 0 true
  | skip (j : UInt64) (n : Nat) (found : Bool) (h : j < bound) (no : ¬ test j)
      (tail : First test bound (j+1) n found) : First test bound j (n+1) found

def nameMismatch (data label : Array UInt8) (range : Cursor) (j : UInt64) : Prop :=
  data[(range.pos+j).toNat]? ≠ label[j.toNat]?
def hasSymbol (sequence : Array UInt64) (symbol : UInt64) (j : UInt64) : Prop :=
  sequence[j.toNat]? = some symbol

theorem name_scan (data label : Array UInt8) (range : Cursor) (bound j : UInt64)
    (n : Nat) (found : Bool) (plan : First (nameMismatch data label range) bound j n found) (fuel : Nat) :
    «$block_named_5$fuel» (m:=Option) (fuel+5*n+3) j bound label data range = some (!found) := by
  induction plan with
  | done j h =>
    rw [«$block_named_5$fuel»]
    simp [h]
  | hit j h yes =>
    rw [«$block_named_5$fuel»]
    simp [nameMismatch] at yes
    simp [h, «$block_named_6$fuel», yes]
  | skip j n found h no tail ih =>
    have hf : fuel+5*(n+1)+3 = (fuel+5*n+3)+5 := by omega
    rw [hf, «$block_named_5$fuel»]
    simp [nameMismatch] at no
    simp [h, «$block_named_6$fuel», no, «$block_named_9$fuel»,
      «$block_named_10$fuel», «$block_named_12$fuel»,ih]

theorem contains_scan (sequence : Array UInt64) (symbol bound j : UInt64)
    (n : Nat) (found : Bool) (plan : First (hasSymbol sequence symbol) bound j n found) (fuel : Nat) :
    «$block_contains_1$fuel» (m:=Option) (fuel+5*n+3) j bound sequence symbol = some found := by
  induction plan with
  | done j h =>
    rw [«$block_contains_1$fuel»]
    simp [h]
  | hit j h yes =>
    rw [«$block_contains_1$fuel»]
    simp [hasSymbol] at yes
    simp [h, «$block_contains_2$fuel»,yes]
  | skip j n found h no tail ih =>
    have hf : fuel+5*(n+1)+3 = (fuel+5*n+3)+5 := by omega
    rw [hf, «$block_contains_1$fuel»]
    simp [hasSymbol] at no
    simp [h, «$block_contains_2$fuel»,no, «$block_contains_5$fuel»,
      «$block_contains_6$fuel», «$block_contains_8$fuel»,ih]

theorem name_wrong_length (data : Array UInt8) (range : Cursor) (text : String)
    (h : range.end-range.pos ≠ text.toUTF8.data.size.toUInt64) (fuel : Nat) :
    «named$fuel» (m:=Option) (fuel+3) data range text = some false := by
  rw [«named$fuel»,«$block_named_0$fuel»]
  simp at h
  simp [h]

theorem name_entry (data : Array UInt8) (range : Cursor) (text : String)
    (h : range.end-range.pos = text.toUTF8.data.size.toUInt64)
    (n : Nat) (found : Bool)
    (plan : First (nameMismatch data text.toUTF8.data range) text.toUTF8.data.size.toUInt64 0 n found) (fuel : Nat) :
    «named$fuel» (m:=Option) (fuel+5*n+7) data range text = some (!found) := by
  rw [«named$fuel»,«$block_named_0$fuel»]
  simp at h
  simp [h]
  simpa using name_scan data text.toUTF8.data range _ 0 n found plan fuel

theorem contains_entry (seq : Array UInt64) (symbol : UInt64) (n : Nat) (found : Bool)
    (plan : First (hasSymbol seq symbol) seq.size.toUInt64 0 n found) (fuel : Nat) :
    «contains$fuel» (m:=Option) (fuel+5*n+5) seq symbol = some found := by
  rw [«contains$fuel»,«$block_contains_0$fuel»]
  exact contains_scan seq symbol _ 0 n found plan fuel

theorem next_word (j bound : UInt64) (h : j < bound) : (j+1).toNat=j.toNat+1 := by
  have hb := UInt64.toNat_lt bound
  change j.toNat < bound.toNat at h
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

theorem first_exists (test : UInt64 → Prop) (bound j : UInt64) :
    ∃ n found, First test bound j n found := by
  classical
  by_cases h : j < bound
  · by_cases yes : test j
    · exact ⟨0,true,First.hit j h yes⟩
    · obtain ⟨n,b,p⟩ := first_exists test bound (j+1)
      exact ⟨n+1,b,First.skip j n b h yes p⟩
  · exact ⟨0,false,First.done j h⟩
termination_by bound.toNat-j.toNat
decreasing_by
  rw [next_word j bound h]
  change j.toNat < bound.toNat at h
  omega

theorem first_meaning (test : UInt64 → Prop) (bound j : UInt64) (n : Nat) (found : Bool)
    (plan : First test bound j n found) :
    found = true ↔ ∃ k : UInt64, j.toNat ≤ k.toNat ∧ k < bound ∧ test k := by
  induction plan with
  | done j h =>
    constructor
    · intro z; contradiction
    · rintro ⟨k,hk,hkb,_⟩
      change ¬ j.toNat < bound.toNat at h
      change k.toNat < bound.toNat at hkb
      omega
  | hit j h yes =>
    constructor
    · intro _; exact ⟨j,Nat.le_refl _,h,yes⟩
    · intro _; rfl
  | skip j n found h no tail ih =>
    have next := next_word j bound h
    rw [ih]
    constructor
    · rintro ⟨k,hk,hkb,yes⟩
      exact ⟨k,by omega,hkb,yes⟩
    · rintro ⟨k,hk,hkb,yes⟩
      by_cases same : k.toNat=j.toNat
      · have eq : k=j := UInt64.toNat_inj.mp same
        exact False.elim (no (eq ▸ yes))
      · exact ⟨k,by omega,hkb,yes⟩

theorem contains_exact (seq : Array UInt64) (symbol : UInt64) (fuel : Nat) :
    ∃ n found, «contains$fuel» (m:=Option) (fuel+5*n+5) seq symbol = some found ∧
      (found=true ↔ ∃ k : UInt64, k < seq.size.toUInt64 ∧ seq[k.toNat]?=some symbol) := by
  obtain ⟨n,b,plan⟩ := first_exists (hasSymbol seq symbol) seq.size.toUInt64 0
  exact ⟨n,b,contains_entry seq symbol n b plan fuel,by simpa [hasSymbol] using first_meaning (hasSymbol seq symbol) seq.size.toUInt64 0 n b plan⟩

theorem named_exact (data : Array UInt8) (range : Cursor) (text : String)
    (h : range.end-range.pos = text.toUTF8.data.size.toUInt64) (fuel : Nat) :
    ∃ n ok, «named$fuel» (m:=Option) (fuel+5*n+7) data range text = some ok ∧
      (ok=true ↔ ∀ k : UInt64, k < text.toUTF8.data.size.toUInt64 →
         data[(range.pos+k).toNat]? = text.toUTF8.data[k.toNat]?) := by
  obtain ⟨n,b,plan⟩ := first_exists (nameMismatch data text.toUTF8.data range) text.toUTF8.data.size.toUInt64 0
  refine ⟨n,!b,name_entry data range text h n b plan fuel,?_⟩
  have semantics := first_meaning (nameMismatch data text.toUTF8.data range) text.toUTF8.data.size.toUInt64 0 n b plan
  cases b <;> simp [nameMismatch] at semantics ⊢
  · exact semantics
  · exact semantics

def SignatureSpec (symbol : UInt64) (t : Vesper.«Type») : Bool :=
  t.kind == 64 &&
    (if symbol == 1 then t.input == 121 && t.output == 105
     else if symbol == 2 then t.input == 104 && t.output == 121
     else if symbol == 3 || symbol == 4 then t.input == 104 && t.output == 119
     else if symbol == 5 then t.input == 119 && t.output == 127
     else if symbol == 6 then t.input == 105 && t.output == 121
     else symbol == 7 && t.input == 119 && t.output == 122)

theorem conforms_exact (symbol : UInt64) (t : Vesper.«Type») :
    «conforms» symbol t = SignatureSpec symbol t := by
  by_cases hk : t.kind = 64
  · by_cases h1 : symbol = 1
    · by_cases hi : t.input = 121 <;> simp [«conforms»,SignatureSpec,hk,h1,hi]
    · by_cases h2 : symbol = 2
      · by_cases hi : t.input = 104 <;> simp [«conforms»,SignatureSpec,hk,h1,h2,hi]
      · by_cases h3 : symbol = 3
        · by_cases hi : t.input = 104 <;> simp [«conforms»,SignatureSpec,hk,h1,h2,h3,hi]
        · by_cases h4 : symbol = 4
          · by_cases hi : t.input = 104 <;> simp [«conforms»,SignatureSpec,hk,h1,h2,h3,h4,hi]
          · by_cases h5 : symbol = 5
            · by_cases hi : t.input = 119 <;> simp [«conforms»,SignatureSpec,hk,h1,h2,h3,h4,h5,hi]
            · by_cases h6 : symbol = 6
              · by_cases hi : t.input = 105 <;> simp [«conforms»,SignatureSpec,hk,h1,h2,h3,h4,h5,h6,hi]
              · by_cases h7 : symbol = 7 <;> by_cases hi : t.input = 119 <;>
                  simp [«conforms»,SignatureSpec,hk,h1,h2,h3,h4,h5,h6,h7,hi]
  · simp [«conforms»,SignatureSpec,hk]

-- The ordinary emitted selector calls opaque pure named definitions.
-- This theorem is a decision formula over those actual observations;
-- it does not equate the opaque definitions to their fuel variants.
def HostSpec (ctor tag lend raw unlend consume peek : Bool) : Except UInt64 UInt64 :=
  if ctor then .ok 1 else if tag then .ok 2 else if lend then .ok 3 else
  if raw then .ok 4 else if unlend then .ok 5 else if consume then .ok 6 else
  if peek then .ok 7 else .error 2

theorem host_selector (data : Array UInt8) (range : Cursor) :
    «matches_host» (m:=Except UInt64) data range =
      HostSpec («named» data range "[constructor]blob") («named» data range "[method]blob.tag")
      («named» data range "[method]blob.lend") («named» data range "[method]blob.raw")
      («named» data range "unlend") («named» data range "consume") («named» data range "peek-raw") := by
  unfold «matches_host» HostSpec
  split <;> simp_all [Pure.pure, Except.pure, Effect_Fail.raise, MonadExcept.throw, Except.bind, Functor.map, Except.map]
  all_goals repeat' (split <;> simp_all [Pure.pure, Except.pure, Effect_Fail.raise, MonadExcept.throw, Except.bind, Functor.map, Except.map])
  all_goals rfl

theorem named_bounded (data : Array UInt8) (range : Cursor) (text : String)
    (ordered : range.pos ≤ range.end)
    (sized : range.end.toNat-range.pos.toNat = text.toUTF8.data.size)
    (bounded : range.end.toNat ≤ data.size) (fuel : Nat) :
    ∃ n ok, «named$fuel» (m:=Option) (fuel+5*n+7) data range text = some ok ∧
      (ok=true ↔ ∀ j : Nat, j < text.toUTF8.data.size →
        data[range.pos.toNat+j]? = text.toUTF8.data[j]?) := by
  have hend := UInt64.toNat_lt range.end
  have hlen : text.toUTF8.data.size < 2^64 := by omega
  have hword : range.end-range.pos = text.toUTF8.data.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ ordered,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hlen,sized]
  obtain ⟨n,ok,run,meaning⟩ := named_exact data range text hword fuel
  refine ⟨n,ok,run,?_⟩
  rw [meaning]
  constructor
  · intro all j hj
    let k := UInt64.ofNat j
    have hk : k.toNat=j := by simp [k,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : j < 2^64)]
    have hb : k < text.toUTF8.data.size.toUInt64 := by
      change k.toNat < (UInt64.ofNat text.toUTF8.data.size).toNat
      rw [hk,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hlen]
      exact hj
    have hi := all k hb
    rw [UInt64.toNat_add,hk,Nat.mod_eq_of_lt (by omega : range.pos.toNat+j < 2^64)] at hi
    exact hi
  · intro all k hb
    change k.toNat < (UInt64.ofNat text.toUTF8.data.size).toNat at hb
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hlen] at hb
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega : range.pos.toNat+k.toNat < 2^64)]
    exact all _ hb

#print axioms name_scan
#print axioms contains_scan
#print axioms name_wrong_length
#print axioms name_entry
#print axioms contains_entry
#print axioms next_word
#print axioms first_exists
#print axioms first_meaning
#print axioms contains_exact
#print axioms named_exact
#print axioms conforms_exact
#print axioms host_selector
#print axioms named_bounded
