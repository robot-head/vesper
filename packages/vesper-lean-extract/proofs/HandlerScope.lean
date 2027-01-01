import HandlerScopeExtract
open Vesper
namespace HandlerScope
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def lastMatch (keyOf : α → UInt32) (table : Array α) (key : UInt32) : Nat → Option α
  | 0 => none
  | n+1 =>
    match table[n]? with
    | some e => if keyOf e == key then some e else lastMatch keyOf table key n
    | none => lastMatch keyOf table key n

theorem indexNat (n : Nat) (h : n < 2^64) : (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem decIndex (n : Nat) (_h : n+1 < 2^64) : UInt64.ofNat (n+1)-1=UInt64.ofNat n := by
  rw [UInt64.ofNat_add]
  change UInt64.ofNat n + 1 - 1 = UInt64.ofNat n
  exact UInt64.add_sub_cancel _ _

theorem cap_scan (n extra : Nat) (g : G) (table : Array Cap) (key : UInt32)
    (hbound : n < 2^64) :
    Vesper.«$block_G::cap_in_1$fuel» (m:=Option) (extra+3+8*n) (UInt64.ofNat n) key g table =
      some ((lastMatch Cap.key table key n).getD no_cap) := by
  induction n generalizing extra with
  | zero =>
    simp [Vesper.«$block_G::cap_in_1$fuel», Vesper.«$block_G::cap_in_3$fuel»,lastMatch]
  | succ n ih =>
    have hn : n < 2^64 := by omega
    have hne : (UInt64.ofNat (n+1) == 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have he : UInt64.ofNat (n+1) = 0 := beq_iff_eq.mp h
      have hp := congrArg UInt64.toNat he
      rw [indexNat _ hbound] at hp
      simp at hp
    rw [show extra+3+8*(n+1) = (extra+3+8*n)+8 by omega]
    rw [Vesper.«$block_G::cap_in_1$fuel»]
    simp only [hne,Bool.false_eq_true,ite_false,
      Vesper.«$block_G::cap_in_4$fuel»,Vesper.«$block_G::cap_in_5$fuel»,decIndex n hbound,indexNat n hn]
    rw [lastMatch]
    cases hE : table[n]? with
    | none =>
      simp only [hE,Vesper.«$block_G::cap_in_9$fuel»,Vesper.«$block_G::cap_in_7$fuel»]
      rw [show extra+3+8*n+3 = (extra+3)+3+8*n by omega]
      exact ih _ hn
    | some e =>
      cases hK : (e.key == key) <;>
        simp only [hE,hK,Bool.false_eq_true,ite_false,ite_true,
        Vesper.«$block_G::cap_in_8$fuel»,Vesper.«$block_G::cap_in_10$fuel»,
        Vesper.«$block_G::cap_in_11$fuel»,Vesper.«$block_G::cap_in_12$fuel»,Vesper.«$block_G::cap_in_7$fuel»,
        Option.getD] <;> try rfl
      rw [show extra+3+8*n+1 = (extra+1)+3+8*n by omega]
      exact ih _ hn

def noCont : Resumption := ⟨4294967295,0,0,false,0,0,0,0,0,4294967295⟩

theorem cont_scan (n extra : Nat) (g : G) (key : UInt32)
    (hbound : n < 2^64) :
    Vesper.«$block_G::cont_1$fuel» (m:=Option) (extra+3+8*n) (UInt64.ofNat n) key g =
      some ((lastMatch Resumption.key g.conts key n).getD noCont) := by
  induction n generalizing extra with
  | zero =>
    simp [Vesper.«$block_G::cont_1$fuel», Vesper.«$block_G::cont_3$fuel»,lastMatch,noCont]
  | succ n ih =>
    have hn : n < 2^64 := by omega
    have hne : (UInt64.ofNat (n+1) == 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have he : UInt64.ofNat (n+1) = 0 := beq_iff_eq.mp h
      have hp := congrArg UInt64.toNat he
      rw [indexNat _ hbound] at hp
      simp at hp
    rw [show extra+3+8*(n+1) = (extra+3+8*n)+8 by omega]
    rw [Vesper.«$block_G::cont_1$fuel»]
    simp only [hne,Bool.false_eq_true,ite_false,
      Vesper.«$block_G::cont_4$fuel»,Vesper.«$block_G::cont_5$fuel»,decIndex n hbound,indexNat n hn]
    rw [lastMatch]
    cases hE : g.conts[n]? with
    | none =>
      simp only [hE,Vesper.«$block_G::cont_9$fuel»,Vesper.«$block_G::cont_7$fuel»]
      rw [show extra+3+8*n+3 = (extra+3)+3+8*n by omega]
      exact ih _ hn
    | some e =>
      cases hK : (e.key == key) <;>
        simp only [hE,hK,Bool.false_eq_true,ite_false,ite_true,
        Vesper.«$block_G::cont_8$fuel»,Vesper.«$block_G::cont_10$fuel»,
        Vesper.«$block_G::cont_11$fuel»,Vesper.«$block_G::cont_12$fuel»,Vesper.«$block_G::cont_7$fuel»,
        Option.getD] <;> try rfl
      rw [show extra+3+8*n+1 = (extra+1)+3+8*n by omega]
      exact ih _ hn

theorem cap_entry (extra : Nat) (g : G) (table : Array Cap) (key : UInt32)
    (hbound : table.size < 2^64) :
    Vesper.«G::cap_in$fuel» (m:=Option) (extra+5+8*table.size) g table key =
      some ((lastMatch Cap.key table key table.size).getD no_cap) := by
  rw [show extra+5+8*table.size = (extra+3+8*table.size)+2 by omega]
  rw [Vesper.«G::cap_in$fuel», Vesper.«$block_G::cap_in_0$fuel»]
  exact cap_scan _ _ _ _ _ hbound

theorem labeled_entry (extra : Nat) (g : G) (key : UInt32) (hbound : g.caps.size < 2^64) :
    Vesper.«G::cap$fuel» (m:=Option) (extra+6+8*g.caps.size) g key =
      some ((lastMatch Cap.key g.caps key g.caps.size).getD no_cap) := by
  rw [show extra+6+8*g.caps.size = (extra+5+8*g.caps.size)+1 by omega]
  rw [Vesper.«G::cap$fuel»]
  dsimp
  rw [cap_entry _ _ _ _ hbound]
  rfl

theorem unlabeled_entry (extra : Nat) (g : G) (key : UInt32) (hbound : g.unlabeled.size < 2^64) :
    Vesper.«G::unlabeled_cap$fuel» (m:=Option) (extra+6+8*g.unlabeled.size) g key =
      some ((lastMatch Cap.key g.unlabeled key g.unlabeled.size).getD no_cap) := by
  rw [show extra+6+8*g.unlabeled.size = (extra+5+8*g.unlabeled.size)+1 by omega]
  rw [Vesper.«G::unlabeled_cap$fuel»]
  dsimp
  rw [cap_entry _ _ _ _ hbound]
  rfl

theorem cont_entry (extra : Nat) (g : G) (key : UInt32) (hbound : g.conts.size < 2^64) :
    Vesper.«G::cont$fuel» (m:=Option) (extra+5+8*g.conts.size) g key =
      some ((lastMatch Resumption.key g.conts key g.conts.size).getD noCont) := by
  rw [show extra+5+8*g.conts.size = (extra+3+8*g.conts.size)+2 by omega]
  rw [Vesper.«G::cont$fuel», Vesper.«$block_G::cont_0$fuel»]
  exact cont_scan _ _ _ _ hbound

def hasKey (keyOf : α → UInt32) (table : Array α) (key : UInt32) (i : Nat) : Prop :=
  ∃ e, table[i]? = some e ∧ keyOf e = key

theorem last_none (keyOf : α → UInt32) (table : Array α) (key : UInt32) (n : Nat) :
    lastMatch keyOf table key n = none ↔ ∀ i, i < n → ¬hasKey keyOf table key i := by
  induction n with
  | zero => simp [lastMatch]
  | succ n ih =>
    have step : (∀ i, i < n+1 → ¬hasKey keyOf table key i) ↔
        (∀ i, i < n → ¬hasKey keyOf table key i) ∧ ¬hasKey keyOf table key n := by
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega),h n (by omega)⟩
      · intro ⟨h,hn⟩ i hi
        by_cases hEq : i=n
        · simpa [hEq] using hn
        · exact h i (by omega)
    rw [step,← ih,lastMatch]
    cases hE : table[n]? with
    | none => simp [hE,hasKey]
    | some e => by_cases hK : keyOf e = key <;> simp [hE,hK,hasKey]

theorem last_some (keyOf : α → UInt32) (table : Array α) (key : UInt32) (n : Nat) (e : α) :
    lastMatch keyOf table key n = some e ↔
      ∃ i, i < n ∧ table[i]? = some e ∧ keyOf e = key ∧
        ∀ j, i < j → j < n → ¬hasKey keyOf table key j := by
  induction n with
  | zero => simp [lastMatch]
  | succ n ih =>
    rw [lastMatch]
    cases hE : table[n]? with
    | none =>
      simp only
      rw [ih]
      constructor
      · rintro ⟨i,hi,hrow,hkey,higher⟩
        refine ⟨i,by omega,hrow,hkey,?_⟩
        intro j hij hj
        by_cases hEq : j=n
        · simp [hEq,hasKey,hE]
        · exact higher j hij (by omega)
      · rintro ⟨i,hi,hrow,hkey,higher⟩
        have hne : i ≠ n := by intro eq; subst i; rw [hE] at hrow; contradiction
        exact ⟨i,by omega,hrow,hkey,fun j hij hj => higher j hij (by omega)⟩
    | some found =>
      by_cases hK : keyOf found = key
      · simp only [hK,beq_self_eq_true,ite_true,Option.some.injEq]
        constructor
        · intro hEq; subst found
          exact ⟨n,by omega,hE,hK,fun j hij hj => by omega⟩
        · rintro ⟨i,hi,hrow,hkey,higher⟩
          have hEq : i=n := by
            by_cases hh : i=n
            · exact hh
            · exact False.elim (higher n (by omega) (by omega) ⟨found,hE,hK⟩)
          subst i
          exact Option.some.inj (hE.symm.trans hrow)
      · simp only [beq_iff_eq,hK,ite_false]
        rw [ih]
        have hn : ¬hasKey keyOf table key n := by simp [hasKey,hE,hK]
        constructor
        · rintro ⟨i,hi,hrow,hkey,higher⟩
          refine ⟨i,by omega,hrow,hkey,?_⟩
          intro j hij hj
          by_cases hEq : j=n
          · simpa [hEq] using hn
          · exact higher j hij (by omega)
        · rintro ⟨i,hi,hrow,hkey,higher⟩
          have hne : i ≠ n := by
            intro eq; subst i
            exact hn ⟨e,hrow,hkey⟩
          exact ⟨i,by omega,hrow,hkey,fun j hij hj => higher j hij (by omega)⟩

def restored (g : G) (saved : Saved) : G :=
  { g with
    scope := g.scope.extract 0 saved.scope_len.toNat
    current := g.current.extract 0 saved.current_len.toNat
    caps := g.caps.extract 0 saved.caps_len.toNat
    unlabeled := g.unlabeled.extract 0 saved.unlabeled_len.toNat
    conts := g.conts.extract 0 saved.conts_len.toNat
    context := saved.context
    body_layers := g.body_layers.extract 0 saved.bl_len.toNat
    bl_start := saved.bl_start
    closures := saved.closures
    clause_aliases := g.clause_aliases.extract 0 saved.ca_len.toNat
    ca_start := saved.ca_start
    alias_written := saved.alias_written
    monad := saved.monad
    monad_id := saved.monad_id
    own_sync := saved.own_sync
    own_sync_start := saved.own_sync_start
    own_sync_count := saved.own_sync_count }

theorem restore_exact (g : G) (saved : Saved) :
    Vesper.«G::restore» g saved = ((),restored g saved) := by rfl

def savedModel (g : G) : Saved :=
  ⟨g.scope.size.toUInt64,g.current.size.toUInt64,g.caps.size.toUInt64,
    g.unlabeled.size.toUInt64,g.conts.size.toUInt64,g.context,
    g.body_layers.size.toUInt64,g.bl_start,g.closures,g.clause_aliases.size.toUInt64,
    g.ca_start,g.alias_written,g.monad,g.monad_id,g.own_sync,g.own_sync_start,g.own_sync_count⟩

theorem save_exact (g : G) : Vesper.«G::save» g = savedModel g := by rfl

def prefixState (outer inner : G) : Prop :=
  inner.scope.extract 0 outer.scope.size = outer.scope ∧
  inner.current.extract 0 outer.current.size = outer.current ∧
  inner.caps.extract 0 outer.caps.size = outer.caps ∧
  inner.unlabeled.extract 0 outer.unlabeled.size = outer.unlabeled ∧
  inner.conts.extract 0 outer.conts.size = outer.conts ∧
  inner.body_layers.extract 0 outer.body_layers.size = outer.body_layers ∧
  inner.clause_aliases.extract 0 outer.clause_aliases.size = outer.clause_aliases

def bounded (g : G) : Prop :=
  g.scope.size < 2^64 ∧ g.current.size < 2^64 ∧ g.caps.size < 2^64 ∧
  g.unlabeled.size < 2^64 ∧ g.conts.size < 2^64 ∧ g.body_layers.size < 2^64 ∧
  g.clause_aliases.size < 2^64

theorem restore_prefix (outer inner : G) (hp : prefixState outer inner) (hb : bounded outer) :
    (Vesper.«G::restore» inner (Vesper.«G::save» outer)).2 =
      {outer with next_context := inner.next_context} := by
  rcases hp with ⟨hs,hc,hk,hu,ht,hbl,hca⟩
  rcases hb with ⟨bs,bc,bk,bu,bt,bbl,bca⟩
  rw [restore_exact,save_exact]
  simp only [restored,savedModel,Prod.snd,Nat.toUInt64,indexNat _ bs,indexNat _ bc,indexNat _ bk,
    indexNat _ bu,indexNat _ bt,indexNat _ bbl,indexNat _ bca,hs,hc,hk,hu,ht,hbl,hca]

theorem enter_exact (g : G) :
    Vesper.«G::enter_clause» g = ((),{g with
      context := g.next_context
      next_context := g.next_context+1
      own_sync := false
      bl_start := g.body_layers.size.toUInt64
      ca_start := g.clause_aliases.size.toUInt64
      alias_written := false}) := by rfl

theorem entered_clause_has_no_alias (g : G) :
    Vesper.«G::has_clause_aliases» (Vesper.«G::enter_clause» g).2 = false := by
  rw [enter_exact]
  simp [Vesper.«G::has_clause_aliases»]

theorem cap_after_restore (extra : Nat) (outer inner : G) (key : UInt32)
    (hp : prefixState outer inner) (hb : bounded outer) :
    Vesper.«G::cap$fuel» (m:=Option) (extra+6+8*outer.caps.size)
      (Vesper.«G::restore» inner (Vesper.«G::save» outer)).2 key =
    Vesper.«G::cap$fuel» (m:=Option) (extra+6+8*outer.caps.size) outer key := by
  rw [restore_prefix _ _ hp hb]
  have h := hb.2.2.1
  rw [labeled_entry extra outer key h, labeled_entry extra {outer with next_context := inner.next_context} key h]

theorem unlabeled_after_restore (extra : Nat) (outer inner : G) (key : UInt32)
    (hp : prefixState outer inner) (hb : bounded outer) :
    Vesper.«G::unlabeled_cap$fuel» (m:=Option) (extra+6+8*outer.unlabeled.size)
      (Vesper.«G::restore» inner (Vesper.«G::save» outer)).2 key =
    Vesper.«G::unlabeled_cap$fuel» (m:=Option) (extra+6+8*outer.unlabeled.size) outer key := by
  rw [restore_prefix _ _ hp hb]
  have h := hb.2.2.2.1
  rw [unlabeled_entry extra outer key h, unlabeled_entry extra {outer with next_context := inner.next_context} key h]

theorem cont_after_restore (extra : Nat) (outer inner : G) (key : UInt32)
    (hp : prefixState outer inner) (hb : bounded outer) :
    Vesper.«G::cont$fuel» (m:=Option) (extra+5+8*outer.conts.size)
      (Vesper.«G::restore» inner (Vesper.«G::save» outer)).2 key =
    Vesper.«G::cont$fuel» (m:=Option) (extra+5+8*outer.conts.size) outer key := by
  rw [restore_prefix _ _ hp hb]
  have h := hb.2.2.2.2.1
  rw [cont_entry extra outer key h, cont_entry extra {outer with next_context := inner.next_context} key h]

def aliasRows (aliases : Array UInt64) (id i : UInt64) : Nat → Bool
  | 0 => false
  | n+1 => (aliases[i.toNat]? == some id) || aliasRows aliases id (i+1) n

theorem alias_scan (n extra : Nat) (g : G) (i bound id : UInt64)
    (hRange : i.toNat+n = bound.toNat) :
    Vesper.«$block_G::is_clause_alias_1$fuel» (m:=Option) (extra+3+8*n) i bound id g =
      some (aliasRows g.clause_aliases id i n) := by
  induction n generalizing i extra with
  | zero =>
    have hlt : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [Vesper.«$block_G::is_clause_alias_1$fuel», Vesper.«$block_G::is_clause_alias_3$fuel»,hlt,aliasRows]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb := bound.toNat_lt
    have hnext : (i+1).toNat+n = bound.toNat := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat+1 < 2^64)]
      omega
    rw [show extra+3+8*(n+1) = (extra+3+8*n)+8 by omega]
    rw [Vesper.«$block_G::is_clause_alias_1$fuel»]
    simp only [hlt,decide_true,ite_true,Vesper.«$block_G::is_clause_alias_2$fuel»,aliasRows]
    cases hE : g.clause_aliases[i.toNat]? with
    | none =>
      simp only [hE,Vesper.«$block_G::is_clause_alias_6$fuel»,Vesper.«$block_G::is_clause_alias_4$fuel»,Vesper.«$block_G::is_clause_alias_11$fuel»]
      rw [show extra+3+8*n+3 = (extra+3)+3+8*n by omega]
      simpa using ih (extra+3) (i+1) hnext
    | some e =>
      cases hK : (e == id) <;>
        simp only [hE,hK,Bool.false_eq_true,ite_false,ite_true,
          Vesper.«$block_G::is_clause_alias_5$fuel»,Vesper.«$block_G::is_clause_alias_7$fuel»,Vesper.«$block_G::is_clause_alias_8$fuel»,Vesper.«$block_G::is_clause_alias_9$fuel»,Vesper.«$block_G::is_clause_alias_4$fuel»,Vesper.«$block_G::is_clause_alias_11$fuel»,
          show (some e == some id) = (e == id) by rfl,hK,Bool.true_or,Bool.false_or] <;> try rfl
      rw [show extra+3+8*n+1 = (extra+1)+3+8*n by omega]
      exact ih (extra+1) (i+1) hnext

theorem alias_entry (extra n : Nat) (g : G) (id : UInt64)
    (hbound : g.clause_aliases.size < 2^64) (hRange : g.ca_start.toNat+n = g.clause_aliases.size) :
    Vesper.«G::is_clause_alias$fuel» (m:=Option) (extra+5+8*n) g id =
      some (aliasRows g.clause_aliases id g.ca_start n) := by
  rw [show extra+5+8*n = (extra+3+8*n)+2 by omega]
  rw [Vesper.«G::is_clause_alias$fuel»,Vesper.«$block_G::is_clause_alias_0$fuel»]
  apply alias_scan
  rw [show g.clause_aliases.size.toUInt64.toNat = g.clause_aliases.size by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt hbound]]
  exact hRange

theorem entered_alias_invisible (extra : Nat) (g : G) (id : UInt64)
    (h : g.clause_aliases.size < 2^64) :
    Vesper.«G::is_clause_alias$fuel» (m:=Option) (extra+5) (Vesper.«G::enter_clause» g).2 id = some false := by
  have hbound : ((Vesper.«G::enter_clause» g).2).clause_aliases.size < 2^64 := by
    rw [enter_exact]; exact h
  have hRange : ((Vesper.«G::enter_clause» g).2).ca_start.toNat+0 =
      ((Vesper.«G::enter_clause» g).2).clause_aliases.size := by
    rw [enter_exact]
    simp [Nat.toUInt64,Nat.mod_eq_of_lt h]
  simpa [aliasRows] using alias_entry extra 0 ((Vesper.«G::enter_clause» g).2) id hbound hRange

theorem latest_removed_hides (extra : Nat) (g : G) (key : UInt32) (i : Nat) (e : Cap)
    (hb : g.caps.size < 2^64) (hi : i < g.caps.size)
    (he : g.caps[i]? = some e) (hk : e.key = key) (hr : e.removed = true)
    (hl : ∀ j, i < j → j < g.caps.size → ¬hasKey Cap.key g.caps key j) :
    (Vesper.«G::cap$fuel» (m:=Option) (extra+6+8*g.caps.size) g key).map Cap.removed = some true := by
  rw [labeled_entry _ _ _ hb, (last_some Cap.key g.caps key g.caps.size e).mpr ⟨i,hi,he,hk,hl⟩]
  simp [hr]

#print axioms indexNat
#print axioms decIndex
#print axioms cap_scan
#print axioms cont_scan
#print axioms cap_entry
#print axioms labeled_entry
#print axioms unlabeled_entry
#print axioms cont_entry
#print axioms last_none
#print axioms last_some
#print axioms restore_exact
#print axioms save_exact
#print axioms restore_prefix
#print axioms enter_exact
#print axioms entered_clause_has_no_alias
#print axioms cap_after_restore
#print axioms unlabeled_after_restore
#print axioms cont_after_restore
#print axioms alias_scan
#print axioms alias_entry
#print axioms entered_alias_invisible
#print axioms latest_removed_hides
end HandlerScope

open Vesper
namespace HandlerScopeControls

def blank : G := {
  scope := #[], current := #[], monad := ⟨0,0⟩, monad_id := true,
  caps := #[], unlabeled := #[], conts := #[], context := 3, next_context := 4,
  body_layers := #[11,12], bl_start := 1, closures := 4, clause_aliases := #[21,22],
  ca_start := 1, alias_written := true, own_sync := true, own_sync_start := 7, own_sync_count := 8 }

def cap (key : UInt32) (removed : Bool) (start : UInt64) : Cap :=
  ⟨key,removed,⟨9,0,0,0,0⟩,⟨start,1⟩,2⟩
def cont (key resume : UInt32) (ctx : UInt64) : Resumption :=
  ⟨key,resume,7,true,8,ctx,2,0,0,4294967295⟩

def outer : G := { blank with
  caps := #[cap 5 false 10,cap 6 false 11]
  unlabeled := #[cap 5 false 30]
  conts := #[cont 5 9 2]
}
def inner : G := { outer with
  caps := #[cap 5 false 10,cap 6 false 11,cap 5 true 20]
  unlabeled := #[cap 5 false 30,cap 5 false 40]
  conts := #[cont 5 9 2,cont 6 10 3,cont 5 11 4]
  context := 4
  next_context := 8
  body_layers := #[11,12,13]
  clause_aliases := #[21,22,23]
  ca_start := 2
  own_sync := false
  alias_written := false
}

def restored : G := (Vesper.«G::restore» inner (Vesper.«G::save» outer)).2
def entered : G := (Vesper.«G::enter_clause» inner).2
def observeCap (v : Option Cap) := v.map (fun e => (e.key,e.removed,e.term.a))
def observeCont (v : Option Resumption) := v.map (fun e => (e.key,e.resume,e.context))

theorem latest_tombstone : observeCap (Vesper.«G::cap$fuel» (m:=Option) 100 inner 5) = some (5,true,20) := by decide
theorem other_label : observeCap (Vesper.«G::cap$fuel» (m:=Option) 100 inner 6) = some (6,false,11) := by decide
theorem missing_label : observeCap (Vesper.«G::cap$fuel» (m:=Option) 100 inner 7) = some (4294967295,true,0) := by decide
theorem unlabeled_separate : observeCap (Vesper.«G::unlabeled_cap$fuel» (m:=Option) 100 inner 5) = some (5,false,40) := by decide
theorem latest_cont : observeCont (Vesper.«G::cont$fuel» (m:=Option) 100 inner 5) = some (5,11,4) := by decide
theorem missing_cont : observeCont (Vesper.«G::cont$fuel» (m:=Option) 100 inner 7) = some (4294967295,0,0) := by decide
theorem restore_label : observeCap (Vesper.«G::cap$fuel» (m:=Option) 100 restored 5) = some (5,false,10) := by decide
theorem restore_unlabeled : observeCap (Vesper.«G::unlabeled_cap$fuel» (m:=Option) 100 restored 5) = some (5,false,30) := by decide
theorem restore_cont : observeCont (Vesper.«G::cont$fuel» (m:=Option) 100 restored 5) = some (5,9,2) := by decide
theorem restore_state : (restored.context,restored.next_context,restored.own_sync,restored.alias_written) = (3,8,true,true) := by decide
theorem old_alias : Vesper.«G::is_clause_alias$fuel» (m:=Option) 100 inner 23 = some true := by decide
theorem clause_hides : Vesper.«G::is_clause_alias$fuel» (m:=Option) 100 entered 23 = some false := by decide
theorem clause_state : (entered.context,entered.next_context,entered.own_sync,entered.alias_written) = (8,9,false,false) := by decide
#print axioms latest_tombstone
#print axioms other_label
#print axioms missing_label
#print axioms unlabeled_separate
#print axioms latest_cont
#print axioms missing_cont
#print axioms restore_label
#print axioms restore_unlabeled
#print axioms restore_cont
#print axioms restore_state
#print axioms old_alias
#print axioms clause_hides
#print axioms clause_state
end HandlerScopeControls

