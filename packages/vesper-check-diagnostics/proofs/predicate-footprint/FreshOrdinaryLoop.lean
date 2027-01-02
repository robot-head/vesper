import FreshFieldBind
namespace Vesper
set_option maxRecDepth 32000

def appendChild (p : Prover) (item : Val) (label : UInt32) : Prover :=
  {p with pending_kids:=p.pending_kids.push item, pending_labels:=p.pending_labels.push label}

-- Actual normal emitted ordinary fresh loop blocks 63→64→67→68→70.
-- The child response is supplied at precisely the fuel passed in block64.
-- The original selected type and label queries are retained, and publication
-- is not invoked at this intermediate cutpoint.
theorem fresh_ordinary_iteration (fuel : Nat) (i bound mark : UInt64)
    (ty : UInt32) (a : Ast) (depth : UInt64) (p q : Prover) (item : Val)
    (hi : i < bound)
    (child : «fresh_typed$fuel» (m:=Option) (fuel+3) a p (element_type a ty i) (depth+1) = some (item,q))
    (healthy : item.kind ≠ 5) :
    «$block_fresh_typed_63$fuel» (m:=Option) (fuel+5) i bound mark ty a depth p =
      «$block_fresh_typed_63$fuel» (m:=Option) fuel (i+1) bound mark ty a depth
        (appendChild q item (element_label a ty i)) := by
  rw [«$block_fresh_typed_63$fuel»]
  simp only [hi,decide_true,ite_true]
  rw [«$block_fresh_typed_64$fuel»]
  simp only [child,Bind.bind,Option.bind,beq_eq_false_iff_ne.mpr healthy,Bool.false_eq_true,ite_false]
  rfl

theorem fresh_ordinary_terminal_dispatch (fuel : Nat) (i bound mark : UInt64)
    (ty : UInt32) (a : Ast) (depth : UInt64) (p : Prover) (hi : ¬ i < bound) :
    «$block_fresh_typed_63$fuel» (m:=Option) (fuel+1) i bound mark ty a depth p =
      «$block_fresh_typed_65$fuel» (m:=Option) fuel mark a p := by
  rw [«$block_fresh_typed_63$fuel»]
  simp only [hi,decide_false,Bool.false_eq_true,ite_false]

theorem fresh_ordinary_failed_child_dispatch (fuel : Nat) (i bound mark : UInt64)
    (ty : UInt32) (a : Ast) (depth : UInt64) (p q : Prover) (item : Val)
    (hi : i < bound)
    (child : «fresh_typed$fuel» (m:=Option) fuel a p (element_type a ty i) (depth+1) = some (item,q))
    (failed : item.kind = 5) :
    «$block_fresh_typed_63$fuel» (m:=Option) (fuel+2) i bound mark ty a depth p =
      «$block_fresh_typed_66$fuel» (m:=Option) fuel mark a q := by
  rw [«$block_fresh_typed_63$fuel»]
  simp only [hi,decide_true,ite_true]
  rw [«$block_fresh_typed_64$fuel»]
  simp only [child,Bind.bind,Option.bind,failed,beq_self_eq_true,ite_true]

theorem append_child_custody (p : Prover) (item : Val) (label : UInt32) :
    FreshCustody p (appendChild p item label) := by
  simp [FreshCustody,appendChild]

def ArenaPrefix (p q : Prover) : Prop :=
  (∃ w : Array UInt64, q.wires=p.wires++w) ∧
  (∃ k : Array Val, q.kids=p.kids++k) ∧
  (∃ l : Array UInt32, q.labels=p.labels++l)

theorem arena_prefix_refl (p : Prover) : ArenaPrefix p p := by
  exact ⟨⟨#[],by simp⟩,⟨#[],by simp⟩,⟨#[],by simp⟩⟩

theorem arena_prefix_trans {p q r : Prover} (h : ArenaPrefix p q) (h' : ArenaPrefix q r) :
    ArenaPrefix p r := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩⟩ := h
  obtain ⟨⟨w',hw'⟩,⟨k',hk'⟩,⟨l',hl'⟩⟩ := h'
  exact ⟨⟨w++w',by rw [hw',hw,Array.append_assoc]⟩,
    ⟨k++k',by rw [hk',hk,Array.append_assoc]⟩,⟨l++l',by rw [hl',hl,Array.append_assoc]⟩⟩

theorem init_to_arena {p q : Prover} (h : InitPrefix p q) : ArenaPrefix p q :=
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem append_child_arena (p : Prover) (item : Val) (label : UInt32) :
    ArenaPrefix p (appendChild p item label) := by
  exact arena_prefix_refl p

-- Admitted actual ordinary loop schedule. Child response/pool invariants are
-- explicit here; a later recursion induction discharges them for supported
-- eligible child schedules. The outer terminal publication is separate.
inductive OrdinaryRowsTrace (a : Ast) (ty : UInt32) (depth bound mark : UInt64) :
    Nat → UInt64 → Prover → Nat → UInt64 → Prover → List Val → List UInt32 → Prop
| done {fuel i p} :
    OrdinaryRowsTrace a ty depth bound mark fuel i p fuel i p [] []
| next {fuel i p q tail j final ks ls} (item : Val) :
    i < bound →
    «fresh_typed$fuel» (m:=Option) (fuel+3) a p (element_type a ty i) (depth+1)=some (item,q) →
    item.kind≠5 →
    InitPrefix p q → FreshCustody p q →
    OrdinaryRowsTrace a ty depth bound mark fuel (i+1)
      (appendChild q item (element_label a ty i)) tail j final ks ls →
    OrdinaryRowsTrace a ty depth bound mark (fuel+5) i p tail j final
      (item::ks) (element_label a ty i::ls)

theorem ordinary_rows_replay {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls) :
    «$block_fresh_typed_63$fuel» (m:=Option) fuel i bound mark ty a depth p =
      «$block_fresh_typed_63$fuel» (m:=Option) tail j bound mark ty a depth final := by
  induction trace with
  | done => rfl
  | next item hi child healthy pref cust tail ih =>
      rw [fresh_ordinary_iteration _ _ _ _ _ _ _ _ _ item hi child healthy,ih]

theorem ordinary_rows_custody_prefix {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls) :
    FreshCustody p final ∧ ArenaPrefix p final := by
  induction trace with
  | done => exact ⟨fresh_custody_refl _,arena_prefix_refl _⟩
  | next item hi child healthy pref cust tail ih =>
      exact ⟨fresh_custody_trans (fresh_custody_trans cust (append_child_custody _ _ _)) ih.1,
        arena_prefix_trans (arena_prefix_trans (init_to_arena pref) (append_child_arena _ _ _)) ih.2⟩

theorem ordinary_rows_pending_order {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls) :
    final.pending_kids.toList = p.pending_kids.toList ++ ks ∧
      final.pending_labels.toList = p.pending_labels.toList ++ ls := by
  induction trace with
  | done => simp
  | next item hi child healthy pref cust tail ih =>
      obtain ⟨_,_,_,pk,pl⟩ := pref
      constructor
      · rw [ih.1]
        simp [appendChild,pk,List.append_assoc]
      · rw [ih.2]
        simp [appendChild,pl,List.append_assoc]

end Vesper
#print axioms Vesper.fresh_ordinary_iteration
#print axioms Vesper.fresh_ordinary_terminal_dispatch
#print axioms Vesper.fresh_ordinary_failed_child_dispatch
#print axioms Vesper.append_child_custody
#print axioms Vesper.arena_prefix_refl
#print axioms Vesper.arena_prefix_trans
#print axioms Vesper.init_to_arena
#print axioms Vesper.append_child_arena
#print axioms Vesper.ordinary_rows_replay
#print axioms Vesper.ordinary_rows_custody_prefix
#print axioms Vesper.ordinary_rows_pending_order
