import TupleDebtExtract
open Vesper
namespace TupleDebtProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

noncomputable abbrev disc (k : Nat) (a : Ast) (id : UInt32) :=
  «discards$fuel» (m := Option) k a id
noncomputable abbrev part (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id v ty : UInt32) (dropped : Bool) :=
  «linear_part$fuel» (m := Option) k a g s id v ty dropped
noncomputable abbrev dropDecision (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id v ty : UInt32) :=
  «drops_linear$fuel» (m := Option) k a g s id v ty

theorem disc_leaf (k : Nat) (a : Ast) (id : UInt32)
    (h : (pat_at a id).kind ≠ 4) :
    disc (k+4) a id = some ((pat_at a id).kind == 1) := by
  simp [disc, «discards$fuel», «$block_discards_0$fuel», «$block_discards_2$fuel», «$block_discards_3$fuel», h]

theorem part_leaf (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id v ty : UInt32) (dropped : Bool) (h : (pat_at a id).kind ≠ 4) :
    part (k+5) a g s id v ty dropped =
      some ((((pat_at a id).kind == 1) == dropped) && may_be_linear a g s v ty) := by
  unfold part «linear_part$fuel»
  simp only [«$block_linear_part_0$fuel», «$block_linear_part_1$fuel»,
    «$block_linear_part_4$fuel», «$block_linear_part_5$fuel», «$block_linear_part_6$fuel»,
    beq_iff_eq, h, ite_false, Bool.false_eq_true]
  cases dropped <;> cases he : ((pat_at a id).kind == 1) <;> simp_all

theorem may_literal (a : Ast) (g : Array UInt64) (s : Flow) (v ty : UInt32)
    (present : v ≠ Vesper.none) (kind : (expr_at a v).kind = 1) :
    may_be_linear a g s v ty = false := by
  simp [may_be_linear, Id.run, pure, present, kind]

theorem may_local (a : Ast) (g : Array UInt64) (s : Flow) (v ty : UInt32)
    (present : v ≠ Vesper.none) (kind : (expr_at a v).kind = 2)
    (row : Local)
    (hit : s.locals[(find_local s (expr_at a v).a).toNat]? = some row) :
    may_be_linear a g s v ty = ((row.value.bits &&& 4) != 0) := by
  simp only [may_be_linear, «$block_may_be_linear_0», «$block_may_be_linear_1»,
    «$block_may_be_linear_5», «$block_may_be_linear_6», «$block_may_be_linear_8»,
    «$block_may_be_linear_12», Id.run, pure, present, kind, hit, bne_iff_ne, beq_iff_eq, ite_true, ite_false]
  rw [ite_eq_left present]
  rfl

theorem may_type (a : Ast) (g : Array UInt64) (s : Flow) (ty : UInt32)
    (present : ty ≠ Vesper.none) (clean : facts a g ty &&& 4 = 0)
    (named : (type_at a (base_type a ty)).kind = 1) :
    may_be_linear a g s Vesper.none ty = !scalar_name a (type_at a (base_type a ty)).a := by
  simp only [may_be_linear, «$block_may_be_linear_0», «$block_may_be_linear_2»,
    «$block_may_be_linear_3», «$block_may_be_linear_17», «$block_may_be_linear_18»,
    «$block_may_be_linear_20», «$block_may_be_linear_21», «$block_may_be_linear_24»,
    «$block_may_be_linear_25», Id.run, pure, present, clean, named, bne_iff_ne, beq_iff_eq, ne_eq, not_true_eq_false, ite_true, ite_false]

theorem drop_no_wild (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id v ty : UInt32) (h : disc (k+6) a id = some false) :
    dropDecision (k+8) a g s id v ty = some false := by
  simp only [dropDecision, «drops_linear$fuel», «$block_drops_linear_0$fuel»,
    «$block_drops_linear_2$fuel», «$block_drops_linear_3$fuel», ← show disc (k+6) a id =
      «discards$fuel» (m := Option) (k+6) a id from rfl, h, Bind.bind, Option.bind, pure]
  rfl

theorem drop_tuple (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id v ty : UInt32) (discarded retained : Bool)
    (hkind : (pat_at a id).kind = 4)
    (hd : disc (k+6) a id = some true)
    (hl : part (k+4) a g s id v ty true = some discarded)
    (hr : part (k+2) a g s id v ty false = some retained) :
    dropDecision (k+8) a g s id v ty = some (discarded || !retained) := by
  unfold disc at hd
  unfold part at hl hr
  cases discarded <;> cases retained <;>
    simp only [dropDecision, «drops_linear$fuel», «$block_drops_linear_0$fuel»,
      «$block_drops_linear_1$fuel», «$block_drops_linear_5$fuel»,
      «$block_drops_linear_6$fuel», «$block_drops_linear_7$fuel», «$block_drops_linear_8$fuel»,
      «$block_drops_linear_9$fuel», «$block_drops_linear_3$fuel», hd, hkind, hl, hr,
      Bind.bind, Option.bind, pure] <;> rfl

noncomputable abbrev discLoop (k : Nat) (i n : UInt64) (p : PatNode) (a : Ast) :=
  «$block_discards_4$fuel» (m := Option) k i n p a

theorem disc_stop (k : Nat) (i n : UInt64) (p : PatNode) (a : Ast)
    (h : ¬ i < n) (ht : p.kind = 4) :
    discLoop (k+3) i n p a = some false := by
  simp only [discLoop, «$block_discards_4$fuel», «$block_discards_6$fuel»,
    «$block_discards_3$fuel», h, ht, decide_false, Bool.false_eq_true, ite_false, pure]
  rfl

theorem disc_child_true (k : Nat) (i n : UInt64) (p : PatNode) (a : Ast)
    (h : i < n) (child : disc (k+3) a (list_at a p.a i) = some true) :
    discLoop (k+5) i n p a = some true := by
  unfold disc at child
  simp only [discLoop, «$block_discards_4$fuel», «$block_discards_5$fuel», «$block_discards_7$fuel»,
    h, child, decide_true, ite_true, Bind.bind, Option.bind, pure]

theorem disc_child_false (k : Nat) (i n : UInt64) (p : PatNode) (a : Ast)
    (h : i < n) (child : disc (k+3) a (list_at a p.a i) = some false) :
    discLoop (k+5) i n p a = discLoop k (i+1) n p a := by
  unfold disc at child
  simp only [discLoop, «$block_discards_4$fuel», «$block_discards_5$fuel»,
    «$block_discards_8$fuel», «$block_discards_9$fuel», «$block_discards_11$fuel»,
    h, child, decide_true, ite_true, Bind.bind, Option.bind, pure]
  rfl

theorem one_more (i n : UInt64) (h : i < n) : (i+1).toNat = i.toNat+1 := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  have hn := n.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at h
  change i.toNat+1 < 2^64
  omega

theorem disc_fold (k : Nat) (i n : UInt64) (p : PatNode) (a : Ast)
    (answers : List Bool) (h : i.toNat + answers.length = n.toNat)
    (ht : p.kind = 4)
    (children : ∀ j : UInt64, i ≤ j → j < n →
      disc (k+5*(n.toNat-j.toNat)+1) a (list_at a p.a j) =
        answers[j.toNat-i.toNat]?) :
    discLoop (k+5*answers.length+3) i n p a = some (answers.any id) := by
  induction answers generalizing i with
  | nil =>
    have eq : i = n := UInt64.toNat_inj.mp (by omega)
    subst i
    simpa using disc_stop k n n p a (UInt64.lt_irrefl _) ht
  | cons b bs ih =>
    have more : i < n := UInt64.lt_iff_toNat_lt.mpr (by simp at h; omega)
    have next := one_more i n more
    have inext : i ≤ i+1 := UInt64.le_iff_toNat_le.mpr (by omega)
    have hc := children i (UInt64.le_refl _) more
    have hc' : disc ((k+5*bs.length+3)+3) a (list_at a p.a i) = some b := by
      simpa [show (k+5*bs.length+3)+3 = k+5*(n.toNat-i.toNat)+1 from by
        simp at h; omega] using hc
    rw [List.length_cons, show k+5*(bs.length+1)+3 = (k+5*bs.length+3)+5 from by omega]
    cases b
    · rw [disc_child_false _ _ _ _ _ more hc']
      apply ih (i+1) (by simp at h; omega)
      intro j hj hlt
      have hh := children j (UInt64.le_trans inext hj) hlt
      have jge : i.toNat+1 ≤ j.toNat := by
        rw [← next]
        exact UInt64.le_iff_toNat_le.mp hj
      have eq : j.toNat-i.toNat = (j.toNat-(i+1).toNat)+1 := by omega
      simpa [eq] using hh
    · exact disc_child_true _ _ _ _ _ more hc'

noncomputable abbrev exprLoop (k : Nat) (i n : UInt64) (t : ExprNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) :=
  «$block_linear_part_17$fuel» (m := Option) k i n t p a d g s

theorem expr_stop (k : Nat) (i n : UInt64) (t : ExprNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) (h : ¬ i < n) :
    exprLoop (k+2) i n t p a d g s = some false := by
  simp only [exprLoop, «$block_linear_part_17$fuel», «$block_linear_part_19$fuel»,
    h, decide_false, Bool.false_eq_true, ite_false, pure]

theorem expr_hit (k : Nat) (i n : UInt64) (t : ExprNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) (h : i < n)
    (child : part (k+3) a g s (list_at a p.a i) (list_at a t.a i) Vesper.none d = some true) :
    exprLoop (k+5) i n t p a d g s = some true := by
  unfold part at child
  simp only [exprLoop, «$block_linear_part_17$fuel», «$block_linear_part_18$fuel»,
    «$block_linear_part_20$fuel», h, child, decide_true, ite_true, Bind.bind, Option.bind, pure]

theorem expr_skip (k : Nat) (i n : UInt64) (t : ExprNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) (h : i < n)
    (child : part (k+3) a g s (list_at a p.a i) (list_at a t.a i) Vesper.none d = some false) :
    exprLoop (k+5) i n t p a d g s = exprLoop k (i+1) n t p a d g s := by
  unfold part at child
  simp only [exprLoop, «$block_linear_part_17$fuel», «$block_linear_part_18$fuel»,
    «$block_linear_part_21$fuel», «$block_linear_part_22$fuel», «$block_linear_part_24$fuel»,
    h, child, decide_true, ite_true, Bind.bind, Option.bind, pure]
  rfl

theorem expr_fold (k : Nat) (i n : UInt64) (t : ExprNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow)
    (answers : List Bool) (h : i.toNat + answers.length = n.toNat)
    (children : ∀ j : UInt64, i ≤ j → j < n →
      part (k+5*(n.toNat-j.toNat)) a g s (list_at a p.a j) (list_at a t.a j) Vesper.none d =
        answers[j.toNat-i.toNat]?) :
    exprLoop (k+5*answers.length+2) i n t p a d g s = some (answers.any id) := by
  induction answers generalizing i with
  | nil =>
    have eq : i = n := UInt64.toNat_inj.mp (by omega)
    subst i
    simpa using expr_stop k n n t p a d g s (UInt64.lt_irrefl _)
  | cons b bs ih =>
    have more : i < n := UInt64.lt_iff_toNat_lt.mpr (by simp at h; omega)
    have next := one_more i n more
    have inext : i ≤ i+1 := UInt64.le_iff_toNat_le.mpr (by omega)
    have hc := children i (UInt64.le_refl _) more
    have hc' : part ((k+5*bs.length+2)+3) a g s (list_at a p.a i) (list_at a t.a i) Vesper.none d = some b := by
      simpa [show (k+5*bs.length+2)+3 = k+5*(n.toNat-i.toNat) from by
        simp at h; omega] using hc
    rw [List.length_cons, show k+5*(bs.length+1)+2 = (k+5*bs.length+2)+5 from by omega]
    cases b
    · rw [expr_skip _ _ _ _ _ _ _ _ _ more hc']
      apply ih (i+1) (by simp at h; omega)
      intro j hj hlt
      have hh := children j (UInt64.le_trans inext hj) hlt
      have jge : i.toNat+1 ≤ j.toNat := by
        rw [← next]
        exact UInt64.le_iff_toNat_le.mp hj
      have eq : j.toNat-i.toNat = (j.toNat-(i+1).toNat)+1 := by omega
      simpa [eq] using hh
    · exact expr_hit _ _ _ _ _ _ _ _ _ more hc'

noncomputable abbrev typeLoop (k : Nat) (i n : UInt64) (t : TypeNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) :=
  «$block_linear_part_42$fuel» (m := Option) k i n t p a d g s

theorem type_stop (k : Nat) (i n : UInt64) (t : TypeNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) (h : ¬ i < n) :
    typeLoop (k+2) i n t p a d g s = some false := by
  simp only [typeLoop, «$block_linear_part_42$fuel», «$block_linear_part_44$fuel»,
    h, decide_false, Bool.false_eq_true, ite_false, pure]

theorem type_hit (k : Nat) (i n : UInt64) (t : TypeNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) (h : i < n)
    (child : part (k+3) a g s (list_at a p.a i) Vesper.none (list_at a t.a i) d = some true) :
    typeLoop (k+5) i n t p a d g s = some true := by
  unfold part at child
  simp only [typeLoop, «$block_linear_part_42$fuel», «$block_linear_part_43$fuel»,
    «$block_linear_part_45$fuel», h, child, decide_true, ite_true, Bind.bind, Option.bind, pure]

theorem type_skip (k : Nat) (i n : UInt64) (t : TypeNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow) (h : i < n)
    (child : part (k+3) a g s (list_at a p.a i) Vesper.none (list_at a t.a i) d = some false) :
    typeLoop (k+5) i n t p a d g s = typeLoop k (i+1) n t p a d g s := by
  unfold part at child
  simp only [typeLoop, «$block_linear_part_42$fuel», «$block_linear_part_43$fuel»,
    «$block_linear_part_46$fuel», «$block_linear_part_47$fuel», «$block_linear_part_49$fuel»,
    h, child, decide_true, ite_true, Bind.bind, Option.bind, pure]
  rfl

theorem type_fold (k : Nat) (i n : UInt64) (t : TypeNode) (p : PatNode)
    (a : Ast) (d : Bool) (g : Array UInt64) (s : Flow)
    (answers : List Bool) (h : i.toNat + answers.length = n.toNat)
    (children : ∀ j : UInt64, i ≤ j → j < n →
      part (k+5*(n.toNat-j.toNat)) a g s (list_at a p.a j) Vesper.none (list_at a t.a j) d =
        answers[j.toNat-i.toNat]?) :
    typeLoop (k+5*answers.length+2) i n t p a d g s = some (answers.any id) := by
  induction answers generalizing i with
  | nil =>
    have eq : i = n := UInt64.toNat_inj.mp (by omega)
    subst i
    simpa using type_stop k n n t p a d g s (UInt64.lt_irrefl _)
  | cons b bs ih =>
    have more : i < n := UInt64.lt_iff_toNat_lt.mpr (by simp at h; omega)
    have next := one_more i n more
    have inext : i ≤ i+1 := UInt64.le_iff_toNat_le.mpr (by omega)
    have hc := children i (UInt64.le_refl _) more
    have hc' : part ((k+5*bs.length+2)+3) a g s (list_at a p.a i) Vesper.none (list_at a t.a i) d = some b := by
      simpa [show (k+5*bs.length+2)+3 = k+5*(n.toNat-i.toNat) from by
        simp at h; omega] using hc
    rw [List.length_cons, show k+5*(bs.length+1)+2 = (k+5*bs.length+2)+5 from by omega]
    cases b
    · rw [type_skip _ _ _ _ _ _ _ _ _ more hc']
      apply ih (i+1) (by simp at h; omega)
      intro j hj hlt
      have hh := children j (UInt64.le_trans inext hj) hlt
      have jge : i.toNat+1 ≤ j.toNat := by
        rw [← next]
        exact UInt64.le_iff_toNat_le.mp hj
      have eq : j.toNat-i.toNat = (j.toNat-(i+1).toNat)+1 := by omega
      simpa [eq] using hh
    · exact type_hit _ _ _ _ _ _ _ _ _ more hc'

theorem expr_entry (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id v ty : UInt32) (d : Bool) (h : (pat_at a id).kind = 4)
    (present : v ≠ Vesper.none) (kind : (expr_at a v).kind = 3)
    (arity : list_len a (expr_at a v).a = list_len a (pat_at a id).a) :
    part (k+8) a g s id v ty d =
      exprLoop k 0 (list_len a (pat_at a id).a) (expr_at a v) (pat_at a id) a d g s := by
  simp only [part, «linear_part$fuel», «$block_linear_part_0$fuel», «$block_linear_part_2$fuel», «$block_linear_part_3$fuel», «$block_linear_part_8$fuel», «$block_linear_part_11$fuel», «$block_linear_part_13$fuel», «$block_linear_part_14$fuel»,
    h, present, kind, arity, beq_iff_eq, bne_iff_ne, ite_true, ite_false, ne_eq, not_true_eq_false]
  rfl

theorem type_entry (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id ty : UInt32) (d : Bool) (h : (pat_at a id).kind = 4)
    (present : ty ≠ Vesper.none) (ann : annotation a ty &&& 4 = 0)
    (kind : (type_at a (base_type a ty)).kind = 2)
    (arity : list_len a (type_at a (base_type a ty)).a = list_len a (pat_at a id).a) :
    part (k+12) a g s id Vesper.none ty d =
      typeLoop k 0 (list_len a (pat_at a id).a) (type_at a (base_type a ty)) (pat_at a id) a d g s := by
  simp only [part, «linear_part$fuel», «$block_linear_part_0$fuel», «$block_linear_part_2$fuel», «$block_linear_part_3$fuel», «$block_linear_part_9$fuel», «$block_linear_part_10$fuel», «$block_linear_part_26$fuel», «$block_linear_part_30$fuel», «$block_linear_part_31$fuel», «$block_linear_part_36$fuel», «$block_linear_part_38$fuel», «$block_linear_part_39$fuel»,
    h, present, ann, kind, arity, beq_iff_eq, bne_iff_ne, ite_true, ite_false, ne_eq, not_true_eq_false]
  rfl

theorem whole_linear (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id ty : UInt32) (d ans : Bool) (h : (pat_at a id).kind = 4)
    (present : ty ≠ Vesper.none) (ann : annotation a ty &&& 4 ≠ 0)
    (hd : disc (k+1) a id = some ans) :
    part (k+10) a g s id Vesper.none ty d = some (d && ans) := by
  unfold disc at hd
  cases d <;> simp only [part, «linear_part$fuel», «$block_linear_part_0$fuel», «$block_linear_part_2$fuel», «$block_linear_part_3$fuel», «$block_linear_part_9$fuel», «$block_linear_part_10$fuel», «$block_linear_part_26$fuel», «$block_linear_part_29$fuel», «$block_linear_part_32$fuel», «$block_linear_part_33$fuel», «$block_linear_part_34$fuel»,
    h, present, ann, beq_iff_eq, bne_iff_ne, ite_true, ite_false, ne_eq, not_true_eq_false]
  all_goals simp only [hd, Bind.bind, Option.bind, pure] <;> rfl

theorem no_split (k : Nat) (a : Ast) (g : Array UInt64) (s : Flow)
    (id : UInt32) (d ans : Bool) (h : (pat_at a id).kind = 4)
    (hd : disc (k+1) a id = some ans) :
    part (k+10) a g s id Vesper.none Vesper.none d = some (d && ans) := by
  unfold disc at hd
  cases d <;> simp only [part, «linear_part$fuel», «$block_linear_part_0$fuel», «$block_linear_part_2$fuel», «$block_linear_part_3$fuel», «$block_linear_part_9$fuel», «$block_linear_part_10$fuel», «$block_linear_part_27$fuel», «$block_linear_part_28$fuel», «$block_linear_part_51$fuel», «$block_linear_part_52$fuel», «$block_linear_part_53$fuel»,
    h, beq_iff_eq, bne_iff_ne, ite_true, ite_false, ne_eq, not_true_eq_false]
  all_goals simp only [hd, Bind.bind, Option.bind, pure] <;> rfl

def pat (k : UInt8) (a : UInt32) : PatNode := ⟨k,0,0,a,0,0⟩
def expr (k : UInt8) (a : UInt32) : ExprNode := ⟨k,0,0,a,0,0,0,0⟩
def typ (k : UInt8) (a : UInt32) : TypeNode := ⟨k,a,0,0,0⟩
def val (bits : UInt64) : Value := ⟨0,0,0,0,bits,0,0,0⟩
def row (name : UInt32) (bits : UInt64) : Local := ⟨name,val bits,false,false,0⟩

def fixture : Ast := {
  pats := #[pat 4 0, pat 1 0, pat 2 9, pat 4 1, pat 4 2, pat 4 8, pat 4 9]
  exprs := #[expr 3 3, expr 1 0, expr 7 0, expr 3 4, expr 3 5, expr 2 9,
             expr 3 10, expr 3 11, expr 3 12]
  types := #[typ 2 6, typ 1 1, typ 1 2, typ 2 7, typ 2 6]
  lists := #[⟨0,2⟩,⟨2,2⟩,⟨4,2⟩,⟨6,2⟩,⟨8,2⟩,⟨10,2⟩,⟨12,2⟩,⟨14,2⟩,
             ⟨16,2⟩,⟨18,2⟩,⟨20,2⟩,⟨22,2⟩,⟨24,1⟩]
  pool := #[1,2,2,1,0,1,1,2,2,1,0,1,1,2,2,1,2,2,1,1,1,5,5,2,1]
  annotations := #[0,0,0,0,4]
  bases := #[0,1,2,3,4]
  scalar_names := #[false,true,false]
}
def flow : Flow := ⟨#[row 9 4,row 9 0]⟩
def linearFlow : Flow := ⟨#[row 9 0,row 9 4]⟩
def graph : Array UInt64 := #[0,0,4,0,4]
def concreteFuel : Nat := 500
noncomputable def obs (s : Flow) (id v ty : UInt32) := dropDecision concreteFuel fixture graph s id v ty
noncomputable def partObs (s : Flow) (id v ty : UInt32) (d : Bool) := part concreteFuel fixture graph s id v ty d

theorem no_wild : obs flow 5 0 Vesper.none = some false := by decide +kernel
theorem whole_wild : obs flow 1 1 Vesper.none = some true := by decide +kernel
theorem expr_keep : obs flow 0 0 Vesper.none = some false := by decide +kernel
theorem expr_drop : obs flow 0 3 Vesper.none = some true := by decide +kernel
theorem expr_keep_reversed : obs flow 3 3 Vesper.none = some false := by decide +kernel
theorem expr_drop_reversed : obs flow 3 0 Vesper.none = some true := by decide +kernel
theorem nested_keep : obs flow 4 4 Vesper.none = some false := by decide +kernel
theorem nested_drop : obs flow 4 3 Vesper.none = some true := by decide +kernel
theorem type_keep : obs flow 0 Vesper.none 0 = some false := by decide +kernel
theorem type_drop : obs flow 0 Vesper.none 3 = some true := by decide +kernel
theorem type_whole_linear : obs flow 0 Vesper.none 4 = some true := by decide +kernel
theorem no_shape : obs flow 0 Vesper.none Vesper.none = some true := by decide +kernel
theorem arity_mismatch : obs flow 0 8 Vesper.none = some true := by decide +kernel
theorem all_wild : obs flow 6 0 Vesper.none = some true := by decide +kernel
theorem local_kept_linear : obs linearFlow 0 6 Vesper.none = some false := by decide +kernel
theorem local_kept_copy : obs flow 0 6 Vesper.none = some true := by decide +kernel
theorem local_dropped_copy : obs flow 0 7 Vesper.none = some false := by decide +kernel
theorem local_dropped_linear : obs linearFlow 0 7 Vesper.none = some true := by decide +kernel
theorem local_newest_copy : may_be_linear fixture graph flow 5 Vesper.none = false := by decide +kernel
theorem local_newest_linear : may_be_linear fixture graph linearFlow 5 Vesper.none = true := by decide +kernel
theorem retained_copy_not_linear : partObs flow 0 6 Vesper.none false = some false := by decide +kernel
theorem dropped_scalar_not_linear : partObs flow 0 Vesper.none 0 true = some false := by decide +kernel

#print axioms disc_leaf
#print axioms part_leaf
#print axioms may_literal
#print axioms may_local
#print axioms may_type
#print axioms drop_no_wild
#print axioms drop_tuple
#print axioms disc_stop
#print axioms disc_child_true
#print axioms disc_child_false
#print axioms one_more
#print axioms disc_fold
#print axioms expr_stop
#print axioms expr_hit
#print axioms expr_skip
#print axioms expr_fold
#print axioms type_stop
#print axioms type_hit
#print axioms type_skip
#print axioms type_fold
#print axioms expr_entry
#print axioms type_entry
#print axioms whole_linear
#print axioms no_split
#print axioms no_wild
#print axioms whole_wild
#print axioms expr_keep
#print axioms expr_drop
#print axioms expr_keep_reversed
#print axioms expr_drop_reversed
#print axioms nested_keep
#print axioms nested_drop
#print axioms type_keep
#print axioms type_drop
#print axioms type_whole_linear
#print axioms no_shape
#print axioms arity_mismatch
#print axioms all_wild
#print axioms local_kept_linear
#print axioms local_kept_copy
#print axioms local_dropped_copy
#print axioms local_dropped_linear
#print axioms local_newest_copy
#print axioms local_newest_linear
#print axioms retained_copy_not_linear
#print axioms dropped_scalar_not_linear
end TupleDebtProof
