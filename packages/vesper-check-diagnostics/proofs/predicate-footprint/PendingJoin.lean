import PendingFamilyPartJoin
namespace Vesper
set_option maxRecDepth 32000

theorem arena_pending_init {p q : Prover} (grow : ArenaGrow p q) (restore : PendingRestored p q) :
    InitPrefix p q := ⟨grow.1,grow.2.1,grow.2.2,restore.1,restore.2⟩

theorem fresh_typed_init (fuel : Nat) (a : Ast) (p : Prover) (ty : UInt32) (depth : UInt64)
    (v : Val) (q : Prover) (hb : PendingBudget p fuel)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p ty depth=some (v,q)) :
    InitPrefix p q ∧ FreshCustody p q :=
  ⟨arena_pending_init (ArenaFamily_fresh_typed fuel a p ty depth v q h)
    (PendingFamily_fresh_typed fuel a p ty depth hb v q h),
    fresh_child_custody fuel a p ty depth v q h⟩

theorem enum_fresh_init (fuel : Nat) (a : Ast) (p : Prover) (info : EnumInfo) (depth : UInt64)
    (v : Val) (q : Prover) (hb : PendingBudget p fuel)
    (h : «enum_fresh$fuel» (m:=Option) fuel a p info depth=some (v,q)) :
    InitPrefix p q ∧ FreshCustody p q := by
  refine ⟨arena_pending_init (ArenaFamily_enum_fresh fuel a p info depth v q h)
    (PendingFamily_enum_fresh fuel a p info depth hb v q h),?_⟩
  have hc := (FreshFamily_enum_fresh fuel a p info depth v q h).symm
  simpa only [FreshCustody,freshProtected,Prod.mk.injEq] using hc

theorem fresh_val_init (fuel : Nat) (p : Prover) (s : Shape) (v : Val) (q : Prover)
    (hb : PendingBudget p fuel) (h : «fresh_val$fuel» (m:=Option) fuel p s=some (v,q)) :
    InitPrefix p q ∧ FreshCustody p q := by
  refine ⟨arena_pending_init (ArenaFamily_fresh_val fuel p s v q h)
    (PendingFamily_fresh_val fuel p s hb v q h),?_⟩
  have hc := (FreshFamily_fresh_val fuel p s v q h).symm
  simpa only [FreshCustody,freshProtected,Prod.mk.injEq] using hc

theorem sequence_value_init (fuel : Nat) (p : Prover) (element : UInt32) (v : Val) (q : Prover)
    (hb : PendingBudget p fuel) (h : «sequence_value$fuel» (m:=Option) fuel p element=some (v,q)) :
    InitPrefix p q ∧ FreshCustody p q := by
  refine ⟨arena_pending_init (ArenaFamily_sequence_value fuel p element v q h)
    (PendingFamily_sequence_value fuel p element hb v q h),?_⟩
  have hc := (FreshFamily_sequence_value fuel p element v q h).symm
  simpa only [FreshCustody,freshProtected,Prod.mk.injEq] using hc

theorem ordinary_rows_next_guarded {a ty depth bound mark fuel i p q tail j final ks ls}
    (item : Val) (hi : i<bound) (hb : PendingBudget p (fuel+3))
    (child : «fresh_typed$fuel» (m:=Option) (fuel+3) a p (element_type a ty i) (depth+1)=some (item,q))
    (healthy : item.kind≠5)
    (rest : OrdinaryRowsTrace a ty depth bound mark fuel (i+1)
      (appendChild q item (element_label a ty i)) tail j final ks ls) :
    OrdinaryRowsTrace a ty depth bound mark (fuel+5) i p tail j final (item::ks) (element_label a ty i::ls) :=
  let h := fresh_typed_init (fuel+3) a p (element_type a ty i) (depth+1) item q hb child
  OrdinaryRowsTrace.next item hi child healthy h.1 h.2 rest

end Vesper
#print axioms Vesper.arena_pending_init
#print axioms Vesper.fresh_typed_init
#print axioms Vesper.enum_fresh_init
#print axioms Vesper.fresh_val_init
#print axioms Vesper.sequence_value_init
#print axioms Vesper.ordinary_rows_next_guarded
