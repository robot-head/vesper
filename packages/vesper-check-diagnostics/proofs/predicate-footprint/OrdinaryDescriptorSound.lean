import OrdinaryDescriptorRun
import RealFreshSuccess
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
def StoredAligned (p : Prover) : Prop := p.kids.size=p.labels.size

inductive RowsRealize (p : Prover) : List (UInt32 × OrdinaryDescriptorSchema) → List Val → Prop where
  | nil : RowsRealize p [] []
  | cons {label schema item fields ks} :
      RealizesOrdinary p schema item → RowsRealize p fields ks →
      RowsRealize p ((label,schema)::fields) (item::ks)

theorem rows_realize_length {p : Prover} {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (h : RowsRealize p fields ks) : fields.length=ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem rows_realize_get {p : Prover} {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (h : RowsRealize p fields ks) (i : Nat) (hi : i<fields.length) (hk : i<ks.length) :
    RealizesOrdinary p (fields[i]'hi).2 (ks[i]'hk) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hhead htail ih =>
    cases i with
    | zero => exact hhead
    | succ i =>
      apply ih i <;> simp_all

theorem rows_realize_arena {p q : Prover} {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (h : RowsRealize p fields ks) (grow : ArenaGrow p q) : RowsRealize q fields ks := by
  induction h with
  | nil => exact .nil
  | cons hhead htail ih => exact .cons (realizes_arena_grow grow hhead) ih

def OrdinarySound (a : Ast) (written : UInt32) (depth : UInt64) (fuel : Nat) (p : Prover)
    (schema : OrdinaryDescriptorSchema) (v : Val) (q : Prover) : Prop :=
  StoredAligned p →
    «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q) ∧
    RealizesOrdinary q schema v ∧ StoredAligned q

def OrdinaryRowsSound (a : Ast) (ty : UInt32) (depth bound mark : UInt64)
    (fuel : Nat) (i : UInt64) (p : Prover) (tail : Nat) (j : UInt64) (final : Prover)
    (fields : List (UInt32 × OrdinaryDescriptorSchema)) (ks : List Val) : Prop :=
  StoredAligned p →
    OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks (fields.map Prod.fst) ∧
    RowsRealize final fields ks ∧ StoredAligned final

theorem ordinary_sound_unsigned {a : Ast} {written : UInt32} {depth : UInt64} {fuel : Nat}
    {p : Prover} {ty : UInt32} {width : UInt64} {t : Term} {ctx : Context}
    (hty : normalizedTy a written=ty) (hs : type_shape a ty=shape 1 width)
    (hop : «option_payload$fuel» (m:=Option) (fuel+17) a ty=some none)
    (henum : enum_of_type_at a ty depth=Option.none) (hseq : sequence_element a ty=none)
    (hres : «result_type$fuel» (m:=Option) (fuel+11) a ty=some false)
    (hf : «fresh$fuel» (m:=Option) (fuel+2) p.ctx 1 width=some (some t,ctx))
    (wireFit : p.wires.size+t.bits.size≤2^64) :
    OrdinarySound a written depth (fuel+19) p (.unsigned width.toNat)
      (intern {p with ctx:=ctx} t).1 (projectedScalar p (intern {p with ctx:=ctx} t)).2 := by
  intro aligned
  have shapeProof := fresh_unsigned_success (fuel+2) p.ctx width t ctx hf
  have hleaf : leaf (shape 1 width)=true := by simp [leaf,typed,shape]
  refine ⟨?_,?_,aligned⟩
  · rw [ordinary_leaf_dispatch (fuel+8) a p written depth ty (shape 1 width) hty hs hop henum hseq hres hleaf,
      fresh_val_unsigned_dispatch fuel p width t ctx hf]
    rfl
  · exact intern_realizes_unsigned {p with ctx:=ctx} t width.toNat shapeProof.2.2.1 shapeProof.2.2.2.1
      shapeProof.1 shapeProof.2.1 wireFit

theorem ordinary_sound_product {a : Ast} {written : UInt32} {depth : UInt64} {fuel : Nat}
    {p : Prover} {ty : UInt32} {s : Shape} {tail : Nat} {j : UInt64} {final : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (hty : normalizedTy a written=ty) (hs : type_shape a ty=s)
    (hop : «option_payload$fuel» (m:=Option) (fuel+14) a ty=some none)
    (henum : enum_of_type_at a ty depth=Option.none) (hseq : sequence_element a ty=none)
    (hres : «result_type$fuel» (m:=Option) (fuel+8) a ty=some false)
    (hleaf : leaf s=false) (hkind : s.kind=7) (hd : depth<6)
    (_rows : OrdinaryRowsRun a ty depth (element_count a ty) p.pending_kids.size.toUInt64
        fuel 0 p (tail+2) j final fields ks)
    (done : ¬j<element_count a ty) (positive : 0<ks.length) (bounded : ks.length≤256)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hmax : p.pending_kids.size+ks.length<2^64) (hpool : final.kids.size≤65536)
    (ih : OrdinaryRowsSound a ty depth (element_count a ty) p.pending_kids.size.toUInt64
        fuel 0 p (tail+2) j final fields ks) :
    OrdinarySound a written depth (fuel+16) p (.product fields)
      ⟨7,ks.length.toUInt64,final.kids.size.toUInt64⟩
      (publishRows (restorePending p final) ks.toArray (fields.map Prod.fst).toArray) := by
  intro aligned
  obtain ⟨trace,real,finalAligned⟩ := ih aligned
  let p0 := restorePending p final
  have he := rows_realize_length real
  refine ⟨?_,?_,?_⟩
  · rw [ordinary_product_dispatch fuel a p written depth ty s hty hs hop henum hseq hres hleaf hkind hd]
    exact ordinary_rows_terminal_publish trace done positive bounded hpend hmax hpool
  · have grow : ArenaGrow final p0 := arena_unchanged rfl rfl rfl
    have real0 := rows_realize_arena real grow
    have hc : ks.toArray.size=fields.length := by simpa using he.symm
    have hp : 0<fields.length := by omega
    have hb : fields.length≤256 := by omega
    have pa : p0.kids.size=p0.labels.size := finalAligned
    have pb : p0.kids.size≤65536 := hpool
    have child : ∀ i : Fin fields.length,
        RealizesOrdinary p0 (fields.get i).2 (ks.toArray[i.val]'(by omega)) := by
      intro i
      have hk : i.val<ks.length := by omega
      simpa [List.get_eq_getElem,List.getElem_toArray] using rows_realize_get real0 i.val i.isLt hk
    have h := publish_rows_realizes p0 fields ks.toArray hc hp hb pa pb child
    simpa only [p0,List.size_toArray,restorePending] using h
  · unfold StoredAligned
    simp [publishRows,restorePending,show final.kids.size=final.labels.size from finalAligned,he]

theorem ordinary_rows_sound_done {a : Ast} {ty : UInt32} {depth bound mark : UInt64}
    {fuel : Nat} {i : UInt64} {p : Prover} :
    OrdinaryRowsSound a ty depth bound mark fuel i p fuel i p [] [] := by
  intro aligned
  exact ⟨.done,.nil,aligned⟩

theorem ordinary_rows_sound_next {a : Ast} {ty : UInt32} {depth bound mark : UInt64}
    {fuel : Nat} {i : UInt64} {p q : Prover} {tail : Nat} {j : UInt64} {final : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    {schema : OrdinaryDescriptorSchema} {item : Val} (hi : i<bound) (budget : PendingBudget p (fuel+3))
    (_child : OrdinaryRun a (element_type a ty i) (depth+1) (fuel+3) p schema item q)
    (_rows : OrdinaryRowsRun a ty depth bound mark fuel (i+1)
        (appendChild q item (element_label a ty i)) tail j final fields ks)
    (hc : OrdinarySound a (element_type a ty i) (depth+1) (fuel+3) p schema item q)
    (hr : OrdinaryRowsSound a ty depth bound mark fuel (i+1)
        (appendChild q item (element_label a ty i)) tail j final fields ks) :
    OrdinaryRowsSound a ty depth bound mark (fuel+5) i p tail j final
      ((element_label a ty i,schema)::fields) (item::ks) := by
  intro aligned
  obtain ⟨child,real,childAligned⟩ := hc aligned
  let p0 := appendChild q item (element_label a ty i)
  have pa : StoredAligned p0 := childAligned
  obtain ⟨trace,tailReal,tailAligned⟩ := hr pa
  have firstGrow : ArenaGrow q p0 := arena_unchanged rfl rfl rfl
  have tailGrow : ArenaGrow p0 final := (ordinary_rows_custody_prefix trace).2
  have headReal := realizes_arena_grow (arena_trans firstGrow tailGrow) real
  exact ⟨ordinary_rows_next_guarded item hi budget child (realizes_healthy real) trace,
    .cons headReal tailReal,tailAligned⟩

theorem ordinary_run_sound {a : Ast} {written : UInt32} {depth : UInt64} {fuel : Nat}
    {p : Prover} {schema : OrdinaryDescriptorSchema} {v : Val} {q : Prover}
    (run : OrdinaryRun a written depth fuel p schema v q) :
    OrdinarySound a written depth fuel p schema v q :=
  OrdinaryRun.rec
    (motive_1:=fun written depth fuel p schema v q _ => OrdinarySound a written depth fuel p schema v q)
    (motive_2:=fun ty depth bound mark fuel i p tail j final fields ks _ => OrdinaryRowsSound a ty depth bound mark fuel i p tail j final fields ks)
    ordinary_sound_unsigned ordinary_sound_product ordinary_rows_sound_done ordinary_rows_sound_next run

theorem ordinary_rows_run_sound {a : Ast} {ty : UInt32} {depth bound mark : UInt64}
    {fuel : Nat} {i : UInt64} {p : Prover} {tail : Nat} {j : UInt64} {final : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (run : OrdinaryRowsRun a ty depth bound mark fuel i p tail j final fields ks) :
    OrdinaryRowsSound a ty depth bound mark fuel i p tail j final fields ks :=
  OrdinaryRowsRun.rec
    (motive_1:=fun written depth fuel p schema v q _ => OrdinarySound a written depth fuel p schema v q)
    (motive_2:=fun ty depth bound mark fuel i p tail j final fields ks _ => OrdinaryRowsSound a ty depth bound mark fuel i p tail j final fields ks)
    ordinary_sound_unsigned ordinary_sound_product ordinary_rows_sound_done ordinary_rows_sound_next run
end Vesper
#print axioms Vesper.rows_realize_length
#print axioms Vesper.rows_realize_get
#print axioms Vesper.rows_realize_arena
#print axioms Vesper.ordinary_sound_unsigned
#print axioms Vesper.ordinary_sound_product
#print axioms Vesper.ordinary_rows_sound_done
#print axioms Vesper.ordinary_rows_sound_next
#print axioms Vesper.ordinary_run_sound
#print axioms Vesper.ordinary_rows_run_sound
