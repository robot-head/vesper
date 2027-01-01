import Schedule
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def freshLoop (n : Nat) (i bound : UInt64) (bits : Array UInt64)
    (wires : UInt64) (ctx : Context) (kind : UInt64) :=
  «$block_fresh_23$fuel» (m:=Option) n i bound bits wires ctx kind

theorem fresh_wire_loop (ctx : Context) (kind wires : UInt64) (i remaining n : Nat)
    (bits : Array UInt64) (hbound : i+remaining<2^64) :
    freshLoop (n+3*remaining+2) i.toUInt64 (i+remaining).toUInt64 bits wires ctx kind =
      some (some (make kind (bits++(wireSuffix ctx.next i remaining).toArray)
        (truth {ctx with next:=ctx.next+wires})), {ctx with next:=ctx.next+wires}) := by
  induction remaining generalizing i bits with
  | zero =>
    simp [freshLoop,«$block_fresh_23$fuel»,«$block_fresh_25$fuel»,wireSuffix]
  | succ r ih =>
    have hi : i<2^64 := by omega
    have hlt : i.toUInt64 < (i+(r+1)).toUInt64 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      simp [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hbound]
    have hstep : i.toUInt64+1=(i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      have hi1 : i+1<2^64 := by omega
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi1]
    have hidx : i+(r+1)=i+1+r := by omega
    have hfuel : n+3*(r+1)+2=(n+3*r+2)+3 := by omega
    rw [hfuel]
    unfold freshLoop
    rw [«$block_fresh_23$fuel»]
    simp only [hlt,decide_true,ite_true, «$block_fresh_24$fuel»,«$block_fresh_26$fuel»,hstep]
    rw [show i+(r+1)=i+1+r by omega]
    have hrec := ih (i+1) (bits.push (input_bit (ctx.next+i.toUInt64))) (by omega)
    unfold freshLoop at hrec
    rw [hrec]
    rw [wireSuffix,List.toArray_cons,Array.push_eq_append,Array.append_assoc]
#print axioms fresh_wire_loop

theorem actual_fresh_dispatch (ctx : Context) (kind width : UInt64) (n : Nat)
    (hn : width≠0) (hw : width≤128) (hb : kind=0 → width=1)
    (hcap : ctx.next+width≤ctx.g.inputs) (hwrap : ctx.next≤ctx.next+width) :
    «fresh$fuel» (m:=Option) (n+16) ctx kind width =
      freshLoop n 0 width #[] width ctx kind := by
  have hw' : ¬ (128:UInt64)<width := UInt64.not_lt.mpr hw
  have hc' : ¬ ctx.g.inputs<ctx.next+width := UInt64.not_lt.mpr hcap
  have hm' : ¬ ctx.next+width<ctx.next := UInt64.not_lt.mpr hwrap
  by_cases hk : kind=0
  · have hwidth := hb hk
    subst kind
    subst width
    simp only [«fresh$fuel»,«$block_fresh_0$fuel»,«$block_fresh_1$fuel»,
      «$block_fresh_3$fuel»,«$block_fresh_5$fuel»,«$block_fresh_6$fuel»,
      «$block_fresh_8$fuel»,«$block_fresh_10$fuel»,«$block_fresh_12$fuel»,
      «$block_fresh_9$fuel»,«$block_fresh_14$fuel»,«$block_fresh_15$fuel»,
      «$block_fresh_17$fuel»,«$block_fresh_18$fuel»,«$block_fresh_20$fuel»,
      «$block_fresh_21$fuel»,hc',hm',freshLoop]
    simp
  · have hkb : (kind==0)=false := by simpa using hk
    have hnb : (width==0)=false := by simpa using hn
    simp only [«fresh$fuel»,«$block_fresh_0$fuel»,hkb,Bool.false_eq_true,ite_false,
      «$block_fresh_2$fuel»,«$block_fresh_3$fuel»,hnb,
      «$block_fresh_5$fuel»,hw',decide_false,«$block_fresh_6$fuel»,
      «$block_fresh_8$fuel»,«$block_fresh_11$fuel»,«$block_fresh_12$fuel»,
      «$block_fresh_9$fuel»,«$block_fresh_14$fuel»,hc',«$block_fresh_15$fuel»,
      «$block_fresh_17$fuel»,hm',«$block_fresh_18$fuel»,«$block_fresh_20$fuel»,
      «$block_fresh_21$fuel»,freshLoop]
    rfl
#print axioms actual_fresh_dispatch

theorem actual_fresh_atom (p : Prover) (kind width : UInt64) (n : Nat)
    (cap : AtomCapacity p kind width) :
    «fresh$fuel» (m:=Option) (n+3*width.toNat+18) p.ctx kind width =
      some (some (atomTerm p kind width),atomContext p width) := by
  obtain ⟨hw0,hw1,hbool,hcap,hwrap,hstored⟩ := cap
  have hn : width≠0 := by intro h; simp [h] at hw0
  have hw : width≤128 := UInt64.le_iff_toNat_le.mpr hw1
  have ha : p.ctx.next+width≤p.ctx.g.inputs := by
    apply UInt64.le_iff_toNat_le.mpr
    simpa [UInt64.toNat_add,Nat.mod_eq_of_lt hwrap] using hcap
  have hb : p.ctx.next≤p.ctx.next+width := by
    apply UInt64.le_iff_toNat_le.mpr
    simp [UInt64.toNat_add,Nat.mod_eq_of_lt hwrap]
  rw [show n+3*width.toNat+18=(n+3*width.toNat+2)+16 by omega,
    actual_fresh_dispatch _ _ _ _ hn hw hbool ha hb]
  have hwidth : width.toNat<2^64 := by omega
  have h := fresh_wire_loop p.ctx kind width 0 width.toNat n #[] (by simpa using hwidth)
  simpa [atomTerm,atomContext,make,truth] using h
#print axioms actual_fresh_atom

theorem atom_output_shape (p : Prover) (kind width : UInt64)
    (ht : typed (shape kind width)=true) (cap : AtomCapacity p kind width) :
    InitShape (atomOutput p kind width).2 (atomOutput p kind width).1 (.scalar kind width) ∧
    InitPrefix p (atomOutput p kind width).2 := by
  constructor
  · apply InitShape.atom
    · rfl
    · rfl
    · exact ht
    · simp [atomOutput,atomTerm,wire_suffix_length,Nat.mod_eq_of_lt cap.2.2.2.2.2]
  · exact ⟨⟨(atomTerm p kind width).bits,rfl⟩,⟨#[],by simp [atomOutput]⟩,
      ⟨#[],by simp [atomOutput]⟩,rfl,rfl⟩
#print axioms atom_output_shape

theorem actual_fresh_val_atom (p : Prover) (kind width : UInt64) (n : Nat)
    (ht : typed (shape kind width)=true) (cap : AtomCapacity p kind width) :
    «fresh_val$fuel» (m:=Option) (n+3*width.toNat+24) p (shape kind width) =
      some (atomOutput p kind width) := by
  have hk : kind≠8 := by
    intro h
    subst kind
    simp [typed,shape] at ht
  have hkb : (kind==8)=false := by simpa using hk
  have hh := actual_fresh_atom p kind width n cap
  rw [show n+3*width.toNat+24=(n+3*width.toNat+18)+6 by omega]
  simp only [«fresh_val$fuel»,«$block_fresh_val_0$fuel»,shape,hkb,Bool.false_eq_true,ite_false,
    «$block_fresh_val_2$fuel»,«$block_fresh_val_3$fuel»,show typed {kind:=kind,width:=width}=true from ht,
    Bool.not_true,«$block_fresh_val_6$fuel»,«$block_fresh_val_7$fuel»,hh]
  simp [hk,show typed {kind:=kind,width:=width}=true from ht,hh,Option.bind,«$block_fresh_val_10$fuel»,«$block_fresh_val_9$fuel»,atomOutput,intern,atomTerm,
    wire_suffix_length]
#print axioms actual_fresh_val_atom

def concreteAtomFuel (n : Nat) (width : UInt64) : Prop :=
  3*width.toNat+24≤n

theorem concrete_atomic_correspondence (a : Ast) : AtomCorrespondence concreteAtomFuel a := by
  intro written kind width depth n p hmetadata cap hfuel
  cases hmetadata with
  | atom ho hs ht =>
    have hsize : n=(n-(3*width.toNat+24))+3*width.toNat+24 := by
      unfold concreteAtomFuel at hfuel
      omega
    have hval := actual_fresh_val_atom p kind width (n-(3*width.toNat+24)) ht cap
    rw [← hsize] at hval
    have hrun := ordinary_leaf_dispatch a written depth p n (shape kind width) ho hs ht
    rw [hval] at hrun
    have hmodel : «fresh_typed$fuel» (m:=Option) (n+11) a p written depth=some (atomOutput p kind width) := by
      simpa [atomOutput,Option.bind] using hrun
    exact ⟨hmodel,atom_output_shape p kind width ht cap⟩
#print axioms concrete_atomic_correspondence

theorem ordinary_recursive_initialization {a written tree depth n p v q}
    (plan : InitSchedule concreteAtomFuel a written tree depth n p v q) :
    «fresh_typed$fuel» (m:=Option) n a p written depth=some (v,q) ∧
      InitShape q v tree ∧ InitPrefix p q :=
  init_schedule_composition (concrete_atomic_correspondence a) plan
#print axioms ordinary_recursive_initialization

theorem ordinary_planned_paired_frame {a f bound n i p rows q}
    (plan : PlannedEntryRows concreteAtomFuel a f bound n i p rows q)
    (entry : Array Local) (fr : Frame) (same : entry=fr.locals) :
    (∃ out : Frame, initLoop a f n i bound p entry fr =
        some (Decision.ContractVerified,q,(rows.map Prod.fst).foldl Array.push entry,out) ∧
      out.locals=(rows.map Prod.fst).foldl Array.push entry ∧ out.reach=fr.reach) ∧
    InitPrefix p q ∧ ∀ item ∈ rows, RowShape q item :=
  planned_paired_frame (concrete_atomic_correspondence a) plan entry fr same
#print axioms ordinary_planned_paired_frame
end Vesper
