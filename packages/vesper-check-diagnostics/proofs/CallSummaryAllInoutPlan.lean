import PrecheckForward
namespace Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

-- The real emitted first loop needs exactly 38 continuation units per
-- ordinary non-erased inout argument. Local helper fuel still depends
-- on path depth, label width and finite descriptor traversal; the
-- successful actual fuel-indexed reads are explicit, not assumed total.
-- No already-built PrepStep/PrepTrace or saved snapshot is supplied.
structure InoutSourceReadPlan (c : PrepContext) (p : Prover) (fr : Frame) (slack : Nat) : Prop where
  selected : ∀ (i : UInt64) (remaining : Nat),
    i.toNat+remaining+1=c.count.toNat →
    ∃ pm : ParamNode, ∃ arg : ArgNode, ∃ v : Val,
      c.params[i.toNat]?=some pm ∧ c.passed[i.toNat]?=some arg ∧
      erased c.a pm.ty=false ∧ pm.pass=1 ∧ arg.pass=pm.pass ∧
      supported (prepShape c pm)=true ∧ refined_update c.a pm.ty=false ∧
      «reaches_unpacking$fuel» (m:=Option) (slack+38*remaining+32) c.a p arg.expr=some false ∧
      «read_place$fuel» (m:=Option) (slack+38*remaining+7) c.a p fr arg.expr=some v ∧
      compatible v (prepShape c pm)=true ∧
      «concrete$fuel» (m:=Option) (slack+38*remaining+5) p v=some true

-- Per-index exact source old row, with retained actual source argument
-- and read witness, not a precomputed value-equality assertion.
def InoutSnapshotAt (c : PrepContext) (p : Prover) (fr : Frame) (out : PrepState) (i : UInt64) : Prop :=
  ∃ pm : ParamNode, ∃ arg : ArgNode, ∃ v : Val, ∃ readFuel : Nat,
    c.params[i.toNat]?=some pm ∧ c.passed[i.toNat]?=some arg ∧ pm.pass=1 ∧
    out.old[i.toNat]?=some ⟨pm.name,v⟩ ∧
    «read_place$fuel» (m:=Option) readFuel c.a p fr arg.expr=some v

theorem inout_plan_rows {c p fr slack}
    (plan : InoutSourceReadPlan c p fr slack) {i : UInt64} (active : i<c.count) :
    ∃ pm : ParamNode, ∃ arg : ArgNode,
      c.params[i.toNat]?=some pm ∧ c.passed[i.toNat]?=some arg ∧
      erased c.a pm.ty=false ∧ pm.pass=1 ∧ arg.pass=1 := by
  have hi:=UInt64.lt_iff_toNat_lt.mp active
  let remaining:=c.count.toNat-i.toNat-1
  obtain ⟨pm,arg,v,hpm,ha,he,hm,ham,_,_,_,_,_,_⟩:=plan.selected i remaining (by dsimp [remaining]; omega)
  exact ⟨pm,arg,hpm,ha,he,hm,ham.trans hm⟩
#print axioms inout_plan_rows

-- Construct the original exact finite loop trace for every array index,
-- and recover every saved descriptor from the actual source read.
-- Preserve incoming prefixes and frame/pool; no symbolic values are
-- equated across different Prover instances.
theorem build_all_inout_trace {c p fr slack} (plan : InoutSourceReadPlan c p fr slack) :
    ∀ (remaining : Nat) (i : UInt64) (s : PrepState),
      i.toNat+remaining=c.count.toNat →
      s.p=p → s.fr=fr → s.old.size=i.toNat →
      ∃ out : PrepState,
        PrepTrace c (slack+38*remaining) i s slack c.count out ∧
        out.p=p ∧ out.fr=fr ∧ out.old.size=c.count.toNat ∧
        (∀ j : Nat, j<i.toNat → out.old[j]?=s.old[j]?) ∧
        (∀ j : UInt64, i.toNat≤j.toNat → j<c.count → InoutSnapshotAt c p fr out j) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i s bound hp hf oldSize
    have eq : i=c.count:=UInt64.toNat_inj.mp (by simpa using bound)
    subst i
    refine ⟨s,?_,hp,hf,oldSize,fun _ _=>rfl,?_⟩
    · simpa using PrepTrace.stop slack c.count s
    · intro j ge lt
      have bad:=UInt64.lt_iff_toNat_lt.mp lt
      omega
  | succ remaining ih =>
    intro i s bound hp hf oldSize
    have active : i<c.count:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:=prep_index_succ active
    let n:=slack+38*remaining
    obtain ⟨pm,arg,v,hpm,ha,he,hm,ham,hs,href,hunpack,hread,hcompat,hconcrete⟩:=
      plan.selected i remaining (by omega)
    let t:=inoutState s i pm v
    have lookup : PrepLookup c i c.count s (n+32) pm arg :=
      ⟨active,hpm,ha,by simpa only [hp,n] using hunpack⟩
    have hstep : PrepStep c i c.count s (n+38) n t :=
      .inout n pm arg v lookup he hm ham hs href (by simpa only [hp,hf,n] using hread) hcompat
        (by simpa only [hp,n] using hconcrete)
    have sizeT : t.old.size=(i+1).toNat := by
      simp only [t,inoutState,Array.size_push,oldSize,next]
    obtain ⟨out,rest,pool,frame,size,oldPrefix,read⟩ :=
      ih (i+1) t (by rw [next]; omega)
        (by simpa [t,inoutState] using hp) (by simpa [t,inoutState] using hf) sizeT
    have run : PrepTrace c (n+38) i s slack c.count out := .step hstep rest
    refine ⟨out,by simpa only [n,show slack+38*(remaining+1)=slack+38*remaining+38 by omega] using run,pool,frame,size,?_,?_⟩
    · intro j hj
      rw [oldPrefix j (by rw [next]; omega)]
      change (s.old.push ⟨pm.name,v⟩)[j]?=s.old[j]?
      have inside:j<s.old.size:=by rw [oldSize]; exact hj
      rw [Array.getElem?_push_lt inside,Array.getElem?_eq_getElem inside]
    · intro j lower upper
      by_cases eq:j=i
      · subst j
        refine ⟨pm,arg,v,n+7,hpm,ha,hm,?_,by simpa only [n] using hread⟩
        rw [oldPrefix i.toNat (by rw [next]; omega)]
        change (s.old.push ⟨pm.name,v⟩)[i.toNat]?=some ⟨pm.name,v⟩
        rw [←oldSize,Array.getElem?_push_size]
      · have different:j.toNat≠i.toNat:=fun e=>eq (UInt64.toNat_inj.mp e)
        exact read j (by rw [next]; omega) upper
#print axioms build_all_inout_trace

-- The nonshared original recheck consumes exactly nine control units
-- per row and preserves the actual previous snapshot. This does not
-- generalize to shared cells, which use different branches.
theorem build_nonshared_recheck {c p fr slack} (plan : InoutSourceReadPlan c p fr slack)
    (s : PrepState) (tailFuel : Nat) :
    ∀ (remaining : Nat) (i : UInt64),
      i.toNat+remaining=c.count.toNat →
      RecheckTrace c (tailFuel+9*remaining) i s tailFuel c.count s := by
  intro remaining
  induction remaining with
  | zero =>
    intro i bound
    have eq:i=c.count:=UInt64.toNat_inj.mp (by simpa using bound)
    subst i
    simpa using RecheckTrace.stop tailFuel c.count s
  | succ remaining ih =>
    intro i bound
    have active : i<c.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:=prep_index_succ active
    obtain ⟨pm,arg,_,argRead,_,_,pass⟩:=inout_plan_rows plan active
    let n:=tailFuel+9*remaining
    have step : RecheckStep c i s (n+9) n s := .nonshared n arg active argRead (by rw [pass]; decide)
    have tail:=ih (i+1) (by rw [next]; omega)
    have result : RecheckTrace c (n+9) i s tailFuel c.count s := .step step tail
    simpa only [n,show tailFuel+9*(remaining+1)=tailFuel+9*remaining+9 by omega] using result
#print axioms build_nonshared_recheck

-- Real source preconditions in this admitted ordinary subclass have
-- no scalar pre-predicate. check_option is the actual reduced source
-- hook and its accepted observation is explicit. We do not infer real
-- production solver success from this adapter.
def InoutAbsentPrePlan (c : PrepContext) : Prop :=
  ∀ i (pm : ParamNode), i<c.count → c.params[i.toNat]?=some pm →
    (pred_of c.a (before c.a pm.ty)).state=0

def InoutAcceptedPreHook (c : PrepContext) : Prop :=
  ∀ i (s : PrepState) (pm : ParamNode) (held : Local),
    i<c.count → c.params[i.toNat]?=some pm → s.old[i.toNat]?=some held →
    ∃ q : Prover, check_option c.a s.p s.fr.reach held.val (before c.a pm.ty) s.old c.e.start c.e.end=(true,q)

theorem reduced_inout_pre_hook (c : PrepContext) : InoutAcceptedPreHook c := by
  intro i s pm held active param old
  exact ⟨(check_option c.a s.p s.fr.reach held.val (before c.a pm.ty) s.old c.e.start c.e.end).2,rfl⟩
#print axioms reduced_inout_pre_hook

theorem build_absent_precheck {c p fr slack} (plan : InoutSourceReadPlan c p fr slack)
    (mode : InoutAbsentPrePlan c) (hook : InoutAcceptedPreHook c) (tailFuel : Nat) :
    ∀ (remaining : Nat) (i : UInt64) (s : PrepState),
      i.toNat+remaining=c.count.toNat → s.old.size=c.count.toNat →
      ∃ out : PrepState, PrecheckTrace c (tailFuel+11*remaining) i s tailFuel c.count out ∧
        out.old=s.old ∧ out.fr=s.fr := by
  intro remaining
  induction remaining with
  | zero =>
    intro i s bound count
    have eq:i=c.count:=UInt64.toNat_inj.mp (by simpa using bound)
    subst i
    exact ⟨s,by simpa using PrecheckTrace.stop tailFuel c.count s,rfl,rfl⟩
  | succ remaining ih =>
    intro i s bound count
    have active : i<c.count:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:=prep_index_succ active
    obtain ⟨pm,arg,param,_,_,_,_⟩:=inout_plan_rows plan active
    have hi : i.toNat<s.old.size := by
      rw [count]; exact UInt64.lt_iff_toNat_lt.mp active
    let held:=s.old[i.toNat]'hi
    have old : s.old[i.toNat]?=some held := Array.getElem?_eq_getElem hi
    have pred:=mode i pm active param
    obtain ⟨q,hq⟩:=hook i s pm held active param old
    let t:PrepState:={s with p:=q}
    let n:=tailFuel+11*remaining
    have step : PrecheckStep c i s (n+11) n t :=
      .absent n pm held q active param old (by rw [pred]; decide) (by rw [pred]; decide) hq
    obtain ⟨out,tail,oldEq,frEq⟩:=ih (i+1) t (by rw [next]; omega) count
    have run : PrecheckTrace c (n+11) i s tailFuel c.count out := .step step tail
    exact ⟨out,by simpa only [n,show tailFuel+11*(remaining+1)=tailFuel+11*remaining+11 by omega] using run,oldEq,frEq⟩
#print axioms build_absent_precheck

-- Measured original continuation accounting: 38 per inout preparation,
-- 9 per nonshared recheck, 11 per absent precondition, plus the existing
-- two/six/two boundary cuts. For count2 writeFuel200 this is start326,
-- admission227, the concrete outer/relay replays. The actually
-- successful read helper calls remain bounded in the plan.
def allInoutPreFuel (c : PrepContext) (writeFuel : Nat) : Nat :=
  writeFuel+2+11*c.count.toNat
def allInoutCheckFuel (c : PrepContext) (writeFuel : Nat) : Nat :=
  allInoutPreFuel c writeFuel+6+9*c.count.toNat
def allInoutPrepSlack (c : PrepContext) (writeFuel : Nat) : Nat :=
  allInoutCheckFuel c writeFuel+2
def allInoutStartFuel (c : PrepContext) (writeFuel : Nat) : Nat :=
  allInoutPrepSlack c writeFuel+38*c.count.toNat
def allInoutAdmissionFuel (c : PrepContext) (writeFuel : Nat) : Nat :=
  allInoutPreFuel c writeFuel+3

end Vesper
