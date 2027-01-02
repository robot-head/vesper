import DirectGate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def directArgMatch (ck : Ck) (ex : Ex) (i start stop : UInt64) : Bool :=
  let arg := actual_arg ck ex i
  let place := «Ck::ex» ck arg.expr
  place.start == start && place.end == stop

def directArgStep (ck : Ck) (ex : Ex) (id i start stop : UInt64) (pass : UInt8)
    (state : DirectRow) : Option DirectRow :=
  let arg := actual_arg ck ex i
  if directArgMatch ck ex i start stop then
    if directGuard ck ex arg state.1 pass || directSigBad ck ex i pass then Option.none
    else some (arg.expr,directCallIndex id,i)
  else some state

def directArgCost (ck : Ck) (ex : Ex) (i start stop : UInt64) : Nat :=
  if directArgMatch ck ex i start stop then 30 else 7

theorem direct_arg_step (ck : Ck) (ex : Ex) (oi ob ai ab id start stop : UInt64) (pass : UInt8)
    (state : DirectRow) (tail : Nat)
    (hlt : ai < ab) (fit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ tail) :
    «$block_direct_argument_14$fuel» (m := Option) (tail+directArgCost ck ex ai start stop)
      oi ob ai ab state.1 id ex state.2.1 state.2.2 ck stop pass start =
    match directArgStep ck ex id ai start stop pass state with
    | .none => some noDirect
    | some next => «$block_direct_argument_14$fuel» (m := Option) tail oi ob (ai+1) ab
        next.1 id ex next.2.1 next.2.2 ck stop pass start := by
  let arg := actual_arg ck ex ai
  let place := «Ck::ex» ck arg.expr
  have prefixReplay : ∀ fuel, «$block_direct_argument_14$fuel» (m := Option) (fuel+5)
      oi ob ai ab state.1 id ex state.2.1 state.2.2 ck stop pass start =
      if directArgMatch ck ex ai start stop then
        «$block_direct_argument_22$fuel» (m := Option) fuel oi ob ai ab state.1 id ex ai arg ck stop pass start
      else «$block_direct_argument_60$fuel» (m := Option) fuel oi ob ai ab state.1 id ex state.2.1 state.2.2 ck stop pass start := by
    intro fuel
    -- Five emitted blocks before60 when skipping, or before22 when matching.
    rw [«$block_direct_argument_14$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_direct_argument_15$fuel»]
    change (if place.start != start then _ else _) = _
    by_cases hs : place.start = start
    · simp only [hs,bne_self_eq_false]
      rw [«$block_direct_argument_18$fuel»]
      change «$block_direct_argument_19$fuel» (m := Option) (fuel+2)
        oi ob ai ab state.1 id ex state.2.1 ai arg state.2.2 ck stop pass start (place.end != stop) = _
      by_cases he : place.end = stop
      · simp only [he,bne_self_eq_false]
        rw [«$block_direct_argument_19$fuel»,«$block_direct_argument_21$fuel»]
        simp [directArgMatch,arg,place,hs,he]
      · simp only [bne_iff_ne.mpr he]
        rw [«$block_direct_argument_19$fuel»,«$block_direct_argument_20$fuel»]
        simp [directArgMatch,arg,place,hs,he]
    · simp only [bne_iff_ne.mpr hs,ite_true]
      rw [«$block_direct_argument_17$fuel»,«$block_direct_argument_19$fuel»,«$block_direct_argument_20$fuel»]
      simp [directArgMatch,arg,place,hs]
  by_cases hm : directArgMatch ck ex ai start stop = true
  · have cost : directArgCost ck ex ai start stop = 30 := by simp [directArgCost,hm]
    rw [cost]
    have fe : tail+30 = (tail+25)+5 := by omega
    rw [fe,prefixReplay]
    simp only [hm,ite_true]
    have correct : tail+25 = (tail+2+11)+12 := by omega
    rw [correct,direct_guard_replay ck ex arg state.1 oi ob ai ab id ai start stop pass (tail+2+11) fit (by omega)]
    rw [direct_sig_replay ck ex arg oi ob ai ab id ai start stop pass (tail+2) (directGuard ck ex arg state.1 pass)]
    by_cases bad : (directGuard ck ex arg state.1 pass || directSigBad ck ex ai pass) = true
    · simp [directArgStep,hm,arg,bad]
    · have bad' : (directGuard ck ex arg state.1 pass || directSigBad ck ex ai pass) = false := by
        cases h : (directGuard ck ex arg state.1 pass || directSigBad ck ex ai pass)
        · rfl
        · exact False.elim (bad h)
      simp only [bad',Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_60$fuel»,«$block_direct_argument_61$fuel»]
      simp [directArgStep,hm,arg,bad']
  · have hf : directArgMatch ck ex ai start stop = false := by
      cases h : directArgMatch ck ex ai start stop
      · rfl
      · exact False.elim (hm h)
    have cost : directArgCost ck ex ai start stop = 7 := by simp [directArgCost,hf]
    rw [cost]
    have fe : tail+7 = (tail+2)+5 := by omega
    rw [fe,prefixReplay]
    simp only [hf,Bool.false_eq_true,ite_false]
    rw [«$block_direct_argument_60$fuel»,«$block_direct_argument_61$fuel»]
    simp [directArgStep,hf]

def directArgsFold (ck : Ck) (ex : Ex) (id start stop : UInt64) (pass : UInt8) (i : Nat) :
    Nat → DirectRow → Option DirectRow
  | 0,state => some state
  | n+1,state => match directArgStep ck ex id i.toUInt64 start stop pass state with
    | .none => Option.none
    | some next => directArgsFold ck ex id start stop pass (i+1) n next

def directArgsCost (ck : Ck) (ex : Ex) (start stop : UInt64) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => directArgsCost ck ex start stop (i+1) n + directArgCost ck ex i.toUInt64 start stop

theorem direct_args_scan (ck : Ck) (ex : Ex) (oi ob id start stop : UInt64) (pass : UInt8)
    (i n extra : Nat) (state : DirectRow)
    (fit : i+n < 2^64) (ckFit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ extra) :
    «$block_direct_argument_14$fuel» (m := Option) (extra+directArgsCost ck ex start stop i n)
      oi ob i.toUInt64 (i+n).toUInt64 state.1 id ex state.2.1 state.2.2 ck stop pass start =
    match directArgsFold ck ex id start stop pass i n state with
    | .none => some noDirect
    | some out => «$block_direct_argument_16$fuel» (m := Option) extra oi ob out.1 out.2.1 out.2.2 ck stop pass start := by
  induction n generalizing i state with
  | zero => simp [directArgsCost,directArgsFold,«$block_direct_argument_14$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    let tail := extra+directArgsCost ck ex start stop (i+1) n
    have fe : extra+directArgsCost ck ex start stop i (n+1) =
        tail+directArgCost ck ex i.toUInt64 start stop := by simp [directArgsCost,tail]; omega
    rw [fe,direct_arg_step ck ex oi ob i.toUInt64 (i+(n+1)).toUInt64 id start stop pass state tail hlt ckFit
      (by dsimp [tail]; omega)]
    cases h : directArgStep ck ex id i.toUInt64 start stop pass state with
    | none => simp [directArgsFold,h]
    | some out =>
      simp only [directArgsFold,h]
      rw [step,next,show tail = extra+directArgsCost ck ex start stop (i+1) n from rfl,ih (i+1) out hf]

def directEx (ck : Ck) (i : Nat) : Ex := «Ck::ex» ck (directCallIndex i.toUInt64)

def directExMatch (ex : Ex) (start stop : UInt64) : Bool :=
  ex.kind == 9 && decide (start ≥ ex.start) && decide (stop ≤ ex.end)

def directArity (ex : Ex) : Nat := (rootIndex ex.n).toNat

def directExStep (ck : Ck) (i : Nat) (start stop : UInt64) (pass : UInt8)
    (state : DirectRow) : Option DirectRow :=
  let ex := directEx ck i
  if directExMatch ex start stop then
    directArgsFold ck ex i.toUInt64 start stop pass 0 (directArity ex) state
  else some state

def directExCost (ck : Ck) (i : Nat) (start stop : UInt64) : Nat :=
  let ex := directEx ck i
  if directExMatch ex start stop then directArgsCost ck ex start stop 0 (directArity ex)+11
  else 9

theorem direct_ex_step (ck : Ck) (i : Nat) (ob start stop : UInt64) (pass : UInt8)
    (state : DirectRow) (tail : Nat) (hlt : i.toUInt64 < ob)
    (fit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ tail) :
    «$block_direct_argument_1$fuel» (m := Option) (tail+directExCost ck i start stop)
      i.toUInt64 ob state.1 state.2.1 state.2.2 ck stop pass start =
    match directExStep ck i start stop pass state with
    | .none => some noDirect
    | some out => «$block_direct_argument_1$fuel» (m := Option) tail (i.toUInt64+1) ob
        out.1 out.2.1 out.2.2 ck stop pass start := by
  let ex := directEx ck i
  have prefixReplay : ∀ f : Nat, «$block_direct_argument_1$fuel» (m := Option) (f+5)
      i.toUInt64 ob state.1 state.2.1 state.2.2 ck stop pass start =
    «$block_direct_argument_9$fuel» (m := Option) f i.toUInt64 ob state.1 i.toUInt64 ex state.2.1 state.2.2 ck stop pass start
      (!directExMatch ex start stop) := by
    intro f
    rw [«$block_direct_argument_1$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_direct_argument_2$fuel»]
    change (if ex.kind != 9 then _ else _) = _
    by_cases hk : ex.kind = 9
    · simp only [hk,bne_self_eq_false]
      rw [«$block_direct_argument_5$fuel»]
      change «$block_direct_argument_6$fuel» (m := Option) (f+2) i.toUInt64 ob state.1 i.toUInt64
        ex state.2.1 state.2.2 ck stop pass start (decide (start < ex.start)) = _
      by_cases hs : start < ex.start
      · simp only [hs,decide_true]
        rw [«$block_direct_argument_6$fuel»,«$block_direct_argument_7$fuel»]
        have hnot : ¬start ≥ ex.start := by
          intro h; have hn1 := UInt64.le_iff_toNat_le.mp h; have hn2 := UInt64.lt_iff_toNat_lt.mp hs; omega
        simp [directExMatch,hk,hnot]
      · simp only [hs,decide_false]
        rw [«$block_direct_argument_6$fuel»,«$block_direct_argument_8$fuel»]
        have hge : start ≥ ex.start := by
          change ex.start ≤ start
          rw [UInt64.le_iff_toNat_le]
          have hnot : ¬start.toNat < ex.start.toNat := by
            intro h; exact hs (UInt64.lt_iff_toNat_lt.mpr h)
          omega
        by_cases he : stop > ex.end
        · have hnot : ¬stop ≤ ex.end := by
            intro h; have hn1 := UInt64.le_iff_toNat_le.mp h; have hn2 := UInt64.lt_iff_toNat_lt.mp he; omega
          simp [directExMatch,hk,hge,he,hnot]
        · have he' : stop ≤ ex.end := by
            rw [UInt64.le_iff_toNat_le]
            have hnot : ¬ex.end.toNat < stop.toNat := by
              intro h; exact he (UInt64.lt_iff_toNat_lt.mpr h)
            omega
          simp [directExMatch,hk,hge,he,he']
    · simp only [bne_iff_ne.mpr hk,ite_true]
      rw [«$block_direct_argument_4$fuel»,«$block_direct_argument_6$fuel»,«$block_direct_argument_7$fuel»]
      have hmatch : directExMatch ex start stop = false := by simp [directExMatch,hk]
      change «$block_direct_argument_9$fuel» (m := Option) f i.toUInt64 ob state.1 i.toUInt64 ex state.2.1 state.2.2 ck stop pass start true = _
      rw [hmatch]
      rfl
  by_cases hm : directExMatch ex start stop = true
  · let n := directArity ex
    have cost : directExCost ck i start stop = directArgsCost ck ex start stop 0 n+11 := by
      simp [directExCost,ex,hm,n]
    rw [cost]
    have fe : tail+(directArgsCost ck ex start stop 0 n+11) = (tail+3+directArgsCost ck ex start stop 0 n+3)+5 := by omega
    rw [fe,prefixReplay]
    simp only [hm,Bool.not_true]
    rw [«$block_direct_argument_9$fuel»,«$block_direct_argument_11$fuel»,«$block_direct_argument_12$fuel»]
    have conv : n.toUInt64 = rootIndex ex.n := by apply UInt64.toNat_inj.mp; simp [n,directArity]
    have ar : (0 : Nat)+n < 2^64 := by simpa [n,directArity] using (rootIndex ex.n).toNat_lt
    have scan := direct_args_scan ck ex i.toUInt64 ob i.toUInt64 start stop pass 0 n (tail+3) state ar fit (by omega)
    simp only [Nat.zero_add,conv,show (0 : Nat).toUInt64 = 0 from rfl] at scan
    change «$block_direct_argument_14$fuel» (m := Option) (tail+3+directArgsCost ck ex start stop 0 n)
      i.toUInt64 ob 0 (rootIndex ex.n) state.1 i.toUInt64 ex state.2.1 state.2.2 ck stop pass start = _
    rw [scan]
    cases h : directArgsFold ck ex i.toUInt64 start stop pass 0 n state with
    | none => simp [directExStep,ex,hm,n,h]
    | some out =>
      change «$block_direct_argument_16$fuel» (m := Option) (tail+3) i.toUInt64 ob out.1 out.2.1 out.2.2 ck stop pass start = _
      rw [«$block_direct_argument_16$fuel»,«$block_direct_argument_62$fuel»,«$block_direct_argument_63$fuel»]
      simp [directExStep,ex,hm,n,h]
  · have hf : directExMatch ex start stop = false := by
      cases h : directExMatch ex start stop
      · rfl
      · exact False.elim (hm h)
    have cost : directExCost ck i start stop = 9 := by simp [directExCost,ex,hf]
    rw [cost]
    have fe : tail+9 = (tail+4)+5 := by omega
    rw [fe,prefixReplay]
    simp only [hf,Bool.not_false]
    rw [«$block_direct_argument_9$fuel»,«$block_direct_argument_10$fuel»,«$block_direct_argument_62$fuel»,«$block_direct_argument_63$fuel»]
    simp [directExStep,ex,hf]

def directCallsFold (ck : Ck) (start stop : UInt64) (pass : UInt8) (i : Nat) :
    Nat → DirectRow → Option DirectRow
  | 0,state => some state
  | n+1,state => match directExStep ck i start stop pass state with
    | .none => Option.none
    | some next => directCallsFold ck start stop pass (i+1) n next

def directCallsCost (ck : Ck) (start stop : UInt64) (i : Nat) : Nat → Nat
  | 0 => 2
  | n+1 => directCallsCost ck start stop (i+1) n + directExCost ck i start stop

theorem direct_calls_scan (ck : Ck) (start stop : UInt64) (pass : UInt8) (i n extra : Nat)
    (state : DirectRow) (fit : i+n < 2^64) (ckFit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ extra) :
    «$block_direct_argument_1$fuel» (m := Option) (extra+directCallsCost ck start stop i n)
      i.toUInt64 (i+n).toUInt64 state.1 state.2.1 state.2.2 ck stop pass start =
      some ((directCallsFold ck start stop pass i n state).getD noDirect) := by
  induction n generalizing i state with
  | zero => simp [directCallsCost,directCallsFold,«$block_direct_argument_1$fuel»,«$block_direct_argument_3$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    let tail := extra+directCallsCost ck start stop (i+1) n
    have fe : extra+directCallsCost ck start stop i (n+1) = tail+directExCost ck i start stop := by
      simp [directCallsCost,tail]; omega
    rw [fe,direct_ex_step ck i (i+(n+1)).toUInt64 start stop pass state tail hlt ckFit (by dsimp [tail]; omega)]
    cases h : directExStep ck i start stop pass state with
    | none => simp [directCallsFold,h]
    | some out =>
      simp only [directCallsFold,h]
      rw [step,next,show tail = extra+directCallsCost ck start stop (i+1) n from rfl,ih (i+1) out hf]

def directBinding (ck : Ck) (start stop : UInt64) (pass : UInt8) : DirectRow :=
  (directCallsFold ck start stop pass 0 ck.exs.size noDirect).getD noDirect

theorem direct_argument_replay (ck : Ck) (start stop : UInt64) (pass : UInt8) (fuel : Nat)
    (fit : ck.exs.size < 2^64)
    (enough : 13*ck.exs.size+4+directCallsCost ck start stop 0 ck.exs.size+2 ≤ fuel) :
    «direct_argument$fuel» (m := Option) fuel ck start stop pass =
      some (directBinding ck start stop pass) := by
  let extra := fuel-(directCallsCost ck start stop 0 ck.exs.size+2)
  have fe : fuel = (extra+directCallsCost ck start stop 0 ck.exs.size)+2 := by
    dsimp [extra]; omega
  rw [fe,«direct_argument$fuel»,«$block_direct_argument_0$fuel»]
  simpa [noDirect,noRoot,directBinding] using direct_calls_scan ck start stop pass
    0 ck.exs.size extra noDirect (by simpa using fit) fit (by dsimp [extra]; omega)

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.direct_arg_step
#print axioms Vesper.CanonicalProjection.direct_args_scan
#print axioms Vesper.CanonicalProjection.direct_ex_step
#print axioms Vesper.CanonicalProjection.direct_calls_scan
#print axioms Vesper.CanonicalProjection.direct_argument_replay
