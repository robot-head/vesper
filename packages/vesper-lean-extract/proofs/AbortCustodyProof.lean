import CustodyExtract
namespace Vesper.AbortCustodyProof
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem count_one_exact (aborts : Array UInt64) (frame : UInt64) :
    count_frame_abort aborts frame = ((),aborts.setIfInBounds frame.toNat (u64_at aborts frame + 1)) := by
  simp [count_frame_abort, Id.run, pure]

def frameScan (st : Proof) (handler i : UInt64) : Nat → UInt64
  | 0 => 18446744073709551615
  | n+1 => if u64_at st.frame_start i = handler then i else frameScan st handler (i+1) n

theorem frame_scan (st : Proof) (handler i bound : UInt64) (n extra : Nat)
    (h : i.toNat + n = bound.toNat) :
    «$block_frame_of_1$fuel» (m := Option) (extra+3+5*n) i bound handler st =
      some (frameScan st handler i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [frameScan, «$block_frame_of_1$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hf : extra+3+5*(n+1) = (extra+3+5*n)+5 := by omega
    rw [hf]
    simp only [«$block_frame_of_1$fuel», «$block_frame_of_2$fuel»,
      «$block_frame_of_4$fuel», «$block_frame_of_5$fuel»,
      «$block_frame_of_6$fuel», «$block_frame_of_8$fuel», hlt,
      decide_true, ite_true, frameScan, beq_iff_eq, pure]
    split
    · rfl
    · exact ih (i+1) (by rw [hadd]; omega)

theorem frame_entry (st : Proof) (handler : UInt64) (extra : Nat)
    (hsize : st.frame_start.size < 18446744073709551616) :
    «frame_of$fuel» (m := Option) (extra+5+5*st.frame_start.size) st handler =
      some (frameScan st handler 0 st.frame_start.size) := by
  have hcast : (Nat.toUInt64 st.frame_start.size).toNat = st.frame_start.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hsize]
  have hf : extra+5+5*st.frame_start.size = (extra+3+5*st.frame_start.size)+2 := by omega
  rw [hf]
  simp only [«frame_of$fuel», «$block_frame_of_0$fuel»]
  exact frame_scan st handler 0 (Nat.toUInt64 st.frame_start.size) st.frame_start.size extra (by simp [hcast])

def revivalScan (st : Proof) (id aborts i : UInt64) (acc : Array UInt64) : Nat → Bool × Proof
  | 0 => (true,{st with revived := acc})
  | n+1 =>
    let k := kept_at st i
    let b := bound_at st k.index
    if k.frame ≠ id ∨ b.consumed = false then
      revivalScan st id aborts (i+1) acc n
    else if k.hits ≠ aborts ∨ b.lin ≠ 1 then (false,st)
    else revivalScan st id aborts (i+1) (acc.push k.index) n

theorem revival_scan (st : Proof) (id aborts i bound : UInt64) (acc : Array UInt64)
    (n extra : Nat) (h : i.toNat + n = bound.toNat) :
    «$block_revive_kept_1$fuel» (m := Option) (extra+3+12*n) i bound acc aborts id st =
      some (revivalScan st id aborts i acc n) := by
  induction n generalizing i acc extra with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_revive_kept_1$fuel», hnot, revivalScan, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hnext : (i+1).toNat+n = bound.toNat := by rw [hadd]; omega
    have hf : extra+3+12*(n+1) = (extra+3+12*n)+12 := by omega
    rw [hf, «$block_revive_kept_1$fuel»]
    simp only [hlt, decide_true, ite_true, «$block_revive_kept_2$fuel», bne_iff_ne, revivalScan]
    by_cases hframe : (kept_at st i).frame = id
    · simp only [hframe, ne_eq, eq_self, not_true_eq_false, ite_false, false_or, «$block_revive_kept_5$fuel»,
        «$block_revive_kept_6$fuel»]
      by_cases hconsumed : (bound_at st (kept_at st i).index).consumed = true
      · simp only [hconsumed, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true, ite_false, «$block_revive_kept_9$fuel»,
          «$block_revive_kept_10$fuel», bne_iff_ne]
        by_cases hhits : (kept_at st i).hits = aborts
        · simp only [hhits, ne_eq, eq_self, not_true_eq_false, ite_false, false_or, «$block_revive_kept_13$fuel»,
            «$block_revive_kept_14$fuel», bne_iff_ne]
          by_cases hlin : (bound_at st (kept_at st i).index).lin = 1
          · simp only [hlin, eq_self, not_true_eq_false, ite_false, «$block_revive_kept_16$fuel»,
              «$block_revive_kept_17$fuel», «$block_revive_kept_19$fuel», «$block_revive_kept_20$fuel»]
            exact ih (i+1) (acc.push (kept_at st i).index) extra hnext
          · simp [hlin, «$block_revive_kept_15$fuel», pure]
        · simp [hhits, «$block_revive_kept_12$fuel», «$block_revive_kept_14$fuel», «$block_revive_kept_15$fuel», pure]
      · have hfalse : (bound_at st (kept_at st i).index).consumed = false := by cases b : (bound_at st (kept_at st i).index).consumed <;> simp_all
        simp only [hfalse, Bool.not_false, ite_true, «$block_revive_kept_8$fuel»,
          «$block_revive_kept_19$fuel», «$block_revive_kept_20$fuel»]
        have hfuel : extra+3+12*n+5 = (extra+5)+3+12*n := by omega
        rw [hfuel]
        exact ih (i+1) acc (extra+5) hnext
    · simp only [ne_eq, hframe, not_false_eq_true, ite_true, true_or, «$block_revive_kept_4$fuel»,
        «$block_revive_kept_19$fuel», «$block_revive_kept_20$fuel»]
      have hfuel : extra+3+12*n+7 = (extra+7)+3+12*n := by omega
      rw [hfuel]
      exact ih (i+1) acc (extra+7) hnext

theorem revival_entry (st : Proof) (id aborts : UInt64) (extra : Nat)
    (hsize : st.kept.size < 18446744073709551616) :
    «revive_kept$fuel» (m := Option) (extra+5+12*st.kept.size) st id aborts =
      some (revivalScan st id aborts 0 #[] st.kept.size) := by
  have hcast : (Nat.toUInt64 st.kept.size).toNat = st.kept.size := by simp [Nat.toUInt64,Nat.mod_eq_of_lt hsize]
  have hf : extra+5+12*st.kept.size = (extra+3+12*st.kept.size)+2 := by omega
  rw [hf]
  simp only [«revive_kept$fuel», «$block_revive_kept_0$fuel»]
  exact revival_scan st id aborts 0 (Nat.toUInt64 st.kept.size) #[] st.kept.size extra (by simp [hcast])

#print axioms revival_scan
#print axioms revival_entry

def keptRows (st : Proof) (i : UInt64) : Nat → List Kept
  | 0 => []
  | n+1 => kept_at st i :: keptRows st (i+1) n

def requested (st : Proof) (id : UInt64) (k : Kept) :=
  k.frame == id && (bound_at st k.index).consumed

def validRevival (st : Proof) (id aborts : UInt64) (k : Kept) :=
  !(requested st id k) || (k.hits == aborts && (bound_at st k.index).lin == 1)

theorem revival_model (st : Proof) (id aborts i : UInt64) (acc : Array UInt64) (n : Nat) :
    revivalScan st id aborts i acc n =
      if (keptRows st i n).all (validRevival st id aborts) then
        (true,{st with revived := (acc.toList ++ ((keptRows st i n).filter
          (requested st id)).map Kept.index).toArray})
      else (false,st) := by
  induction n generalizing i acc with
  | zero => simp [revivalScan,keptRows]
  | succ n ih =>
    simp only [revivalScan,keptRows,List.all_cons,List.filter_cons]
    by_cases hc : (kept_at st i).frame = id ∧ (bound_at st (kept_at st i).index).consumed = true
    · obtain ⟨hf,hb⟩ := hc
      simp [requested,validRevival,hf,hb]
      by_cases hv : (kept_at st i).hits = aborts ∧ (bound_at st (kept_at st i).index).lin = 1
      · obtain ⟨hh,hl⟩ := hv
        simp [hh,hl,ih,Array.toList_push,List.append_assoc,validRevival,requested]
      · have h : (kept_at st i).hits ≠ aborts ∨ (bound_at st (kept_at st i).index).lin ≠ 1 := by grind
        simp [h,hv]
    · have h : (kept_at st i).frame ≠ id ∨ (bound_at st (kept_at st i).index).consumed = false := by grind
      simp [h,hc,validRevival,ih,requested]

theorem revival_exact (st : Proof) (id aborts : UInt64) (extra : Nat)
    (hsize : st.kept.size < 18446744073709551616) :
    «revive_kept$fuel» (m := Option) (extra+5+12*st.kept.size) st id aborts =
      some (if (keptRows st 0 st.kept.size).all (validRevival st id aborts) then
        (true,{st with revived := (((keptRows st 0 st.kept.size).filter
          (requested st id)).map Kept.index).toArray})
      else (false,st)) := by
  rw [revival_entry st id aborts extra hsize, revival_model]
  simp

#print axioms revival_model
#print axioms revival_exact

def b (name : UInt32) (lin drop : UInt8 := 1) (consumed : Bool := false) (owned : Bool := true) : Bound :=
  ⟨name,name,lin,drop,false,owned,consumed,10,11,0,0,0⟩

def st : Proof :=
  ⟨#[b 0 1 0,b 1 1 0,b 2 1 0,b 3 0 1,b 4 0 0],#[],#[100,200],#[1,2],
    #[11,22],#[0,0],#[],#[99],#[⟨0,0⟩,⟨1,1⟩,⟨2,2⟩],true⟩
def ck (catches : Array UInt64) : Ck :=
  ⟨catches,#[0,1,2,3,4],#[false,false,false,false,false,false,false,true],
    #[⟨5,6⟩,⟨7,8⟩,⟨9,10⟩],#[80,81,82]⟩
def both : Ck := ck #[30,31,7,200,30,31,7,100]
def onlyInner : Ck := ck #[30,31,7,200]
def onlyOuter : Ck := ck #[30,31,7,100]
def outside : Ck := ck #[30,31,7,999]
def noframe : Proof := {st with frame_start := #[],frame_floor := #[],frame_id := #[],frame_aborts := #[],guards := #[]}

def selected (c : Ck) (p : Proof := st) (effect : UInt32 := 7) :=
  «catching_frame$fuel» (m := Option) 1200 c p 30 31 effect
def count (c : Ck) (effect : UInt32 := 7) :=
  («count_abort$fuel» (m := Option) 1200 c st.frame_start st.frame_aborts 30 31 effect).map Prod.snd
def abort (c : Ck) (p : Proof := st) (effect : UInt32 := 7) :=
  («abort_report$fuel» (m := Option) 2400 c p 30 31 effect).map Prod.snd
def keptView (p : Proof) := p.kept.map (fun (k : Kept) => #[k.frame,k.index,k.start,k.end,k.hits])
def diagView (p : Proof) := p.unwinds.map (fun (d : FailUnwind) => #[d.kind.toUInt64,d.name.toUInt64,d.start,d.end])
def observed (c : Ck) (p : Proof := st) (effect : UInt32 := 7) :=
  (abort c p effect).map (fun p => (p.ok,p.frame_aborts,keptView p,diagView p))
def initial : Proof := (abort both).getD st
def second : Proof := ((«abort_report$fuel» (m := Option) 2400 (ck #[32,33,7,100]) initial 32 33 7).map Prod.snd).getD st
def afterConsume : Proof := {second with binds := second.binds.setIfInBounds 0 (b 0 1 0 true)}
def revive (p : Proof) (id n : UInt64) :=
  («revive_kept$fuel» (m := Option) 1200 p id n).map (fun (ok,p) => (ok,p.revived))
def report (p : Proof) (id : UInt64) :=
  («kept_report$fuel» (m := Option) 2400 both p id).map (fun (_,p) => (keptView p,diagView p))

theorem outermost : selected both = some 0 := by decide +kernel
theorem inner_only : selected onlyInner = some 1 := by decide +kernel
theorem none_outside : selected outside = some 18446744073709551615 := by decide +kernel
theorem unresolved : selected (ck #[]) = some 18446744073709551614 := by decide +kernel
theorem no_handler : selected (ck #[]) noframe = some 18446744073709551615 := by decide +kernel
theorem fail_spelling : selected both st 4294967295 = some 0 := by decide +kernel
theorem both_counts : count both = some #[1,1] := by decide +kernel
theorem duplicate_count : count (ck #[30,31,7,200,30,31,7,200]) = some #[0,1] := by decide +kernel
theorem unmatched_count : count both 6 = some #[1,1] := by decide +kernel
theorem outer_keeps : observed both =
  some (true,#[1,1],#[#[11,0,30,31,1]],#[#[20,81,30,31],#[20,82,30,31],#[0,1,30,31],#[0,2,30,31],#[22,3,30,31]]) := by decide +kernel
theorem inner_keeps : observed onlyInner =
  some (true,#[0,1],#[#[22,0,30,31,1],#[22,1,30,31,1]],#[#[20,82,30,31],#[0,2,30,31],#[22,3,30,31]]) := by decide +kernel
theorem unresolved_refusal : observed (ck #[]) =
  some (false,#[1,1],#[],#[]) := by decide +kernel
theorem second_keeps_first : keptView second = #[#[11,0,30,31,2]] := by decide +kernel
theorem revive_all : revive afterConsume 11 2 = some (true,#[0]) := by decide +kernel
theorem revive_partial_refuses : revive afterConsume 11 3 = some (false,#[99]) := by decide +kernel
theorem revive_affine_refuses :
    revive {afterConsume with binds := afterConsume.binds.setIfInBounds 0 (b 0 0 1 true)} 11 2 =
      some (false,#[99]) := by decide +kernel
theorem revive_live_not_needed : revive second 11 2 = some (true,#[]) := by decide +kernel
theorem forget_only_frame :
  («forget_kept$fuel» (m := Option) 1200 {second with kept := second.kept.push ⟨22,1,4,5,1⟩} 11).map
     (fun (_,p) => keptView p) = some #[#[22,1,4,5,1]] := by decide +kernel
theorem report_first_checkpoint :
    (report afterConsume 11).map (fun (kept,rows) => (kept,rows.back?)) =
    some (#[],some #[12,0,30,31]) := by decide +kernel

#print axioms count_one_exact
#print axioms frame_scan
#print axioms frame_entry
#print axioms outermost
#print axioms inner_only
#print axioms none_outside
#print axioms unresolved
#print axioms no_handler
#print axioms fail_spelling
#print axioms both_counts
#print axioms duplicate_count
#print axioms unmatched_count
#print axioms outer_keeps
#print axioms inner_keeps
#print axioms unresolved_refusal
#print axioms second_keeps_first
#print axioms revive_all
#print axioms revive_partial_refuses
#print axioms revive_affine_refuses
#print axioms revive_live_not_needed
#print axioms forget_only_frame
#print axioms report_first_checkpoint
end Vesper.AbortCustodyProof
