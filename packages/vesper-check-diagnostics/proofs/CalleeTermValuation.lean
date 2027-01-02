import CalleeSwapBlock
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Exactly the emitted source wire read, including the original
-- UInt64 wrapping offset and missing row refusal. No manufactured
-- wire values or scalar Nat interpretation.
def gather (p : Prover) (v : Val) (i : UInt64) (count : Nat)
    (bits : Array UInt64) : Option (Array UInt64) :=
  match count with
  | 0=>some bits
  | k+1=>match p.wires[(v.at+i).toNat]? with
    | .none=>Option.none
    | some wire=>gather p v (i+1) k (bits.push wire)

def termLoop (p : Prover) (v : Val) (i bound : UInt64) (bits : Array UInt64) (fuel : Nat) :=
  «$block_term_of_11$fuel» (m:=Option) fuel i bound bits p v

-- Actual finite source term reader. Every row is taken from the real
-- source wire arena; the source loop index cannot wrap under this
-- explicit finite interval. Missing wire returns inner None.
theorem actual_term_loop {p v i bound bits count n}
    (interval : i.toNat+count=bound.toNat) :
    termLoop p v i bound bits (n+5*count+2)=
      some ((gather p v i count bits).map (fun found=>term v.kind found (truth p.ctx))) := by
  induction count generalizing i bits with
  | zero =>
    have eq:i=bound:=UInt64.toNat_inj.mp (by simpa using interval)
    subst i
    simp only [Nat.mul_zero,Nat.add_zero,termLoop,«$block_term_of_11$fuel»,show ¬bound<bound from fun h => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h),decide_false,
      Bool.false_eq_true,ite_false,«$block_term_of_13$fuel»,gather]
    rfl
  | succ k ih =>
    have inside:i<bound:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:(i+1).toNat+k=bound.toNat:=by
      rw [UInt64.toNat_add]
      have b:=bound.toNat_lt
      change (i.toNat+1)%2^64+k=bound.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have fuelEq:n+5*(k+1)+2=(n+5*k+2)+5:=by omega
    rw [fuelEq]
    simp only [termLoop,«$block_term_of_11$fuel»,inside,decide_true,ite_true,«$block_term_of_12$fuel»]
    cases read:p.wires[(v.at+i).toNat]? with
    | none =>
      simp only [read,«$block_term_of_16$fuel»,gather,Option.map_none]
      rfl
    | some wire =>
      simp only [read,«$block_term_of_15$fuel»,«$block_term_of_14$fuel»,«$block_term_of_18$fuel»,gather]
      exact ih next
#print axioms actual_term_loop

-- The actual source term_of prefix checks unsigned kind1, then
-- enters the real copied wire loop with exact width.
theorem actual_unsigned_term_of {p : Prover} {v : Val} (n : Nat) (unsigned : v.kind=1) :
    «term_of$fuel» (m:=Option) (n+5*v.width.toNat+10) p v=
      some ((gather p v 0 v.width.toNat #[]).map (fun found=>term v.kind found (truth p.ctx))) := by
  have fuelEq:n+5*v.width.toNat+10=(n+5*v.width.toNat+2)+8:=by omega
  rw [fuelEq]
  simp only [«term_of$fuel»,«$block_term_of_0$fuel»,unsigned,bne_iff_ne,
    show (1:UInt64)≠0 by decide,ite_true,«$block_term_of_1$fuel»,ne_self_iff_false,
    ite_false,«$block_term_of_3$fuel»,«$block_term_of_5$fuel»,«$block_term_of_6$fuel»,
    «$block_term_of_8$fuel»,«$block_term_of_9$fuel»]
  change termLoop p v 0 v.width #[] (n+5*v.width.toNat+2)=_
  simpa only [unsigned] using (actual_term_loop (p:=p) (v:=v) (i:=0) (bound:=v.width) (bits:=#[]) (count:=v.width.toNat) (n:=n) (by change 0+v.width.toNat=v.width.toNat; omega))
#print axioms actual_unsigned_term_of

-- Exact term equality and numeric valuation are separate. A Boolean
-- assignment to real wire IDs (including polarity semantics, supplied
-- by the real solver/context relation) evaluates little-endian bits.
-- The value is never derived from symbolic descriptor offset/ID.
abbrev WireTruth := UInt64→Bool
def termWord (truthValue : WireTruth) (t : Term) : Nat :=
  (List.range t.bits.size).foldl
    (fun acc i=>acc+if truthValue (t.bits[i]?.getD 0) then 2^i else 0) 0

def sourceWord (truthValue : WireTruth) (p : Prover) (v : Val) : Option Nat :=
  (gather p v 0 v.width.toNat #[]).map (fun bits=>termWord truthValue (term v.kind bits (truth p.ctx)))

theorem actual_term_word {p v t n} (unsigned : v.kind=1)
    (run : «term_of$fuel» (m:=Option) (n+5*v.width.toNat+10) p v=some (some t))
    (truthValue : WireTruth) :
    sourceWord truthValue p v=some (termWord truthValue t) := by
  rw [actual_unsigned_term_of n unsigned] at run
  have eq:=Option.some.inj run
  unfold sourceWord
  cases g : gather p v 0 v.width.toNat #[] with
  | none => simp [g] at eq
  | some found => simp [g] at eq ⊢; rw [eq]
#print axioms actual_term_word

-- The actual ordinary block preserves real source wire arena, so
-- swapped symbolic descriptors evaluate to the exact old terms in
-- that SAME wire valuation. This is not fresh caller summary equality.
theorem gather_same_arena {p q v i count bits}
    (arena : p.wires=q.wires) :
    gather p v i count bits=gather q v i count bits := by
  induction count generalizing i bits with
  | zero=>rfl
  | succ k ih =>
    simp only [gather,arena]
    split
    · rfl
    · exact ih
#print axioms gather_same_arena

theorem source_word_same_arena {p q v} (arena : p.wires=q.wires) (ctx : p.ctx=q.ctx)
    (truthValue : WireTruth) :
    sourceWord truthValue p v=sourceWord truthValue q v := by
  unfold sourceWord
  rw [gather_same_arena arena,ctx]
#print axioms source_word_same_arena

theorem actual_swap_descriptor_words {p : Prover} {fr : Frame} {pat : PatNode} {aPost bPost : Bool}
    (left right : Local) (truthValue : WireTruth) :
    sourceWord truthValue (secondSwapState p fr pat aPost bPost) right.val=sourceWord truthValue p right.val ∧
    sourceWord truthValue (secondSwapState p fr pat aPost bPost) left.val=sourceWord truthValue p left.val := by
  have h:=scalar_swap_arena_unchanged p fr pat aPost bPost
  have ctx : (secondSwapState p fr pat aPost bPost).ctx=p.ctx:=by cases aPost <;> cases bPost <;> rfl
  exact ⟨source_word_same_arena h.1 ctx truthValue,source_word_same_arena h.1 ctx truthValue⟩
#print axioms actual_swap_descriptor_words

end Vesper.CalleeActual
