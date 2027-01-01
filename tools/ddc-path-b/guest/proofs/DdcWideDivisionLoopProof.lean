import WideDivisionLoopExtract

namespace Vesper.DdcWideDivisionLoopProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev wideBits : Nat := 128
abbrev wordBits : UInt64 := 64
abbrev lastBit : UInt64 := 127
abbrev wordBitMask : UInt64 := 63
abbrev entryCost : Nat := 2
abbrev terminalCost : Nat := 4
abbrev noSubtractCost : Nat := 7
abbrev subtractCost : Nat := 9

def loop (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) : Option Pair :=
  «$block_divide_1$fuel» (m := Option) fuel step bound q r quotient x y

def bitPosition (step : UInt64) : UInt64 := lastBit - step

def wordAt (x : Pair) (i : UInt64) : UInt64 :=
  if wordBits ≤ i then x.hi else x.lo

def bitIndex (i : UInt64) : UInt32 :=
  UInt32.ofInt (Int.ofNat (i &&& wordBitMask).toNat)

def brought (r : Pair) (word : UInt64) (i : UInt64) : Pair :=
  let shifted := shift r 1 true false
  { shifted with lo := shifted.lo ||| (wrapping_shr_u64 word (bitIndex i) &&& 1) }

def setQuotientBit (q : Pair) (i : UInt64) (b : UInt32) : Pair :=
  let flag := wrapping_shl_u64 1 b
  if wordBits ≤ i then { q with hi := q.hi ||| flag }
  else { q with lo := q.lo ||| flag }

-- The entry and terminal branches contain two and four fuel-consuming
-- calls, respectively; the loop state is the actual emitted argument list.
theorem entry_exact (fuel : Nat) (x y : Pair) (quotient : Bool) :
    «divide$fuel» (m := Option) (fuel + entryCost) x y quotient =
      loop fuel 0 128 (pair 0 0) (pair 0 0) quotient x y := by
  rfl

theorem terminal_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (h : ¬ step < bound) :
    loop (fuel + terminalCost) step bound q r quotient x y =
      some (if quotient then q else r) := by
  cases quotient <;>
    simp [loop, terminalCost, «$block_divide_1$fuel», «$block_divide_3$fuel»,
      «$block_divide_14$fuel», «$block_divide_15$fuel», «$block_divide_16$fuel», h]

theorem enter_step (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (h : step < bound) :
    loop (fuel+1) step bound q r quotient x y =
      «$block_divide_2$fuel» (m := Option) fuel step bound q r quotient x y := by
  simp [loop, «$block_divide_1$fuel», h]

-- Two calls select the source bit position and word.
theorem select_word_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) :
    «$block_divide_2$fuel» (m := Option) (fuel+2) step bound q r quotient x y =
      «$block_divide_6$fuel» (m := Option) fuel step bound (bitPosition step)
        q r quotient x y (wordAt x (bitPosition step)) := by
  by_cases h : (64 : UInt64) ≤ 127 - step <;>
    simp [«$block_divide_2$fuel», «$block_divide_4$fuel», «$block_divide_5$fuel»,
      bitPosition, lastBit, wordAt, wordBits, h]

-- One call brings down the actual source bit and branches on the
-- resulting remainder against the actual divisor.
theorem bring_exact (fuel : Nat) (step bound i : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (word : UInt64) :
    «$block_divide_6$fuel» (m := Option) (fuel+1) step bound i q r quotient x y word =
      if less (brought r word i) y then
        «$block_divide_8$fuel» (m := Option) fuel step bound q (brought r word i) quotient x y
      else
        «$block_divide_7$fuel» (m := Option) fuel step bound i q (bitIndex i)
          (brought r word i) quotient x y := by
  by_cases h : less (brought r word i) y = true <;>
    simp [«$block_divide_6$fuel», brought, bitIndex, wordBitMask] at * <;> simp_all

-- Three calls return to the loop without changing q or the brought remainder.
theorem no_subtract_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) :
    «$block_divide_8$fuel» (m := Option) (fuel+3) step bound q r quotient x y =
      loop fuel (step+1) bound q r quotient x y := by
  rfl

-- Five calls subtract y, OR the correct quotient-word bit, and advance.
theorem subtract_exact (fuel : Nat) (step bound i : UInt64) (q r : Pair) (b : UInt32)
    (quotient : Bool) (x y : Pair) :
    «$block_divide_7$fuel» (m := Option) (fuel+5) step bound i q b r quotient x y =
      loop fuel (step+1) bound (setQuotientBit q i b) (add r (neg y)) quotient x y := by
  by_cases h : (64 : UInt64) ≤ i <;>
    simp [«$block_divide_7$fuel», «$block_divide_10$fuel», «$block_divide_11$fuel»,
      «$block_divide_12$fuel», «$block_divide_9$fuel», «$block_divide_13$fuel»,
      loop, setQuotientBit, wordBits, h]

theorem step_exact (fuel : Nat) (step bound : UInt64) (q r : Pair)
    (quotient : Bool) (x y : Pair) (h : step < bound) :
    loop (fuel + subtractCost) step bound q r quotient x y =
      let i := bitPosition step
      let next := brought r (wordAt x i) i
      if less next y then loop (fuel+2) (step+1) bound q next quotient x y
      else loop fuel (step+1) bound (setQuotientBit q i (bitIndex i))
        (add next (neg y)) quotient x y := by
  change loop (fuel+9) step bound q r quotient x y = _
  rw [enter_step (fuel+8) step bound q r quotient x y h,
    select_word_exact (fuel+6) step bound q r quotient x y,
    bring_exact (fuel+5) step bound (bitPosition step) q r quotient x y
      (wordAt x (bitPosition step))]
  dsimp only
  split
  · exact no_subtract_exact (fuel+2) step bound q _ quotient x y
  · exact subtract_exact fuel step bound (bitPosition step) q _ _ quotient x y

-- For any actual bounded state, the cursor increments without word wrap
-- and remaining iterations decrease by one. The proof claims a some result,
-- not a numerical quotient invariant.
theorem loop_sufficient (n : Nat) :
    ∀ (step bound : UInt64) (q r : Pair) (quotient : Bool) (x y : Pair)
      (fuel : Nat), bound.toNat = step.toNat + n → bound.toNat ≤ wideBits →
      subtractCost*n + terminalCost ≤ fuel →
      ∃ result : Pair, loop fuel step bound q r quotient x y = some result := by
  induction n with
  | zero =>
    intro step bound q r quotient x y fuel h hb hf
    have hstop : ¬ step < bound := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    have eq : fuel = (fuel-terminalCost)+terminalCost := by
      simp [terminalCost] at *
      omega
    rw [eq, terminal_exact _ _ _ _ _ _ _ _ hstop]
    exact ⟨_, rfl⟩
  | succ n ih =>
    intro step bound q r quotient x y fuel h hb hf
    have hnext : step < bound := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    have increment : (step+1).toNat = step.toNat+1 := by
      rw [UInt64.toNat_add]
      change (step.toNat+1) % 2^64 = step.toNat+1
      apply Nat.mod_eq_of_lt
      simp only [wideBits] at hb
      omega
    have remaining : bound.toNat = (step+1).toNat + n := by omega
    have eq : fuel = (fuel-subtractCost)+subtractCost := by
      simp [subtractCost,terminalCost] at *
      omega
    rw [eq, step_exact _ _ _ _ _ _ _ _ hnext]
    dsimp only
    split
    · apply ih (step+1) bound q _ quotient x y (fuel-subtractCost+2) remaining hb
      simp only [subtractCost,terminalCost] at *
      omega
    · apply ih (step+1) bound _ _ quotient x y (fuel-subtractCost) remaining hb
      simp only [subtractCost,terminalCost] at *
      omega

theorem divide_fuel_sufficient (fuel : Nat) (x y : Pair) (quotient : Bool)
    (hf : subtractCost*wideBits + terminalCost + entryCost ≤ fuel) :
    ∃ result : Pair, «divide$fuel» (m := Option) fuel x y quotient = some result := by
  have eq : fuel = (fuel-entryCost)+entryCost := by
    simp [subtractCost,wideBits,terminalCost,entryCost] at *
    omega
  rw [eq, entry_exact]
  apply loop_sufficient wideBits 0 128 (pair 0 0) (pair 0 0) quotient x y (fuel-entryCost)
  · decide
  · decide
  · simp [subtractCost,wideBits,terminalCost,entryCost] at *
    omega

-- Actual generated total helper: sufficient and exact-boundary fuel controls.
example : (match «divide$fuel» (m := Option) 1158 (pair 18446744073709551615 18446744073709551615) (pair 1 0) true with | some r => r.lo == 18446744073709551615 && r.hi == 18446744073709551615 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1157 (pair 18446744073709551615 18446744073709551615) (pair 1 0) true with | none => true | some _ => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 18446744073709551615 18446744073709551615) (pair 1 0) false with | some r => r.lo == 0 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 902 (pair 0 0) (pair 1 0) true with | some r => r.lo == 0 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 901 (pair 0 0) (pair 1 0) true with | none => true | some _ => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 1 0) (pair 1 0) true with | some r => r.lo == 1 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 7 0) (pair 3 0) true with | some r => r.lo == 2 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 7 0) (pair 3 0) false with | some r => r.lo == 1 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 0 1) (pair 1 0) true with | some r => r.lo == 0 && r.hi == 1 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 18446744073709551615 18446744073709551615) (pair 0 1) true with | some r => r.lo == 18446744073709551615 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 18446744073709551615 18446744073709551615) (pair 0 1) false with | some r => r.lo == 18446744073709551615 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 18446744073709551615 18446744073709551615) (pair 18446744073709551615 18446744073709551615) true with | some r => r.lo == 1 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 1158 (pair 18446744073709551615 18446744073709551615) (pair 18446744073709551615 18446744073709551615) false with | some r => r.lo == 0 && r.hi == 0 | none => false) = true := by decide
example : (match «divide$fuel» (m := Option) 0 (pair 7 0) (pair 3 0) true with | none => true | some _ => false) = true := by decide
example : (match «$block_divide_1$fuel» (m := Option) 4 128 128 (pair 3 4) (pair 5 6) true (pair 0 0) (pair 1 0) with | some r => r.lo == 3 && r.hi == 4 | none => false) = true := by decide
example : (match «$block_divide_1$fuel» (m := Option) 4 128 128 (pair 3 4) (pair 5 6) false (pair 0 0) (pair 1 0) with | some r => r.lo == 5 && r.hi == 6 | none => false) = true := by decide
example : (match «$block_divide_1$fuel» (m := Option) 3 128 128 (pair 3 4) (pair 5 6) true (pair 0 0) (pair 1 0) with | none => true | some _ => false) = true := by decide

#print axioms entry_exact
#print axioms terminal_exact
#print axioms enter_step
#print axioms select_word_exact
#print axioms bring_exact
#print axioms no_subtract_exact
#print axioms subtract_exact
#print axioms step_exact
#print axioms loop_sufficient
#print axioms divide_fuel_sufficient
end Vesper.DdcWideDivisionLoopProof
