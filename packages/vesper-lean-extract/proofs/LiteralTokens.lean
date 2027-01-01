import DecisionExtracted
import ExtractorSoundness
import GrammarNonMalleability

/-!
# Integer literals from the source buffer to the range check

The width decisions agree for an arbitrary supplied magnitude. The word
decoder consumes the plain integer span returned by the number scanner.
Its success or overflow follows from unbounded positional arithmetic.
-/

namespace Vesper.DecisionCorrespondence

/-! ## Integer literal ranges (`ints.ves`) -/

open Vesper.GrammarNonMalleability.Classification (IntWidth inRange)

def litValue (v : «Vesper».«Lit») : Int :=
  let magnitude : Int := (v.«hi».toNat * 2 ^ 64 + v.«mag».toNat : Nat)
  if v.«neg» then -magnitude else magnitude

private theorem shifted_one :
    «Vesper».«wrapping_shl_u64» 1 7 = 128 ∧ «Vesper».«wrapping_shl_u64» 1 8 = 256 ∧
    «Vesper».«wrapping_shl_u64» 1 15 = 32768 ∧ «Vesper».«wrapping_shl_u64» 1 16 = 65536 ∧
    «Vesper».«wrapping_shl_u64» 1 31 = 2147483648 ∧ «Vesper».«wrapping_shl_u64» 1 32 = 4294967296 ∧
    «Vesper».«wrapping_shl_u64» 1 63 = 9223372036854775808 := by decide

/-- The type checker accepts a literal for a width exactly when the value is
in that width's range. A negative literal is never zero. -/
theorem fits_width_iff_in_range (w : IntWidth) (v : «Vesper».«Lit»)
    (nonzero : v.«neg» = true → v.«hi» ≠ 0 ∨ v.«mag» ≠ 0) :
    «Vesper».«fits_width» (UInt32.ofNat w.bits) (!w.isSigned) v = true ↔
      inRange w (litValue v) := by
  obtain ⟨s7, s8, s15, s16, s31, s32, s63⟩ := shifted_one
  obtain ⟨neg, mag, hi⟩ := v
  have magBound := mag.toNat_lt
  have hiBound := hi.toNat_lt
  have hiZero : hi = 0 ↔ hi.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have magZero : mag = 0 ↔ mag.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  cases w <;> cases neg <;>
    simp [«Vesper».«fits_width», IntWidth.bits, IntWidth.isSigned, inRange, litValue, Id.run, pure,
      s7, s8, s15, s16, s31, s32, s63] at nonzero ⊢ <;>
    by_cases zero : hi = 0 <;> (try have := mt hiZero.mpr zero) <;>
    (try simp [zero, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at nonzero ⊢)
  all_goals (repeat' split)
  all_goals (try simp [← UInt64.toNat_inj])
  all_goals (intros; omega)

/-! ## Suffixed literals in the parser (`util.ves`) -/

/-- The value of the two words of a literal's magnitude. -/
def magnitude (hi lo : UInt64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

private theorem all_set_words :
    «Vesper».«all_set» 7 = (127, 0) ∧ «Vesper».«all_set» 8 = (255, 0) ∧
    «Vesper».«all_set» 15 = (32767, 0) ∧ «Vesper».«all_set» 16 = (65535, 0) ∧
    «Vesper».«all_set» 31 = (2147483647, 0) ∧ «Vesper».«all_set» 32 = (4294967295, 0) ∧
    «Vesper».«all_set» 63 = (9223372036854775807, 0) ∧
    «Vesper».«all_set» 64 = (18446744073709551615, 0) ∧
    «Vesper».«all_set» 127 = (18446744073709551615, 9223372036854775807) ∧
    «Vesper».«all_set» 128 = (18446744073709551615, 18446744073709551615) := by decide

/-- The parser accepts a suffixed literal exactly when its value is in the
range of the suffix, with or without a `-` before it. -/
theorem suffixed_literal_fits_iff_in_range (w : IntWidth) (negated : Bool) (hi lo : UInt64) :
    «Vesper».«suffixed_magnitude_fits» (UInt64.ofNat w.bits) w.isSigned negated hi lo = true ↔
      inRange w (if negated then -(magnitude hi lo : Int) else (magnitude hi lo : Int)) := by
  obtain ⟨a7, a8, a15, a16, a31, a32, a63, a64, a127, a128⟩ := all_set_words
  have loBound := lo.toNat_lt
  have hiBound := hi.toNat_lt
  have hiZero : hi = 0 ↔ hi.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have loZero : lo = 0 ↔ lo.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have less : ∀ x : UInt64, x ≠ 0 → (x - 1).toNat = x.toNat - 1 := by
    intro x nonzero
    have : x.toNat ≠ 0 := fun h => nonzero (UInt64.toNat_inj.mp h)
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), one]
  cases w <;> cases negated <;>
    simp [«Vesper».«suffixed_magnitude_fits», IntWidth.bits, IntWidth.isSigned, inRange,
      magnitude, Id.run, pure, a7, a8, a15, a16, a31, a32, a63, a64, a127, a128] <;>
    by_cases hz : hi = 0 <;> (try have := mt hiZero.mpr hz) <;> (try have := less hi hz) <;>
    by_cases lz : lo = 0 <;> (try have := mt loZero.mpr lz) <;> (try have := less lo lz) <;>
    (try simp [hz, lz, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj])
  all_goals (repeat' split)
  all_goals (try simp)
  all_goals (intros; omega)

/-- The parser's range rule for a suffixed literal agrees with the type
checker's. A `-` before zero leaves it zero. -/
theorem suffixed_literal_matches_checker (w : IntWidth) (negated : Bool) (hi lo : UInt64) :
    «Vesper».«suffixed_magnitude_fits» (UInt64.ofNat w.bits) w.isSigned negated hi lo =
      «Vesper».«fits_width» (UInt32.ofNat w.bits) (!w.isSigned)
        ⟨negated && !(hi == 0 && lo == 0), lo, hi⟩ := by
  have hiZero : hi = 0 ↔ hi.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have loZero : lo = 0 ↔ lo.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have value : litValue ⟨negated && !(hi == 0 && lo == 0), lo, hi⟩ =
      if negated then -(magnitude hi lo : Int) else (magnitude hi lo : Int) := by
    by_cases zero : hi = 0 ∧ lo = 0
    · obtain ⟨rfl, rfl⟩ := zero
      cases negated <;> simp [litValue, magnitude]
    · have both : (hi == 0 && lo == 0) = false := by simpa using zero
      cases negated <;> simp [litValue, magnitude, both]
  have nonzero : (negated && !(hi == 0 && lo == 0)) = true → hi ≠ 0 ∨ lo ≠ 0 := by
    intro h
    by_cases zero : hi = 0 ∧ lo = 0
    · obtain ⟨rfl, rfl⟩ := zero
      simp at h
    · exact Decidable.not_and_iff_or_not.mp zero
  rw [Bool.eq_iff_iff, suffixed_literal_fits_iff_in_range,
    fits_width_iff_in_range w _ nonzero, value]

/-! ## Integer token decoding (`parse.ves` and `util.ves`)

The reference calculation uses unbounded positional arithmetic. The proof
connects it to the checked operations and the recursive fuel companion of
the word loop, including the digit and overflow returns. The final section obtains
the bounds and alphabet for plain integer results of the number scanner. -/

namespace Literal

open Vesper.ExtractorSoundness.UnsignedArithmetic

abbrev separator : UInt8 := '_'.toNat.toUInt8
private abbrev leadingZero : UInt8 := '0'.toNat.toUInt8

def digit (c : UInt8) : Nat :=
  if '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat then c.toNat - '0'.toNat
  else if 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'f'.toNat then c.toNat - 'a'.toNat + 10
  else if 'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'F'.toNat then c.toNat - 'A'.toNat + 10
  else 16

/-- The production decoder returns 16 for a byte outside the hex alphabet. -/
theorem hex_value_exact (c : UInt8) : (hex_value c).toNat = digit c := by
  have all : ∀ b : Fin 256, (hex_value (UInt8.ofNat b.val)).toNat =
      digit (UInt8.ofNat b.val) := by decide +kernel
  simpa using all ⟨c.toNat, c.toNat_lt⟩

def radix (c : UInt8) : Nat :=
  if c = 'B'.toNat.toUInt8 ∨ c = 'b'.toNat.toUInt8 then 2
  else if c = 'O'.toNat.toUInt8 ∨ c = 'o'.toNat.toUInt8 then 8
  else if c = 'X'.toNat.toUInt8 ∨ c = 'x'.toNat.toUInt8 then 16
  else 10

theorem integer_radix_exact (c : UInt8) : (integer_radix c).toNat = radix c := by
  have all : ∀ b : Fin 256, (integer_radix (UInt8.ofNat b.val)).toNat =
      radix (UInt8.ofNat b.val) := by decide +kernel
  simpa using all ⟨c.toNat, c.toNat_lt⟩

private theorem word_id (x : UInt64) : UInt64.ofInt (Int.ofNat x.toNat) = x := by
  have bound := x.toNat_lt
  apply UInt64.toNat_inj.mp
  simp [UInt64.ofInt]
  omega

private theorem mul_checked (x y : UInt64) :
    checked_mul_u64 x y =
      if x.toNat * y.toNat < 2 ^ 64 then some (UInt64.ofNat (x.toNat * y.toNat)) else none := by
  change (if ((mul_wide (UInt64.ofInt (Int.ofNat x.toNat)) (UInt64.ofInt (Int.ofNat y.toNat))).2 != 0)
    then none else some (UInt64.ofInt (Int.ofNat
      (mul_wide (UInt64.ofInt (Int.ofNat x.toNat)) (UInt64.ofInt (Int.ofNat y.toNat))).1.toNat))) = _
  rw [word_id, word_id, word_id, show mul_wide x y = wideMultiply64 x y by rfl]
  obtain ⟨lo, hi⟩ := wideMultiply64_words x y
  have low : (wideMultiply64 x y).1 = UInt64.ofNat (x.toNat * y.toNat) :=
    UInt64.toNat_inj.mp lo
  change (wideMultiply64 x y).2.toNat = x.toNat * y.toNat / 2 ^ 64 at hi
  have zero : (wideMultiply64 x y).2 = 0 ↔ x.toNat * y.toNat / 2 ^ 64 = 0 := by
    rw [← UInt64.toNat_inj, hi]
    rfl
  simp only [low, bne_iff_ne, ne_eq, zero]
  split <;> split <;> first | rfl | omega

private theorem add_checked (x y : UInt64) :
    checked_add_u64 x y =
      if x.toNat + y.toNat < 2 ^ 64 then some (UInt64.ofNat (x.toNat + y.toNat)) else none := by
  change (if decide (x + y < x) then none else some (x + y)) = _
  have sum : x + y = UInt64.ofNat (x.toNat + y.toNat) :=
    UInt64.toNat_inj.mp (UInt64.toNat_add x y)
  have bx := x.toNat_lt
  have by' := y.toNat_lt
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, sum, UInt64.toNat_ofNat']
  split <;> split <;> first | rfl | omega

variable {M : Type → Type} [Monad M] [VesperDiverge M]

private noncomputable abbrev loop (fuel : Nat) (i last : UInt64) (seen : Bool)
    (base acc : UInt64) (src : Array UInt8) : M (Bool × UInt64) :=
  «$block_integer_word_8$fuel» fuel i last base acc seen src

private theorem at_end (fuel : Nat) (i : UInt64) (seen : Bool)
    (base acc : UInt64) (src : Array UInt8) :
    loop (M := M) (fuel + 2) i i seen base acc src = pure (seen, acc) := by
  unfold loop
  rw [«$block_integer_word_8$fuel»]
  simp only [show ¬i < i by rw [UInt64.lt_iff_toNat_lt]; omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

-- A digit visits blocks 8, 9, 11, 15, 16, 19, 18, 23, 22, 13 and 26. A
-- separator visits 8, 9, 12, 13 and 26, leaving six more steps for the suffix.
private theorem step (f : Nat) (i last : UInt64) (seen : Bool)
    (base acc : UInt64) (src : Array UInt8) (before : i < last) :
    loop (M := M) (f + 11) i last seen base acc src =
      if byte src i = separator then loop (f + 6) (i + 1) last seen base acc src
      else if base ≤ hex_value (byte src i) then pure (false, 0)
      else
        match checked_mul_u64 acc base with
        | none => pure (false, 0)
        | some product =>
          match checked_add_u64 product (hex_value (byte src i)) with
          | none => pure (false, 0)
          | some next => loop f (i + 1) last true base next src := by
  unfold loop
  rw [«$block_integer_word_8$fuel»]
  simp only [before, decide_true, ↓reduceIte]
  rw [«$block_integer_word_9$fuel»]
  simp only [bne_iff_ne, show (95 : UInt8) = separator by rfl]
  by_cases sep : byte src i = separator
  · simp only [sep, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  · simp only [sep, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [«$block_integer_word_11$fuel»]
    dsimp only
    by_cases large : base ≤ hex_value (byte src i)
    · simp only [ge_iff_le, large, decide_true, ↓reduceIte]
      rfl
    · simp only [ge_iff_le, large, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [«$block_integer_word_15$fuel»]
      rw [«$block_integer_word_16$fuel»]
      dsimp only
      cases h : checked_mul_u64 acc base with
      | none => rfl
      | some p =>
        simp only [«$block_integer_word_19$fuel», «$block_integer_word_18$fuel»]
        cases h' : checked_add_u64 p (hex_value (byte src i)) <;> rfl

/-- A byte interval from an integer token, excluding any prefix and suffix.
The lexer is responsible for the digit alphabet and separator placement. -/
def value (base : Nat) : Nat → List UInt8 → Nat
  | v, [] => v
  | v, c :: rest =>
    value base (if c = separator then v else v * base + digit c) rest

/-- A token byte is a separator or a digit below the base. -/
def allowed (base : Nat) (c : UInt8) : Bool :=
  c == separator || decide (digit c < base)

def result (seen : Bool) (base v : Nat) (bytes : List UInt8) : Bool × UInt64 :=
  if bytes.all (allowed base) = true ∧ value base v bytes < 2 ^ 64 then
    (seen || bytes.any (· != separator), UInt64.ofNat (value base v bytes))
  else (false, 0)

private theorem monotone {base : Nat} (pos : 0 < base) (v : Nat) (bytes : List UInt8) :
    v ≤ value base v bytes := by
  induction bytes generalizing v with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [value]
    refine Nat.le_trans ?_ (ih _)
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_mul_of_pos_right v pos) (Nat.le_add_right ..)

private theorem overflow {base v : Nat} (pos : 0 < base) (large : 2 ^ 64 ≤ v)
    (bytes : List UInt8) : result true base v bytes = (false, 0) := by
  exact ite_eq_right fun fit =>
    Nat.not_lt.mpr (Nat.le_trans large (monotone pos _ _)) fit.2

private theorem consumed {c : UInt8} (next : c ≠ separator) (base : Nat) (small : digit c < base)
    (seen : Bool) (v : Nat) (rest : List UInt8) :
    result seen base v (c :: rest) = result true base (v * base + digit c) rest := by
  have digitSeen := bne_iff_ne.mpr next
  have fit : allowed base c = true := by simp [allowed, small]
  simp only [result, value, ite_eq_right next, List.any_cons, List.all_cons, fit, digitSeen,
    Bool.true_and, Bool.true_or, Bool.or_true]

private theorem rejected {c : UInt8} (next : c ≠ separator) (base : Nat) (large : base ≤ digit c)
    (seen : Bool) (v : Nat) (rest : List UInt8) :
    result seen base v (c :: rest) = (false, 0) := by
  have bad : allowed base c = false := by
    simp only [allowed, beq_eq_false_iff_ne.mpr next, Bool.false_or]
    exact decide_eq_false (Nat.not_lt.mpr large)
  simp [result, bad]

private theorem byte_at (src : Array UInt8) (i : UInt64) (hi : i.toNat < src.toList.length) :
    src.toList.drop i.toNat = byte src i :: src.toList.drop (i.toNat + 1) := by
  rw [List.drop_eq_getElem_cons hi]
  have h : i.toNat < src.size := by simpa using hi
  simp [byte, Id.run, pure, h]

private theorem next_index {i last : UInt64} (before : i < last) :
    (i + 1).toNat = i.toNat + 1 := by
  have high := last.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at before
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

-- In addition to the digit blocks, the loop needs its test and exit.
private theorem scan (n fuel : Nat) (src : Array UInt8) (i last base acc : UInt64)
    (seen : Bool) (pos : 0 < base.toNat) (bounded : last.toNat ≤ src.size)
    (span : i.toNat + n = last.toNat) (enough : 11 * n + 2 ≤ fuel) :
    loop (M := M) fuel i last seen base acc src =
      pure (result seen base.toNat acc.toNat ((src.toList.drop i.toNat).take n)) := by
  induction n generalizing i fuel seen acc with
  | zero =>
    have eq : i = last := UInt64.toNat_inj.mp (by omega)
    subst i
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ fuel by omega)
    rw [Nat.add_comm, at_end]
    simp [result, value, acc.toNat_lt]
  | succ n ih =>
    have before : i < last := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have post := next_index before
    have ix : i.toNat < src.toList.length := by rw [Array.length_toList]; omega
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ fuel by omega)
    rw [Nat.add_comm 11, step _ _ _ _ _ _ _ before, byte_at src i ix, List.take_succ_cons]
    by_cases sep : byte src i = separator
    · rw [ite_eq_left sep, ih (f + 6) (i + 1) acc seen (by omega) (by omega), post]
      simp [result, value, allowed, sep]
    rw [ite_eq_right sep]
    by_cases large : base ≤ hex_value (byte src i)
    · rw [ite_eq_left large, rejected sep]
      rwa [UInt64.le_iff_toNat_le, hex_value_exact] at large
    have small : digit (byte src i) < base.toNat := by
      rw [UInt64.le_iff_toNat_le, hex_value_exact] at large
      omega
    rw [ite_eq_right large, consumed sep _ small, mul_checked]
    by_cases mulFits : acc.toNat * base.toNat < 2 ^ 64
    · simp only [ite_eq_left mulFits, add_checked, UInt64.toNat_ofNat_of_lt' mulFits,
        hex_value_exact]
      by_cases sumFits : acc.toNat * base.toNat + digit (byte src i) < 2 ^ 64
      · simp only [ite_eq_left sumFits]
        rw [ih f (i + 1) _ true (by omega) (by omega), post, UInt64.toNat_ofNat_of_lt' sumFits]
      · rw [ite_eq_right sumFits, overflow pos (by omega)]
    · rw [ite_eq_right mulFits, overflow pos (by omega)]

def baseOf (src : Array UInt8) (s e : Nat) : Nat :=
  if 2 ≤ e - s ∧ src[s]?.getD 0 = leadingZero then radix (src[s + 1]?.getD 0) else 10

def first (src : Array UInt8) (s e : Nat) : Nat :=
  if baseOf src s e = 10 then s else s + 2

private theorem read_byte (src : Array UInt8) (i : UInt64) :
    byte src i = src[i.toNat]?.getD 0 := by
  simp [byte, Id.run, pure]
  cases src[i.toNat]? <;> rfl

theorem prefix_exact (src : Array UInt8) (s e : UInt64) (order : s.toNat ≤ e.toNat) :
    (integer_start src s e).1.toNat = first src s.toNat e.toNat ∧
    (integer_start src s e).2.toNat = baseOf src s.toNat e.toNat := by
  have span : 2 ≤ e - s ↔ 2 ≤ e.toNat - s.toNat := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr order)]
    rfl
  have ten (b : UInt8) : integer_radix b = 10 ↔ radix b = 10 := by
    rw [← UInt64.toNat_inj, integer_radix_exact]
    rfl
  by_cases pair : 2 ≤ e.toNat - s.toNat
  · have bound := e.toNat_lt
    have one : (s + 1).toNat = s.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have two : (s + 2).toNat = s.toNat + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    simp [integer_start, Id.run, pure, add, inc, first, baseOf, span, pair, read_byte, one, ten]
    by_cases zero : src[s.toNat]?.getD 0 = 48
    · by_cases decimal : radix (src[s.toNat + 1]?.getD 0) = 10 <;>
        simp [zero, decimal, integer_radix_exact, two]
    · simp [zero]
  · simp [integer_start, Id.run, pure, first, baseOf, span, pair]

def body (src : Array UInt8) (s e : Nat) : List UInt8 :=
  let start := first src s e
  (src.toList.drop start).take (e - start)

private theorem bounds (src : Array UInt8) (s e : Nat) (ordered : s ≤ e) :
    s ≤ first src s e ∧ first src s e ≤ e ∧ 0 < baseOf src s e := by
  have pos (c : UInt8) : 0 < radix c := by unfold radix; repeat' first | split | decide
  by_cases pair : 2 ≤ e - s
  · have nonzero : 0 < baseOf src s e := by unfold baseOf; split <;> first | apply pos | decide
    exact ⟨by unfold first; split <;> omega, by unfold first; split <;> omega, nonzero⟩
  · simp [first, baseOf, pair, ordered]

/-- The fuel companion of the production word decoder reads an ordered
interval in bounds. Six entry blocks and two terminal blocks suffice in
addition to at most eleven blocks per source byte, in any target monad. -/
theorem word_exact (src : Array UInt8) (s e : UInt64) (fuel : Nat)
    (fits : src.size < 2^64) (ordered : s.toNat ≤ e.toNat) (bounded : e.toNat ≤ src.size)
    (enough : 11 * (e.toNat - s.toNat) + 8 ≤ fuel) :
    «integer_word$fuel» (m := M) fuel src s e =
      pure (result false (baseOf src s.toNat e.toNat) 0 (body src s.toNat e.toNat)) := by
  have h := prefix_exact src s e ordered
  obtain ⟨lower, upper, pos⟩ := bounds src _ _ ordered
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ fuel by omega)
  have forward : ¬ s > e := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; omega
  have inside : ¬ e > Nat.toUInt64 src.size := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt,
      show (Nat.toUInt64 src.size).toNat = src.size from Nat.mod_eq_of_lt fits]
    omega
  cases entry : integer_start src s e with
  | mk i base =>
    rw [entry] at h
    obtain ⟨hi, hb⟩ := h
    dsimp only at hi hb
    rw [Nat.add_comm 6]
    simp only [«integer_word$fuel», «$block_integer_word_0$fuel», forward, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    simp only [«$block_integer_word_2$fuel», inside, decide_false]
    simp only [«$block_integer_word_3$fuel», Bool.false_eq_true, ↓reduceIte]
    simp only [«$block_integer_word_5$fuel», «$block_integer_word_6$fuel», entry]
    have valid : 0 < base.toNat := by rwa [hb]
    have size : i.toNat + (e.toNat - i.toNat) = e.toNat := by omega
    change loop (M := M) f i e false base 0 src = _
    rw [scan _ f _ _ _ _ _ _ valid bounded size (by omega)]
    simp only [body, hi, hb, UInt64.toNat_zero]

def number (src : Array UInt8) (s e : Nat) : Nat :=
  value (baseOf src s e) 0 (body src s e)

/-- The fast path succeeds precisely when at least one nonseparator
contributes and the unbounded positional value equals the returned word. -/
theorem word_success_iff (src : Array UInt8) (s e v : UInt64) (fuel : Nat)
    (fits : src.size < 2^64) (ordered : s.toNat ≤ e.toNat) (bounded : e.toNat ≤ src.size)
    (enough : 11 * (e.toNat - s.toNat) + 8 ≤ fuel) :
    «integer_word$fuel» (m := Option) fuel src s e = some (true, v) ↔
      (body src s.toNat e.toNat).any (· != separator) = true ∧
      (body src s.toNat e.toNat).all (allowed (baseOf src s.toNat e.toNat)) = true ∧
      number src s.toNat e.toNat = v.toNat := by
  rw [word_exact _ _ _ _ fits ordered bounded enough]
  unfold result number
  generalize body src s.toNat e.toNat = bytes
  generalize baseOf src s.toNat e.toNat = base
  simp only [pure, Option.some.injEq, Bool.false_or]
  split
  · rename_i fit
    obtain ⟨digits, small⟩ := fit
    simp only [Prod.mk.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' small, digits,
      true_and]
  · rename_i unfit
    have bound := v.toNat_lt
    simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, false_iff]
    rintro ⟨_, digits, eq⟩
    exact unfit ⟨digits, by omega⟩

/-- On a successful word decode, the same natural magnitude underlies the
suffix test and the type check. Negating zero is harmless in both. -/
theorem decoded_width (src : Array UInt8) (s e v : UInt64) (fuel : Nat)
    (fits : src.size < 2^64) (ordered : s.toNat ≤ e.toNat) (bounded : e.toNat ≤ src.size)
    (enough : 11 * (e.toNat - s.toNat) + 8 ≤ fuel)
    (read : «integer_word$fuel» (m := Option) fuel src s e = some (true, v))
    (w : IntWidth) (negated : Bool) :
    let n : Int := number src s.toNat e.toNat
    let fits := inRange w (if negated then -n else n)
    (suffixed_magnitude_fits (UInt64.ofNat w.bits) w.isSigned negated 0 v = true ↔ fits) ∧
    (fits_width (UInt32.ofNat w.bits) (!w.isSigned)
      ⟨negated && !(v == 0), v, 0⟩ = true ↔ fits) := by
  have val := ((word_success_iff _ _ _ _ _ fits ordered bounded enough).mp read).2.2
  have same := suffixed_literal_matches_checker w negated 0 v
  simp only [BEq.rfl, Bool.true_and] at same
  dsimp only
  rw [← same, val]
  have width := suffixed_literal_fits_iff_in_range w negated 0 v
  simpa [magnitude] using And.intro width width

/-- The Chapter 1 polynomial in decimal and hexadecimal, the final
counter value, and the first magnitude needing the wide path. -/
theorem wal_numerals :
    number "7".toUTF8.data 0 1 = 7 ∧ number "0x07".toUTF8.data 0 4 = 7 ∧
    number "18446744073709551615".toUTF8.data 0 20 = 2 ^ 64 - 1 ∧
    number "18_446_744_073_709_551_616".toUTF8.data 0 26 = 2 ^ 64 := by
  decide +kernel

end Literal

end Vesper.DecisionCorrespondence

/-!
## From an integer token to the decoded word

The lexer considers decimal digits, prefixes and floating alternatives in
parallel. The result below starts at its digit dispatch. Only a plain integer
result reaches the word decoder here. A separator-only hexadecimal body can
survive the lexer, so success still requires a contributing digit.
-/

namespace Vesper.DecisionCorrespondence.Literal

set_option maxHeartbeats 1400000

private noncomputable def choice (src : Array UInt8) (f : Nat)
    (stop floatStop decStop floatSuffix : UInt64) : Option (UInt8 × UInt64) :=
  if decide (floatSuffix > decStop) then some (k_suffixed_float, floatSuffix)
  else if decide (floatStop > stop) then some (k_float, floatStop)
  else («integer_suffix_end$fuel» (m := Option) f src stop).bind fun suffix =>
    if decide (suffix > stop) then some (k_suffixed_int, suffix)
    else some (k_int, stop)

private theorem choice_stop (src : Array UInt8) (f : Nat)
    (stop floatStop decStop floatSuffix e : UInt64)
    (token : choice src f stop floatStop decStop floatSuffix = some (k_int, e)) :
    e = stop := by
  have sf : k_suffixed_float ≠ k_int := by decide +kernel
  have fl : k_float ≠ k_int := by decide +kernel
  have si : k_suffixed_int ≠ k_int := by decide +kernel
  unfold choice at token
  split at token
  · simp only [Option.some.injEq, Prod.mk.injEq, sf, false_and] at token
  split at token
  · simp only [Option.some.injEq, Prod.mk.injEq, fl, false_and] at token
  obtain ⟨suffix, _, hit⟩ := Option.bind_eq_some_iff.mp token
  split at hit
  · simp only [Option.some.injEq, Prod.mk.injEq, si, false_and] at hit
  exact (Prod.mk.inj (Option.some.inj hit)).2.symm

private noncomputable def trySuffix (src : Array UInt8) (f : Nat)
    (digits stop floatStop decStop : UInt64) : Option (UInt8 × UInt64) :=
  if stop == digits then
    («float_suffix_end$fuel» (m := Option) f src decStop).bind (choice src f stop floatStop decStop)
  else choice src f stop floatStop decStop decStop

private theorem trySuffix_stop (src : Array UInt8) (f : Nat)
    (digits stop floatStop decStop e : UInt64)
    (token : trySuffix src f digits stop floatStop decStop = some (k_int, e)) :
    e = stop := by
  unfold trySuffix at token
  split at token
  · obtain ⟨suffix, _, hit⟩ := Option.bind_eq_some_iff.mp token
    exact choice_stop _ _ _ _ _ _ _ hit
  exact choice_stop _ _ _ _ _ _ _ token

private noncomputable def consider (src : Array UInt8) (f : Nat)
    (digits stop floatStop : UInt64) : Option (UInt8 × UInt64) :=
  if decide (floatStop > digits) then trySuffix src f digits stop floatStop floatStop
  else trySuffix src f digits stop floatStop digits

private theorem consider_stop (src : Array UInt8) (f : Nat)
    (digits stop floatStop e : UInt64)
    (token : consider src f digits stop floatStop = some (k_int, e)) :
    e = stop := by
  unfold consider at token
  split at token <;> exact trySuffix_stop _ _ _ _ _ _ _ token

private noncomputable def alternatives (src : Array UInt8) (f : Nat)
    (s digits stop : UInt64) : Option (UInt8 × UInt64) :=
  if decide (digits < src.size.toUInt64) && byte src digits == '.'.toNat.toUInt8 &&
      decide (inc digits < src.size.toUInt64) && is_digit (byte src (inc digits)) then
    consider src f digits stop (exponent src (scan_digits src (inc digits)))
  else if decide (exponent src digits > digits) then
    consider src f digits stop (exponent src digits)
  else consider src f digits stop s

private theorem alternatives_stop (src : Array UInt8) (f : Nat)
    (s digits stop e : UInt64)
    (token : alternatives src f s digits stop = some (k_int, e)) :
    e = stop := by
  unfold alternatives at token
  split at token
  · exact consider_stop _ _ _ _ _ _ token
  split at token <;> exact consider_stop _ _ _ _ _ _ token

private theorem number_cases (src : Array UInt8) (s : UInt64) (f : Nat) :
    «number$fuel» (m := Option) (f + 1) src s =
      let digits := scan_digits src (inc s)
      let stop := prefixed_digits src (add s 2) (integer_radix (byte src (inc s)))
      if byte src s == leadingZero && decide (inc s < src.size.toUInt64) then
        if decide (stop > add s 2) && decide (stop > digits) then
          alternatives src f s digits stop
        else alternatives src f s digits digits
      else alternatives src f s digits digits := by
  rfl

/-- Float and suffix competition can reject an integer candidate, but
a returned plain integer ends at one of the two digit runs. -/
theorem number_stop (src : Array UInt8) (s e : UInt64) (f : Nat)
    (token : «number$fuel» (m := Option) (f + 1) src s = some (k_int, e)) :
    e = scan_digits src (inc s) ∨
      (byte src s = leadingZero ∧ inc s < src.size.toUInt64 ∧ add s 2 < e ∧
       e = prefixed_digits src (add s 2) (integer_radix (byte src (inc s)))) := by
  rw [number_cases] at token
  dsimp only at token
  split at token
  · rename_i starts
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at starts
    split at token
    · rename_i wins
      simp only [Bool.and_eq_true, decide_eq_true_eq] at wins
      have eq := alternatives_stop _ _ _ _ _ _ token
      exact Or.inr ⟨starts.1, starts.2, eq.symm ▸ wins.1, eq⟩
    exact Or.inl (alternatives_stop _ _ _ _ _ _ token)
  exact Or.inl (alternatives_stop _ _ _ _ _ _ token)

-- A mask pair covers the ASCII alphabet. All other bytes end the run.
private abbrev maskBits : Nat := 64
private abbrev highBit : Nat := 128

def classHit (lo hi : UInt64) (byte : UInt8) : Bool :=
  let x := byte.toNat
  if x.blt maskBits then lo.toNat.testBit x
  else if x.blt highBit then hi.toNat.testBit (Nat.sub x maskBits)
  else false

def nextByte (b : Array UInt8) (p : Nat) := b[p]?.getD 0

def FirstOutside (b : Array UInt8) (p q : Nat) (test : UInt8 → Bool) : Prop :=
  p ≤ q ∧ q ≤ b.size ∧
    (q < b.size → ¬test (nextByte b q)) ∧
    ∀ i, p ≤ i → i < q → test (nextByte b i)

private def scanClass (a : Array UInt8) (lo hi : UInt64) :=
  (a.toList.findIdx? fun x => !(classHit lo hi x)).map Nat.toUInt64

private theorem run_end_call (b : Array UInt8) (p lo hi : UInt64) (inside : p < b.size.toUInt64) :
    run_end b p lo hi = match scanClass (b.extract p.toNat b.size.toUInt64.toNat) lo hi with
      | some j => p+j
      | none => b.size.toUInt64 := by
  have go : ¬p ≥ b.size.toUInt64 := UInt64.not_le.mpr inside
  simp only [run_end, «$block_run_end_0», «$block_run_end_2», Id.run, pure, go, decide_false,
    Bool.false_eq_true, ite_false]
  change (match scanClass (b.extract p.toNat b.size.toUInt64.toNat) lo hi with
    | some j => «$block_run_end_5» j p
    | none => «$block_run_end_6» b.size.toUInt64) = _
  cases scanClass (b.extract p.toNat b.size.toUInt64.toNat) lo hi <;> rfl

/-- The scanner consumes precisely the maximal initial run described by both masks. -/
theorem run_end_exact (b : Array UInt8) (p lo hi : UInt64)
    (fits : b.size < 2^64) (inside : p.toNat ≤ b.size) :
    FirstOutside b p.toNat (run_end b p lo hi).toNat (classHit lo hi) := by
  have size : b.size.toUInt64.toNat = b.size := Nat.mod_eq_of_lt fits
  by_cases done : p ≥ b.size.toUInt64
  · have atEnd : p.toNat = b.size := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, size] at done
      omega
    have endAt : run_end b p lo hi = b.size.toUInt64 := by
      simp only [run_end, «$block_run_end_0», Id.run, pure, done, decide_true, ite_true]
      rfl
    rw [endAt, size, atEnd, FirstOutside]
    grind
  rw [run_end_call _ _ _ _ (UInt64.not_le.mp done), size, scanClass]
  let a := (b.extract p.toNat b.size).toList
  have len : a.length = b.size-p.toNat := by simp [a]
  have get (i : Nat) (lt : i < a.length) : a[i] = nextByte b (p.toNat+i) := by
    simp only [a, Array.getElem_toList, Array.getElem_extract, nextByte,
      Array.getElem?_eq_getElem (by omega : p.toNat+i < b.size), Option.getD_some]
  cases eq : a.findIdx? (fun x => !(classHit lo hi x)) with
  | none =>
    rw [List.findIdx?_eq_none_iff] at eq
    change FirstOutside b p.toNat b.size.toUInt64.toNat _
    rw [size]
    refine ⟨inside, Nat.le_refl _, fun h => False.elim (Nat.lt_irrefl _ h), ?_⟩
    intro i start before
    have lt : i-p.toNat < a.length := by omega
    have member := eq _ (List.getElem_mem lt)
    rw [get _ lt, Nat.add_sub_of_le start] at member
    simpa only [Bool.not_eq_false'] using member
  | some j =>
    obtain ⟨lt, exit, all⟩ := List.findIdx?_eq_some_iff_getElem.mp eq
    change FirstOutside b p.toNat (p+j.toUInt64).toNat _
    rw [UInt64.toNat_add, show j.toUInt64.toNat = j by exact Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro _
      rw [← get _ lt]
      simpa only [Bool.not_eq_true', Bool.not_eq_true] using exit
    · intro i start before
      have member := all (i-p.toNat) (by omega)
      rw [get, Nat.add_sub_of_le start] at member
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using member

private abbrev separatorMask : UInt64 := 2147483648
private abbrev hexMask : UInt64 := 543313363070

private def lowMask (r : UInt64) : UInt64 :=
  shl (shl 1 (narrow r) - 1) (UInt32.ofInt (Int.ofNat leadingZero.toNat))

/-- All byte values, including non-ASCII bytes, classified against the
decimal, hexadecimal, binary and octal masks that the scanner passes. -/
theorem mask_exact (c : UInt8) :
    classHit digit_class separatorMask c = allowed 10 c ∧
    classHit digit_class hexMask c = allowed 16 c ∧
    classHit (lowMask 2) separatorMask c = allowed 2 c ∧
    classHit (lowMask 8) separatorMask c = allowed 8 c := by
  have all : ∀ b : Fin 256,
      let x := UInt8.ofNat b.val
      classHit digit_class separatorMask x = allowed 10 x ∧
      classHit digit_class hexMask x = allowed 16 x ∧
      classHit (lowMask 2) separatorMask x = allowed 2 x ∧
      classHit (lowMask 8) separatorMask x = allowed 8 x := by decide +kernel
  simpa using all ⟨c.toNat, c.toNat_lt⟩

private def offset (c : UInt8) : UInt64 :=
  UInt64.ofInt (Int.ofNat (c - leadingZero).toNat)

private theorem ascii_exact (c : UInt8) :
    (is_digit c = true → (offset c).toNat = digit c ∧ digit c < 10) ∧
    (allowed 10 c = true → radix c = 10) := by
  have all : ∀ b : Fin 256, let x := UInt8.ofNat b.val
      (is_digit x = true → (offset x).toNat = digit x ∧ digit x < 10) ∧
      (allowed 10 x = true → radix x = 10) := by decide +kernel
  simpa using all ⟨c.toNat, c.toNat_lt⟩

private theorem radix_cases (c : UInt8) :
    integer_radix c = 2 ∨ integer_radix c = 8 ∨ integer_radix c = 16 ∨ integer_radix c = 10 := by
  have all : ∀ b : Fin 256, let r := integer_radix (UInt8.ofNat b.val)
      r = 2 ∨ r = 8 ∨ r = 16 ∨ r = 10 := by decide +kernel
  simpa using all ⟨c.toNat, c.toNat_lt⟩

private theorem scanner_byte (src : Array UInt8) (i : UInt64) :
    byte src i = nextByte src i.toNat :=
  read_byte src i

private theorem plus_one (s : UInt64) (fit : s.toNat + 1 < 2^64) :
    (inc s).toNat = s.toNat + 1 := by
  change (s + 1).toNat = _
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt fit]

private theorem include_first (src : Array UInt8) (p q base : Nat)
    (head : allowed base (nextByte src p) = true)
    (tail : FirstOutside src (p + 1) q (allowed base)) :
    FirstOutside src p q (allowed base) := by
  obtain ⟨lower, upper, stop, inside⟩ := tail
  refine ⟨by omega, upper, stop, ?_⟩
  intro i start last
  rcases Nat.eq_or_lt_of_le start with h | h
  · rwa [← h]
  exact inside i h last

private theorem small_radix_call (src : Array UInt8) (p r : UInt64)
    (small : r = 2 ∨ r = 8) :
    prefixed_digits src p r =
      if decide (p ≥ src.size.toUInt64) then p
      else if !is_digit (byte src p) then p
      else if decide (offset (byte src p) ≥ r) then p
      else run_end src (inc p) (lowMask r) separatorMask := by
  rcases small with rfl | rfl <;> rfl

private theorem small_radix_run (src : Array UInt8) (p r : UInt64)
    (small : r = 2 ∨ r = 8) (fits : src.size < 2^64)
    (used : p < prefixed_digits src p r) :
    FirstOutside src p.toNat (prefixed_digits src p r).toNat (allowed r.toNat) := by
  rw [small_radix_call _ _ _ small] at used ⊢
  have irrefl : ¬ p < p := by rw [UInt64.lt_iff_toNat_lt]; omega
  split at used
  · exact (irrefl used).elim
  rename_i inside
  rw [ite_eq_right inside]
  split at used
  · exact (irrefl used).elim
  rename_i decimal
  rw [ite_eq_right decimal]
  split at used
  · exact (irrefl used).elim
  rename_i valid
  rw [ite_eq_right valid]
  simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
    show src.size.toUInt64.toNat = src.size by exact Nat.mod_eq_of_lt fits] at inside valid
  have lead : is_digit (byte src p) = true := by simpa using decimal
  rw [((ascii_exact _).1 lead).1] at valid
  have ok : allowed r.toNat (nextByte src p.toNat) = true := by
    rw [← scanner_byte, allowed, Bool.or_eq_true]
    exact Or.inr (decide_eq_true (by omega))
  apply include_first _ _ _ _ ok
  have step := plus_one p (by omega)
  have run := run_end_exact src (inc p) (lowMask r) separatorMask fits (by omega)
  have eq : classHit (lowMask r) separatorMask = allowed r.toNat := by
    funext c
    rcases small with rfl | rfl
    · exact (mask_exact c).2.2.1
    exact (mask_exact c).2.2.2
  rwa [eq, step] at run

/-- Binary and octal require a first digit. The hexadecimal mask admits
a leading separator and the word decoder checks for an actual digit. -/
theorem prefixed_run (src : Array UInt8) (p : UInt64) (c : UInt8)
    (fits : src.size < 2^64) (start : p.toNat ≤ src.size)
    (used : p < prefixed_digits src p (integer_radix c)) :
    radix c ≠ 10 ∧
      FirstOutside src p.toNat (prefixed_digits src p (integer_radix c)).toNat (allowed (radix c)) := by
  rw [← integer_radix_exact]
  rcases radix_cases c with h | h | h | h <;> rw [h] at used ⊢
  · exact ⟨by decide, small_radix_run src p _ (Or.inl rfl) fits used⟩
  · exact ⟨by decide, small_radix_run src p _ (Or.inr rfl) fits used⟩
  · refine ⟨by decide, ?_⟩
    have run := run_end_exact src p digit_class hexMask fits start
    rw [show classHit digit_class hexMask = allowed 16 from funext fun x =>
      (mask_exact x).2.1] at run
    exact run
  change p < p at used
  rw [UInt64.lt_iff_toNat_lt] at used
  omega

private theorem decimal_run (src : Array UInt8) (s : UInt64)
    (fits : src.size < 2^64) (start : s.toNat < src.size)
    (dispatch : is_digit (byte src s) = true) :
    let e := (scan_digits src (inc s)).toNat
    s.toNat < e ∧ baseOf src s.toNat e = 10 ∧
      FirstOutside src s.toNat e (allowed 10) := by
  have one := plus_one s (by omega)
  have tail := run_end_exact src (inc s) digit_class separatorMask fits (by omega)
  rw [show classHit digit_class separatorMask = allowed 10 from funext fun x =>
    (mask_exact x).1, one] at tail
  have lead : allowed 10 (nextByte src s.toNat) = true := by
    rw [← scanner_byte, allowed, Bool.or_eq_true]
    exact Or.inr (decide_eq_true ((ascii_exact _).1 dispatch).2)
  have run := include_first _ _ _ _ lead tail
  refine ⟨tail.1, ?_, run⟩
  unfold baseOf
  split
  · rename_i starts
    change 2 ≤ (run_end src (inc s) digit_class separatorMask).toNat - s.toNat ∧ _ at starts
    exact (ascii_exact _).2 (run.2.2.2 (s.toNat + 1) (by omega) (by omega))
  rfl

/-- For a digit dispatch returning a plain integer the exact body is
nonempty, in bounds and maximal for the radix read by the parser. -/
theorem number_span (src : Array UInt8) (s e : UInt64) (f : Nat)
    (fits : src.size < 2^64) (start : s.toNat < src.size)
    (dispatch : is_digit (byte src s) = true)
    (token : «number$fuel» (m := Option) (f + 1) src s = some (k_int, e)) :
    s.toNat < e.toNat ∧ first src s.toNat e.toNat < e.toNat ∧
      FirstOutside src (first src s.toNat e.toNat) e.toNat
        (allowed (baseOf src s.toNat e.toNat)) := by
  rcases number_stop _ _ _ _ token with decimal | ⟨zero, room, more, pref⟩
  · subst e
    obtain ⟨lower, base, run⟩ := decimal_run src s fits start dispatch
    simp only [first, base, ↓reduceIte]
    exact ⟨lower, lower, run⟩
  have one := plus_one s (by omega)
  rw [UInt64.lt_iff_toNat_lt, one,
    show src.size.toUInt64.toNat = src.size by exact Nat.mod_eq_of_lt fits] at room
  have two : (add s 2).toNat = s.toNat + 2 := by
    change (s + 2).toNat = _
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have wins := more
  rw [pref] at wins
  rw [UInt64.lt_iff_toNat_lt, two] at more
  obtain ⟨nondecimal, run⟩ := prefixed_run src _ _ fits (by rw [two]; omega) wins
  have base : baseOf src s.toNat e.toNat = radix (byte src (inc s)) := by
    unfold baseOf
    have hzero : src[s.toNat]?.getD 0 = leadingZero := (scanner_byte src s).symm.trans zero
    rw [ite_eq_left ⟨by omega, hzero⟩, scanner_byte, one, nextByte]
  rw [two, ← pref] at run
  simp only [first, base, nondecimal, ↓reduceIte]
  exact ⟨by omega, more, run⟩

private theorem body_allowed (src : Array UInt8) (s e : Nat)
    (run : FirstOutside src (first src s e) e (allowed (baseOf src s e))) :
    (body src s e).all (allowed (baseOf src s e)) = true := by
  rw [List.all_eq_true]
  intro c member
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp member
  simp only [body, List.length_take, List.length_drop, Array.length_toList] at hj
  have inside := run.2.2.2 (first src s e + j) (by omega) (by omega)
  have lt : first src s e + j < src.size := by omega
  simpa [body, nextByte, Array.getElem?_eq_getElem lt] using inside

/-- Exact fast-path success from the lexer's return. This also covers
separator-only bodies and magnitudes for which the parser tries a wide word. -/
theorem token_word_iff (src : Array UInt8) (s e v : UInt64) (f fuel : Nat)
    (fits : src.size < 2^64) (start : s.toNat < src.size)
    (dispatch : is_digit (byte src s) = true)
    (token : «number$fuel» (m := Option) (f + 1) src s = some (k_int, e))
    (enough : 11 * (e.toNat - s.toNat) + 8 ≤ fuel) :
    «integer_word$fuel» (m := Option) fuel src s e = some (true, v) ↔
      (body src s.toNat e.toNat).any (· != separator) = true ∧
      number src s.toNat e.toNat = v.toNat := by
  obtain ⟨lower, _, run⟩ := number_span _ _ _ _ fits start dispatch token
  rw [word_success_iff _ _ _ _ _ fits (Nat.le_of_lt lower) run.2.1 enough]
  simp only [body_allowed _ _ _ run, true_and]

open Vesper.GrammarNonMalleability.Classification (IntWidth inRange)

/-- The lexer's plain integer and the parser's successful fast path suffice
to obtain the type checker's signed or unsigned range decision. -/
theorem token_width (src : Array UInt8) (s e v : UInt64) (f fuel : Nat)
    (fits : src.size < 2^64) (start : s.toNat < src.size)
    (dispatch : is_digit (byte src s) = true)
    (token : «number$fuel» (m := Option) (f + 1) src s = some (k_int, e))
    (enough : 11 * (e.toNat - s.toNat) + 8 ≤ fuel)
    (read : «integer_word$fuel» (m := Option) fuel src s e = some (true, v))
    (w : IntWidth) (negated : Bool) :
    let n : Int := number src s.toNat e.toNat
    fits_width (UInt32.ofNat w.bits) (!w.isSigned) ⟨negated && !(v == 0), v, 0⟩ = true ↔
      inRange w (if negated then -n else n) := by
  obtain ⟨lower, _, _, upper, _⟩ := number_span _ _ _ _ fits start dispatch token
  exact (decoded_width _ _ _ _ _ fits (Nat.le_of_lt lower) upper enough read w negated).2

-- These short inputs give the suffix lookahead and word decoder the same
-- budget. The general word bound above needs at most 63 steps here.
private abbrev exampleFuel : Nat := 64

/-- The hexadecimal scan permits separators before the first digit.
The word decoder distinguishes a missing digit from a decoded zero. -/
theorem separator_cases :
    let empty := "0x___,".toUTF8.data
    let zero := "0x_0,".toUTF8.data
    «number$fuel» (m := Option) exampleFuel empty 0 = some (k_int, 5) ∧
    «integer_word$fuel» (m := Option) exampleFuel empty 0 5 = some (false, 0) ∧
    «number$fuel» (m := Option) exampleFuel zero 0 = some (k_int, 4) ∧
    «integer_word$fuel» (m := Option) exampleFuel zero 0 4 = some (true, 0) := by
  decide +kernel

end Vesper.DecisionCorrespondence.Literal
