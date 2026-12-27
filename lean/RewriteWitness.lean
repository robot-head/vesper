
/-!
# Mathematical replay of rewrite witnesses and their side conditions

The semantic functions below describe strict, deterministic integer expressions
with one empty abortive overflow failure. They do not model arbitrary effects,
source binding, Rust admission/checking, code generation, or machine execution.
Generated declarations reference earlier semantic functions and equality proofs;
sharing those declarations does not give expression evaluation a CSE/let meaning.

Constants require an explicit range proof. Unsigned values decode through
`toNat`, signed i64 values through two's-complement `toInt`; the nominal Value
wrapper keeps u64 and i64 distinct despite their common bit width.
-/

namespace Vesper.RewriteWitness

inductive Kind where
  | u8 | u32 | u64 | i64

def Kind.width : Kind → Nat
  | .u8 => 8
  | .u32 => 32
  | .u64 | .i64 => 64

structure Value (k : Kind) where
  bits : BitVec k.width
  deriving DecidableEq

abbrev Env (k : Kind) := Nat → Value k
abbrev Sem (k : Kind) := Env k → Option (Value k)

private def lower : Kind → Int
  | .i64 => -9223372036854775808
  | _ => 0

private def upper : Kind → Int
  | .u8 => 255
  | .u32 => 4294967295
  | .u64 => 18446744073709551615
  | .i64 => 9223372036854775807

def Fits (k : Kind) (n : Int) : Prop := lower k ≤ n ∧ n ≤ upper k

instance (k : Kind) (n : Int) : Decidable (Fits k n) :=
  inferInstanceAs (Decidable (lower k ≤ n ∧ n ≤ upper k))

def toInt {k : Kind} (v : Value k) : Int :=
  match k with
  | .i64 => v.bits.toInt
  | .u8 | .u32 | .u64 => v.bits.toNat

def literalValue (k : Kind) (n : Int) (h : Fits k n) : Value k :=
  let _ := h
  ⟨BitVec.ofInt k.width n⟩

-- Work directly over Nat here. Some Std signed-bound helpers, and omega
-- applied to an unsplit conjunction, introduce Classical.choice in Lean 4.37.1.
private theorem signedNatBounds (n : Nat) (h : n < 18446744073709551616) :
    -9223372036854775808 ≤
      (if 2 * n < 18446744073709551616 then (n : Int) else (n : Int) - 18446744073709551616) ∧
    (if 2 * n < 18446744073709551616 then (n : Int) else (n : Int) - 18446744073709551616)
      ≤ 9223372036854775807 := by
  by_cases hc : 2 * n < 18446744073709551616
  · simp only [ite_eq_left hc]
    constructor <;> omega
  · simp only [ite_eq_right hc]
    constructor <;> omega

theorem value_fits {k : Kind} (v : Value k) : Fits k (toInt v) := by
  cases k with
  | u8 =>
    have h : v.bits.toNat < 256 := v.bits.isLt
    change 0 ≤ (v.bits.toNat : Int) ∧ (v.bits.toNat : Int) ≤ 255
    constructor <;> omega
  | u32 =>
    have h : v.bits.toNat < 4294967296 := v.bits.isLt
    change 0 ≤ (v.bits.toNat : Int) ∧ (v.bits.toNat : Int) ≤ 4294967295
    constructor <;> omega
  | u64 =>
    have h : v.bits.toNat < 18446744073709551616 := v.bits.isLt
    change 0 ≤ (v.bits.toNat : Int) ∧ (v.bits.toNat : Int) ≤ 18446744073709551615
    constructor <;> omega
  | i64 =>
    change -9223372036854775808 ≤ v.bits.toInt ∧ v.bits.toInt ≤ 9223372036854775807
    rw [BitVec.toInt_eq_toNat_cond]
    exact signedNatBounds v.bits.toNat v.bits.isLt

theorem literal_exact (k : Kind) (n : Int) (h : Fits k n) :
    toInt (literalValue k n h) = n := by
  cases k with
  | u8 =>
    change ((BitVec.ofInt 8 n).toNat : Int) = n
    rw [BitVec.toNat_ofInt,
      Int.emod_eq_of_lt h.1 (by have hh := h.2; change n ≤ 255 at hh; omega)]
    exact Int.toNat_of_nonneg h.1
  | u32 =>
    change ((BitVec.ofInt 32 n).toNat : Int) = n
    rw [BitVec.toNat_ofInt,
      Int.emod_eq_of_lt h.1 (by have hh := h.2; change n ≤ 4294967295 at hh; omega)]
    exact Int.toNat_of_nonneg h.1
  | u64 =>
    change ((BitVec.ofInt 64 n).toNat : Int) = n
    rw [BitVec.toNat_ofInt,
      Int.emod_eq_of_lt h.1 (by have hh := h.2; change n ≤ 18446744073709551615 at hh; omega)]
    exact Int.toNat_of_nonneg h.1
  | i64 =>
    change (BitVec.ofInt 64 n).toInt = n
    apply BitVec.toInt_ofInt_eq_self (by decide)
    · exact h.1
    · have hh := h.2
      change n ≤ 9223372036854775807 at hh
      omega

theorem value_toInt_injective {k : Kind} {a b : Value k}
    (h : toInt a = toInt b) : a = b := by
  cases a with
  | mk a =>
    cases b with
    | mk b =>
      have hab : a = b := by
        cases k with
        | u8 => exact BitVec.toNat_inj.mp (Int.ofNat.inj h)
        | u32 => exact BitVec.toNat_inj.mp (Int.ofNat.inj h)
        | u64 => exact BitVec.toNat_inj.mp (Int.ofNat.inj h)
        | i64 => exact BitVec.toInt_inj.mp h
      cases hab
      rfl

theorem literal_roundtrip {k : Kind} (v : Value k) :
    literalValue k (toInt v) (value_fits v) = v := by
  apply value_toInt_injective
  exact literal_exact k (toInt v) (value_fits v)

private theorem zeroFits (k : Kind) : Fits k 0 := by cases k <;> decide
private theorem oneFits (k : Kind) : Fits k 1 := by cases k <;> decide

def const (k : Kind) (n : Int) (h : Fits k n) : Sem k :=
  fun _ => some (literalValue k n h)
def var (k : Kind) (id : Nat) : Sem k := fun env => some (env id)
def zero (k : Kind) : Sem k := const k 0 (zeroFits k)
def one (k : Kind) : Sem k := const k 1 (oneFits k)

inductive IntOp where
  | add | sub | mul

private def exactInt (op : IntOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

def checkedValue {k : Kind} (op : IntOp) (a b : Value k) : Option (Value k) :=
  let n := exactInt op (toInt a) (toInt b)
  if h : Fits k n then some (literalValue k n h) else none

def wrappingValue {k : Kind} (op : IntOp) (a b : Value k) : Value k :=
  ⟨match op with
    | .add => a.bits + b.bits
    | .sub => a.bits - b.bits
    | .mul => a.bits * b.bits⟩

def checked {k : Kind} (op : IntOp) (a b : Sem k) : Sem k := fun env =>
  match a env, b env with
  | some x, some y => checkedValue op x y
  | _, _ => none

def wrapping {k : Kind} (op : IntOp) (a b : Sem k) : Sem k := fun env =>
  match a env, b env with
  | some x, some y => some (wrappingValue op x y)
  | _, _ => none

def Total {k : Kind} (x : Sem k) : Prop := ∀ env, ∃ v, x env = some v

theorem total_const (k : Kind) (n : Int) (h : Fits k n) : Total (const k n h) :=
  fun _ => ⟨literalValue k n h, rfl⟩
theorem total_var (k : Kind) (id : Nat) : Total (var k id) :=
  fun env => ⟨env id, rfl⟩
theorem total_of_eq {k : Kind} {x y : Sem k} (h : x = y) (hy : Total y) : Total x := by
  cases h
  exact hy

theorem congr_checked {k : Kind} {a a' b b' : Sem k} (op : IntOp)
    (ha : a = a') (hb : b = b') : checked op a b = checked op a' b' := by
  cases ha
  cases hb
  rfl
theorem congr_wrapping {k : Kind} {a a' b b' : Sem k} (op : IntOp)
    (ha : a = a') (hb : b = b') : wrapping op a b = wrapping op a' b' := by
  cases ha
  cases hb
  rfl

private def zeroValue (k : Kind) : Value k := literalValue k 0 (zeroFits k)
private def oneValue (k : Kind) : Value k := literalValue k 1 (oneFits k)

private theorem zeroInt (k : Kind) : toInt (zeroValue k) = 0 := literal_exact k 0 _
private theorem oneInt (k : Kind) : toInt (oneValue k) = 1 := literal_exact k 1 _
private theorem zeroBits (k : Kind) : (zeroValue k).bits = BitVec.ofNat k.width 0 := by
  cases k <;> rfl
private theorem oneBits (k : Kind) : (oneValue k).bits = BitVec.ofNat k.width 1 := by
  cases k <;> rfl

private theorem checkedExact {k : Kind} (op : IntOp) (a b : Value k) (n : Int)
    (hn : Fits k n) (h : exactInt op (toInt a) (toInt b) = n) :
    checkedValue op a b = some (literalValue k n hn) := by
  simp only [checkedValue, h, dite_eq_left hn]

private theorem cAddZero {k : Kind} (a : Value k) :
    checkedValue .add a (zeroValue k) = some a := by
  have h := checkedExact .add a (zeroValue k) (toInt a) (value_fits a)
    (by simp only [exactInt, zeroInt, Int.add_zero])
  simpa only [literal_roundtrip] using h
private theorem cZeroAdd {k : Kind} (a : Value k) :
    checkedValue .add (zeroValue k) a = some a := by
  have h := checkedExact .add (zeroValue k) a (toInt a) (value_fits a)
    (by simp only [exactInt, zeroInt, Int.zero_add])
  simpa only [literal_roundtrip] using h
private theorem cSubZero {k : Kind} (a : Value k) :
    checkedValue .sub a (zeroValue k) = some a := by
  have h := checkedExact .sub a (zeroValue k) (toInt a) (value_fits a)
    (by simp only [exactInt, zeroInt, Int.sub_zero])
  simpa only [literal_roundtrip] using h
private theorem cMulOne {k : Kind} (a : Value k) :
    checkedValue .mul a (oneValue k) = some a := by
  have h := checkedExact .mul a (oneValue k) (toInt a) (value_fits a)
    (by simp only [exactInt, oneInt, Int.mul_one])
  simpa only [literal_roundtrip] using h
private theorem cOneMul {k : Kind} (a : Value k) :
    checkedValue .mul (oneValue k) a = some a := by
  have h := checkedExact .mul (oneValue k) a (toInt a) (value_fits a)
    (by simp only [exactInt, oneInt, Int.one_mul])
  simpa only [literal_roundtrip] using h
private theorem cMulZero {k : Kind} (a : Value k) :
    checkedValue .mul a (zeroValue k) = some (zeroValue k) :=
  checkedExact .mul a (zeroValue k) 0 (zeroFits k)
    (by simp only [exactInt, zeroInt, Int.mul_zero])
private theorem cZeroMul {k : Kind} (a : Value k) :
    checkedValue .mul (zeroValue k) a = some (zeroValue k) :=
  checkedExact .mul (zeroValue k) a 0 (zeroFits k)
    (by simp only [exactInt, zeroInt, Int.zero_mul])
private theorem cSelfSub {k : Kind} (a : Value k) :
    checkedValue .sub a a = some (zeroValue k) :=
  checkedExact .sub a a 0 (zeroFits k) (by simp only [exactInt, Int.sub_self])

-- Do not use Std BitVec.mul_one/one_mul: their 4.24 axiom closures contain
-- Classical.choice. This direct modular identity needs only natural bounds.
private theorem widthPowGtOne (k : Kind) : 1 < 2 ^ k.width := by cases k <;> decide
private theorem bitsMulOne (k : Kind) (a : BitVec k.width) :
    a * BitVec.ofNat k.width 1 = a := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_mul]
  change (a.toNat * (1 % 2 ^ k.width)) % 2 ^ k.width = a.toNat
  rw [Nat.mod_eq_of_lt (widthPowGtOne k), Nat.mul_one]
  exact Nat.mod_eq_of_lt a.isLt

private theorem wAddZero {k : Kind} (a : Value k) : wrappingValue .add a (zeroValue k) = a := by
  change (Value.mk (a.bits + (zeroValue k).bits) : Value k) = Value.mk a.bits
  rw [zeroBits, BitVec.add_zero]
private theorem wSubZero {k : Kind} (a : Value k) : wrappingValue .sub a (zeroValue k) = a := by
  change (Value.mk (a.bits - (zeroValue k).bits) : Value k) = Value.mk a.bits
  rw [zeroBits, BitVec.sub_zero]
private theorem wMulOne {k : Kind} (a : Value k) : wrappingValue .mul a (oneValue k) = a := by
  change (Value.mk (a.bits * (oneValue k).bits) : Value k) = Value.mk a.bits
  rw [oneBits, bitsMulOne]
private theorem wMulZero {k : Kind} (a : Value k) :
    wrappingValue .mul a (zeroValue k) = zeroValue k := by
  change (Value.mk (a.bits * (zeroValue k).bits) : Value k) = Value.mk (zeroValue k).bits
  rw [zeroBits, BitVec.mul_zero]
private theorem wSelfSub {k : Kind} (a : Value k) : wrappingValue .sub a a = zeroValue k := by
  change (Value.mk (a.bits - a.bits) : Value k) = Value.mk (zeroValue k).bits
  rw [zeroBits, BitVec.sub_self]

theorem r01_add_zero {k : Kind} (x : Sem k) : checked .add x (zero k) = x := by
  funext env
  cases hx : x env <;> simp only [checked, zero, const, hx]
  exact cAddZero _
theorem r02_zero_add {k : Kind} (x : Sem k) : checked .add (zero k) x = x := by
  funext env
  cases hx : x env <;> simp only [checked, zero, const, hx]
  exact cZeroAdd _
theorem r03_sub_zero {k : Kind} (x : Sem k) : checked .sub x (zero k) = x := by
  funext env
  cases hx : x env <;> simp only [checked, zero, const, hx]
  exact cSubZero _
theorem r04_mul_one {k : Kind} (x : Sem k) : checked .mul x (one k) = x := by
  funext env
  cases hx : x env <;> simp only [checked, one, const, hx]
  exact cMulOne _
theorem r05_one_mul {k : Kind} (x : Sem k) : checked .mul (one k) x = x := by
  funext env
  cases hx : x env <;> simp only [checked, one, const, hx]
  exact cOneMul _
theorem r06_mul_zero {k : Kind} (x : Sem k) (hx : Total x) :
    checked .mul x (zero k) = zero k := by
  funext env
  obtain ⟨v, hv⟩ := hx env
  simp only [checked, zero, const, hv]
  exact cMulZero v
theorem r07_zero_mul {k : Kind} (x : Sem k) (hx : Total x) :
    checked .mul (zero k) x = zero k := by
  funext env
  obtain ⟨v, hv⟩ := hx env
  simp only [checked, zero, const, hv]
  exact cZeroMul v
theorem r08_self_sub {k : Kind} (x : Sem k) (hx : Total x) :
    checked .sub x x = zero k := by
  funext env
  obtain ⟨v, hv⟩ := hx env
  simp only [checked, zero, const, hv]
  exact cSelfSub v
theorem r09_wadd_zero {k : Kind} (x : Sem k) : wrapping .add x (zero k) = x := by
  funext env
  cases hx : x env <;> simp only [wrapping, zero, const, hx]
  exact congrArg some (wAddZero _)
theorem r10_wsub_zero {k : Kind} (x : Sem k) : wrapping .sub x (zero k) = x := by
  funext env
  cases hx : x env <;> simp only [wrapping, zero, const, hx]
  exact congrArg some (wSubZero _)
theorem r11_wmul_one {k : Kind} (x : Sem k) : wrapping .mul x (one k) = x := by
  funext env
  cases hx : x env <;> simp only [wrapping, one, const, hx]
  exact congrArg some (wMulOne _)
theorem r12_wadd_comm {k : Kind} (x y : Sem k) : wrapping .add x y = wrapping .add y x := by
  funext env
  cases hx : x env <;> cases hy : y env <;>
    simp only [wrapping, hx, hy, wrappingValue, BitVec.add_comm]
theorem r13_wmul_comm {k : Kind} (x y : Sem k) : wrapping .mul x y = wrapping .mul y x := by
  funext env
  cases hx : x env <;> cases hy : y env <;>
    simp only [wrapping, hx, hy, wrappingValue, BitVec.mul_comm]
theorem r14_wadd_assoc {k : Kind} (x y z : Sem k) :
    wrapping .add (wrapping .add x y) z = wrapping .add x (wrapping .add y z) := by
  funext env
  cases hx : x env <;> cases hy : y env <;> cases hz : z env <;>
    simp only [wrapping, hx, hy, hz, wrappingValue, BitVec.add_assoc]
theorem r15_wmul_assoc {k : Kind} (x y z : Sem k) :
    wrapping .mul (wrapping .mul x y) z = wrapping .mul x (wrapping .mul y z) := by
  funext env
  cases hx : x env <;> cases hy : y env <;> cases hz : z env <;>
    simp only [wrapping, hx, hy, hz, wrappingValue, BitVec.mul_assoc]
theorem r16_wadd_cancel {k : Kind} (x y : Sem k) (hy : Total y) :
    wrapping .sub (wrapping .add x y) y = x := by
  funext env
  obtain ⟨v, hv⟩ := hy env
  cases hx : x env <;>
    simp only [wrapping, hx, hv, wrappingValue, BitVec.add_sub_cancel]
theorem r17_wmul_zero {k : Kind} (x : Sem k) (hx : Total x) :
    wrapping .mul x (zero k) = zero k := by
  funext env
  obtain ⟨v, hv⟩ := hx env
  simp only [wrapping, zero, const, hv]
  exact congrArg some (wMulZero v)
theorem r18_wself_sub {k : Kind} (x : Sem k) (hx : Total x) :
    wrapping .sub x x = zero k := by
  funext env
  obtain ⟨v, hv⟩ := hx env
  simp only [wrapping, zero, const, hv]
  exact congrArg some (wSelfSub v)

theorem r19_checked_add_constants {k : Kind} (a b r : Int)
    (ha : Fits k a) (hb : Fits k b) (hr : Fits k r)
    (h : checkedValue .add (literalValue k a ha) (literalValue k b hb) = some (literalValue k r hr)) :
    checked .add (const k a ha) (const k b hb) = const k r hr := by funext env; exact h
theorem r20_checked_sub_constants {k : Kind} (a b r : Int)
    (ha : Fits k a) (hb : Fits k b) (hr : Fits k r)
    (h : checkedValue .sub (literalValue k a ha) (literalValue k b hb) = some (literalValue k r hr)) :
    checked .sub (const k a ha) (const k b hb) = const k r hr := by funext env; exact h
theorem r21_checked_mul_constants {k : Kind} (a b r : Int)
    (ha : Fits k a) (hb : Fits k b) (hr : Fits k r)
    (h : checkedValue .mul (literalValue k a ha) (literalValue k b hb) = some (literalValue k r hr)) :
    checked .mul (const k a ha) (const k b hb) = const k r hr := by funext env; exact h
theorem r22_wrapping_add_constants {k : Kind} (a b r : Int)
    (ha : Fits k a) (hb : Fits k b) (hr : Fits k r)
    (h : wrappingValue .add (literalValue k a ha) (literalValue k b hb) = literalValue k r hr) :
    wrapping .add (const k a ha) (const k b hb) = const k r hr := by funext env; exact congrArg some h
theorem r23_wrapping_sub_constants {k : Kind} (a b r : Int)
    (ha : Fits k a) (hb : Fits k b) (hr : Fits k r)
    (h : wrappingValue .sub (literalValue k a ha) (literalValue k b hb) = literalValue k r hr) :
    wrapping .sub (const k a ha) (const k b hb) = const k r hr := by funext env; exact congrArg some h
theorem r24_wrapping_mul_constants {k : Kind} (a b r : Int)
    (ha : Fits k a) (hb : Fits k b) (hr : Fits k r)
    (h : wrappingValue .mul (literalValue k a ha) (literalValue k b hb) = literalValue k r hr) :
    wrapping .mul (const k a ha) (const k b hb) = const k r hr := by funext env; exact congrArg some h


/-! ## Contexts and non-arithmetic side conditions

A congruence edge records which argument changes and preserves the other
argument, the operation and its overflow mode. These are semantic statements
about the premises checked during replay. The byte decoder and the extraction
of a site from an AST remain separate implementation obligations. -/

inductive Frame (k : Kind) where
  | left (wrap : Bool) (op : IntOp) (other : Sem k)
  | right (wrap : Bool) (op : IntOp) (other : Sem k)

def Frame.apply {k : Kind} (f : Frame k) (x : Sem k) : Sem k :=
  match f with
  | .left w op y => if w then wrapping op x y else checked op x y
  | .right w op y => if w then wrapping op y x else checked op y x

def plug {k : Kind} (path : List (Frame k)) (x : Sem k) : Sem k :=
  path.foldl (fun t f => f.apply t) x

theorem congruence_path {k : Kind} (path : List (Frame k)) {x y : Sem k}
    (eq : x = y) : plug path x = plug path y :=
  congrArg (plug path) eq

/-- A guarded rewrite under an arbitrary sequence of contexts. The erased
operand may itself be a checked expression. The earlier equality gives
totality even when that operand is not syntactically a leaf. -/
theorem guarded_mul_zero_at {k : Kind} (path : List (Frame k)) (x : Sem k)
    (id : Nat) (prior : x = var k id) :
    plug path (checked .mul x (zero k)) = plug path (zero k) :=
  congruence_path path (r06_mul_zero x (total_of_eq prior (total_var k id)))

/-! ## Replay after decoding

A term stands for a row after resolving its earlier children. A history
stores the endpoints of earlier proofs in wire order. A rule constructor
instantiates the variables of one identity with the indicated terms.
Guards refer to the same history as the two congruence premises. -/

namespace Dag

inductive Term (k : Kind) where
  | lit (n : Int) (fits : Fits k n)
  | input (id : Nat)
  | chk (op : IntOp) (x y : Term k)
  | wrap (op : IntOp) (x y : Term k)

variable {k : Kind}

def Term.denote : Term k → Sem k
  | .lit n h => const k n h
  | .input i => var k i
  | .chk op x y => checked op x.denote y.denote
  | .wrap op x y => wrapping op x.denote y.denote

abbrev Term.z (k : Kind) : Term k := .lit 0 (zeroFits k)
abbrev Term.u (k : Kind) : Term k := .lit 1 (oneFits k)
abbrev History (k : Kind) := List (Term k × Term k)

inductive Leaf : Term k → Prop where
  | lit (n h) : Leaf (.lit n h)
  | input (i) : Leaf (.input i)

inductive Guard (ps : History k) (x : Term k) : Prop where
  | direct (leaf : Leaf x)
  | forward {y} (i : Nat) (earlier : ps[i]? = some (x, y)) (leaf : Leaf y)
  | backward {y} (i : Nat) (earlier : ps[i]? = some (y, x)) (leaf : Leaf y)

inductive Row (ps : History k) : Term k → Term k → Prop where
  | addZero (x) : Row ps (.chk .add x (.z k)) x
  | zeroAdd (x) : Row ps (.chk .add (.z k) x) x
  | subZero (x) : Row ps (.chk .sub x (.z k)) x
  | mulOne (x) : Row ps (.chk .mul x (.u k)) x
  | oneMul (x) : Row ps (.chk .mul (.u k) x) x
  | mulZero (x) (h : Guard ps x) : Row ps (.chk .mul x (.z k)) (.z k)
  | zeroMul (x) (h : Guard ps x) : Row ps (.chk .mul (.z k) x) (.z k)
  | selfSub (x) (h : Guard ps x) : Row ps (.chk .sub x x) (.z k)
  | waddZero (x) : Row ps (.wrap .add x (.z k)) x
  | wsubZero (x) : Row ps (.wrap .sub x (.z k)) x
  | wmulOne (x) : Row ps (.wrap .mul x (.u k)) x
  | waddComm (x y) : Row ps (.wrap .add x y) (.wrap .add y x)
  | wmulComm (x y) : Row ps (.wrap .mul x y) (.wrap .mul y x)
  | waddAssoc (x y z) :
      Row ps (.wrap .add (.wrap .add x y) z) (.wrap .add x (.wrap .add y z))
  | wmulAssoc (x y z) :
      Row ps (.wrap .mul (.wrap .mul x y) z) (.wrap .mul x (.wrap .mul y z))
  | cancel (x y) (h : Guard ps y) :
      Row ps (.wrap .sub (.wrap .add x y) y) x
  | wmulZero (x) (h : Guard ps x) : Row ps (.wrap .mul x (.z k)) (.z k)
  | wselfSub (x) (h : Guard ps x) : Row ps (.wrap .sub x x) (.z k)
  | checkedFold (op a b r ha hb hr)
      (result : checkedValue op (literalValue k a ha) (literalValue k b hb) =
        some (literalValue k r hr)) :
      Row ps (.chk op (.lit a ha) (.lit b hb)) (.lit r hr)
  | wrappingFold (op a b r ha hb hr)
      (result : wrappingValue op (literalValue k a ha) (literalValue k b hb) =
        literalValue k r hr) :
      Row ps (.wrap op (.lit a ha) (.lit b hb)) (.lit r hr)
  | refl (x) : Row ps x x
  | symm {x y} (i : Nat) (p : ps[i]? = some (x, y)) : Row ps y x
  | trans {x y z} (i j : Nat) (p : ps[i]? = some (x, y)) (q : ps[j]? = some (y, z)) :
      Row ps x z
  | congChecked {a b c d} (op : IntOp) (i j : Nat) (p : ps[i]? = some (a, c)) (q : ps[j]? = some (b, d)) :
      Row ps (.chk op a b) (.chk op c d)
  | congWrapping {a b c d} (op : IntOp) (i j : Nat) (p : ps[i]? = some (a, c)) (q : ps[j]? = some (b, d)) :
      Row ps (.wrap op a b) (.wrap op c d)

inductive Replay : History k → Prop where
  | empty : Replay []
  | push {ps x y} (earlier : Replay ps) (step : Row ps x y) : Replay (ps ++ [(x, y)])

def Sound (ps : History k) : Prop := ∀ {x y}, (x, y) ∈ ps → x.denote = y.denote

private theorem lookup {ps : History k} (ok : Sound ps) {i : Nat} {x y}
    (p : ps[i]? = some (x, y)) : x.denote = y.denote :=
  ok (List.mem_of_getElem? p)

private theorem Leaf.total {x : Term k} (leaf : Leaf x) : Total x.denote := by
  cases leaf with
  | lit n h => exact total_const k n h
  | input i => exact total_var k i

private theorem Guard.total {ps : History k} {x} (h : Guard ps x) (ok : Sound ps) :
    Total x.denote := by
  cases h with
  | direct leaf => exact leaf.total
  | forward _ p leaf => exact total_of_eq (lookup ok p) leaf.total
  | backward _ p leaf => exact total_of_eq (lookup ok p).symm leaf.total

private theorem Row.sound {ps : History k} {x y} (row : Row ps x y) (ok : Sound ps) :
    x.denote = y.denote := by
  cases row with
  | addZero _ => exact r01_add_zero _
  | zeroAdd _ => exact r02_zero_add _
  | subZero _ => exact r03_sub_zero _
  | mulOne _ => exact r04_mul_one _
  | oneMul _ => exact r05_one_mul _
  | mulZero t h => exact r06_mul_zero t.denote (h.total ok)
  | zeroMul t h => exact r07_zero_mul t.denote (h.total ok)
  | selfSub t h => exact r08_self_sub t.denote (h.total ok)
  | waddZero _ => exact r09_wadd_zero _
  | wsubZero _ => exact r10_wsub_zero _
  | wmulOne _ => exact r11_wmul_one _
  | waddComm a b => exact r12_wadd_comm a.denote b.denote
  | wmulComm a b => exact r13_wmul_comm a.denote b.denote
  | waddAssoc a b c => exact r14_wadd_assoc a.denote b.denote c.denote
  | wmulAssoc a b c => exact r15_wmul_assoc a.denote b.denote c.denote
  | cancel _ b h => exact r16_wadd_cancel _ b.denote (h.total ok)
  | wmulZero t h => exact r17_wmul_zero t.denote (h.total ok)
  | wselfSub t h => exact r18_wself_sub t.denote (h.total ok)
  | checkedFold op a b r ha hb hr result =>
    cases op with
    | add => exact r19_checked_add_constants a b r ha hb hr result
    | sub => exact r20_checked_sub_constants a b r ha hb hr result
    | mul => exact r21_checked_mul_constants a b r ha hb hr result
  | wrappingFold op a b r ha hb hr result =>
    cases op with
    | add => exact r22_wrapping_add_constants a b r ha hb hr result
    | sub => exact r23_wrapping_sub_constants a b r ha hb hr result
    | mul => exact r24_wrapping_mul_constants a b r ha hb hr result
  | refl _ => rfl
  | symm _ p => exact (lookup ok p).symm
  | trans _ _ p q => exact (lookup ok p).trans (lookup ok q)
  | congChecked op _ _ p q => exact congr_checked op (lookup ok p) (lookup ok q)
  | congWrapping op _ _ p q => exact congr_wrapping op (lookup ok p) (lookup ok q)

theorem replay_sound {ps : History k} (replay : Replay ps) : Sound ps := by
  induction replay with
  | empty => intro x y h; cases h
  | push _ row ih =>
    intro x y h
    rcases List.mem_append.mp h with old | last
    · exact ih old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      exact row.sound ih

/-- A conclusion can cite any checked row, including a row with shared
premises, but it has to name the actual input and output in that order. -/
theorem conclusion_sound {ps : History k} (replay : Replay ps) (i : Nat) {src dst}
    (result : ps[i]? = some (src, dst)) (path : List (Frame k)) :
    plug path src.denote = plug path dst.denote :=
  congruence_path path (lookup (replay_sound replay) result)

/-- The two rows for the guarded product in Section 10.5. The second
row cites the equality in the first row as its totality premise. -/
theorem guarded_example (k : Kind) (i : Nat) :
    Replay [(.chk .add (.input i) (.z k), .input i),
      (.chk .mul (.chk .add (.input i) (.z k)) (.z k), .z k)] := by
  have first : Replay [(.chk .add (.input i) (.z k), .input i)] :=
    Replay.push Replay.empty (.addZero _)
  exact Replay.push first (.mulZero _ (.forward 0 rfl (.input i)))

/-- At 255 the nested addition fails before the multiplication. No
well-founded proof table can justify erasing this operation. -/
theorem overflow_cannot_replay (ps : History .u8) (i : Nat) (ok : Replay ps) :
    ps[i]? ≠ some (.chk .mul (.chk .add (.input 0) (.u .u8)) (.z .u8), .z .u8) := by
  intro accepted
  have eq := lookup (replay_sound ok) accepted
  have bad := congrFun eq (fun _ => literalValue .u8 255 (by decide))
  exact (by decide : (none : Option (Value .u8)) ≠ some (literalValue .u8 0 (by decide))) bad

end Dag

namespace Destination

inductive HoleKind where
  | inlineField | boxedCell

inductive Cell where
  | openHole (age : Nat) (kind : HoleKind)
  | filled (age valueAge : Nat)
  | abandoned (age : Nat)

abbrev Heap := Nat → Option Cell

def put (s : Heap) (i : Nat) (v : Cell) : Heap :=
  fun j => if j = i then some v else s j

/-- A constructor consumes its parent and issues fresh permissions at its
age. A distinct id is required even for a child of a consumed parent. -/
inductive Action : Heap → Heap → Prop where
  | openRoot (s : Heap) (i age : Nat) (kind : HoleKind) (fresh : s i = none) :
      Action s (put s i (.openHole age kind))
  | fill (s : Heap) (i age valueAge : Nat) (kind : HoleKind)
      (owned : s i = some (.openHole age kind)) (safe : valueAge ≤ age) :
      Action s (put s i (.filled age valueAge))
  | constructor (s : Heap) (i age first count : Nat) (kind child : HoleKind)
      (owned : s i = some (.openHole age kind))
      (fresh : ∀ j, first ≤ j → j < first + count → s j = none) :
      Action s (fun j => if first ≤ j ∧ j < first + count then some (.openHole age child)
        else put s i (.filled age age) j)
  | giveUp (s : Heap) (i age : Nat) (kind : HoleKind) (owned : s i = some (.openHole age kind)) :
      Action s (put s i (.abandoned age))

inductive Trace : Heap → Heap → Prop where
  | done (s : Heap) : Trace s s
  | step {s t u : Heap} (first : Action s t) (rest : Trace t u) : Trace s u

def Closed (v : Cell) : Prop :=
  match v with
  | .openHole .. => False
  | _ => True

private theorem put_preserves {s : Heap} {i j : Nat} {v : Cell}
    (atJ : s j = some v) (closed : Closed v)
    (free : s i = none ∨ ∃ a k, s i = some (.openHole a k)) (next : Cell) :
    put s i next j = some v := by
  by_cases eq : j = i
  · subst j
    rcases free with h | ⟨a,k,h⟩
    · rw [h] at atJ
      contradiction
    · rw [h] at atJ
      cases atJ
      exact False.elim closed
  · simp [put, eq, atJ]

theorem Action.preserves {s t : Heap} {j : Nat} {v : Cell} (step : Action s t)
    (atJ : s j = some v) (closed : Closed v) : t j = some v := by
  cases step with
  | openRoot _ _ _ fresh => exact put_preserves atJ closed (.inl fresh) _
  | fill _ _ _ _ owned _ => exact put_preserves atJ closed (.inr ⟨_,_,owned⟩) _
  | giveUp _ _ _ owned => exact put_preserves atJ closed (.inr ⟨_,_,owned⟩) _
  | constructor _ _ _ _ _ _ owned fresh =>
    dsimp only
    split
    · next h =>
      rw [fresh j h.1 h.2] at atJ
      contradiction
    · exact put_preserves atJ closed (.inr ⟨_,_,owned⟩) _

/-- Neither a later write, an allocation nor constructor expansion can
reacquire a permission consumed by a fill or an explicit give-up. -/
theorem write_once {s t : Heap} {j : Nat} {v : Cell} (run : Trace s t)
    (atJ : s j = some v) (closed : Closed v) : t j = some v := by
  induction run with
  | done => exact atJ
  | step first _ ih => exact ih (first.preserves atJ closed)

def Safe (s : Heap) : Prop := ∀ j age a, s j = some (.filled age a) → a ≤ age

theorem Action.safe {s t : Heap} (step : Action s t) (h : Safe s) : Safe t := by
  intro j age a filled
  cases step with
  | constructor _ _ _ _ _ _ _ _ =>
    simp only [put] at filled
    split at filled
    · cases filled
    · split at filled
      · cases filled
        exact Nat.le_refl _
      · exact h j age a filled
  | fill _ _ _ _ _ ok =>
    unfold put at filled
    split at filled
    · cases filled
      exact ok
    · exact h j age a filled
  | _ =>
    unfold put at filled
    split at filled
    · cases filled
    · exact h j age a filled

theorem no_age_escape {s t : Heap} (run : Trace s t) (h : Safe s) : Safe t := by
  induction run with
  | done => exact h
  | step first _ ih => exact ih (first.safe h)

/-- Depth is reused by siblings. Open permissions at this depth must
all be consumed. The abandonment count starts at zero on entry, even if
the heap retains the tombstone of an earlier failed block. -/
def MayClose (entry exit : Heap) (age : Nat) (failed : Bool) : Prop :=
  (∀ i k, exit i ≠ some (.openHole age k)) ∧
  (failed = true ∨ ∀ i, entry i = none → exit i ≠ some (.abandoned age))

theorem returning_block {entry exit : Heap} {age : Nat} (ok : MayClose entry exit age false) :
    (∀ i k, exit i ≠ some (.openHole age k)) ∧
    ∀ i, entry i = none → exit i ≠ some (.abandoned age) :=
  ⟨ok.1, ok.2.resolve_left (by decide)⟩

def Cell.age : Cell → Nat
  | .openHole a _ | .filled a _ | .abandoned a => a

/-- The recorded owner of a permission cannot disappear or change when a
constructor introduces children or another permission is consumed. -/
private theorem Action.keeps_age {s t : Heap} (step : Action s t) (i : Nat) {v}
    (seen : s i = some v) : ∃ w, t i = some w ∧ w.age = v.age := by
  cases step with
  | openRoot j a k fresh =>
    have ne : i ≠ j := by intro eq; subst i; rw [fresh] at seen; contradiction
    exact ⟨v, by simp [put, ne, seen], rfl⟩
  | constructor j a first count k child owned fresh =>
    have out : ¬ (first ≤ i ∧ i < first + count) := by
      intro h
      rw [fresh i h.1 h.2] at seen
      contradiction
    simp only [ite_eq_right out, put]
    by_cases same : i = j
    · subst i
      rw [owned] at seen
      cases seen
      exact ⟨_, ite_eq_left rfl, rfl⟩
    · exact ⟨v, (ite_eq_right same).trans seen, rfl⟩
  | fill j _ _ _ owned _ | giveUp j _ _ owned =>
    unfold put
    by_cases same : i = j
    · subst i
      rw [owned] at seen
      cases seen
      exact ⟨_, ite_eq_left rfl, rfl⟩
    · exact ⟨v, (ite_eq_right same).trans seen, rfl⟩

private theorem Trace.keeps_age {s t : Heap} (run : Trace s t) (i : Nat) {v}
    (seen : s i = some v) : ∃ w, t i = some w ∧ w.age = v.age := by
  induction run generalizing v with
  | done => exact ⟨v, seen, rfl⟩
  | step first _ ih =>
    obtain ⟨w, atW, ageW⟩ := first.keeps_age i seen
    obtain ⟨u, atU, ageU⟩ := ih atW
    exact ⟨u, atU, ageU.trans ageW⟩

/-- Apply this theorem to the suffix starting at any new root or child.
The permission can only have been filled or explicitly abandoned on a
failed exit. Either result persists through all subsequent actions. -/
theorem closed_on_exit {entry s t u : Heap} {i age : Nat} {kind : HoleKind}
    {failed : Bool} (fresh : entry i = none) (issued : s i = some (.openHole age kind))
    (safe : Safe s) (run : Trace s t) (ok : MayClose entry t age failed) (later : Trace t u) :
    (∃ a, a ≤ age ∧ t i = some (.filled age a) ∧ u i = some (.filled age a)) ∨
    (failed = true ∧ t i = some (.abandoned age) ∧ u i = some (.abandoned age)) := by
  obtain ⟨w, atW, ageW⟩ := run.keeps_age i issued
  cases w with
  | openHole a k =>
    change a = age at ageW
    subst a
    exact False.elim (ok.1 i k atW)
  | abandoned a =>
    change a = age at ageW
    subst a
    have failedExit := ok.2.resolve_right (fun kept => kept i fresh atW)
    exact .inr ⟨failedExit, atW, write_once later atW True.intro⟩
  | filled a n =>
    change a = age at ageW
    subst a
    exact .inl ⟨n, no_age_escape run safe i age n atW, atW, write_once later atW True.intro⟩

theorem filled_on_return {entry s t u : Heap} {i age : Nat} {kind : HoleKind}
    (fresh : entry i = none) (issued : s i = some (.openHole age kind)) (safe : Safe s)
    (run : Trace s t) (ok : MayClose entry t age false) (later : Trace t u) :
    ∃ a, a ≤ age ∧ t i = some (.filled age a) ∧ u i = some (.filled age a) :=
  (closed_on_exit fresh issued safe run ok later).resolve_right (fun h => Bool.noConfusion h.1)

end Destination

namespace Region

structure Request where
  bytes : Nat
  align : Nat

def advance (base used : Nat) (r : Request) : Nat :=
  used + ((r.align - (base + used) % r.align) % r.align) + r.bytes

def unchecked (base : Nat) : Nat → List Request → Nat
  | pos, [] => pos
  | pos, r :: rs => unchecked base (advance base pos r) rs

def checkedBumps (base limit : Nat) : Nat → List Request → Option Nat
  | pos, [] => some pos
  | pos, r :: rs =>
    let next := advance base pos r
    if next ≤ limit then checkedBumps base limit next rs else none

private theorem monotone (base pos : Nat) (rs : List Request) :
    pos ≤ unchecked base pos rs := by
  induction rs generalizing pos with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    apply Nat.le_trans _ (ih (advance base pos r))
    unfold advance
    omega

/-- The grade includes address-dependent padding. As the cursor only moves
forward, the final charge covers every prefix, including zero-byte bumps. -/
theorem bump_elision (base used capacity grade : Nat) (rs : List Request)
    (fits : used + grade ≤ capacity) (cost : unchecked base used rs ≤ used + grade)
    (word : base + capacity < 2^64) :
    checkedBumps base capacity used rs = some (unchecked base used rs) ∧
    base + unchecked base used rs < 2^64 := by
  refine ⟨?_, by omega⟩
  have bound := Nat.le_trans cost fits
  clear cost fits word
  induction rs generalizing used with
  | nil => rfl
  | cons r rs ih =>
    change unchecked base (advance base used r) rs ≤ capacity at bound
    have h := Nat.le_trans (monotone base (advance base used r) rs) bound
    simpa only [checkedBumps, unchecked, ite_eq_left h] using ih (advance base used r) bound

/-- Replay charges padding before payload, matching the two comparisons
of the wire reader. The positivity test admits every power-of-two alignment. -/
def accepts (base : Nat) : Nat → Nat → List Request → Bool
  | _, _, [] => true
  | pos, remaining, r :: rs =>
    let gap := (r.align - (base + pos) % r.align) % r.align
    if 0 < r.align ∧ gap ≤ remaining ∧ r.bytes ≤ remaining - gap then
      accepts base (advance base pos r) (remaining - gap - r.bytes) rs
    else false

private theorem accepted_cost (base pos budget : Nat) (rs : List Request)
    (ok : accepts base pos budget rs = true) : unchecked base pos rs ≤ pos + budget := by
  induction rs generalizing pos budget with
  | nil => exact Nat.le_add_right _ _
  | cons r rs ih =>
    simp only [accepts] at ok
    split at ok
    · have bound := ih _ _ ok
      simp only [unchecked, advance] at *
      omega
    · contradiction

theorem accepted_bumps (base used capacity grade : Nat) (rs : List Request)
    (fits : used + grade ≤ capacity) (word : base + capacity < 2^64)
    (ok : accepts base used grade rs = true) :
    checkedBumps base capacity used rs = some (unchecked base used rs) ∧
    base + unchecked base used rs < 2^64 :=
  bump_elision base used capacity grade rs fits (accepted_cost base used grade rs ok) word

/-- For the single byte bump recognized by the optimizer the charge is
exact. The wire record starts at the incoming cursor, with zero relative
usage, and has capacity up to the exclusive limit. -/
theorem installed_byte_bump (cursor bytes limit : Nat)
    (fits : cursor + bytes ≤ limit) (word : limit < 2^64) :
    accepts cursor 0 bytes [⟨bytes, 1⟩] = true ∧
    checkedBumps cursor (limit - cursor) 0 [⟨bytes, 1⟩] = some bytes ∧
    cursor + bytes < 2^64 := by
  have ok : accepts cursor 0 bytes [⟨bytes, 1⟩] = true := by simp [accepts, Nat.mod_one]
  have valid := accepted_bumps cursor 0 (limit - cursor) bytes [⟨bytes, 1⟩]
    (by omega) (by omega) ok
  exact ⟨ok, by simpa only [unchecked, advance, Nat.mod_one, Nat.add_zero, Nat.zero_add] using valid⟩

-- Prove the masking identity by bit position. The standard library
-- version depends on choice, outside the bootstrap axiom policy.
private theorem mask_bit (n i : Nat) : Nat.testBit (2^n - 1) i = decide (i < n) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero, Nat.sub_self, Nat.zero_testBit]
    exact (decide_eq_false (Nat.not_lt_zero _)).symm
  | succ n ih =>
    have positive := Nat.two_pow_pos n
    rw [Nat.pow_succ]
    cases i with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      rw [decide_eq_true (show (2^n * 2 - 1) % 2 = 1 by omega),
        decide_eq_true (Nat.zero_lt_succ _)]
    | succ i =>
      rw [Nat.testBit_succ, show (2^n * 2 - 1) / 2 = 2^n - 1 by omega, ih]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Nat.succ_lt_succ_iff])

private theorem word_mask (a n : Nat) : a &&& (2^n - 1) = a % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, mask_bit, Nat.testBit_mod_two_pow, Bool.and_comm]

/-- For an accepted power-of-two alignment, the reader masks the low
bits of a wrapping word negation. The result is the exact gap to the
next aligned address, including zero for an aligned address. -/
def wordGap (address align : Nat) : Nat :=
  ((2^64 - address) % 2^64) &&& (align - 1)

theorem word_gap_exact (a n : Nat) (word : a < 2^64) (power : n < 64) :
    wordGap a (2^n) = (2^n - a % 2^n) % 2^n := by
  have divides : (2:Nat)^n ∣ 2^64 := Nat.pow_dvd_pow 2 (Nat.le_of_lt power)
  rw [wordGap, word_mask, Nat.mod_mod_of_dvd _ divides]
  obtain ⟨q, hq⟩ := divides
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨a / 2^n + 1, q, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / 2^n), Nat.mul_comm q, ← hq]
  have split := Nat.mod_add_div a (2^n)
  have remainder := Nat.mod_lt a (Nat.two_pow_pos n)
  omega

theorem word_gap_aligned (a n : Nat) (word : a < 2^64) (power : n < 64) :
    (a + wordGap a (2^n)) % 2^n = 0 ∧
      ∀ p < wordGap a (2^n), (a + p) % 2^n ≠ 0 := by
  rw [word_gap_exact a n word power]
  have remainder := Nat.mod_lt a (Nat.two_pow_pos n)
  constructor
  · rw [Nat.add_mod_mod, ← Nat.mod_add_mod a (2^n),
      Nat.add_sub_of_le (Nat.le_of_lt remainder), Nat.mod_self]
  · intro p before
    by_cases exact : a % 2^n = 0
    · simp [exact] at before
    · have short := Nat.mod_le (2^n - a % 2^n) (2^n)
      rw [← Nat.mod_add_mod a (2^n), Nat.mod_eq_of_lt (by omega)]
      omega

/-- The reader first tests the gap against the remaining grade, then the
payload against the difference. It advances only after both tests. -/
def wordReplay (base : Nat) : Nat → Nat → List Request → Bool
  | _, _, [] => true
  | pos, available, r :: rs =>
    let gap := wordGap (base + pos) r.align
    if gap ≤ available ∧ r.bytes ≤ available - gap then
      wordReplay base (pos + (gap + r.bytes)) (available - (gap + r.bytes)) rs
    else false

private theorem wordReplay_accepts (base pos available : Nat) (rs : List Request)
    (power : ∀ r ∈ rs, ∃ n < 64, r.align = 2^n)
    (room : base + pos + available < 2^64)
    (ok : wordReplay base pos available rs = true) :
    accepts base pos available rs = true := by
  induction rs generalizing pos available with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n, bits, align⟩ := power r (by simp)
    have padding : wordGap (base + pos) r.align =
        (r.align - (base + pos) % r.align) % r.align := by
      rw [align, word_gap_exact _ n (by omega) bits]
    have positive : 0 < r.align := align.symm ▸ Nat.two_pow_pos n
    simp only [wordReplay, padding] at ok
    split at ok
    · next valid =>
      simp only [accepts, ite_eq_left (And.intro positive valid), advance,
        Nat.add_assoc pos, Nat.sub_sub]
      exact ih _ _ (fun t ht => power t (by simp [ht])) (by omega) ok
    · contradiction

theorem wire_bumps (base used capacity grade : Nat) (rs : List Request)
    (power : ∀ r ∈ rs, ∃ n < 64, r.align = 2^n)
    (fits : used + grade ≤ capacity) (word : base + capacity < 2^64)
    (ok : wordReplay base used grade rs = true) :
    checkedBumps base capacity used rs = some (unchecked base used rs) ∧
    base + unchecked base used rs < 2^64 :=
  accepted_bumps base used capacity grade rs fits word
    (wordReplay_accepts base used grade rs power (by omega) ok)

end Region

namespace Handler

/-- Each operation returns a value to its continuation and threads state.
A tail resumption has no computation after the single call. -/
inductive Body (Op Answer Result : Type) where
  | pure (value : Result)
  | request (op : Op) (next : Answer → Body Op Answer Result)

variable {Op Answer Result State : Type}

def handleTail (dispatch : Op → State → Answer × State) :
    Body Op Answer Result → State → Result × State
  | .pure x, s => (x, s)
  | .request op next, s =>
    let resume := fun a s' => handleTail dispatch (next a) s'
    let (a, s') := dispatch op s
    resume a s'

/-- The fused implementation carries the state as an argument in each
residual computation and makes no resumption object. -/
def fuse (dispatch : Op → State → Answer × State) :
    Body Op Answer Result → State → Result × State
  | .pure x => fun s => (x, s)
  | .request op next =>
    let k := fun a => fuse dispatch (next a)
    fun s => let r := dispatch op s; k r.1 r.2

theorem tail_fusion (dispatch : Op → State → Answer × State)
    (body : Body Op Answer Result) (s : State) :
    fuse dispatch body s = handleTail dispatch body s := by
  induction body generalizing s with
  | pure => rfl
  | request op next ih => exact ih _ _

/-- A hop out of the handler removes precisely the discarded frames. A
certificate reports their total live linear resource count. -/
theorem abort_preserves_live (discard kept : List Nat) (empty : discard.sum = 0) :
    (discard ++ kept).sum = kept.sum := by
  simp [List.sum_append, empty]

end Handler

namespace Simd

/-- The scalar loop reads the same offsets of two immutable inputs. -/
def scalar {k : Kind} (op : IntOp) (xs ys : Nat → Value k) (start count : Nat) :
    List (Value k) :=
  (List.range count).map fun i => wrappingValue op (xs (start+i)) (ys (start+i))

/-- Lane descriptors name the two input lanes to gather. -/
def packed {k : Kind} (op : IntOp) (xs ys : Nat → Value k) (start : Nat)
    (lanes : List (Nat × Nat)) : List (Value k) :=
  lanes.map fun ij => wrappingValue op (xs (start+ij.1)) (ys (start+ij.2))

def laneCheck : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | i, (x,y) :: rest => x == i && y == i && laneCheck (i+1) rest

private theorem identity_lanes (offset : Nat) (lanes : List (Nat × Nat))
    (ok : laneCheck offset lanes = true) :
    lanes = (List.range' offset lanes.length).map (fun i => (i,i)) := by
  induction lanes generalizing offset with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨x,y⟩
    simp only [laneCheck, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,rest⟩ := ok
    simp only [List.length_cons, List.range', List.map_cons, List.cons.injEq, true_and]
    exact ih _ rest

/-- Read indices, scalar order and wrapping results all agree for a full
128-bit chunk. A short tail does not satisfy the bound. -/
theorem map_refines_scalar {k : Kind} (op : IntOp) (xs ys : Nat → Value k)
    (start limit : Nat) (lanes : List (Nat × Nat))
    (width : lanes.length * k.width = 128) (room : start + lanes.length ≤ limit)
    (ok : laneCheck 0 lanes = true) :
    packed op xs ys start lanes = scalar op xs ys start lanes.length ∧
    (∀ ij ∈ lanes, start + ij.1 < limit ∧ start + ij.2 < limit) ∧
    (packed op xs ys start lanes).length * k.width = 128 := by
  have shape := identity_lanes 0 lanes ok
  rw [← List.range_eq_range'] at shape
  refine ⟨?_, ?_, by simpa [packed] using width⟩
  · unfold packed scalar
    conv => lhs; rw [shape]
    simp [Function.comp_def]
  · intro ij member
    rw [shape] at member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    have lt := List.mem_range.mp hi
    exact ⟨by dsimp; omega, by dsimp; omega⟩

end Simd

end Vesper.RewriteWitness

-- Report every fixed catalog/support root, including rules unused by a fixture.
#print axioms Vesper.RewriteWitness.r01_add_zero
#print axioms Vesper.RewriteWitness.r02_zero_add
#print axioms Vesper.RewriteWitness.r03_sub_zero
#print axioms Vesper.RewriteWitness.r04_mul_one
#print axioms Vesper.RewriteWitness.r05_one_mul
#print axioms Vesper.RewriteWitness.r06_mul_zero
#print axioms Vesper.RewriteWitness.r07_zero_mul
#print axioms Vesper.RewriteWitness.r08_self_sub
#print axioms Vesper.RewriteWitness.r09_wadd_zero
#print axioms Vesper.RewriteWitness.r10_wsub_zero
#print axioms Vesper.RewriteWitness.r11_wmul_one
#print axioms Vesper.RewriteWitness.r12_wadd_comm
#print axioms Vesper.RewriteWitness.r13_wmul_comm
#print axioms Vesper.RewriteWitness.r14_wadd_assoc
#print axioms Vesper.RewriteWitness.r15_wmul_assoc
#print axioms Vesper.RewriteWitness.r16_wadd_cancel
#print axioms Vesper.RewriteWitness.r17_wmul_zero
#print axioms Vesper.RewriteWitness.r18_wself_sub
#print axioms Vesper.RewriteWitness.r19_checked_add_constants
#print axioms Vesper.RewriteWitness.r20_checked_sub_constants
#print axioms Vesper.RewriteWitness.r21_checked_mul_constants
#print axioms Vesper.RewriteWitness.r22_wrapping_add_constants
#print axioms Vesper.RewriteWitness.r23_wrapping_sub_constants
#print axioms Vesper.RewriteWitness.r24_wrapping_mul_constants
#print axioms Vesper.RewriteWitness.value_fits
#print axioms Vesper.RewriteWitness.literal_exact
#print axioms Vesper.RewriteWitness.value_toInt_injective
#print axioms Vesper.RewriteWitness.literal_roundtrip
#print axioms Vesper.RewriteWitness.total_const
#print axioms Vesper.RewriteWitness.total_var
#print axioms Vesper.RewriteWitness.total_of_eq
#print axioms Vesper.RewriteWitness.congr_checked
#print axioms Vesper.RewriteWitness.congr_wrapping
#print axioms Vesper.RewriteWitness.guarded_mul_zero_at
#print axioms Vesper.RewriteWitness.Dag.replay_sound
#print axioms Vesper.RewriteWitness.Dag.conclusion_sound
#print axioms Vesper.RewriteWitness.Dag.guarded_example
#print axioms Vesper.RewriteWitness.Dag.overflow_cannot_replay
#print axioms Vesper.RewriteWitness.Destination.write_once
#print axioms Vesper.RewriteWitness.Destination.no_age_escape
#print axioms Vesper.RewriteWitness.Destination.returning_block
#print axioms Vesper.RewriteWitness.Destination.filled_on_return
#print axioms Vesper.RewriteWitness.Region.bump_elision
#print axioms Vesper.RewriteWitness.Region.accepted_bumps
#print axioms Vesper.RewriteWitness.Destination.closed_on_exit
#print axioms Vesper.RewriteWitness.Region.word_gap_exact
#print axioms Vesper.RewriteWitness.Region.word_gap_aligned
#print axioms Vesper.RewriteWitness.Region.wire_bumps
#print axioms Vesper.RewriteWitness.Region.installed_byte_bump
#print axioms Vesper.RewriteWitness.Handler.tail_fusion
#print axioms Vesper.RewriteWitness.Handler.abort_preserves_live
#print axioms Vesper.RewriteWitness.Simd.map_refines_scalar
