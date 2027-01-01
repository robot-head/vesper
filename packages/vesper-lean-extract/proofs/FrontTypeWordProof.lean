import FrontTypeWordExtract

namespace Vesper.FrontTypeWordProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev primitiveRank (n : Nat) : Prop := 30≤n ∧ n≤44
abbrev floatRank (n : Nat) : Prop := n=40 ∨ n=41
abbrev integerRank (n : Nat) : Prop := (30≤n ∧ n≤39) ∨ n=43 ∨ n=44
abbrev argumentRank (n : Nat) : Prop := primitiveRank n ∨ n=56
abbrev castRank (n : Nat) (lossless : Bool) : Prop :=
  integerRank n ∨ (lossless=true ∧ floatRank n)

def pack5 (a b c d e : Nat) : Nat := a+256*b+65536*c+16777216*d+4294967296*e

abbrev endianRank (n : Nat) : Prop :=
  n=pack5 117 49 54 108 101 ∨ n=pack5 117 51 50 108 101 ∨
  n=pack5 117 54 52 108 101 ∨ n=pack5 117 49 54 98 101 ∨
  n=pack5 117 51 50 98 101 ∨ n=pack5 117 54 52 98 101

theorem word8_roundtrip (x : UInt8) : UInt8.ofNat x.toNat=x := by
  rw [←UInt8.toNat_inj,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem all_float : ∀ k : Fin 256,
    is_float_kind_word (UInt8.ofNat k.val)=true ↔ floatRank k.val := by decide

theorem all_primitive : ∀ k : Fin 256,
    is_primitive_word (UInt8.ofNat k.val)=true ↔ primitiveRank k.val := by decide

theorem all_argument : ∀ k : Fin 256,
    is_argument_word (UInt8.ofNat k.val)=true ↔ argumentRank k.val := by decide

theorem all_cast : ∀ k : Fin 256, ∀ lossless : Bool,
    is_cast_target_word (UInt8.ofNat k.val) lossless=true ↔ castRank k.val lossless := by decide

theorem float_exact (w : UInt8) : is_float_kind_word w=true ↔ floatRank w.toNat := by
  have h:=all_float ⟨w.toNat,w.toNat_lt⟩
  simpa only [word8_roundtrip] using h

theorem primitive_exact (w : UInt8) : is_primitive_word w=true ↔ primitiveRank w.toNat := by
  have h:=all_primitive ⟨w.toNat,w.toNat_lt⟩
  simpa only [word8_roundtrip] using h

theorem argument_exact (w : UInt8) : is_argument_word w=true ↔ argumentRank w.toNat := by
  have h:=all_argument ⟨w.toNat,w.toNat_lt⟩
  simpa only [word8_roundtrip] using h

theorem cast_exact (w : UInt8) (l : Bool) :
    is_cast_target_word w l=true ↔ castRank w.toNat l := by
  have h:=all_cast ⟨w.toNat,w.toNat_lt⟩ l
  simpa only [word8_roundtrip] using h

theorem nonlossless_integer (w : UInt8) :
    is_cast_target_word w false=true ↔ integerRank w.toNat := by
  rw [cast_exact]
  simp [castRank]

theorem lossless_integer_float (w : UInt8) :
    is_cast_target_word w true=true ↔ integerRank w.toNat ∨ floatRank w.toNat := by
  rw [cast_exact]
  simp [castRank]

theorem cast_monotone (w : UInt8) (h:is_cast_target_word w false=true) :
    is_cast_target_word w true=true := by
  exact (lossless_integer_float w).mpr (Or.inl ((nonlossless_integer w).mp h))

theorem lossless_only_float (w : UInt8) :
    (is_cast_target_word w true=true ∧ is_cast_target_word w false=false) ↔ floatRank w.toNat := by
  have htrue:=lossless_integer_float w
  have hfalse:=nonlossless_integer w
  cases h:is_cast_target_word w false <;> simp_all [integerRank,floatRank] <;> omega

theorem cast_always_primitive (w : UInt8) (l : Bool) (h:is_cast_target_word w l=true) :
    is_primitive_word w=true := by
  have hc:=(cast_exact w l).mp h
  apply (primitive_exact w).mpr
  unfold castRank integerRank floatRank primitiveRank at *
  omega

theorem argument_nonprimitive_wire (w : UInt8) :
    (is_argument_word w=true ∧ is_primitive_word w=false) ↔ w.toNat=56 := by
  have ha:=argument_exact w
  have hp:=primitive_exact w
  cases h:is_primitive_word w <;> simp_all [argumentRank,primitiveRank] <;> omega

theorem wire_never_cast (l : Bool) :
    is_argument_word 56=true ∧ is_primitive_word 56=false ∧
      is_cast_target_word 56 l=false := by cases l <;> decide

theorem bool_never_cast (l : Bool) :
    is_argument_word 42=true ∧ is_primitive_word 42=true ∧
      is_cast_target_word 42 l=false := by cases l <;> decide

theorem wides_always_cast (l : Bool) :
    is_cast_target_word 43 l=true ∧ is_cast_target_word 44 l=true := by cases l <;> decide

theorem wire_spelling_exact (w : UInt64) :
    wire_spelling w=true ↔ endianRank w.toNat := by
  simp [wire_spelling,Id.run,pure,endianRank,pack5,←UInt64.toNat_inj]
  omega

theorem wire_packed_bound (w : UInt64) (h:wire_spelling w=true) :
    w.toNat<2^40 := by
  have he:=(wire_spelling_exact w).mp h
  unfold endianRank pack5 at he
  omega

theorem wire_lower_tag (w : UInt64) (h:wire_spelling w=true) :
    lower_word_of w=56 := by
  simp [lower_word_of,Id.run,pure,h,w_wire_type]

theorem wire_spelling_routes (w : UInt64) (h:endianRank w.toNat) :
    lower_word_of w=56 ∧ is_argument_word (lower_word_of w)=true ∧
      is_cast_target_word (lower_word_of w) false=false ∧
      is_cast_target_word (lower_word_of w) true=false := by
  rw [wire_lower_tag w ((wire_spelling_exact w).mpr h)]
  decide

-- Actual emitted type word controls
example : is_float_kind_word 0=false := by decide
example : is_primitive_word 0=false := by decide
example : is_argument_word 0=false := by decide
example : is_cast_target_word 0 false=false := by decide
example : is_cast_target_word 0 true=false := by decide
example : is_float_kind_word 1=false := by decide
example : is_primitive_word 1=false := by decide
example : is_argument_word 1=false := by decide
example : is_cast_target_word 1 false=false := by decide
example : is_cast_target_word 1 true=false := by decide
example : is_float_kind_word 2=false := by decide
example : is_primitive_word 2=false := by decide
example : is_argument_word 2=false := by decide
example : is_cast_target_word 2 false=false := by decide
example : is_cast_target_word 2 true=false := by decide
example : is_float_kind_word 3=false := by decide
example : is_primitive_word 3=false := by decide
example : is_argument_word 3=false := by decide
example : is_cast_target_word 3 false=false := by decide
example : is_cast_target_word 3 true=false := by decide
example : is_float_kind_word 4=false := by decide
example : is_primitive_word 4=false := by decide
example : is_argument_word 4=false := by decide
example : is_cast_target_word 4 false=false := by decide
example : is_cast_target_word 4 true=false := by decide
example : is_float_kind_word 5=false := by decide
example : is_primitive_word 5=false := by decide
example : is_argument_word 5=false := by decide
example : is_cast_target_word 5 false=false := by decide
example : is_cast_target_word 5 true=false := by decide
example : is_float_kind_word 6=false := by decide
example : is_primitive_word 6=false := by decide
example : is_argument_word 6=false := by decide
example : is_cast_target_word 6 false=false := by decide
example : is_cast_target_word 6 true=false := by decide
example : is_float_kind_word 7=false := by decide
example : is_primitive_word 7=false := by decide
example : is_argument_word 7=false := by decide
example : is_cast_target_word 7 false=false := by decide
example : is_cast_target_word 7 true=false := by decide
example : is_float_kind_word 8=false := by decide
example : is_primitive_word 8=false := by decide
example : is_argument_word 8=false := by decide
example : is_cast_target_word 8 false=false := by decide
example : is_cast_target_word 8 true=false := by decide
example : is_float_kind_word 9=false := by decide
example : is_primitive_word 9=false := by decide
example : is_argument_word 9=false := by decide
example : is_cast_target_word 9 false=false := by decide
example : is_cast_target_word 9 true=false := by decide
example : is_float_kind_word 10=false := by decide
example : is_primitive_word 10=false := by decide
example : is_argument_word 10=false := by decide
example : is_cast_target_word 10 false=false := by decide
example : is_cast_target_word 10 true=false := by decide
example : is_float_kind_word 11=false := by decide
example : is_primitive_word 11=false := by decide
example : is_argument_word 11=false := by decide
example : is_cast_target_word 11 false=false := by decide
example : is_cast_target_word 11 true=false := by decide
example : is_float_kind_word 12=false := by decide
example : is_primitive_word 12=false := by decide
example : is_argument_word 12=false := by decide
example : is_cast_target_word 12 false=false := by decide
example : is_cast_target_word 12 true=false := by decide
example : is_float_kind_word 13=false := by decide
example : is_primitive_word 13=false := by decide
example : is_argument_word 13=false := by decide
example : is_cast_target_word 13 false=false := by decide
example : is_cast_target_word 13 true=false := by decide
example : is_float_kind_word 14=false := by decide
example : is_primitive_word 14=false := by decide
example : is_argument_word 14=false := by decide
example : is_cast_target_word 14 false=false := by decide
example : is_cast_target_word 14 true=false := by decide
example : is_float_kind_word 15=false := by decide
example : is_primitive_word 15=false := by decide
example : is_argument_word 15=false := by decide
example : is_cast_target_word 15 false=false := by decide
example : is_cast_target_word 15 true=false := by decide
example : is_float_kind_word 16=false := by decide
example : is_primitive_word 16=false := by decide
example : is_argument_word 16=false := by decide
example : is_cast_target_word 16 false=false := by decide
example : is_cast_target_word 16 true=false := by decide
example : is_float_kind_word 17=false := by decide
example : is_primitive_word 17=false := by decide
example : is_argument_word 17=false := by decide
example : is_cast_target_word 17 false=false := by decide
example : is_cast_target_word 17 true=false := by decide
example : is_float_kind_word 18=false := by decide
example : is_primitive_word 18=false := by decide
example : is_argument_word 18=false := by decide
example : is_cast_target_word 18 false=false := by decide
example : is_cast_target_word 18 true=false := by decide
example : is_float_kind_word 19=false := by decide
example : is_primitive_word 19=false := by decide
example : is_argument_word 19=false := by decide
example : is_cast_target_word 19 false=false := by decide
example : is_cast_target_word 19 true=false := by decide
example : is_float_kind_word 20=false := by decide
example : is_primitive_word 20=false := by decide
example : is_argument_word 20=false := by decide
example : is_cast_target_word 20 false=false := by decide
example : is_cast_target_word 20 true=false := by decide
example : is_float_kind_word 21=false := by decide
example : is_primitive_word 21=false := by decide
example : is_argument_word 21=false := by decide
example : is_cast_target_word 21 false=false := by decide
example : is_cast_target_word 21 true=false := by decide
example : is_float_kind_word 22=false := by decide
example : is_primitive_word 22=false := by decide
example : is_argument_word 22=false := by decide
example : is_cast_target_word 22 false=false := by decide
example : is_cast_target_word 22 true=false := by decide
example : is_float_kind_word 23=false := by decide
example : is_primitive_word 23=false := by decide
example : is_argument_word 23=false := by decide
example : is_cast_target_word 23 false=false := by decide
example : is_cast_target_word 23 true=false := by decide
example : is_float_kind_word 24=false := by decide
example : is_primitive_word 24=false := by decide
example : is_argument_word 24=false := by decide
example : is_cast_target_word 24 false=false := by decide
example : is_cast_target_word 24 true=false := by decide
example : is_float_kind_word 25=false := by decide
example : is_primitive_word 25=false := by decide
example : is_argument_word 25=false := by decide
example : is_cast_target_word 25 false=false := by decide
example : is_cast_target_word 25 true=false := by decide
example : is_float_kind_word 26=false := by decide
example : is_primitive_word 26=false := by decide
example : is_argument_word 26=false := by decide
example : is_cast_target_word 26 false=false := by decide
example : is_cast_target_word 26 true=false := by decide
example : is_float_kind_word 27=false := by decide
example : is_primitive_word 27=false := by decide
example : is_argument_word 27=false := by decide
example : is_cast_target_word 27 false=false := by decide
example : is_cast_target_word 27 true=false := by decide
example : is_float_kind_word 28=false := by decide
example : is_primitive_word 28=false := by decide
example : is_argument_word 28=false := by decide
example : is_cast_target_word 28 false=false := by decide
example : is_cast_target_word 28 true=false := by decide
example : is_float_kind_word 29=false := by decide
example : is_primitive_word 29=false := by decide
example : is_argument_word 29=false := by decide
example : is_cast_target_word 29 false=false := by decide
example : is_cast_target_word 29 true=false := by decide
example : is_float_kind_word 30=false := by decide
example : is_primitive_word 30=true := by decide
example : is_argument_word 30=true := by decide
example : is_cast_target_word 30 false=true := by decide
example : is_cast_target_word 30 true=true := by decide
example : is_float_kind_word 31=false := by decide
example : is_primitive_word 31=true := by decide
example : is_argument_word 31=true := by decide
example : is_cast_target_word 31 false=true := by decide
example : is_cast_target_word 31 true=true := by decide
example : is_float_kind_word 32=false := by decide
example : is_primitive_word 32=true := by decide
example : is_argument_word 32=true := by decide
example : is_cast_target_word 32 false=true := by decide
example : is_cast_target_word 32 true=true := by decide
example : is_float_kind_word 33=false := by decide
example : is_primitive_word 33=true := by decide
example : is_argument_word 33=true := by decide
example : is_cast_target_word 33 false=true := by decide
example : is_cast_target_word 33 true=true := by decide
example : is_float_kind_word 34=false := by decide
example : is_primitive_word 34=true := by decide
example : is_argument_word 34=true := by decide
example : is_cast_target_word 34 false=true := by decide
example : is_cast_target_word 34 true=true := by decide
example : is_float_kind_word 35=false := by decide
example : is_primitive_word 35=true := by decide
example : is_argument_word 35=true := by decide
example : is_cast_target_word 35 false=true := by decide
example : is_cast_target_word 35 true=true := by decide
example : is_float_kind_word 36=false := by decide
example : is_primitive_word 36=true := by decide
example : is_argument_word 36=true := by decide
example : is_cast_target_word 36 false=true := by decide
example : is_cast_target_word 36 true=true := by decide
example : is_float_kind_word 37=false := by decide
example : is_primitive_word 37=true := by decide
example : is_argument_word 37=true := by decide
example : is_cast_target_word 37 false=true := by decide
example : is_cast_target_word 37 true=true := by decide
example : is_float_kind_word 38=false := by decide
example : is_primitive_word 38=true := by decide
example : is_argument_word 38=true := by decide
example : is_cast_target_word 38 false=true := by decide
example : is_cast_target_word 38 true=true := by decide
example : is_float_kind_word 39=false := by decide
example : is_primitive_word 39=true := by decide
example : is_argument_word 39=true := by decide
example : is_cast_target_word 39 false=true := by decide
example : is_cast_target_word 39 true=true := by decide
example : is_float_kind_word 40=true := by decide
example : is_primitive_word 40=true := by decide
example : is_argument_word 40=true := by decide
example : is_cast_target_word 40 false=false := by decide
example : is_cast_target_word 40 true=true := by decide
example : is_float_kind_word 41=true := by decide
example : is_primitive_word 41=true := by decide
example : is_argument_word 41=true := by decide
example : is_cast_target_word 41 false=false := by decide
example : is_cast_target_word 41 true=true := by decide
example : is_float_kind_word 42=false := by decide
example : is_primitive_word 42=true := by decide
example : is_argument_word 42=true := by decide
example : is_cast_target_word 42 false=false := by decide
example : is_cast_target_word 42 true=false := by decide
example : is_float_kind_word 43=false := by decide
example : is_primitive_word 43=true := by decide
example : is_argument_word 43=true := by decide
example : is_cast_target_word 43 false=true := by decide
example : is_cast_target_word 43 true=true := by decide
example : is_float_kind_word 44=false := by decide
example : is_primitive_word 44=true := by decide
example : is_argument_word 44=true := by decide
example : is_cast_target_word 44 false=true := by decide
example : is_cast_target_word 44 true=true := by decide
example : is_float_kind_word 45=false := by decide
example : is_primitive_word 45=false := by decide
example : is_argument_word 45=false := by decide
example : is_cast_target_word 45 false=false := by decide
example : is_cast_target_word 45 true=false := by decide
example : is_float_kind_word 46=false := by decide
example : is_primitive_word 46=false := by decide
example : is_argument_word 46=false := by decide
example : is_cast_target_word 46 false=false := by decide
example : is_cast_target_word 46 true=false := by decide
example : is_float_kind_word 47=false := by decide
example : is_primitive_word 47=false := by decide
example : is_argument_word 47=false := by decide
example : is_cast_target_word 47 false=false := by decide
example : is_cast_target_word 47 true=false := by decide
example : is_float_kind_word 48=false := by decide
example : is_primitive_word 48=false := by decide
example : is_argument_word 48=false := by decide
example : is_cast_target_word 48 false=false := by decide
example : is_cast_target_word 48 true=false := by decide
example : is_float_kind_word 49=false := by decide
example : is_primitive_word 49=false := by decide
example : is_argument_word 49=false := by decide
example : is_cast_target_word 49 false=false := by decide
example : is_cast_target_word 49 true=false := by decide
example : is_float_kind_word 50=false := by decide
example : is_primitive_word 50=false := by decide
example : is_argument_word 50=false := by decide
example : is_cast_target_word 50 false=false := by decide
example : is_cast_target_word 50 true=false := by decide
example : is_float_kind_word 51=false := by decide
example : is_primitive_word 51=false := by decide
example : is_argument_word 51=false := by decide
example : is_cast_target_word 51 false=false := by decide
example : is_cast_target_word 51 true=false := by decide
example : is_float_kind_word 52=false := by decide
example : is_primitive_word 52=false := by decide
example : is_argument_word 52=false := by decide
example : is_cast_target_word 52 false=false := by decide
example : is_cast_target_word 52 true=false := by decide
example : is_float_kind_word 53=false := by decide
example : is_primitive_word 53=false := by decide
example : is_argument_word 53=false := by decide
example : is_cast_target_word 53 false=false := by decide
example : is_cast_target_word 53 true=false := by decide
example : is_float_kind_word 54=false := by decide
example : is_primitive_word 54=false := by decide
example : is_argument_word 54=false := by decide
example : is_cast_target_word 54 false=false := by decide
example : is_cast_target_word 54 true=false := by decide
example : is_float_kind_word 55=false := by decide
example : is_primitive_word 55=false := by decide
example : is_argument_word 55=false := by decide
example : is_cast_target_word 55 false=false := by decide
example : is_cast_target_word 55 true=false := by decide
example : is_float_kind_word 56=false := by decide
example : is_primitive_word 56=false := by decide
example : is_argument_word 56=true := by decide
example : is_cast_target_word 56 false=false := by decide
example : is_cast_target_word 56 true=false := by decide
example : is_float_kind_word 57=false := by decide
example : is_primitive_word 57=false := by decide
example : is_argument_word 57=false := by decide
example : is_cast_target_word 57 false=false := by decide
example : is_cast_target_word 57 true=false := by decide
example : is_float_kind_word 58=false := by decide
example : is_primitive_word 58=false := by decide
example : is_argument_word 58=false := by decide
example : is_cast_target_word 58 false=false := by decide
example : is_cast_target_word 58 true=false := by decide
example : is_float_kind_word 59=false := by decide
example : is_primitive_word 59=false := by decide
example : is_argument_word 59=false := by decide
example : is_cast_target_word 59 false=false := by decide
example : is_cast_target_word 59 true=false := by decide
example : is_float_kind_word 60=false := by decide
example : is_primitive_word 60=false := by decide
example : is_argument_word 60=false := by decide
example : is_cast_target_word 60 false=false := by decide
example : is_cast_target_word 60 true=false := by decide
example : is_float_kind_word 61=false := by decide
example : is_primitive_word 61=false := by decide
example : is_argument_word 61=false := by decide
example : is_cast_target_word 61 false=false := by decide
example : is_cast_target_word 61 true=false := by decide
example : is_float_kind_word 62=false := by decide
example : is_primitive_word 62=false := by decide
example : is_argument_word 62=false := by decide
example : is_cast_target_word 62 false=false := by decide
example : is_cast_target_word 62 true=false := by decide
example : is_float_kind_word 63=false := by decide
example : is_primitive_word 63=false := by decide
example : is_argument_word 63=false := by decide
example : is_cast_target_word 63 false=false := by decide
example : is_cast_target_word 63 true=false := by decide
example : is_float_kind_word 64=false := by decide
example : is_primitive_word 64=false := by decide
example : is_argument_word 64=false := by decide
example : is_cast_target_word 64 false=false := by decide
example : is_cast_target_word 64 true=false := by decide
example : is_float_kind_word 65=false := by decide
example : is_primitive_word 65=false := by decide
example : is_argument_word 65=false := by decide
example : is_cast_target_word 65 false=false := by decide
example : is_cast_target_word 65 true=false := by decide
example : is_float_kind_word 66=false := by decide
example : is_primitive_word 66=false := by decide
example : is_argument_word 66=false := by decide
example : is_cast_target_word 66 false=false := by decide
example : is_cast_target_word 66 true=false := by decide
example : is_float_kind_word 67=false := by decide
example : is_primitive_word 67=false := by decide
example : is_argument_word 67=false := by decide
example : is_cast_target_word 67 false=false := by decide
example : is_cast_target_word 67 true=false := by decide
example : is_float_kind_word 68=false := by decide
example : is_primitive_word 68=false := by decide
example : is_argument_word 68=false := by decide
example : is_cast_target_word 68 false=false := by decide
example : is_cast_target_word 68 true=false := by decide
example : is_float_kind_word 69=false := by decide
example : is_primitive_word 69=false := by decide
example : is_argument_word 69=false := by decide
example : is_cast_target_word 69 false=false := by decide
example : is_cast_target_word 69 true=false := by decide
example : is_float_kind_word 70=false := by decide
example : is_primitive_word 70=false := by decide
example : is_argument_word 70=false := by decide
example : is_cast_target_word 70 false=false := by decide
example : is_cast_target_word 70 true=false := by decide
example : is_float_kind_word 71=false := by decide
example : is_primitive_word 71=false := by decide
example : is_argument_word 71=false := by decide
example : is_cast_target_word 71 false=false := by decide
example : is_cast_target_word 71 true=false := by decide
example : is_float_kind_word 72=false := by decide
example : is_primitive_word 72=false := by decide
example : is_argument_word 72=false := by decide
example : is_cast_target_word 72 false=false := by decide
example : is_cast_target_word 72 true=false := by decide
example : is_float_kind_word 73=false := by decide
example : is_primitive_word 73=false := by decide
example : is_argument_word 73=false := by decide
example : is_cast_target_word 73 false=false := by decide
example : is_cast_target_word 73 true=false := by decide
example : is_float_kind_word 74=false := by decide
example : is_primitive_word 74=false := by decide
example : is_argument_word 74=false := by decide
example : is_cast_target_word 74 false=false := by decide
example : is_cast_target_word 74 true=false := by decide
example : is_float_kind_word 75=false := by decide
example : is_primitive_word 75=false := by decide
example : is_argument_word 75=false := by decide
example : is_cast_target_word 75 false=false := by decide
example : is_cast_target_word 75 true=false := by decide
example : is_float_kind_word 76=false := by decide
example : is_primitive_word 76=false := by decide
example : is_argument_word 76=false := by decide
example : is_cast_target_word 76 false=false := by decide
example : is_cast_target_word 76 true=false := by decide
example : is_float_kind_word 77=false := by decide
example : is_primitive_word 77=false := by decide
example : is_argument_word 77=false := by decide
example : is_cast_target_word 77 false=false := by decide
example : is_cast_target_word 77 true=false := by decide
example : is_float_kind_word 78=false := by decide
example : is_primitive_word 78=false := by decide
example : is_argument_word 78=false := by decide
example : is_cast_target_word 78 false=false := by decide
example : is_cast_target_word 78 true=false := by decide
example : is_float_kind_word 79=false := by decide
example : is_primitive_word 79=false := by decide
example : is_argument_word 79=false := by decide
example : is_cast_target_word 79 false=false := by decide
example : is_cast_target_word 79 true=false := by decide
example : is_float_kind_word 80=false := by decide
example : is_primitive_word 80=false := by decide
example : is_argument_word 80=false := by decide
example : is_cast_target_word 80 false=false := by decide
example : is_cast_target_word 80 true=false := by decide
example : is_float_kind_word 81=false := by decide
example : is_primitive_word 81=false := by decide
example : is_argument_word 81=false := by decide
example : is_cast_target_word 81 false=false := by decide
example : is_cast_target_word 81 true=false := by decide
example : is_float_kind_word 82=false := by decide
example : is_primitive_word 82=false := by decide
example : is_argument_word 82=false := by decide
example : is_cast_target_word 82 false=false := by decide
example : is_cast_target_word 82 true=false := by decide
example : is_float_kind_word 83=false := by decide
example : is_primitive_word 83=false := by decide
example : is_argument_word 83=false := by decide
example : is_cast_target_word 83 false=false := by decide
example : is_cast_target_word 83 true=false := by decide
example : is_float_kind_word 84=false := by decide
example : is_primitive_word 84=false := by decide
example : is_argument_word 84=false := by decide
example : is_cast_target_word 84 false=false := by decide
example : is_cast_target_word 84 true=false := by decide
example : is_float_kind_word 85=false := by decide
example : is_primitive_word 85=false := by decide
example : is_argument_word 85=false := by decide
example : is_cast_target_word 85 false=false := by decide
example : is_cast_target_word 85 true=false := by decide
example : is_float_kind_word 86=false := by decide
example : is_primitive_word 86=false := by decide
example : is_argument_word 86=false := by decide
example : is_cast_target_word 86 false=false := by decide
example : is_cast_target_word 86 true=false := by decide
example : is_float_kind_word 87=false := by decide
example : is_primitive_word 87=false := by decide
example : is_argument_word 87=false := by decide
example : is_cast_target_word 87 false=false := by decide
example : is_cast_target_word 87 true=false := by decide
example : is_float_kind_word 88=false := by decide
example : is_primitive_word 88=false := by decide
example : is_argument_word 88=false := by decide
example : is_cast_target_word 88 false=false := by decide
example : is_cast_target_word 88 true=false := by decide
example : is_float_kind_word 89=false := by decide
example : is_primitive_word 89=false := by decide
example : is_argument_word 89=false := by decide
example : is_cast_target_word 89 false=false := by decide
example : is_cast_target_word 89 true=false := by decide
example : is_float_kind_word 90=false := by decide
example : is_primitive_word 90=false := by decide
example : is_argument_word 90=false := by decide
example : is_cast_target_word 90 false=false := by decide
example : is_cast_target_word 90 true=false := by decide
example : is_float_kind_word 91=false := by decide
example : is_primitive_word 91=false := by decide
example : is_argument_word 91=false := by decide
example : is_cast_target_word 91 false=false := by decide
example : is_cast_target_word 91 true=false := by decide
example : is_float_kind_word 92=false := by decide
example : is_primitive_word 92=false := by decide
example : is_argument_word 92=false := by decide
example : is_cast_target_word 92 false=false := by decide
example : is_cast_target_word 92 true=false := by decide
example : is_float_kind_word 93=false := by decide
example : is_primitive_word 93=false := by decide
example : is_argument_word 93=false := by decide
example : is_cast_target_word 93 false=false := by decide
example : is_cast_target_word 93 true=false := by decide
example : is_float_kind_word 94=false := by decide
example : is_primitive_word 94=false := by decide
example : is_argument_word 94=false := by decide
example : is_cast_target_word 94 false=false := by decide
example : is_cast_target_word 94 true=false := by decide
example : is_float_kind_word 95=false := by decide
example : is_primitive_word 95=false := by decide
example : is_argument_word 95=false := by decide
example : is_cast_target_word 95 false=false := by decide
example : is_cast_target_word 95 true=false := by decide
example : is_float_kind_word 96=false := by decide
example : is_primitive_word 96=false := by decide
example : is_argument_word 96=false := by decide
example : is_cast_target_word 96 false=false := by decide
example : is_cast_target_word 96 true=false := by decide
example : is_float_kind_word 97=false := by decide
example : is_primitive_word 97=false := by decide
example : is_argument_word 97=false := by decide
example : is_cast_target_word 97 false=false := by decide
example : is_cast_target_word 97 true=false := by decide
example : is_float_kind_word 98=false := by decide
example : is_primitive_word 98=false := by decide
example : is_argument_word 98=false := by decide
example : is_cast_target_word 98 false=false := by decide
example : is_cast_target_word 98 true=false := by decide
example : is_float_kind_word 99=false := by decide
example : is_primitive_word 99=false := by decide
example : is_argument_word 99=false := by decide
example : is_cast_target_word 99 false=false := by decide
example : is_cast_target_word 99 true=false := by decide
example : is_float_kind_word 100=false := by decide
example : is_primitive_word 100=false := by decide
example : is_argument_word 100=false := by decide
example : is_cast_target_word 100 false=false := by decide
example : is_cast_target_word 100 true=false := by decide
example : is_float_kind_word 101=false := by decide
example : is_primitive_word 101=false := by decide
example : is_argument_word 101=false := by decide
example : is_cast_target_word 101 false=false := by decide
example : is_cast_target_word 101 true=false := by decide
example : is_float_kind_word 102=false := by decide
example : is_primitive_word 102=false := by decide
example : is_argument_word 102=false := by decide
example : is_cast_target_word 102 false=false := by decide
example : is_cast_target_word 102 true=false := by decide
example : is_float_kind_word 103=false := by decide
example : is_primitive_word 103=false := by decide
example : is_argument_word 103=false := by decide
example : is_cast_target_word 103 false=false := by decide
example : is_cast_target_word 103 true=false := by decide
example : is_float_kind_word 104=false := by decide
example : is_primitive_word 104=false := by decide
example : is_argument_word 104=false := by decide
example : is_cast_target_word 104 false=false := by decide
example : is_cast_target_word 104 true=false := by decide
example : is_float_kind_word 105=false := by decide
example : is_primitive_word 105=false := by decide
example : is_argument_word 105=false := by decide
example : is_cast_target_word 105 false=false := by decide
example : is_cast_target_word 105 true=false := by decide
example : is_float_kind_word 106=false := by decide
example : is_primitive_word 106=false := by decide
example : is_argument_word 106=false := by decide
example : is_cast_target_word 106 false=false := by decide
example : is_cast_target_word 106 true=false := by decide
example : is_float_kind_word 107=false := by decide
example : is_primitive_word 107=false := by decide
example : is_argument_word 107=false := by decide
example : is_cast_target_word 107 false=false := by decide
example : is_cast_target_word 107 true=false := by decide
example : is_float_kind_word 108=false := by decide
example : is_primitive_word 108=false := by decide
example : is_argument_word 108=false := by decide
example : is_cast_target_word 108 false=false := by decide
example : is_cast_target_word 108 true=false := by decide
example : is_float_kind_word 109=false := by decide
example : is_primitive_word 109=false := by decide
example : is_argument_word 109=false := by decide
example : is_cast_target_word 109 false=false := by decide
example : is_cast_target_word 109 true=false := by decide
example : is_float_kind_word 110=false := by decide
example : is_primitive_word 110=false := by decide
example : is_argument_word 110=false := by decide
example : is_cast_target_word 110 false=false := by decide
example : is_cast_target_word 110 true=false := by decide
example : is_float_kind_word 111=false := by decide
example : is_primitive_word 111=false := by decide
example : is_argument_word 111=false := by decide
example : is_cast_target_word 111 false=false := by decide
example : is_cast_target_word 111 true=false := by decide
example : is_float_kind_word 112=false := by decide
example : is_primitive_word 112=false := by decide
example : is_argument_word 112=false := by decide
example : is_cast_target_word 112 false=false := by decide
example : is_cast_target_word 112 true=false := by decide
example : is_float_kind_word 113=false := by decide
example : is_primitive_word 113=false := by decide
example : is_argument_word 113=false := by decide
example : is_cast_target_word 113 false=false := by decide
example : is_cast_target_word 113 true=false := by decide
example : is_float_kind_word 114=false := by decide
example : is_primitive_word 114=false := by decide
example : is_argument_word 114=false := by decide
example : is_cast_target_word 114 false=false := by decide
example : is_cast_target_word 114 true=false := by decide
example : is_float_kind_word 115=false := by decide
example : is_primitive_word 115=false := by decide
example : is_argument_word 115=false := by decide
example : is_cast_target_word 115 false=false := by decide
example : is_cast_target_word 115 true=false := by decide
example : is_float_kind_word 116=false := by decide
example : is_primitive_word 116=false := by decide
example : is_argument_word 116=false := by decide
example : is_cast_target_word 116 false=false := by decide
example : is_cast_target_word 116 true=false := by decide
example : is_float_kind_word 117=false := by decide
example : is_primitive_word 117=false := by decide
example : is_argument_word 117=false := by decide
example : is_cast_target_word 117 false=false := by decide
example : is_cast_target_word 117 true=false := by decide
example : is_float_kind_word 118=false := by decide
example : is_primitive_word 118=false := by decide
example : is_argument_word 118=false := by decide
example : is_cast_target_word 118 false=false := by decide
example : is_cast_target_word 118 true=false := by decide
example : is_float_kind_word 119=false := by decide
example : is_primitive_word 119=false := by decide
example : is_argument_word 119=false := by decide
example : is_cast_target_word 119 false=false := by decide
example : is_cast_target_word 119 true=false := by decide
example : is_float_kind_word 120=false := by decide
example : is_primitive_word 120=false := by decide
example : is_argument_word 120=false := by decide
example : is_cast_target_word 120 false=false := by decide
example : is_cast_target_word 120 true=false := by decide
example : is_float_kind_word 121=false := by decide
example : is_primitive_word 121=false := by decide
example : is_argument_word 121=false := by decide
example : is_cast_target_word 121 false=false := by decide
example : is_cast_target_word 121 true=false := by decide
example : is_float_kind_word 122=false := by decide
example : is_primitive_word 122=false := by decide
example : is_argument_word 122=false := by decide
example : is_cast_target_word 122 false=false := by decide
example : is_cast_target_word 122 true=false := by decide
example : is_float_kind_word 123=false := by decide
example : is_primitive_word 123=false := by decide
example : is_argument_word 123=false := by decide
example : is_cast_target_word 123 false=false := by decide
example : is_cast_target_word 123 true=false := by decide
example : is_float_kind_word 124=false := by decide
example : is_primitive_word 124=false := by decide
example : is_argument_word 124=false := by decide
example : is_cast_target_word 124 false=false := by decide
example : is_cast_target_word 124 true=false := by decide
example : is_float_kind_word 125=false := by decide
example : is_primitive_word 125=false := by decide
example : is_argument_word 125=false := by decide
example : is_cast_target_word 125 false=false := by decide
example : is_cast_target_word 125 true=false := by decide
example : is_float_kind_word 126=false := by decide
example : is_primitive_word 126=false := by decide
example : is_argument_word 126=false := by decide
example : is_cast_target_word 126 false=false := by decide
example : is_cast_target_word 126 true=false := by decide
example : is_float_kind_word 127=false := by decide
example : is_primitive_word 127=false := by decide
example : is_argument_word 127=false := by decide
example : is_cast_target_word 127 false=false := by decide
example : is_cast_target_word 127 true=false := by decide
example : is_float_kind_word 128=false := by decide
example : is_primitive_word 128=false := by decide
example : is_argument_word 128=false := by decide
example : is_cast_target_word 128 false=false := by decide
example : is_cast_target_word 128 true=false := by decide
example : is_float_kind_word 129=false := by decide
example : is_primitive_word 129=false := by decide
example : is_argument_word 129=false := by decide
example : is_cast_target_word 129 false=false := by decide
example : is_cast_target_word 129 true=false := by decide
example : is_float_kind_word 130=false := by decide
example : is_primitive_word 130=false := by decide
example : is_argument_word 130=false := by decide
example : is_cast_target_word 130 false=false := by decide
example : is_cast_target_word 130 true=false := by decide
example : is_float_kind_word 131=false := by decide
example : is_primitive_word 131=false := by decide
example : is_argument_word 131=false := by decide
example : is_cast_target_word 131 false=false := by decide
example : is_cast_target_word 131 true=false := by decide
example : is_float_kind_word 132=false := by decide
example : is_primitive_word 132=false := by decide
example : is_argument_word 132=false := by decide
example : is_cast_target_word 132 false=false := by decide
example : is_cast_target_word 132 true=false := by decide
example : is_float_kind_word 133=false := by decide
example : is_primitive_word 133=false := by decide
example : is_argument_word 133=false := by decide
example : is_cast_target_word 133 false=false := by decide
example : is_cast_target_word 133 true=false := by decide
example : is_float_kind_word 134=false := by decide
example : is_primitive_word 134=false := by decide
example : is_argument_word 134=false := by decide
example : is_cast_target_word 134 false=false := by decide
example : is_cast_target_word 134 true=false := by decide
example : is_float_kind_word 135=false := by decide
example : is_primitive_word 135=false := by decide
example : is_argument_word 135=false := by decide
example : is_cast_target_word 135 false=false := by decide
example : is_cast_target_word 135 true=false := by decide
example : is_float_kind_word 136=false := by decide
example : is_primitive_word 136=false := by decide
example : is_argument_word 136=false := by decide
example : is_cast_target_word 136 false=false := by decide
example : is_cast_target_word 136 true=false := by decide
example : is_float_kind_word 137=false := by decide
example : is_primitive_word 137=false := by decide
example : is_argument_word 137=false := by decide
example : is_cast_target_word 137 false=false := by decide
example : is_cast_target_word 137 true=false := by decide
example : is_float_kind_word 138=false := by decide
example : is_primitive_word 138=false := by decide
example : is_argument_word 138=false := by decide
example : is_cast_target_word 138 false=false := by decide
example : is_cast_target_word 138 true=false := by decide
example : is_float_kind_word 139=false := by decide
example : is_primitive_word 139=false := by decide
example : is_argument_word 139=false := by decide
example : is_cast_target_word 139 false=false := by decide
example : is_cast_target_word 139 true=false := by decide
example : is_float_kind_word 140=false := by decide
example : is_primitive_word 140=false := by decide
example : is_argument_word 140=false := by decide
example : is_cast_target_word 140 false=false := by decide
example : is_cast_target_word 140 true=false := by decide
example : is_float_kind_word 141=false := by decide
example : is_primitive_word 141=false := by decide
example : is_argument_word 141=false := by decide
example : is_cast_target_word 141 false=false := by decide
example : is_cast_target_word 141 true=false := by decide
example : is_float_kind_word 142=false := by decide
example : is_primitive_word 142=false := by decide
example : is_argument_word 142=false := by decide
example : is_cast_target_word 142 false=false := by decide
example : is_cast_target_word 142 true=false := by decide
example : is_float_kind_word 143=false := by decide
example : is_primitive_word 143=false := by decide
example : is_argument_word 143=false := by decide
example : is_cast_target_word 143 false=false := by decide
example : is_cast_target_word 143 true=false := by decide
example : is_float_kind_word 144=false := by decide
example : is_primitive_word 144=false := by decide
example : is_argument_word 144=false := by decide
example : is_cast_target_word 144 false=false := by decide
example : is_cast_target_word 144 true=false := by decide
example : is_float_kind_word 145=false := by decide
example : is_primitive_word 145=false := by decide
example : is_argument_word 145=false := by decide
example : is_cast_target_word 145 false=false := by decide
example : is_cast_target_word 145 true=false := by decide
example : is_float_kind_word 146=false := by decide
example : is_primitive_word 146=false := by decide
example : is_argument_word 146=false := by decide
example : is_cast_target_word 146 false=false := by decide
example : is_cast_target_word 146 true=false := by decide
example : is_float_kind_word 147=false := by decide
example : is_primitive_word 147=false := by decide
example : is_argument_word 147=false := by decide
example : is_cast_target_word 147 false=false := by decide
example : is_cast_target_word 147 true=false := by decide
example : is_float_kind_word 148=false := by decide
example : is_primitive_word 148=false := by decide
example : is_argument_word 148=false := by decide
example : is_cast_target_word 148 false=false := by decide
example : is_cast_target_word 148 true=false := by decide
example : is_float_kind_word 149=false := by decide
example : is_primitive_word 149=false := by decide
example : is_argument_word 149=false := by decide
example : is_cast_target_word 149 false=false := by decide
example : is_cast_target_word 149 true=false := by decide
example : is_float_kind_word 150=false := by decide
example : is_primitive_word 150=false := by decide
example : is_argument_word 150=false := by decide
example : is_cast_target_word 150 false=false := by decide
example : is_cast_target_word 150 true=false := by decide
example : is_float_kind_word 151=false := by decide
example : is_primitive_word 151=false := by decide
example : is_argument_word 151=false := by decide
example : is_cast_target_word 151 false=false := by decide
example : is_cast_target_word 151 true=false := by decide
example : is_float_kind_word 152=false := by decide
example : is_primitive_word 152=false := by decide
example : is_argument_word 152=false := by decide
example : is_cast_target_word 152 false=false := by decide
example : is_cast_target_word 152 true=false := by decide
example : is_float_kind_word 153=false := by decide
example : is_primitive_word 153=false := by decide
example : is_argument_word 153=false := by decide
example : is_cast_target_word 153 false=false := by decide
example : is_cast_target_word 153 true=false := by decide
example : is_float_kind_word 154=false := by decide
example : is_primitive_word 154=false := by decide
example : is_argument_word 154=false := by decide
example : is_cast_target_word 154 false=false := by decide
example : is_cast_target_word 154 true=false := by decide
example : is_float_kind_word 155=false := by decide
example : is_primitive_word 155=false := by decide
example : is_argument_word 155=false := by decide
example : is_cast_target_word 155 false=false := by decide
example : is_cast_target_word 155 true=false := by decide
example : is_float_kind_word 156=false := by decide
example : is_primitive_word 156=false := by decide
example : is_argument_word 156=false := by decide
example : is_cast_target_word 156 false=false := by decide
example : is_cast_target_word 156 true=false := by decide
example : is_float_kind_word 157=false := by decide
example : is_primitive_word 157=false := by decide
example : is_argument_word 157=false := by decide
example : is_cast_target_word 157 false=false := by decide
example : is_cast_target_word 157 true=false := by decide
example : is_float_kind_word 158=false := by decide
example : is_primitive_word 158=false := by decide
example : is_argument_word 158=false := by decide
example : is_cast_target_word 158 false=false := by decide
example : is_cast_target_word 158 true=false := by decide
example : is_float_kind_word 159=false := by decide
example : is_primitive_word 159=false := by decide
example : is_argument_word 159=false := by decide
example : is_cast_target_word 159 false=false := by decide
example : is_cast_target_word 159 true=false := by decide
example : is_float_kind_word 160=false := by decide
example : is_primitive_word 160=false := by decide
example : is_argument_word 160=false := by decide
example : is_cast_target_word 160 false=false := by decide
example : is_cast_target_word 160 true=false := by decide
example : is_float_kind_word 161=false := by decide
example : is_primitive_word 161=false := by decide
example : is_argument_word 161=false := by decide
example : is_cast_target_word 161 false=false := by decide
example : is_cast_target_word 161 true=false := by decide
example : is_float_kind_word 162=false := by decide
example : is_primitive_word 162=false := by decide
example : is_argument_word 162=false := by decide
example : is_cast_target_word 162 false=false := by decide
example : is_cast_target_word 162 true=false := by decide
example : is_float_kind_word 163=false := by decide
example : is_primitive_word 163=false := by decide
example : is_argument_word 163=false := by decide
example : is_cast_target_word 163 false=false := by decide
example : is_cast_target_word 163 true=false := by decide
example : is_float_kind_word 164=false := by decide
example : is_primitive_word 164=false := by decide
example : is_argument_word 164=false := by decide
example : is_cast_target_word 164 false=false := by decide
example : is_cast_target_word 164 true=false := by decide
example : is_float_kind_word 165=false := by decide
example : is_primitive_word 165=false := by decide
example : is_argument_word 165=false := by decide
example : is_cast_target_word 165 false=false := by decide
example : is_cast_target_word 165 true=false := by decide
example : is_float_kind_word 166=false := by decide
example : is_primitive_word 166=false := by decide
example : is_argument_word 166=false := by decide
example : is_cast_target_word 166 false=false := by decide
example : is_cast_target_word 166 true=false := by decide
example : is_float_kind_word 167=false := by decide
example : is_primitive_word 167=false := by decide
example : is_argument_word 167=false := by decide
example : is_cast_target_word 167 false=false := by decide
example : is_cast_target_word 167 true=false := by decide
example : is_float_kind_word 168=false := by decide
example : is_primitive_word 168=false := by decide
example : is_argument_word 168=false := by decide
example : is_cast_target_word 168 false=false := by decide
example : is_cast_target_word 168 true=false := by decide
example : is_float_kind_word 169=false := by decide
example : is_primitive_word 169=false := by decide
example : is_argument_word 169=false := by decide
example : is_cast_target_word 169 false=false := by decide
example : is_cast_target_word 169 true=false := by decide
example : is_float_kind_word 170=false := by decide
example : is_primitive_word 170=false := by decide
example : is_argument_word 170=false := by decide
example : is_cast_target_word 170 false=false := by decide
example : is_cast_target_word 170 true=false := by decide
example : is_float_kind_word 171=false := by decide
example : is_primitive_word 171=false := by decide
example : is_argument_word 171=false := by decide
example : is_cast_target_word 171 false=false := by decide
example : is_cast_target_word 171 true=false := by decide
example : is_float_kind_word 172=false := by decide
example : is_primitive_word 172=false := by decide
example : is_argument_word 172=false := by decide
example : is_cast_target_word 172 false=false := by decide
example : is_cast_target_word 172 true=false := by decide
example : is_float_kind_word 173=false := by decide
example : is_primitive_word 173=false := by decide
example : is_argument_word 173=false := by decide
example : is_cast_target_word 173 false=false := by decide
example : is_cast_target_word 173 true=false := by decide
example : is_float_kind_word 174=false := by decide
example : is_primitive_word 174=false := by decide
example : is_argument_word 174=false := by decide
example : is_cast_target_word 174 false=false := by decide
example : is_cast_target_word 174 true=false := by decide
example : is_float_kind_word 175=false := by decide
example : is_primitive_word 175=false := by decide
example : is_argument_word 175=false := by decide
example : is_cast_target_word 175 false=false := by decide
example : is_cast_target_word 175 true=false := by decide
example : is_float_kind_word 176=false := by decide
example : is_primitive_word 176=false := by decide
example : is_argument_word 176=false := by decide
example : is_cast_target_word 176 false=false := by decide
example : is_cast_target_word 176 true=false := by decide
example : is_float_kind_word 177=false := by decide
example : is_primitive_word 177=false := by decide
example : is_argument_word 177=false := by decide
example : is_cast_target_word 177 false=false := by decide
example : is_cast_target_word 177 true=false := by decide
example : is_float_kind_word 178=false := by decide
example : is_primitive_word 178=false := by decide
example : is_argument_word 178=false := by decide
example : is_cast_target_word 178 false=false := by decide
example : is_cast_target_word 178 true=false := by decide
example : is_float_kind_word 179=false := by decide
example : is_primitive_word 179=false := by decide
example : is_argument_word 179=false := by decide
example : is_cast_target_word 179 false=false := by decide
example : is_cast_target_word 179 true=false := by decide
example : is_float_kind_word 180=false := by decide
example : is_primitive_word 180=false := by decide
example : is_argument_word 180=false := by decide
example : is_cast_target_word 180 false=false := by decide
example : is_cast_target_word 180 true=false := by decide
example : is_float_kind_word 181=false := by decide
example : is_primitive_word 181=false := by decide
example : is_argument_word 181=false := by decide
example : is_cast_target_word 181 false=false := by decide
example : is_cast_target_word 181 true=false := by decide
example : is_float_kind_word 182=false := by decide
example : is_primitive_word 182=false := by decide
example : is_argument_word 182=false := by decide
example : is_cast_target_word 182 false=false := by decide
example : is_cast_target_word 182 true=false := by decide
example : is_float_kind_word 183=false := by decide
example : is_primitive_word 183=false := by decide
example : is_argument_word 183=false := by decide
example : is_cast_target_word 183 false=false := by decide
example : is_cast_target_word 183 true=false := by decide
example : is_float_kind_word 184=false := by decide
example : is_primitive_word 184=false := by decide
example : is_argument_word 184=false := by decide
example : is_cast_target_word 184 false=false := by decide
example : is_cast_target_word 184 true=false := by decide
example : is_float_kind_word 185=false := by decide
example : is_primitive_word 185=false := by decide
example : is_argument_word 185=false := by decide
example : is_cast_target_word 185 false=false := by decide
example : is_cast_target_word 185 true=false := by decide
example : is_float_kind_word 186=false := by decide
example : is_primitive_word 186=false := by decide
example : is_argument_word 186=false := by decide
example : is_cast_target_word 186 false=false := by decide
example : is_cast_target_word 186 true=false := by decide
example : is_float_kind_word 187=false := by decide
example : is_primitive_word 187=false := by decide
example : is_argument_word 187=false := by decide
example : is_cast_target_word 187 false=false := by decide
example : is_cast_target_word 187 true=false := by decide
example : is_float_kind_word 188=false := by decide
example : is_primitive_word 188=false := by decide
example : is_argument_word 188=false := by decide
example : is_cast_target_word 188 false=false := by decide
example : is_cast_target_word 188 true=false := by decide
example : is_float_kind_word 189=false := by decide
example : is_primitive_word 189=false := by decide
example : is_argument_word 189=false := by decide
example : is_cast_target_word 189 false=false := by decide
example : is_cast_target_word 189 true=false := by decide
example : is_float_kind_word 190=false := by decide
example : is_primitive_word 190=false := by decide
example : is_argument_word 190=false := by decide
example : is_cast_target_word 190 false=false := by decide
example : is_cast_target_word 190 true=false := by decide
example : is_float_kind_word 191=false := by decide
example : is_primitive_word 191=false := by decide
example : is_argument_word 191=false := by decide
example : is_cast_target_word 191 false=false := by decide
example : is_cast_target_word 191 true=false := by decide
example : is_float_kind_word 192=false := by decide
example : is_primitive_word 192=false := by decide
example : is_argument_word 192=false := by decide
example : is_cast_target_word 192 false=false := by decide
example : is_cast_target_word 192 true=false := by decide
example : is_float_kind_word 193=false := by decide
example : is_primitive_word 193=false := by decide
example : is_argument_word 193=false := by decide
example : is_cast_target_word 193 false=false := by decide
example : is_cast_target_word 193 true=false := by decide
example : is_float_kind_word 194=false := by decide
example : is_primitive_word 194=false := by decide
example : is_argument_word 194=false := by decide
example : is_cast_target_word 194 false=false := by decide
example : is_cast_target_word 194 true=false := by decide
example : is_float_kind_word 195=false := by decide
example : is_primitive_word 195=false := by decide
example : is_argument_word 195=false := by decide
example : is_cast_target_word 195 false=false := by decide
example : is_cast_target_word 195 true=false := by decide
example : is_float_kind_word 196=false := by decide
example : is_primitive_word 196=false := by decide
example : is_argument_word 196=false := by decide
example : is_cast_target_word 196 false=false := by decide
example : is_cast_target_word 196 true=false := by decide
example : is_float_kind_word 197=false := by decide
example : is_primitive_word 197=false := by decide
example : is_argument_word 197=false := by decide
example : is_cast_target_word 197 false=false := by decide
example : is_cast_target_word 197 true=false := by decide
example : is_float_kind_word 198=false := by decide
example : is_primitive_word 198=false := by decide
example : is_argument_word 198=false := by decide
example : is_cast_target_word 198 false=false := by decide
example : is_cast_target_word 198 true=false := by decide
example : is_float_kind_word 199=false := by decide
example : is_primitive_word 199=false := by decide
example : is_argument_word 199=false := by decide
example : is_cast_target_word 199 false=false := by decide
example : is_cast_target_word 199 true=false := by decide
example : is_float_kind_word 200=false := by decide
example : is_primitive_word 200=false := by decide
example : is_argument_word 200=false := by decide
example : is_cast_target_word 200 false=false := by decide
example : is_cast_target_word 200 true=false := by decide
example : is_float_kind_word 201=false := by decide
example : is_primitive_word 201=false := by decide
example : is_argument_word 201=false := by decide
example : is_cast_target_word 201 false=false := by decide
example : is_cast_target_word 201 true=false := by decide
example : is_float_kind_word 202=false := by decide
example : is_primitive_word 202=false := by decide
example : is_argument_word 202=false := by decide
example : is_cast_target_word 202 false=false := by decide
example : is_cast_target_word 202 true=false := by decide
example : is_float_kind_word 203=false := by decide
example : is_primitive_word 203=false := by decide
example : is_argument_word 203=false := by decide
example : is_cast_target_word 203 false=false := by decide
example : is_cast_target_word 203 true=false := by decide
example : is_float_kind_word 204=false := by decide
example : is_primitive_word 204=false := by decide
example : is_argument_word 204=false := by decide
example : is_cast_target_word 204 false=false := by decide
example : is_cast_target_word 204 true=false := by decide
example : is_float_kind_word 205=false := by decide
example : is_primitive_word 205=false := by decide
example : is_argument_word 205=false := by decide
example : is_cast_target_word 205 false=false := by decide
example : is_cast_target_word 205 true=false := by decide
example : is_float_kind_word 206=false := by decide
example : is_primitive_word 206=false := by decide
example : is_argument_word 206=false := by decide
example : is_cast_target_word 206 false=false := by decide
example : is_cast_target_word 206 true=false := by decide
example : is_float_kind_word 207=false := by decide
example : is_primitive_word 207=false := by decide
example : is_argument_word 207=false := by decide
example : is_cast_target_word 207 false=false := by decide
example : is_cast_target_word 207 true=false := by decide
example : is_float_kind_word 208=false := by decide
example : is_primitive_word 208=false := by decide
example : is_argument_word 208=false := by decide
example : is_cast_target_word 208 false=false := by decide
example : is_cast_target_word 208 true=false := by decide
example : is_float_kind_word 209=false := by decide
example : is_primitive_word 209=false := by decide
example : is_argument_word 209=false := by decide
example : is_cast_target_word 209 false=false := by decide
example : is_cast_target_word 209 true=false := by decide
example : is_float_kind_word 210=false := by decide
example : is_primitive_word 210=false := by decide
example : is_argument_word 210=false := by decide
example : is_cast_target_word 210 false=false := by decide
example : is_cast_target_word 210 true=false := by decide
example : is_float_kind_word 211=false := by decide
example : is_primitive_word 211=false := by decide
example : is_argument_word 211=false := by decide
example : is_cast_target_word 211 false=false := by decide
example : is_cast_target_word 211 true=false := by decide
example : is_float_kind_word 212=false := by decide
example : is_primitive_word 212=false := by decide
example : is_argument_word 212=false := by decide
example : is_cast_target_word 212 false=false := by decide
example : is_cast_target_word 212 true=false := by decide
example : is_float_kind_word 213=false := by decide
example : is_primitive_word 213=false := by decide
example : is_argument_word 213=false := by decide
example : is_cast_target_word 213 false=false := by decide
example : is_cast_target_word 213 true=false := by decide
example : is_float_kind_word 214=false := by decide
example : is_primitive_word 214=false := by decide
example : is_argument_word 214=false := by decide
example : is_cast_target_word 214 false=false := by decide
example : is_cast_target_word 214 true=false := by decide
example : is_float_kind_word 215=false := by decide
example : is_primitive_word 215=false := by decide
example : is_argument_word 215=false := by decide
example : is_cast_target_word 215 false=false := by decide
example : is_cast_target_word 215 true=false := by decide
example : is_float_kind_word 216=false := by decide
example : is_primitive_word 216=false := by decide
example : is_argument_word 216=false := by decide
example : is_cast_target_word 216 false=false := by decide
example : is_cast_target_word 216 true=false := by decide
example : is_float_kind_word 217=false := by decide
example : is_primitive_word 217=false := by decide
example : is_argument_word 217=false := by decide
example : is_cast_target_word 217 false=false := by decide
example : is_cast_target_word 217 true=false := by decide
example : is_float_kind_word 218=false := by decide
example : is_primitive_word 218=false := by decide
example : is_argument_word 218=false := by decide
example : is_cast_target_word 218 false=false := by decide
example : is_cast_target_word 218 true=false := by decide
example : is_float_kind_word 219=false := by decide
example : is_primitive_word 219=false := by decide
example : is_argument_word 219=false := by decide
example : is_cast_target_word 219 false=false := by decide
example : is_cast_target_word 219 true=false := by decide
example : is_float_kind_word 220=false := by decide
example : is_primitive_word 220=false := by decide
example : is_argument_word 220=false := by decide
example : is_cast_target_word 220 false=false := by decide
example : is_cast_target_word 220 true=false := by decide
example : is_float_kind_word 221=false := by decide
example : is_primitive_word 221=false := by decide
example : is_argument_word 221=false := by decide
example : is_cast_target_word 221 false=false := by decide
example : is_cast_target_word 221 true=false := by decide
example : is_float_kind_word 222=false := by decide
example : is_primitive_word 222=false := by decide
example : is_argument_word 222=false := by decide
example : is_cast_target_word 222 false=false := by decide
example : is_cast_target_word 222 true=false := by decide
example : is_float_kind_word 223=false := by decide
example : is_primitive_word 223=false := by decide
example : is_argument_word 223=false := by decide
example : is_cast_target_word 223 false=false := by decide
example : is_cast_target_word 223 true=false := by decide
example : is_float_kind_word 224=false := by decide
example : is_primitive_word 224=false := by decide
example : is_argument_word 224=false := by decide
example : is_cast_target_word 224 false=false := by decide
example : is_cast_target_word 224 true=false := by decide
example : is_float_kind_word 225=false := by decide
example : is_primitive_word 225=false := by decide
example : is_argument_word 225=false := by decide
example : is_cast_target_word 225 false=false := by decide
example : is_cast_target_word 225 true=false := by decide
example : is_float_kind_word 226=false := by decide
example : is_primitive_word 226=false := by decide
example : is_argument_word 226=false := by decide
example : is_cast_target_word 226 false=false := by decide
example : is_cast_target_word 226 true=false := by decide
example : is_float_kind_word 227=false := by decide
example : is_primitive_word 227=false := by decide
example : is_argument_word 227=false := by decide
example : is_cast_target_word 227 false=false := by decide
example : is_cast_target_word 227 true=false := by decide
example : is_float_kind_word 228=false := by decide
example : is_primitive_word 228=false := by decide
example : is_argument_word 228=false := by decide
example : is_cast_target_word 228 false=false := by decide
example : is_cast_target_word 228 true=false := by decide
example : is_float_kind_word 229=false := by decide
example : is_primitive_word 229=false := by decide
example : is_argument_word 229=false := by decide
example : is_cast_target_word 229 false=false := by decide
example : is_cast_target_word 229 true=false := by decide
example : is_float_kind_word 230=false := by decide
example : is_primitive_word 230=false := by decide
example : is_argument_word 230=false := by decide
example : is_cast_target_word 230 false=false := by decide
example : is_cast_target_word 230 true=false := by decide
example : is_float_kind_word 231=false := by decide
example : is_primitive_word 231=false := by decide
example : is_argument_word 231=false := by decide
example : is_cast_target_word 231 false=false := by decide
example : is_cast_target_word 231 true=false := by decide
example : is_float_kind_word 232=false := by decide
example : is_primitive_word 232=false := by decide
example : is_argument_word 232=false := by decide
example : is_cast_target_word 232 false=false := by decide
example : is_cast_target_word 232 true=false := by decide
example : is_float_kind_word 233=false := by decide
example : is_primitive_word 233=false := by decide
example : is_argument_word 233=false := by decide
example : is_cast_target_word 233 false=false := by decide
example : is_cast_target_word 233 true=false := by decide
example : is_float_kind_word 234=false := by decide
example : is_primitive_word 234=false := by decide
example : is_argument_word 234=false := by decide
example : is_cast_target_word 234 false=false := by decide
example : is_cast_target_word 234 true=false := by decide
example : is_float_kind_word 235=false := by decide
example : is_primitive_word 235=false := by decide
example : is_argument_word 235=false := by decide
example : is_cast_target_word 235 false=false := by decide
example : is_cast_target_word 235 true=false := by decide
example : is_float_kind_word 236=false := by decide
example : is_primitive_word 236=false := by decide
example : is_argument_word 236=false := by decide
example : is_cast_target_word 236 false=false := by decide
example : is_cast_target_word 236 true=false := by decide
example : is_float_kind_word 237=false := by decide
example : is_primitive_word 237=false := by decide
example : is_argument_word 237=false := by decide
example : is_cast_target_word 237 false=false := by decide
example : is_cast_target_word 237 true=false := by decide
example : is_float_kind_word 238=false := by decide
example : is_primitive_word 238=false := by decide
example : is_argument_word 238=false := by decide
example : is_cast_target_word 238 false=false := by decide
example : is_cast_target_word 238 true=false := by decide
example : is_float_kind_word 239=false := by decide
example : is_primitive_word 239=false := by decide
example : is_argument_word 239=false := by decide
example : is_cast_target_word 239 false=false := by decide
example : is_cast_target_word 239 true=false := by decide
example : is_float_kind_word 240=false := by decide
example : is_primitive_word 240=false := by decide
example : is_argument_word 240=false := by decide
example : is_cast_target_word 240 false=false := by decide
example : is_cast_target_word 240 true=false := by decide
example : is_float_kind_word 241=false := by decide
example : is_primitive_word 241=false := by decide
example : is_argument_word 241=false := by decide
example : is_cast_target_word 241 false=false := by decide
example : is_cast_target_word 241 true=false := by decide
example : is_float_kind_word 242=false := by decide
example : is_primitive_word 242=false := by decide
example : is_argument_word 242=false := by decide
example : is_cast_target_word 242 false=false := by decide
example : is_cast_target_word 242 true=false := by decide
example : is_float_kind_word 243=false := by decide
example : is_primitive_word 243=false := by decide
example : is_argument_word 243=false := by decide
example : is_cast_target_word 243 false=false := by decide
example : is_cast_target_word 243 true=false := by decide
example : is_float_kind_word 244=false := by decide
example : is_primitive_word 244=false := by decide
example : is_argument_word 244=false := by decide
example : is_cast_target_word 244 false=false := by decide
example : is_cast_target_word 244 true=false := by decide
example : is_float_kind_word 245=false := by decide
example : is_primitive_word 245=false := by decide
example : is_argument_word 245=false := by decide
example : is_cast_target_word 245 false=false := by decide
example : is_cast_target_word 245 true=false := by decide
example : is_float_kind_word 246=false := by decide
example : is_primitive_word 246=false := by decide
example : is_argument_word 246=false := by decide
example : is_cast_target_word 246 false=false := by decide
example : is_cast_target_word 246 true=false := by decide
example : is_float_kind_word 247=false := by decide
example : is_primitive_word 247=false := by decide
example : is_argument_word 247=false := by decide
example : is_cast_target_word 247 false=false := by decide
example : is_cast_target_word 247 true=false := by decide
example : is_float_kind_word 248=false := by decide
example : is_primitive_word 248=false := by decide
example : is_argument_word 248=false := by decide
example : is_cast_target_word 248 false=false := by decide
example : is_cast_target_word 248 true=false := by decide
example : is_float_kind_word 249=false := by decide
example : is_primitive_word 249=false := by decide
example : is_argument_word 249=false := by decide
example : is_cast_target_word 249 false=false := by decide
example : is_cast_target_word 249 true=false := by decide
example : is_float_kind_word 250=false := by decide
example : is_primitive_word 250=false := by decide
example : is_argument_word 250=false := by decide
example : is_cast_target_word 250 false=false := by decide
example : is_cast_target_word 250 true=false := by decide
example : is_float_kind_word 251=false := by decide
example : is_primitive_word 251=false := by decide
example : is_argument_word 251=false := by decide
example : is_cast_target_word 251 false=false := by decide
example : is_cast_target_word 251 true=false := by decide
example : is_float_kind_word 252=false := by decide
example : is_primitive_word 252=false := by decide
example : is_argument_word 252=false := by decide
example : is_cast_target_word 252 false=false := by decide
example : is_cast_target_word 252 true=false := by decide
example : is_float_kind_word 253=false := by decide
example : is_primitive_word 253=false := by decide
example : is_argument_word 253=false := by decide
example : is_cast_target_word 253 false=false := by decide
example : is_cast_target_word 253 true=false := by decide
example : is_float_kind_word 254=false := by decide
example : is_primitive_word 254=false := by decide
example : is_argument_word 254=false := by decide
example : is_cast_target_word 254 false=false := by decide
example : is_cast_target_word 254 true=false := by decide
example : is_float_kind_word 255=false := by decide
example : is_primitive_word 255=false := by decide
example : is_argument_word 255=false := by decide
example : is_cast_target_word 255 false=false := by decide
example : is_cast_target_word 255 true=false := by decide
example : wire_spelling 435607187829=true := by decide
example : lower_word_of 435607187829=56 := by decide
example : wire_spelling 435607187828=false := by decide
example : wire_spelling 435607187830=false := by decide
example : wire_spelling 435607188085=false := by decide
example : wire_spelling 435607253365=false := by decide
example : wire_spelling 435623965045=false := by decide
example : wire_spelling 439902155125=false := by decide
example : wire_spelling 1535118815605=false := by decide
example : wire_spelling 435606926197=true := by decide
example : lower_word_of 435606926197=56 := by decide
example : wire_spelling 435606926196=false := by decide
example : wire_spelling 435606926198=false := by decide
example : wire_spelling 435606926453=false := by decide
example : wire_spelling 435606991733=false := by decide
example : wire_spelling 435623703413=false := by decide
example : wire_spelling 439901893493=false := by decide
example : wire_spelling 1535118553973=false := by decide
example : wire_spelling 435607058037=true := by decide
example : lower_word_of 435607058037=56 := by decide
example : wire_spelling 435607058036=false := by decide
example : wire_spelling 435607058038=false := by decide
example : wire_spelling 435607058293=false := by decide
example : wire_spelling 435607123573=false := by decide
example : wire_spelling 435623835253=false := by decide
example : wire_spelling 439902025333=false := by decide
example : wire_spelling 1535118685813=false := by decide
example : wire_spelling 435439415669=true := by decide
example : lower_word_of 435439415669=56 := by decide
example : wire_spelling 435439415668=false := by decide
example : wire_spelling 435439415670=false := by decide
example : wire_spelling 435439415925=false := by decide
example : wire_spelling 435439481205=false := by decide
example : wire_spelling 435456192885=false := by decide
example : wire_spelling 439734382965=false := by decide
example : wire_spelling 1534951043445=false := by decide
example : wire_spelling 435439154037=true := by decide
example : lower_word_of 435439154037=56 := by decide
example : wire_spelling 435439154036=false := by decide
example : wire_spelling 435439154038=false := by decide
example : wire_spelling 435439154293=false := by decide
example : wire_spelling 435439219573=false := by decide
example : wire_spelling 435455931253=false := by decide
example : wire_spelling 439734121333=false := by decide
example : wire_spelling 1534950781813=false := by decide
example : wire_spelling 435439285877=true := by decide
example : lower_word_of 435439285877=56 := by decide
example : wire_spelling 435439285876=false := by decide
example : wire_spelling 435439285878=false := by decide
example : wire_spelling 435439286133=false := by decide
example : wire_spelling 435439351413=false := by decide
example : wire_spelling 435456063093=false := by decide
example : wire_spelling 439734253173=false := by decide
example : wire_spelling 1534950913653=false := by decide
example : lower_word_of 14453=30 := by decide
example : lower_word_of 3551605=31 := by decide
example : lower_word_of 3289973=32 := by decide
example : lower_word_of 3421813=33 := by decide
example : lower_word_of 435845428085=34 := by decide
example : lower_word_of 14441=35 := by decide
example : lower_word_of 3551593=36 := by decide
example : lower_word_of 3289961=37 := by decide
example : lower_word_of 3421801=38 := by decide
example : lower_word_of 435845428073=39 := by decide
example : lower_word_of 3289958=40 := by decide
example : lower_word_of 3421798=41 := by decide
example : lower_word_of 1819242338=42 := by decide
example : lower_word_of 942813557=43 := by decide
example : lower_word_of 942813545=44 := by decide
#print axioms word8_roundtrip
#print axioms all_float
#print axioms all_primitive
#print axioms all_argument
#print axioms all_cast
#print axioms float_exact
#print axioms primitive_exact
#print axioms argument_exact
#print axioms cast_exact
#print axioms nonlossless_integer
#print axioms lossless_integer_float
#print axioms cast_monotone
#print axioms lossless_only_float
#print axioms cast_always_primitive
#print axioms argument_nonprimitive_wire
#print axioms wire_never_cast
#print axioms bool_never_cast
#print axioms wides_always_cast
#print axioms wire_spelling_exact
#print axioms wire_packed_bound
#print axioms wire_lower_tag
#print axioms wire_spelling_routes
end Vesper.FrontTypeWordProof
