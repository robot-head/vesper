import BracketExtracted

namespace Vesper.BracketCorrespondence

theorem pass_markers (kind : UInt8) :
    pass_marker kind = true ↔
      kind = k_in ∨ kind = k_inout ∨ kind = k_sink ∨ kind = k_out ∨ kind = k_escrow := by
  simp [pass_marker, Id.run, pure]
  grind

def packed (text : String) : UInt64 :=
  text.toUTF8.data.foldr (fun byte rest => rest * 256 + byte.toUInt64) 0

def wireNames : List String := ["u16le", "u32le", "u64le", "u16be", "u32be", "u64be"]

theorem wire_spellings (w : UInt64) :
    wire_spelling w = true ↔ ∃ name ∈ wireNames, packed name = w := by
  have words : wireNames.map packed =
      [435607187829, 435606926197, 435607058037, 435439415669, 435439154037, 435439285877] := by
    decide
  rw [← List.mem_map, words]
  simp [wire_spelling, Id.run, pure]
  grind

theorem wire_tag (name : String) (mem : name ∈ wireNames) :
    lower_word_of (packed name) = w_wire_type := by
  have yes := (wire_spellings _).mpr ⟨name, mem, rfl⟩
  simp only [lower_word_of, «$block_lower_word_of_0», yes, ↓reduceIte, Id.run, pure]

theorem argument_word (word : UInt8) :
    is_argument_word word = true ↔
      is_primitive_word word = true ∨ word = w_wire_type := by
  simp [is_argument_word, Id.run, pure]
  grind

theorem dynamic_head (second third : UInt8) :
    dyn_trait_start second third = true ↔
      second = k_upper ∨ second = k_at ∨
        (second = k_lower ∨ second = k_self_kw) ∧ third = k_colon_colon := by
  simp [dyn_trait_start, Id.run, pure]
  grind

def FloatConstructor (word second third tail : UInt8) : Prop :=
  is_float_kind_word word = true ∧ second = k_colon_colon ∧
    third = k_lower ∧ tail = w_from_bits

/-- A scalar type word that a binary operator follows is an operand. -/
def Operand (second word : UInt8) : Prop :=
  is_argument_word word = true ∧ is_binary_operator_kind second = true

theorem lower_head (second third fourth word tail : UInt8) :
    generic_arguments k_lower second third fourth word tail = true ↔
      ¬ Operand second word ∧
      (second = k_colon ∨
      (word = w_super ∧ second = k_colon_colon) ∨
      (word = w_dyn ∧ dyn_trait_start second third = true) ∨
      (is_argument_word word = true ∧ ¬ FloatConstructor word second third tail)) := by
  simp [generic_arguments, FloatConstructor, Operand, Id.run, pure,
    show k_lower ≠ k_upper from by decide]
  grind

theorem other_head (first second third fourth word tail : UInt8) (other : first ≠ k_lower) :
    generic_arguments first second third fourth word tail = true ↔
      (first = k_upper ∧ ¬ (second = k_colon_colon ∧ third = k_lower ∧
        (fourth = k_l_paren ∨ fourth = k_l_bracket))) ∨
      first = k_l_bracket ∨ first = k_fn ∨ first = k_at ∨
      (first = k_eff ∧ (second = k_lower ∨ second = k_l_bracket)) ∨
      ((first = k_copy ∨ first = k_affine ∨ first = k_linear) ∧ second = k_fn) ∨
      (first = k_self_kw ∧ second = k_colon_colon) := by
  by_cases named : first = k_upper
  · subst named
    by_cases associated : second = k_colon_colon ∧ third = k_lower
    · obtain ⟨rfl, rfl⟩ := associated
      simp [generic_arguments, Id.run, pure,
        show k_upper ≠ k_l_bracket from by decide, show k_upper ≠ k_fn from by decide,
        show k_upper ≠ k_at from by decide, show k_upper ≠ k_eff from by decide,
        show k_upper ≠ k_copy from by decide, show k_upper ≠ k_affine from by decide,
        show k_upper ≠ k_linear from by decide, show k_upper ≠ k_self_kw from by decide]
      by_cases paren : fourth = k_l_paren <;> simp [paren]
    · simp [generic_arguments, Id.run, pure]
      grind
  · simp [generic_arguments, is_mode_kind, other, named, Id.run, pure]
    grind

theorem wire_argument (name : String) (mem : name ∈ wireNames) (second third fourth tail : UInt8)
    (operator : is_binary_operator_kind second = false) :
    generic_arguments k_lower second third fourth (lower_word_of (packed name)) tail = true := by
  rw [wire_tag name mem, lower_head]
  refine ⟨fun operand => Bool.false_ne_true (operator.symm.trans operand.2), ?_⟩
  exact Or.inr (Or.inr (Or.inr ⟨(argument_word _).mpr (Or.inr rfl),
    fun constructor => (by decide : is_float_kind_word w_wire_type ≠ true) constructor.1⟩))

theorem float_index (fourth word : UInt8) (floating : is_float_kind_word word = true) :
    generic_arguments k_lower k_colon_colon k_lower fourth word w_from_bits = false := by
  have notDyn : word ≠ w_dyn := by
    intro same
    rw [same] at floating
    exact (by decide : is_float_kind_word w_dyn ≠ true) floating
  have notSuper : word ≠ w_super := by
    intro same
    rw [same] at floating
    exact (by decide : is_float_kind_word w_super ≠ true) floating
  apply Bool.eq_false_iff.mpr
  rw [Ne, lower_head]
  simp [FloatConstructor, floating, notDyn, notSuper,
    show k_colon_colon ≠ k_colon from by decide]

theorem float_argument (word second third fourth tail : UInt8)
    (floating : is_float_kind_word word = true) (plain : second ≠ k_colon_colon)
    (operator : is_binary_operator_kind second = false) :
    generic_arguments k_lower second third fourth word tail = true := by
  rw [lower_head]
  refine ⟨fun operand => Bool.false_ne_true (operator.symm.trans operand.2),
    Or.inr (Or.inr (Or.inr ⟨(argument_word _).mpr (Or.inl ?_), fun c => plain c.2.1⟩))⟩
  simp [is_float_kind_word, Id.run, pure] at floating
  simp [is_primitive_word, Id.run, pure]
  grind

theorem dynamic_path (second third fourth tail : UInt8)
    (root : second = k_lower ∨ second = k_self_kw) :
    generic_arguments k_lower second third fourth w_dyn tail = true ↔ third = k_colon_colon := by
  rw [lower_head, dynamic_head]
  rcases root with rfl | rfl <;> simp [Operand, show w_dyn ≠ w_super from by decide,
    show is_argument_word w_dyn = false from by decide, k_lower, k_upper, k_self_kw, k_colon, k_at]

end Vesper.BracketCorrespondence
