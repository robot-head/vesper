import ModelReplayExtracted
open Vesper
namespace Vesper.ModelReplay
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

def readWord (model : Array UInt64) (wire : UInt64) : Option UInt64 :=
  (model[(wire / 2 - 1).toNat]?).map (fun bit => bit ^^^ (wire % 2))

private theorem read_eq (model : Array UInt64) (wire : UInt64) :
    model_bit model wire = readWord model wire := by
  simp [model_bit, readWord, Id.run, pure]
  cases model[(wire / 2 - 1).toNat]? <;> rfl

def readSpec (model : Array UInt64) (wire : UInt64) : Option UInt64 :=
  if wire.toNat / 2 = 0 then none else
    (model[wire.toNat / 2 - 1]?).map (fun bit => bit ^^^ UInt64.ofNat (wire.toNat % 2))

theorem read_exact (model : Array UInt64) (wire : UInt64)
    (size : model.size < 2^64) :
    concrete_wire model wire = readSpec model wire := by
  simp [concrete_wire, Id.run, pure, read_eq, readWord, readSpec]
  have wd : (wire / 2).toNat = wire.toNat / 2 := by simp [UInt64.toNat_div]
  have wp : wire % 2 = UInt64.ofNat (wire.toNat % 2) := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_mod, UInt64.toNat_ofNat']
    omega
  by_cases h : wire.toNat / 2 = 0
  · have idx : (wire / 2 - 1).toNat = 2^64 - 1 := by
      simp [UInt64.toNat_sub, wd, h]
    have absent : model[(wire / 2 - 1).toNat]? = none := by
      rw [idx]
      exact Array.getElem?_eq_none (by omega)
    simp [h, absent, show ¬ 2 ≤ wire.toNat by omega]
  · have idx : (wire / 2 - 1).toNat = wire.toNat / 2 - 1 := by
      have wb := UInt64.toNat_lt wire
      simp [UInt64.toNat_sub, wd]
      omega
    simp [idx, wp, show ¬ wire.toNat < 2 by omega]

theorem input_literal (index : UInt64) (fit : index.toNat + 1 < 2^63) :
    (input_bit index).toNat = 2 * (index.toNat + 1) := by
  simp [input_bit, UInt64.toNat_mul, UInt64.toNat_add]
  omega

theorem opposite_var (wire : UInt64) :
    (opposite wire).toNat / 2 = wire.toNat / 2 ∧
    (opposite wire).toNat % 2 = 1 - wire.toNat % 2 := by
  simp [opposite, UInt64.toNat_xor, Nat.xor_div_two]
  have xt : (wire.toNat ^^^ 1) % 2 = 1 ↔ wire.toNat % 2 = 0 := by
    rw [Nat.xor_mod_two_eq_one]
    omega
  omega

def replayRows (g : Builder) (root : UInt64) : Nat → UInt64 → Array UInt64 → Option (Array UInt64)
  | 0, _, values => if readWord values root = some 1 then some values else none
  | n+1, i, values =>
    match readWord values (g.left[i.toNat]?.getD 0),
          readWord values (g.right[i.toNat]?.getD 0) with
    | some a, some b => replayRows g root n (i+1) (values.push (a &&& b))
    | _, _ => none

private theorem unwrap_eq (o : Option UInt64) :
    «Option::unwrap_or» o 0 = o.getD 0 := by
  cases o <;> rfl

theorem gate_loop_fuel (g : Builder) (root i bound : UInt64) (values : Array UInt64)
    (n extra : Nat) (fit : i.toNat + n = bound.toNat) :
    «$block_replay_word_model_20$fuel» (m := Option) (extra + 5*n + 4) i bound values g root =
      some (replayRows g root n i values) := by
  induction n generalizing i values with
  | zero =>
    have equal : i = bound := UInt64.toNat_inj.mp (by simpa using fit)
    subst i
    simp [replayRows, «$block_replay_word_model_20$fuel», read_eq, pure]
    split <;> rfl
  | succ n ih =>
    have lt : i < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have step : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := UInt64.toNat_lt bound; omega)
    rw [show extra + 5*(n+1) + 4 = extra + 5*n + 4 + 5 by omega, replayRows]
    rw [«$block_replay_word_model_20$fuel»]
    simp only [decide_eq_true lt, ite_true, «$block_replay_word_model_21$fuel», read_eq, unwrap_eq]
    cases ha : readWord values (g.left[i.toNat]?.getD 0) <;>
      cases hb : readWord values (g.right[i.toNat]?.getD 0) <;>
      simp [«$block_replay_word_model_24$fuel», «$block_replay_word_model_23$fuel»,
        «$block_replay_word_model_27$fuel», «$block_replay_word_model_25$fuel», pure]
    exact ih (i+1) _ (by omega)

def Binary (values : Array UInt64) : Prop := ∀ v ∈ values, v = 0 ∨ v = 1

private theorem read_binary (values : Array UInt64) (wire bit : UInt64)
    (binary : Binary values) (read : readWord values wire = some bit) :
    bit = 0 ∨ bit = 1 := by
  unfold readWord at read
  cases e : values[(wire / 2 - 1).toNat]? with
  | none => simp [e] at read
  | some b =>
    simp [e] at read
    obtain ⟨index, eq⟩ := Array.getElem?_eq_some_iff.mp e
    have mem : b ∈ values := eq ▸ Array.getElem_mem index
    have parity : wire % 2 = 0 ∨ wire % 2 = 1 := by
      have bnd : (wire % 2).toNat < 2 := by
        rw [UInt64.toNat_mod]
        exact Nat.mod_lt _ (by decide)
      by_cases zero : (wire % 2).toNat = 0
      · exact Or.inl (UInt64.toNat_inj.mp (by simpa using zero))
      · have one : (wire % 2).toNat = 1 := by omega
        exact Or.inr (UInt64.toNat_inj.mp (by simpa using one))
    rcases binary b mem with bitCase | bitCase <;> rcases parity with pCase | pCase <;>
      rw [← read, bitCase, pCase] <;> decide

private theorem push_binary (values : Array UInt64) (bit : UInt64)
    (binary : Binary values) (b : bit = 0 ∨ bit = 1) : Binary (values.push bit) := by
  intro v mem
  rcases Array.mem_push.mp mem with old | last
  · exact binary v old
  · rw [last]
    exact b

theorem replay_rows_sound (g : Builder) (root i : UInt64) (values result : Array UInt64)
    (n : Nat) (binary : Binary values) (accepted : replayRows g root n i values = some result) :
    Binary result ∧ result.size = values.size + n ∧ readWord result root = some 1 := by
  induction n generalizing i values with
  | zero =>
    unfold replayRows at accepted
    split at accepted
    · rename_i h
      simp at accepted
      subst result
      exact ⟨binary, by simp, h⟩
    · contradiction
  | succ n ih =>
    unfold replayRows at accepted
    cases ha : readWord values (g.left[i.toNat]?.getD 0) <;>
      cases hb : readWord values (g.right[i.toNat]?.getD 0) <;> simp_all
    rename_i a b
    have aBinary := read_binary values (g.left[i.toNat]?.getD 0) a binary ha
    have bBinary := read_binary values (g.right[i.toNat]?.getD 0) b binary hb
    have andBinary : a &&& b = 0 ∨ a &&& b = 1 := by
      rcases aBinary with aa | aa <;> rcases bBinary with bb | bb <;> rw [aa, bb] <;> decide
    have out := ih (i+1) (values.push (a &&& b)) (push_binary _ _ binary andBinary) accepted
    exact ⟨out.1, by simp [Array.size_push] at out; omega, out.2.2⟩

def collectInputs (inputs : Array UInt64) : Nat → UInt64 → Array UInt64 → Option (Array UInt64)
  | 0, _, values => some values
  | n+1, i, values =>
    match inputs[i.toNat]? with
    | none => none
    | some bit => if bit > 1 then none else collectInputs inputs n (i+1) (values.push bit)

theorem input_loop_fuel (g : Builder) (root i bound : UInt64) (inputs values : Array UInt64)
    (n extra : Nat) (fit : i.toNat + n = bound.toNat) (sizeBound : g.left.size < 2^64) :
    «$block_replay_word_model_8$fuel» (m := Option)
      (extra + 5*g.left.size + 6 + 7*n) i bound values g inputs root =
      some ((collectInputs inputs n i values).bind (fun vs => replayRows g root g.left.size 0 vs)) := by
  induction n generalizing i values with
  | zero =>
    have equal : i = bound := UInt64.toNat_inj.mp (by simpa using fit)
    subst i
    simp [collectInputs, «$block_replay_word_model_8$fuel»]
    have gate := gate_loop_fuel g root 0 (UInt64.ofNat g.left.size) values g.left.size extra
      (by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt sizeBound])
    exact gate
  | succ n ih =>
    have lt : i < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have step : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := UInt64.toNat_lt bound; omega)
    rw [show extra + 5*g.left.size + 6 + 7*(n+1) =
      extra + 5*g.left.size + 6 + 7*n + 7 by omega, collectInputs]
    rw [«$block_replay_word_model_8$fuel»]
    simp only [decide_eq_true lt, ite_true, «$block_replay_word_model_9$fuel»]
    cases h : inputs[i.toNat]? with
    | none => simp [pure]
    | some bit =>
      by_cases bad : bit > 1 <;> simp [bad, «$block_replay_word_model_12$fuel»,
        «$block_replay_word_model_11$fuel», «$block_replay_word_model_16$fuel»,
        «$block_replay_word_model_17$fuel», «$block_replay_word_model_19$fuel», pure]
      exact ih (i+1) (values.push bit) (by omega)

def replaySpec (g : Builder) (root : UInt64) (inputs : Array UInt64) : Option (Array UInt64) :=
  if inputs.size < g.inputs.toNat ∨ g.left.size ≠ g.right.size then none
  else (collectInputs inputs g.inputs.toNat 0 #[]).bind (fun vs => replayRows g root g.left.size 0 vs)

theorem replay_fuel (g : Builder) (root : UInt64) (inputs : Array UInt64)
    (extra : Nat) (inBound : inputs.size < 2^64) (lBound : g.left.size < 2^64)
    (rBound : g.right.size < 2^64) :
    «replay_word_model$fuel» (m := Option) (extra + 5*g.left.size + 12 + 7*g.inputs.toNat)
      g root inputs = some (replaySpec g root inputs) := by
  have short : UInt64.ofNat inputs.size < g.inputs ↔ inputs.size < g.inputs.toNat := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt inBound]
  have same : UInt64.ofNat g.left.size = UInt64.ofNat g.right.size ↔ g.left.size = g.right.size := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt lBound, Nat.mod_eq_of_lt rBound]
  rw [show extra + 5*g.left.size + 12 + 7*g.inputs.toNat =
    extra + 5*g.left.size + 6 + 7*g.inputs.toNat + 6 by omega]
  by_cases s : inputs.size < g.inputs.toNat <;> by_cases e : g.left.size = g.right.size
  · simp [«replay_word_model$fuel», replaySpec, short.mpr s, s, e, pure]
  · simp [«replay_word_model$fuel», replaySpec, short.mpr s, s, e, pure]
  · have ns : ¬ UInt64.ofNat inputs.size < g.inputs := fun h => s (short.mp h)
    simp [«replay_word_model$fuel», replaySpec, ns, s, e]
    simpa [e] using input_loop_fuel g root 0 g.inputs inputs #[] g.inputs.toNat extra (by simp) lBound
  · have ns : ¬ UInt64.ofNat inputs.size < g.inputs := fun h => s (short.mp h)
    have ne : UInt64.ofNat g.left.size ≠ UInt64.ofNat g.right.size := fun h => e (same.mp h)
    simp [«replay_word_model$fuel», replaySpec, ns, ne, s, e, pure]

theorem collect_inputs_sound (inputs values result : Array UInt64) (i : UInt64) (n : Nat)
    (binary : Binary values) (accepted : collectInputs inputs n i values = some result) :
    Binary result ∧ result.size = values.size + n := by
  induction n generalizing i values with
  | zero =>
    simp [collectInputs] at accepted
    subst result
    exact ⟨binary, by simp⟩
  | succ n ih =>
    unfold collectInputs at accepted
    cases h : inputs[i.toNat]? with
    | none => simp [h] at accepted
    | some bit =>
      by_cases bad : bit > 1
      · simp [h, bad] at accepted
      · simp [h, bad] at accepted
        have bound : bit.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp bad)
        have b : bit = 0 ∨ bit = 1 := by
          by_cases z : bit.toNat = 0
          · exact Or.inl (UInt64.toNat_inj.mp (by simpa using z))
          · have o : bit.toNat = 1 := by omega
            exact Or.inr (UInt64.toNat_inj.mp (by simpa using o))
        obtain ⟨out, len⟩ := ih (values.push bit) (i+1) (push_binary _ _ binary b) accepted
        exact ⟨out, by simp at len; omega⟩

theorem replay_success (g : Builder) (root : UInt64) (inputs result : Array UInt64)
    (extra : Nat) (inBound : inputs.size < 2^64) (lBound : g.left.size < 2^64)
    (rBound : g.right.size < 2^64)
    (accepted : «replay_word_model$fuel» (m := Option)
      (extra + 5*g.left.size + 12 + 7*g.inputs.toNat) g root inputs = some (some result)) :
    Binary result ∧ result.size = g.inputs.toNat + g.left.size ∧ concrete_wire result root = some 1 := by
  rw [replay_fuel g root inputs extra inBound lBound rBound] at accepted
  simp only [Option.some.injEq, replaySpec] at accepted
  split at accepted
  · contradiction
  · cases h : collectInputs inputs g.inputs.toNat 0 #[] with
    | none => simp [h] at accepted
    | some init =>
      simp [h] at accepted
      have emptyBinary : Binary (#[] : Array UInt64) := by simp [Binary]
      obtain ⟨bits, len⟩ := collect_inputs_sound inputs #[] init 0 g.inputs.toNat emptyBinary h
      obtain ⟨allBits, count, trueRoot⟩ := replay_rows_sound g root 0 init result g.left.size bits accepted
      refine ⟨allBits, by simp at len; omega, ?_⟩
      simpa [concrete_wire, read_eq, Id.run, pure] using trueRoot

#print axioms replay_success
#print axioms collect_inputs_sound
#print axioms replay_fuel
#print axioms input_loop_fuel
#print axioms replay_rows_sound
#print axioms gate_loop_fuel
#print axioms read_exact
#print axioms input_literal
#print axioms opposite_var
end Vesper.ModelReplay
