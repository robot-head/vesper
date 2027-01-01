import StabilityExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace Stability
def replayFuel : Nat := 3000

theorem known_exact (lc : Lc) (name : UInt32) :
  known_cut lc name = if !lc.cuts_scanned || decide (find lc name > 4294967295) || contains_name lc.cut_writes name then 18446744073709551615 else find lc name := by
  cases h : lc.cuts_scanned <;> by_cases i : find lc name > 4294967295 <;> cases w : contains_name lc.cut_writes name <;>
    simp [known_cut,Id.run,pure,h,i,w]

theorem not_scanned (lc : Lc) (name : UInt32) (h : lc.cuts_scanned = false) :
  known_cut lc name = 18446744073709551615 := by simp [known_exact,h]

theorem written_refused (lc : Lc) (name : UInt32) (h : contains_name lc.cut_writes name = true) :
  known_cut lc name = 18446744073709551615 := by simp [known_exact,h]

theorem stable_identity (lc : Lc) (name : UInt32) (h : lc.cuts_scanned = true)
  (i : find lc name ≤ 4294967295) (w : contains_name lc.cut_writes name = false) :
  known_cut lc name = find lc name := by simp [known_exact,h,w,UInt64.not_lt.mpr i]

theorem note_missing (rows : Array UInt32) :
  note_written rows 4294967295 = ((),rows) := by simp [note_written,Id.run,pure]
theorem note_present (rows : Array UInt32) (name : UInt32) (h : name ≠ 4294967295) :
  note_written rows name = ((),rows.push name) := by simp [note_written,Id.run,pure,h]

theorem tag_exact (name : UInt32) : constant_cut name = 4294967296 + UInt64.ofInt (Int.ofNat name.toNat) := by
  simp [constant_cut,w,inc,add,Id.run,pure] <;> rfl

theorem tag_nat (name : UInt32) : (constant_cut name).toNat = 4294967296 + name.toNat := by
  rw [tag_exact,UInt64.toNat_add]
  simp [UInt64.ofInt]
  have h := name.toNat_lt
  omega

theorem tag_above_binding (name : UInt32) (index : UInt64) (h : index ≤ 4294967295) :
  index < constant_cut name := by
  apply UInt64.lt_iff_toNat_lt.mpr
  have h' := UInt64.le_iff_toNat_le.mp h
  change index.toNat ≤ 4294967295 at h'
  rw [tag_nat]
  omega

theorem tag_not_absent (name : UInt32) : constant_cut name ≠ 18446744073709551615 := by
  intro h
  have h' := congrArg UInt64.toNat h
  rw [tag_nat] at h'
  change 4294967296 + name.toNat = 18446744073709551615 at h'
  have b := name.toNat_lt
  omega

theorem tag_injective (a b : UInt32) (h : constant_cut a = constant_cut b) : a = b := by
  have h' := congrArg UInt64.toNat h
  rw [tag_nat,tag_nat] at h'
  apply UInt32.toNat_inj.mp
  omega

theorem bare_local (lc : Lc) (a : Ast) (e : Ex) (k : e.kind = 2)
  (h : known_cut lc (n32 e.a) ≠ 18446744073709551615) :
  bound_name lc a e = known_cut lc (n32 e.a) := by simp [bound_name,Id.run,pure,k,h]

theorem bare_constant (lc : Lc) (a : Ast) (e : Ex) (k : e.kind = 2)
  (h : known_cut lc (n32 e.a) = 18446744073709551615)
  (c : «Ast::is_constant» a (n32 e.a) = true) :
  bound_name lc a e = constant_cut (n32 e.a) := by simp [bound_name,Id.run,pure,k,h,c]

theorem bare_unknown (lc : Lc) (a : Ast) (e : Ex) (k : e.kind = 2)
  (h : known_cut lc (n32 e.a) = 18446744073709551615)
  (c : «Ast::is_constant» a (n32 e.a) = false) :
  bound_name lc a e = 18446744073709551615 := by simp [bound_name,Id.run,pure,k,h,c]

theorem call_constant (lc : Lc) (a : Ast) (e : Ex) (k : e.kind = 11) (z : e.n = 0)
  (callee : («Ast::ex» a e.a).kind = 2)
  (c : «Ast::is_constant» a (n32 («Ast::ex» a e.a).a) = true) :
  bound_name lc a e = constant_cut (n32 («Ast::ex» a e.a).a) := by simp [bound_name,Id.run,pure,k,z,callee,c]

theorem nonzero_call (lc : Lc) (a : Ast) (e : Ex) (k : e.kind = 11) (z : e.n ≠ 0) :
  bound_name lc a e = 18446744073709551615 := by simp [bound_name,Id.run,pure,k,z]

theorem other_expression (lc : Lc) (a : Ast) (e : Ex) (k : e.kind ≠ 2) (j : e.kind ≠ 11) :
  bound_name lc a e = 18446744073709551615 := by simp [bound_name,Id.run,pure,k,j]

theorem observed_base_0 : «base_control$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_base_1 : «base_control$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_base_2 : «base_control$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_base_3 : «base_control$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_base_4 : «base_control$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_base_5 : «base_control$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_base_6 : «base_control$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_base_7 : «base_control$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_base_8 : «base_control$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_base_9 : «base_control$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem observed_base_10 : «base_control$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem observed_base_11 : «base_control$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem observed_base_12 : «base_control$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem observed_base_13 : «base_control$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel
theorem observed_base_14 : «base_control$fuel» (m := Option) replayFuel 14 = some true := by decide +kernel
theorem observed_base_15 : «base_control$fuel» (m := Option) replayFuel 15 = some true := by decide +kernel
theorem observed_base_16 : «base_control$fuel» (m := Option) replayFuel 16 = some true := by decide +kernel
theorem observed_base_17 : «base_control$fuel» (m := Option) replayFuel 17 = some true := by decide +kernel

end Stability
#print axioms Stability.known_exact
#print axioms Stability.not_scanned
#print axioms Stability.written_refused
#print axioms Stability.stable_identity
#print axioms Stability.note_missing
#print axioms Stability.note_present
#print axioms Stability.tag_exact
#print axioms Stability.tag_nat
#print axioms Stability.tag_above_binding
#print axioms Stability.tag_not_absent
#print axioms Stability.tag_injective
#print axioms Stability.bare_local
#print axioms Stability.bare_constant
#print axioms Stability.bare_unknown
#print axioms Stability.call_constant
#print axioms Stability.nonzero_call
#print axioms Stability.other_expression
#print axioms Stability.observed_base_0
#print axioms Stability.observed_base_1
#print axioms Stability.observed_base_2
#print axioms Stability.observed_base_3
#print axioms Stability.observed_base_4
#print axioms Stability.observed_base_5
#print axioms Stability.observed_base_6
#print axioms Stability.observed_base_7
#print axioms Stability.observed_base_8
#print axioms Stability.observed_base_9
#print axioms Stability.observed_base_10
#print axioms Stability.observed_base_11
#print axioms Stability.observed_base_12
#print axioms Stability.observed_base_13
#print axioms Stability.observed_base_14
#print axioms Stability.observed_base_15
#print axioms Stability.observed_base_16
#print axioms Stability.observed_base_17
