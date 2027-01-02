import CallbackSourceExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace CallbackSource

def replayFuel : Nat := 192
def missingSlot : UInt64 := 18446744073709551615
def missingType : UInt32 := 4294967295
def offsetMask : UInt64 := 4294967295

theorem binding_present (l : Lc) (i : UInt64) (b : Lb) (h : l.env[i.toNat]? = some b) :
    binding l i = b := by simp [binding, h, Id.run, pure]

theorem binding_absent (l : Lc) (i : UInt64) (h : l.env[i.toNat]? = none) :
    (binding l i).ty = missingType ∧ (binding l i).kind = 0 := by
  simp [binding, missingType, h, Id.run, pure]

theorem type_present (t : Types) (i : UInt32) (n : TypeNode) (h : t.nodes[(UInt64.ofInt (↑i.toNat : Int)).toNat]? = some n) :
    «Types::node» t i = n := by
  simp [«Types::node», Id.run, pure]
  rw [h]

theorem type_absent (t : Types) (i : UInt32) (h : t.nodes[(UInt64.ofInt (↑i.toNat : Int)).toNat]? = none) :
    «Types::kind» t i = 5 := by
  simp [«Types::kind», «Types::node», Id.run, pure]
  rw [h]

theorem type_kind (t : Types) (i : UInt32) : «Types::kind» t i = («Types::node» t i).kind := by
  simp [«Types::kind», Id.run, pure]

theorem ast_present (a : Ast) (i : UInt64) (e : Ex) (h : a.exs[i.toNat]? = some e) :
    «Ast::ex» a i = e := by simp [«Ast::ex», h, Id.run, pure]

theorem ast_absent (a : Ast) (i : UInt64) (h : a.exs[i.toNat]? = none) :
    («Ast::ex» a i).kind = 0 := by simp [«Ast::ex», h, Id.run, pure]

theorem parameter_owned (p : UInt8) : parameter_kind p = (if p = 2 then 1 else 2) := by
  simp [parameter_kind, Id.run, pure]

theorem owned_move : use_whole 0 true = (1,false) := by decide +kernel
theorem moved_reuse : use_whole 1 true = (2,true) := by decide +kernel
theorem borrowed_read : use_whole 0 false = (0,false) := by decide +kernel

abbrev findLoop (f : Nat) (i : UInt64) (l : Lc) (name : UInt32) :=
  «$block_find_1$fuel» (m := Option) f i l name

theorem find_start (f : Nat) (l : Lc) (name : UInt32) :
    «find$fuel» (m := Option) (f+2) l name = findLoop f l.env.size.toUInt64 l name := by
  simp [«find$fuel», «$block_find_0$fuel», findLoop]

theorem find_empty (f : Nat) (l : Lc) (name : UInt32) :
    findLoop (f+2) 0 l name = some missingSlot := by
  simp [findLoop, «$block_find_1$fuel», «$block_find_3$fuel», «$block_find_4$fuel», «$block_find_5$fuel», «$block_find_8$fuel», «$block_find_9$fuel», «$block_find_10$fuel», «$block_find_11$fuel», «$block_find_12$fuel», «$block_find_7$fuel», missingSlot]

theorem find_hit (f : Nat) (i : UInt64) (l : Lc) (name : UInt32) (b : Lb) (h : i ≠ 0)
    (row : l.env[(i-1).toNat]? = some b) (same : b.name = name) :
    findLoop (f+5) i l name = some (i-1) := by
  simp [findLoop, «$block_find_1$fuel», «$block_find_3$fuel», «$block_find_4$fuel», «$block_find_5$fuel», «$block_find_8$fuel», «$block_find_9$fuel», «$block_find_10$fuel», «$block_find_11$fuel», «$block_find_12$fuel», «$block_find_7$fuel», h, row, same]

theorem find_skip (f : Nat) (i : UInt64) (l : Lc) (name : UInt32) (b : Lb) (h : i ≠ 0)
    (row : l.env[(i-1).toNat]? = some b) (different : b.name ≠ name) :
    findLoop (f+7) i l name = findLoop f (i-1) l name := by
  simp [findLoop, «$block_find_1$fuel», «$block_find_3$fuel», «$block_find_4$fuel», «$block_find_5$fuel», «$block_find_8$fuel», «$block_find_9$fuel», «$block_find_10$fuel», «$block_find_11$fuel», «$block_find_12$fuel», «$block_find_7$fuel», h, row, different]

theorem find_hole (f : Nat) (i : UInt64) (l : Lc) (name : UInt32) (h : i ≠ 0)
    (row : l.env[(i-1).toNat]? = none) :
    findLoop (f+5) i l name = findLoop f (i-1) l name := by
  simp [findLoop, «$block_find_1$fuel», «$block_find_3$fuel», «$block_find_4$fuel», «$block_find_5$fuel», «$block_find_8$fuel», «$block_find_9$fuel», «$block_find_10$fuel», «$block_find_11$fuel», «$block_find_12$fuel», «$block_find_7$fuel», h,row]

inductive FindTrace (l : Lc) (name : UInt32) : UInt64 → UInt64 → Nat → Prop where
  | empty : FindTrace l name 0 missingSlot 2
  | hit (i : UInt64) (b : Lb) (h : i ≠ 0) (row : l.env[(i-1).toNat]? = some b) (same : b.name = name) :
      FindTrace l name i (i-1) 5
  | skip (i : UInt64) (b : Lb) (h : i ≠ 0) (row : l.env[(i-1).toNat]? = some b) (different : b.name ≠ name)
      {out : UInt64} {cost : Nat} (t : FindTrace l name (i-1) out cost) : FindTrace l name i out (cost+7)
  | hole (i : UInt64) (h : i ≠ 0) (row : l.env[(i-1).toNat]? = none)
      {out : UInt64} {cost : Nat} (t : FindTrace l name (i-1) out cost) : FindTrace l name i out (cost+5)

theorem find_trace {l name i out cost} (t : FindTrace l name i out cost) :
    findLoop cost i l name = some out := by
  induction t with
  | empty => exact find_empty 0 l name
  | hit i b h row same => exact find_hit 0 i l name b h row same
  | skip i b h row different t ih => exact (find_skip _ i l name b h row different).trans ih
  | hole i h row t ih => exact (find_hole _ i l name h row).trans ih

theorem find_entry_trace {l name out cost} (t : FindTrace l name l.env.size.toUInt64 out cost) :
    «find$fuel» (m := Option) (cost+2) l name = some out := by
  exact (find_start cost l name).trans (find_trace t)

abbrev rootLoop (f : Nat) (a : Ast) (i : UInt64) :=
  «$block_place_root_1$fuel» (m := Option) f i a

theorem root_start (f : Nat) (a : Ast) (i : UInt64) :
    «place_root$fuel» (m := Option) (f+2) a i = rootLoop f a i := by
  simp [«place_root$fuel», «$block_place_root_0$fuel», rootLoop]

theorem root_name (f : Nat) (a : Ast) (i : UInt64) (e : Ex) (row : «Ast::ex» a i = e) (h : e.kind = 2) :
    rootLoop (f+2) a i = some (n32 e.a) := by simp [rootLoop, «$block_place_root_1$fuel», «$block_place_root_3$fuel», «$block_place_root_4$fuel», «$block_place_root_5$fuel», «$block_place_root_7$fuel», «$block_place_root_8$fuel», «$block_place_root_9$fuel», row,h]

theorem root_other (f : Nat) (a : Ast) (i : UInt64) (e : Ex) (row : «Ast::ex» a i = e)
    (h : e.kind ≠ 2) (field : e.kind ≠ 5) :
    rootLoop (f+4) a i = some missingType := by simp [rootLoop, «$block_place_root_1$fuel», «$block_place_root_3$fuel», «$block_place_root_4$fuel», «$block_place_root_5$fuel», «$block_place_root_7$fuel», «$block_place_root_8$fuel», «$block_place_root_9$fuel», row,h,field,missingType]

theorem root_field (f : Nat) (a : Ast) (i : UInt64) (e : Ex) (row : «Ast::ex» a i = e) (h : e.kind = 5) :
    rootLoop (f+5) a i = rootLoop f a e.a := by simp [rootLoop, «$block_place_root_1$fuel», «$block_place_root_3$fuel», «$block_place_root_4$fuel», «$block_place_root_5$fuel», «$block_place_root_7$fuel», «$block_place_root_8$fuel», «$block_place_root_9$fuel», row,h]

inductive RootTrace (a : Ast) : UInt64 → UInt32 → Nat → Prop where
  | name (i : UInt64) (e : Ex) (row : «Ast::ex» a i = e) (h : e.kind = 2) : RootTrace a i (n32 e.a) 2
  | other (i : UInt64) (e : Ex) (row : «Ast::ex» a i = e) (h : e.kind ≠ 2) (field : e.kind ≠ 5) :
      RootTrace a i missingType 4
  | field (i : UInt64) (e : Ex) (row : «Ast::ex» a i = e) (h : e.kind = 5)
      {out : UInt32} {cost : Nat} (t : RootTrace a e.a out cost) : RootTrace a i out (cost+5)

theorem root_trace {a i out cost} (t : RootTrace a i out cost) : rootLoop cost a i = some out := by
  induction t with
  | name i e row h => exact root_name 0 a i e row h
  | other i e row h fld => exact root_other 0 a i e row h fld
  | field i e row h t ih => exact (root_field _ a i e row h).trans ih

theorem root_entry_trace {a i out cost} (t : RootTrace a i out cost) :
    «place_root$fuel» (m := Option) (cost+2) a i = some out := by
  exact (root_start cost a i).trans (root_trace t)

theorem local_callable (f : Nat) (c : Ctx) (l : Lc) (e : Ex) (i : UInt64) (h : e.kind = 2)
    (lookup : «find$fuel» (m := Option) (f+5) l (n32 e.a) = some i)
    (present : i ≠ missingSlot) (ty : (binding l i).ty ≠ missingType)
    (kind : «Types::kind» c.types (binding l i).ty = 3) :
    «callback_type$fuel» (m := Option) (f+8) c l e = some (binding l i).ty := by
  simp only [missingSlot] at present
  simp only [missingType] at ty
  simp [«callback_type$fuel», «$block_callback_type_0$fuel», «$block_callback_type_1$fuel», «$block_callback_type_2$fuel», «$block_callback_type_3$fuel», «$block_callback_type_4$fuel», «$block_callback_type_5$fuel», «$block_callback_type_6$fuel», «$block_callback_type_7$fuel», «$block_callback_type_8$fuel», «$block_callback_type_9$fuel», «$block_callback_type_10$fuel», «$block_callback_type_11$fuel», «$block_callback_type_12$fuel», h, lookup, missingSlot, missingType, present, ty, kind]

theorem callback_nonname (f : Nat) (c : Ctx) (l : Lc) (e : Ex) (h : e.kind ≠ 2) :
    «callback_type$fuel» (m := Option) (f+4) c l e =
      «World::expr_type$fuel» (m := Option) f c.world e.s0 e.s1 := by
  simp [«callback_type$fuel», «$block_callback_type_0$fuel», «$block_callback_type_1$fuel», «$block_callback_type_2$fuel», «$block_callback_type_3$fuel», «$block_callback_type_4$fuel», «$block_callback_type_5$fuel», «$block_callback_type_6$fuel», «$block_callback_type_7$fuel», «$block_callback_type_8$fuel», «$block_callback_type_9$fuel», «$block_callback_type_10$fuel», «$block_callback_type_11$fuel», «$block_callback_type_12$fuel», h]

theorem callback_no_local (f : Nat) (c : Ctx) (l : Lc) (e : Ex) (h : e.kind = 2)
    (lookup : «find$fuel» (m := Option) (f+3) l (n32 e.a) = some missingSlot) :
    «callback_type$fuel» (m := Option) (f+6) c l e =
      «World::expr_type$fuel» (m := Option) f c.world e.s0 e.s1 := by
  simp [«callback_type$fuel», «$block_callback_type_0$fuel», «$block_callback_type_1$fuel», «$block_callback_type_2$fuel», «$block_callback_type_3$fuel», «$block_callback_type_4$fuel», «$block_callback_type_5$fuel», «$block_callback_type_6$fuel», «$block_callback_type_7$fuel», «$block_callback_type_8$fuel», «$block_callback_type_9$fuel», «$block_callback_type_10$fuel», «$block_callback_type_11$fuel», «$block_callback_type_12$fuel», h,lookup,missingSlot]

theorem callback_non_fn (f : Nat) (c : Ctx) (l : Lc) (e : Ex) (i : UInt64) (h : e.kind = 2)
    (lookup : «find$fuel» (m := Option) (f+7) l (n32 e.a) = some i)
    (present : i ≠ missingSlot)
    (bad : (binding l i).ty = 4294967295 ∨ «Types::kind» c.types (binding l i).ty ≠ 3) :
    «callback_type$fuel» (m := Option) (f+10) c l e =
      «World::expr_type$fuel» (m := Option) f c.world e.s0 e.s1 := by
  simp only [missingSlot] at present
  by_cases ht : (binding l i).ty = 4294967295
  · simp [«callback_type$fuel», «$block_callback_type_0$fuel», «$block_callback_type_1$fuel», «$block_callback_type_2$fuel», «$block_callback_type_3$fuel», «$block_callback_type_4$fuel», «$block_callback_type_5$fuel», «$block_callback_type_6$fuel», «$block_callback_type_7$fuel», «$block_callback_type_8$fuel», «$block_callback_type_9$fuel», «$block_callback_type_10$fuel», «$block_callback_type_11$fuel», «$block_callback_type_12$fuel», h,lookup,missingSlot,missingType,present, ht]
  · have hk := bad.resolve_left ht
    simp [«callback_type$fuel», «$block_callback_type_0$fuel», «$block_callback_type_1$fuel», «$block_callback_type_2$fuel», «$block_callback_type_3$fuel», «$block_callback_type_4$fuel», «$block_callback_type_5$fuel», «$block_callback_type_6$fuel», «$block_callback_type_7$fuel», «$block_callback_type_8$fuel», «$block_callback_type_9$fuel», «$block_callback_type_10$fuel», «$block_callback_type_11$fuel», «$block_callback_type_12$fuel», h,lookup,missingSlot,missingType,present,ht,hk]

theorem owned_nonplace (f : Nat) (l : Lc) (a : Ast) (i : UInt64)
    (root : «place_root$fuel» (m := Option) (f+1) a i = some missingType) :
    «owned_value$fuel» (m := Option) (f+3) l a i = some true := by
  simp [«owned_value$fuel», «$block_owned_value_0$fuel», «$block_owned_value_1$fuel», «$block_owned_value_2$fuel», «$block_owned_value_3$fuel», «$block_owned_value_5$fuel», «$block_owned_value_6$fuel», «$block_owned_value_7$fuel»,missingType,root]

theorem owned_resolved (f : Nat) (l : Lc) (a : Ast) (i owner : UInt64) (name : UInt32) (h : name ≠ missingType)
    (root : «place_root$fuel» (m := Option) (f+4) a i = some name)
    (lookup : «find$fuel» (m := Option) (f+2) l name = some owner) :
    «owned_value$fuel» (m := Option) (f+6) l a i =
      some (if owner = missingSlot then true else (binding l owner).kind == 1) := by
  simp only [missingType] at h
  by_cases o : owner = 18446744073709551615 <;>
    simp [«owned_value$fuel», «$block_owned_value_0$fuel», «$block_owned_value_1$fuel», «$block_owned_value_2$fuel», «$block_owned_value_3$fuel», «$block_owned_value_5$fuel», «$block_owned_value_6$fuel», «$block_owned_value_7$fuel», missingType,missingSlot,root,lookup,h,o]

theorem observed_global (f : Nat) (c : Ctx) (l : Lc) (a : Ast) (i : UInt64) (name ty : UInt32)
    (resolved : name ≠ missingType)
    (t : «callback_type$fuel» (m := Option) (f+6) c l («Ast::ex» a i) = some ty) :
    «observed_take$fuel» (m := Option) (f+8) c l a i name = some false := by
  simp only [missingType] at resolved
  simp [«observed_take$fuel», «$block_observed_take_0$fuel», «$block_observed_take_1$fuel», «$block_observed_take_2$fuel», «$block_observed_take_3$fuel», «$block_observed_take_4$fuel», «$block_observed_take_5$fuel», «$block_observed_take_6$fuel», «$block_observed_take_7$fuel», «$block_observed_take_8$fuel», «$block_observed_take_9$fuel», missingType,resolved,t]

theorem observed_copy (f : Nat) (c : Ctx) (l : Lc) (a : Ast) (i : UInt64) (ty : UInt32)
    (t : «callback_type$fuel» (m := Option) (f+6) c l («Ast::ex» a i) = some ty)
    (isCopy : («Types::node» c.types ty).mode = 0) :
    «observed_take$fuel» (m := Option) (f+8) c l a i missingType = some false := by
  by_cases k : «Types::kind» c.types ty = 3 <;>
    simp [«observed_take$fuel», «$block_observed_take_0$fuel», «$block_observed_take_1$fuel», «$block_observed_take_2$fuel», «$block_observed_take_3$fuel», «$block_observed_take_4$fuel», «$block_observed_take_5$fuel», «$block_observed_take_6$fuel», «$block_observed_take_7$fuel», «$block_observed_take_8$fuel», «$block_observed_take_9$fuel», missingType,t,k,isCopy]

theorem observed_owned_callable (f : Nat) (c : Ctx) (l : Lc) (a : Ast) (i : UInt64) (ty : UInt32) (v : Bool)
    (t : «callback_type$fuel» (m := Option) (f+6) c l («Ast::ex» a i) = some ty)
    (kind : «Types::kind» c.types ty = 3) (noncopy : («Types::node» c.types ty).mode ≠ 0)
    (owned : «owned_value$fuel» (m := Option) (f+1) l a i = some v) :
    «observed_take$fuel» (m := Option) (f+8) c l a i missingType = some v := by
  simp [«observed_take$fuel», «$block_observed_take_0$fuel», «$block_observed_take_1$fuel», «$block_observed_take_2$fuel», «$block_observed_take_3$fuel», «$block_observed_take_4$fuel», «$block_observed_take_5$fuel», «$block_observed_take_6$fuel», «$block_observed_take_7$fuel», «$block_observed_take_8$fuel», «$block_observed_take_9$fuel», missingType,t,kind,noncopy,owned]

abbrev spanLoop (f : Nat) (lo hi : UInt64) (rows : Array SpanRow) (s e : UInt64) :=
  «$block_span_position_1$fuel» (m := Option) f lo hi e rows s

def midpoint (lo hi : UInt64) := lo + (hi-lo)/2

theorem span_start (f : Nat) (rows : Array SpanRow) (s e : UInt64) :
    «span_position$fuel» (m := Option) (f+2) rows s e = spanLoop f 0 rows.size.toUInt64 rows s e := by
  simp [«span_position$fuel», «$block_span_position_0$fuel», spanLoop]

theorem span_end (f : Nat) (lo hi : UInt64) (rows : Array SpanRow) (s e : UInt64) (h : ¬ lo < hi) :
    spanLoop (f+3) lo hi rows s e = some lo := by simp [spanLoop, «$block_span_position_1$fuel», «$block_span_position_2$fuel», «$block_span_position_3$fuel», «$block_span_position_4$fuel», «$block_span_position_5$fuel», «$block_span_position_6$fuel», «$block_span_position_7$fuel», «$block_span_position_8$fuel», «$block_span_position_9$fuel», «$block_span_position_10$fuel», «$block_span_position_11$fuel», «$block_span_position_12$fuel», «$block_span_position_13$fuel», «$block_span_position_14$fuel», «$block_span_position_15$fuel», «$block_span_position_16$fuel», «$block_span_position_17$fuel», h]

theorem span_missing (f : Nat) (lo hi : UInt64) (rows : Array SpanRow) (s e : UInt64) (h : lo < hi)
    (row : rows[(midpoint lo hi).toNat]? = none) :
    spanLoop (f+3) lo hi rows s e = some rows.size.toUInt64 := by
  simp only [midpoint, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat] at row
  simp [spanLoop, «$block_span_position_1$fuel», «$block_span_position_2$fuel», «$block_span_position_3$fuel», «$block_span_position_4$fuel», «$block_span_position_5$fuel», «$block_span_position_6$fuel», «$block_span_position_7$fuel», «$block_span_position_8$fuel», «$block_span_position_9$fuel», «$block_span_position_10$fuel», «$block_span_position_11$fuel», «$block_span_position_12$fuel», «$block_span_position_13$fuel», «$block_span_position_14$fuel», «$block_span_position_15$fuel», «$block_span_position_16$fuel», «$block_span_position_17$fuel», h,row,midpoint]

theorem span_less_start (f : Nat) (lo hi : UInt64) (rows : Array SpanRow) (s e : UInt64) (r : SpanRow) (h : lo < hi)
    (row : rows[(midpoint lo hi).toNat]? = some r) (less : r.start < s) :
    spanLoop (f+9) lo hi rows s e = spanLoop f (midpoint lo hi + 1) hi rows s e := by
  simp only [midpoint, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat] at row
  simp [spanLoop, «$block_span_position_1$fuel», «$block_span_position_2$fuel», «$block_span_position_3$fuel», «$block_span_position_4$fuel», «$block_span_position_5$fuel», «$block_span_position_6$fuel», «$block_span_position_7$fuel», «$block_span_position_8$fuel», «$block_span_position_9$fuel», «$block_span_position_10$fuel», «$block_span_position_11$fuel», «$block_span_position_12$fuel», «$block_span_position_13$fuel», «$block_span_position_14$fuel», «$block_span_position_15$fuel», «$block_span_position_16$fuel», «$block_span_position_17$fuel», h,row,less,midpoint]

theorem span_equal_start_less_end (f : Nat) (lo hi : UInt64) (rows : Array SpanRow) (s e : UInt64) (r : SpanRow) (h : lo < hi)
    (row : rows[(midpoint lo hi).toNat]? = some r) (eq : r.start = s) (less : r.end < e) :
    spanLoop (f+11) lo hi rows s e = spanLoop f (midpoint lo hi + 1) hi rows s e := by
  simp only [midpoint, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat] at row
  simp [spanLoop, «$block_span_position_1$fuel», «$block_span_position_2$fuel», «$block_span_position_3$fuel», «$block_span_position_4$fuel», «$block_span_position_5$fuel», «$block_span_position_6$fuel», «$block_span_position_7$fuel», «$block_span_position_8$fuel», «$block_span_position_9$fuel», «$block_span_position_10$fuel», «$block_span_position_11$fuel», «$block_span_position_12$fuel», «$block_span_position_13$fuel», «$block_span_position_14$fuel», «$block_span_position_15$fuel», «$block_span_position_16$fuel», «$block_span_position_17$fuel», h,row,eq,less,midpoint]

theorem span_not_less (f : Nat) (lo hi : UInt64) (rows : Array SpanRow) (s e : UInt64) (r : SpanRow) (h : lo < hi)
    (row : rows[(midpoint lo hi).toNat]? = some r) (less : ¬ r.start < s) (other : r.start ≠ s ∨ ¬ r.end < e) :
    spanLoop (f+11) lo hi rows s e = spanLoop f lo (midpoint lo hi) rows s e := by
  simp only [midpoint, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat] at row
  by_cases eq : r.start = s
  · have he := other.resolve_left (by simp [eq])
    simp [spanLoop, «$block_span_position_1$fuel», «$block_span_position_2$fuel», «$block_span_position_3$fuel», «$block_span_position_4$fuel», «$block_span_position_5$fuel», «$block_span_position_6$fuel», «$block_span_position_7$fuel», «$block_span_position_8$fuel», «$block_span_position_9$fuel», «$block_span_position_10$fuel», «$block_span_position_11$fuel», «$block_span_position_12$fuel», «$block_span_position_13$fuel», «$block_span_position_14$fuel», «$block_span_position_15$fuel», «$block_span_position_16$fuel», «$block_span_position_17$fuel», h,row,eq,less,he,midpoint]
  · simp [spanLoop, «$block_span_position_1$fuel», «$block_span_position_2$fuel», «$block_span_position_3$fuel», «$block_span_position_4$fuel», «$block_span_position_5$fuel», «$block_span_position_6$fuel», «$block_span_position_7$fuel», «$block_span_position_8$fuel», «$block_span_position_9$fuel», «$block_span_position_10$fuel», «$block_span_position_11$fuel», «$block_span_position_12$fuel», «$block_span_position_13$fuel», «$block_span_position_14$fuel», «$block_span_position_15$fuel», «$block_span_position_16$fuel», «$block_span_position_17$fuel», h,row,eq,less,midpoint]

theorem find_span_hit (f : Nat) (rows : Array SpanRow) (s e i : UInt64) (r : SpanRow)
    (pos : «span_position$fuel» (m := Option) (f+5) rows s e = some i)
    (row : rows[i.toNat]? = some r) (hs : r.start = s) (he : r.end = e) :
    «find_span$fuel» (m := Option) (f+7) rows s e = some i := by
  simp [«find_span$fuel», «$block_find_span_0$fuel», «$block_find_span_1$fuel», «$block_find_span_2$fuel», «$block_find_span_3$fuel», «$block_find_span_4$fuel», «$block_find_span_5$fuel», «$block_find_span_6$fuel», «$block_find_span_7$fuel», «$block_find_span_8$fuel», «$block_find_span_9$fuel»,pos,row,hs,he]

theorem find_span_absent (f : Nat) (rows : Array SpanRow) (s e i : UInt64)
    (pos : «span_position$fuel» (m := Option) (f+3) rows s e = some i)
    (row : rows[i.toNat]? = none) :
    «find_span$fuel» (m := Option) (f+5) rows s e = some rows.size.toUInt64 := by
  simp [«find_span$fuel», «$block_find_span_0$fuel», «$block_find_span_1$fuel», «$block_find_span_2$fuel», «$block_find_span_3$fuel», «$block_find_span_4$fuel», «$block_find_span_5$fuel», «$block_find_span_6$fuel», «$block_find_span_7$fuel», «$block_find_span_8$fuel», «$block_find_span_9$fuel»,pos,row]

theorem expr_type_link (f : Nat) (w : World) (s e keyS keyE i : UInt64)
    (key : «World::expr_key$fuel» (m := Option) f w s e = some (keyS,keyE))
    (lookup : «find_span$fuel» (m := Option) f w.expr_types keyS keyE = some i) :
    «World::expr_type$fuel» (m := Option) (f+2) w s e = some (span_row w.expr_types i).ty := by
  simp [«World::expr_type$fuel», «World::expr_type_index$fuel»,key,lookup]

theorem span_row_present (rows : Array SpanRow) (i : UInt64) (r : SpanRow) (h : rows[i.toNat]? = some r) :
    span_row rows i = r := by simp [span_row, h, Id.run, pure]

theorem span_row_absent (rows : Array SpanRow) (i : UInt64) (h : rows[i.toNat]? = none) :
    (span_row rows i).ty = missingType := by simp [span_row, h, missingType, Id.run, pure]

abbrev keyLoop (f : Nat) (lo hi : UInt64) (w : World) (s e : UInt64) :=
  «$block_World::expr_key_11$fuel» (m := Option) f lo hi e w s

theorem key_direct (f : Nat) (w : World) (s e : UInt64)
    (direct : w.source_bases.size.toUInt64 = 0 ∨ s > 4294967295 ∨ e > 4294967295) :
    «World::expr_key$fuel» (m := Option) (f+7) w s e = some (s,e) := by
  by_cases h : w.source_bases.size.toUInt64 = 0
  · simp [«World::expr_key$fuel», «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel»,h]
  · by_cases hs : s > 4294967295
    · simp [«World::expr_key$fuel», «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel»,h,hs]
    · have he := (direct.resolve_left h).resolve_left hs
      simp [«World::expr_key$fuel», «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel»,h,hs,he]

theorem key_start (f : Nat) (w : World) (s e : UInt64)
    (nonempty : w.source_bases.size.toUInt64 ≠ 0) (hs : ¬ s > 4294967295) (he : ¬ e > 4294967295) :
    «World::expr_key$fuel» (m := Option) (f+8) w s e = keyLoop f 0 w.source_bases.size.toUInt64 w s e := by
  simp [«World::expr_key$fuel», «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel»,keyLoop,nonempty,hs,he]

theorem key_end (f : Nat) (w : World) (s e lo hi : UInt64) (h : ¬ lo+1 < hi) :
    keyLoop (f+3) lo hi w s e = some ((wrapping_shl_u64 lo 32) ||| (s-u64_at w.source_bases lo), e-u64_at w.source_bases lo) := by
  simp [keyLoop, «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel», h]

theorem key_advance (f : Nat) (w : World) (s e lo hi : UInt64) (h : lo+1 < hi)
    (base : u64_at w.source_bases (midpoint lo hi) ≤ s) :
    keyLoop (f+5) lo hi w s e = keyLoop f (midpoint lo hi) hi w s e := by
  unfold midpoint at base
  simp [keyLoop, «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel», h,base,midpoint]

theorem key_retreat (f : Nat) (w : World) (s e lo hi : UInt64) (h : lo+1 < hi)
    (base : ¬ u64_at w.source_bases (midpoint lo hi) ≤ s) :
    keyLoop (f+5) lo hi w s e = keyLoop f lo (midpoint lo hi) w s e := by
  unfold midpoint at base
  simp [keyLoop, «$block_World::expr_key_0$fuel», «$block_World::expr_key_1$fuel», «$block_World::expr_key_2$fuel», «$block_World::expr_key_3$fuel», «$block_World::expr_key_4$fuel», «$block_World::expr_key_5$fuel», «$block_World::expr_key_6$fuel», «$block_World::expr_key_7$fuel», «$block_World::expr_key_8$fuel», «$block_World::expr_key_9$fuel», «$block_World::expr_key_11$fuel», «$block_World::expr_key_12$fuel», «$block_World::expr_key_13$fuel», «$block_World::expr_key_14$fuel», «$block_World::expr_key_15$fuel», «$block_World::expr_key_16$fuel», «$block_World::expr_key_17$fuel», «$block_World::expr_key_18$fuel», h,base,midpoint]

theorem observed_0 : «fixture$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_1 : «fixture$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_2 : «fixture$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_3 : «fixture$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_4 : «fixture$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_5 : «fixture$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_6 : «fixture$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_7 : «fixture$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_8 : «fixture$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_9 : «fixture$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem observed_10 : «fixture$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem observed_11 : «fixture$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem observed_12 : «fixture$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem observed_13 : «fixture$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel
theorem observed_14 : «fixture$fuel» (m := Option) replayFuel 14 = some true := by decide +kernel
theorem observed_15 : «fixture$fuel» (m := Option) replayFuel 15 = some true := by decide +kernel
theorem observed_16 : «fixture$fuel» (m := Option) replayFuel 16 = some true := by decide +kernel
theorem observed_17 : «fixture$fuel» (m := Option) replayFuel 17 = some true := by decide +kernel
theorem observed_18 : «fixture$fuel» (m := Option) replayFuel 18 = some true := by decide +kernel
theorem observed_19 : «fixture$fuel» (m := Option) replayFuel 19 = some true := by decide +kernel
theorem observed_20 : «fixture$fuel» (m := Option) replayFuel 20 = some true := by decide +kernel
theorem observed_21 : «fixture$fuel» (m := Option) replayFuel 21 = some true := by decide +kernel


end CallbackSource

#print axioms CallbackSource.binding_present
#print axioms CallbackSource.binding_absent
#print axioms CallbackSource.type_present
#print axioms CallbackSource.type_absent
#print axioms CallbackSource.type_kind
#print axioms CallbackSource.ast_present
#print axioms CallbackSource.ast_absent
#print axioms CallbackSource.parameter_owned
#print axioms CallbackSource.owned_move
#print axioms CallbackSource.moved_reuse
#print axioms CallbackSource.borrowed_read
#print axioms CallbackSource.find_start
#print axioms CallbackSource.find_empty
#print axioms CallbackSource.find_hit
#print axioms CallbackSource.find_skip
#print axioms CallbackSource.find_hole
#print axioms CallbackSource.find_trace
#print axioms CallbackSource.find_entry_trace
#print axioms CallbackSource.root_start
#print axioms CallbackSource.root_name
#print axioms CallbackSource.root_other
#print axioms CallbackSource.root_field
#print axioms CallbackSource.root_trace
#print axioms CallbackSource.root_entry_trace
#print axioms CallbackSource.local_callable
#print axioms CallbackSource.callback_nonname
#print axioms CallbackSource.callback_no_local
#print axioms CallbackSource.callback_non_fn
#print axioms CallbackSource.owned_nonplace
#print axioms CallbackSource.owned_resolved
#print axioms CallbackSource.observed_global
#print axioms CallbackSource.observed_copy
#print axioms CallbackSource.observed_owned_callable
#print axioms CallbackSource.span_start
#print axioms CallbackSource.span_end
#print axioms CallbackSource.span_missing
#print axioms CallbackSource.span_less_start
#print axioms CallbackSource.span_equal_start_less_end
#print axioms CallbackSource.span_not_less
#print axioms CallbackSource.find_span_hit
#print axioms CallbackSource.find_span_absent
#print axioms CallbackSource.expr_type_link
#print axioms CallbackSource.span_row_present
#print axioms CallbackSource.span_row_absent
#print axioms CallbackSource.key_direct
#print axioms CallbackSource.key_start
#print axioms CallbackSource.key_end
#print axioms CallbackSource.key_advance
#print axioms CallbackSource.key_retreat
#print axioms CallbackSource.observed_0
#print axioms CallbackSource.observed_1
#print axioms CallbackSource.observed_2
#print axioms CallbackSource.observed_3
#print axioms CallbackSource.observed_4
#print axioms CallbackSource.observed_5
#print axioms CallbackSource.observed_6
#print axioms CallbackSource.observed_7
#print axioms CallbackSource.observed_8
#print axioms CallbackSource.observed_9
#print axioms CallbackSource.observed_10
#print axioms CallbackSource.observed_11
#print axioms CallbackSource.observed_12
#print axioms CallbackSource.observed_13
#print axioms CallbackSource.observed_14
#print axioms CallbackSource.observed_15
#print axioms CallbackSource.observed_16
#print axioms CallbackSource.observed_17
#print axioms CallbackSource.observed_18
#print axioms CallbackSource.observed_19
#print axioms CallbackSource.observed_20
#print axioms CallbackSource.observed_21
