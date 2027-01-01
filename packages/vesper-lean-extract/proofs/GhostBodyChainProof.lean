import ChainExtract
namespace Vesper.GhostBodyChain
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem reach_one_exact (seen : Array Bool) (reached : Array UInt32) (id : UInt32) :
    reach_one seen reached id =
      if seen[(UInt64.ofInt (Int.ofNat id.toNat)).toNat]? = some false then ((), seen.setIfInBounds (UInt64.ofInt (Int.ofNat id.toNat)).toNat true, reached.push id)
      else ((), seen, reached) := by
  simp [reach_one, Id.run, pure]

theorem bounded_exact (a : Ast) (e : ExprNode) :
    bounded_for a e = true ↔ e.kind = 18 ∧ e.b ≠ none ∧ (expr_at a e.b).kind = 19 := by
  simp [bounded_for, Id.run, pure]
  grind

def paramScan (a : Ast) (f : FnNode) (target : ExprNode) (i : UInt64) : Nat → Bool
  | 0 => true
  | n+1 => if (param_node a (list_at a f.params i)).name = target.a then false
           else paramScan a f target (i+1) n

theorem parameter_scan (a : Ast) (f : FnNode) (target : ExprNode)
    (i bound : UInt64) (n extra : Nat) (h : i.toNat + n = bound.toNat) :
    «$block_body_local_write_5$fuel» (m := Option) (extra + 3 + 5*n) i bound target a f =
      some (paramScan a f target i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [paramScan, «$block_body_local_write_5$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hf : extra + 3 + 5*(n+1) = (extra + 3 + 5*n)+5 := by omega
    rw [hf]
    simp only [«$block_body_local_write_5$fuel», «$block_body_local_write_6$fuel»,
      «$block_body_local_write_9$fuel», «$block_body_local_write_10$fuel»,
      «$block_body_local_write_12$fuel», «$block_body_local_write_8$fuel»,
      hlt, decide_true, ite_true, paramScan, beq_iff_eq, pure]
    split
    · rfl
    · exact ih (i+1) (by rw [hadd]; omega)

theorem local_write_exact (a : Ast) (f : FnNode) (x : ExprNode) (extra : Nat) :
    «body_local_write$fuel» (m := Option) (extra+7+5*(list_len a f.params).toNat) a f x =
      some (if (expr_at a x.b).kind = 2 then
        paramScan a f (expr_at a x.b) 0 (list_len a f.params).toNat else false) := by
  have hf : extra+7+5*(list_len a f.params).toNat =
      (extra+3+5*(list_len a f.params).toNat)+4 := by omega
  rw [hf]
  simp only [«body_local_write$fuel», «$block_body_local_write_0$fuel»,
    «$block_body_local_write_1$fuel», «$block_body_local_write_2$fuel»,
    «$block_body_local_write_3$fuel», bne_iff_ne, pure]
  split
  · simp_all
  · rename_i h
    have he : (expr_at a x.b).kind = 2 := by simpa using h
    rw [if_pos he]
    exact parameter_scan a f (expr_at a x.b) 0 (list_len a f.params)
      (list_len a f.params).toNat extra (by simp)

#print axioms parameter_scan
#print axioms local_write_exact

theorem no_root_scan (a : Ast) (calls : Array ProofCall) (err : Option GateDiagnostic)
    (ops : Array ExprNode) (i bound : UInt64) (n extra : Nat)
    (h : i.toNat + n = bound.toNat) (hbound : bound.toNat ≤ calls.size)
    (plain : ∀ (j : Nat) (c : ProofCall), calls[j]? = some c → c.erased = false) :
    «$block_check_proof_calls_1$fuel» (m := Option) (extra + 3 + 7*n) i bound false a calls err ops =
      some (false,err,ops) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_check_proof_calls_1$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : i.toNat < calls.size := by omega
    have hc : calls[i.toNat]? = some calls[i.toNat] := by simp [hi]
    have he := plain _ _ hc
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hf : extra + 3 + 7*(n+1) = (extra + 3 + 7*n)+7 := by omega
    rw [hf]
    simp only [«$block_check_proof_calls_1$fuel», «$block_check_proof_calls_2$fuel»,
      «$block_check_proof_calls_5$fuel», «$block_check_proof_calls_8$fuel»,
      «$block_check_proof_calls_9$fuel», «$block_check_proof_calls_4$fuel»,
      «$block_check_proof_calls_10$fuel», hlt, decide_true, ite_true, hc, he, ite_false]
    exact ih (i+1) (by rw [hadd]; omega)

theorem no_root_gate (a : Ast) (calls : Array ProofCall) (err : Option GateDiagnostic)
    (ops : Array ExprNode) (extra : Nat) (hsize : calls.size < 18446744073709551616)
    (plain : ∀ (j : Nat) (c : ProofCall), calls[j]? = some c → c.erased = false) :
    «check_proof_calls$fuel» (m := Option) (extra+5+7*calls.size) a calls err ops =
      some (false,err,ops) := by
  have hcast : (Nat.toUInt64 calls.size).toNat = calls.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt hsize]
  have hf : extra+5+7*calls.size = (extra+3+7*calls.size)+2 := by omega
  rw [hf]
  simp only [«check_proof_calls$fuel», «$block_check_proof_calls_0$fuel»]
  exact no_root_scan a calls err ops 0 (Nat.toUInt64 calls.size) calls.size extra
    (by simp [hcast]) (by simp [hcast]) plain

#print axioms no_root_scan
#print axioms no_root_gate

def ex (kind : UInt8) (start end_ : UInt32) (a b : UInt32 := 0) : ExprNode :=
  ⟨kind,start,end_,a,b,0,0,0⟩
def fn (start end_ : UInt32) (params : UInt32 := 4294967295) : FnNode :=
  ⟨0,false,4294967295,params,0,4294967295,0,start,end_⟩
def call (owner site target : UInt32) (erased : Bool := false)
    (kind : ProofTarget := .CheckedCallee) : ProofCall :=
  ⟨owner,site,target,kind,erased⟩
def world (exprs : Array ExprNode) : Ast :=
  ⟨exprs,#[fn 10 30, fn 40 60, fn 70 90],#[],#[],#[],#[]⟩
def graph : Array ProofCall := #[call 99 0 0 true, call 0 1 1, call 2 2 2]
def base : Ast := world #[ex 6 1 2, ex 6 12 13, ex 6 72 73, ex 11 42 43]
def reach (a : Ast) (calls : Array ProofCall) :=
  «proof_reach$fuel» (m := Option) 800 a calls
def bodies (a : Ast) (calls : Array ProofCall) (sites : Array Bool) :=
  («proof_bodies$fuel» (m := Option) 800 a calls sites #[]).map
    (fun (flags,ops) => (flags,ops.map ExprNode.start))
def result (a : Ast) (calls : Array ProofCall) :=
  («check_proof_calls$fuel» (m := Option) 1000 a calls Option.none #[]).map
    (fun (bad,err,ops) => (bad,err.map (fun (d : GateDiagnostic) => (d.start,d.end)),ops.map ExprNode.start))

theorem reachable_chain : reach base graph = some #[0,1] := by decide +kernel
theorem body_operator : bodies base graph #[true,true,true,false] =
    some (#[false,false,false],#[42]) := by decide +kernel
theorem accept_chain : result base graph = some (false,Option.none,#[42]) := by decide +kernel
theorem reject_unrecorded : result (world (base.exprs.push (ex 6 44 45))) graph =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem reject_loop : result (world (base.exprs.push (ex 17 44 45))) graph =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem unreachable_loop : result (world (base.exprs.push (ex 17 74 75))) graph =
    some (false,Option.none,#[42]) := by decide +kernel
#print axioms reach_one_exact
#print axioms bounded_exact
#print axioms reachable_chain
#print axioms body_operator
#print axioms accept_chain
#print axioms reject_unrecorded
#print axioms reject_loop
#print axioms unreachable_loop
def paramWorld : Ast :=
  { world (base.exprs ++ #[ex 2 44 45 7, ex 12 44 45 0 4]) with
    fns := #[fn 10 30,fn 40 60 0,fn 70 90],
    params := #[⟨7,0,0,0,0,0,0⟩], lists := #[⟨0,1⟩], pool := #[0] }

theorem reject_parameter_write : result paramWorld graph = some (true,some (1,2),#[42]) := by decide +kernel
theorem accept_local_write : result { paramWorld with params := #[⟨8,0,0,0,0,0,0⟩] } graph =
    some (false,Option.none,#[42]) := by decide +kernel
theorem reject_try : result (world (base.exprs.push (ex 9 44 45))) graph =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem reject_handle : result (world (base.exprs.push (ex 16 44 45))) graph =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem reject_index : result (world (base.exprs.push (ex 8 44 45))) graph =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem reject_unbounded_for : result (world (base.exprs.push (ex 18 44 45))) graph =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem accept_bounded_for : result (world (base.exprs ++ #[ex 19 44 45,ex 18 44 45 0 4])) graph =
    some (false,Option.none,#[42]) := by decide +kernel
theorem duplicate_reach : reach base (graph.push (call 0 1 1)) = some #[0,1] := by decide +kernel
theorem reject_cycle : result base (graph.push (call 1 3 0)) =
    some (true,some (1,2),#[42]) := by decide +kernel
theorem no_erased_root : result base #[call 0 1 1,call 2 2 2] =
    some (false,Option.none,#[]) := by decide +kernel
theorem ordered_ops : result (world (base.exprs ++ #[ex 10 14 15,ex 11 44 45])) graph =
    some (false,Option.none,#[42,14,44]) := by decide +kernel

#print axioms reject_parameter_write
#print axioms accept_local_write
#print axioms reject_try
#print axioms reject_handle
#print axioms reject_index
#print axioms reject_unbounded_for
#print axioms accept_bounded_for
#print axioms duplicate_reach
#print axioms reject_cycle
#print axioms no_erased_root
#print axioms ordered_ops

end Vesper.GhostBodyChain
