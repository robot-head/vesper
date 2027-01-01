import EscrowTransitionExtract
open Vesper
namespace EscrowTransition
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def slot (p : EscrowPool) (t : ReapToken) (index : UInt64) : Nat :=
  (t.cell*p.max_tickets+index).toNat

def permitted (p : EscrowPool) (t : ReapToken) (index : UInt64) : Prop :=
  t.pool = p.id ∧ index < p.max_tickets ∧
  (cell_state p t.cell).generation = t.generation ∧ index < t.operations ∧
  (terminal_at p t.cell index).set = false ∧ (cell_state p t.cell).remaining ≠ 0

instance (p : EscrowPool) (t : ReapToken) (index : UInt64) : Decidable (permitted p t index) := by
  unfold permitted
  infer_instance

def commit (p : EscrowPool) (t : ReapToken) (index result : UInt64) : EscrowPool :=
  let st := cell_state p t.cell
  {p with
    terminal := p.terminal.setIfInBounds (slot p t index) ⟨true,result⟩
    cells := p.cells.setIfInBounds t.cell.toNat ⟨st.generation,st.remaining-1,st.step⟩}

theorem cell_read (p : EscrowPool) (cell : UInt64) :
    cell_state p cell = p.cells[cell.toNat]?.getD ⟨0,0,0⟩ := by
  unfold cell_state
  simp only [Vesper.«$block_cell_state_0»,Vesper.«$block_cell_state_2»,Vesper.«$block_cell_state_1»]
  split <;> rename_i _ h <;> rw [h] <;> rfl

theorem terminal_read (p : EscrowPool) (cell index : UInt64) :
    terminal_at p cell index = p.terminal[(cell*p.max_tickets+index).toNat]?.getD ⟨false,0⟩ := by
  unfold terminal_at
  simp only [Vesper.«$block_terminal_at_0»,Vesper.«$block_terminal_at_2»,Vesper.«$block_terminal_at_1»]
  split <;> rename_i _ h <;> rw [h] <;> rfl

theorem remaining_exact (current issued index count : UInt64) (occupied : Bool) (remaining : UInt64) :
    remaining_after current issued index count occupied remaining =
      if current=issued ∧ index<count ∧ occupied=false ∧ remaining≠0 then some (remaining-1) else none := by
  unfold remaining_after
  by_cases hC : current=issued <;> by_cases hI : index<count <;>
    cases occupied <;> by_cases hR : remaining=0 <;>
    simp [hC,hI,hR,Vesper.«$block_remaining_after_8»,Vesper.«$block_remaining_after_10»]

theorem completion_exact (p : EscrowPool) (t : ReapToken) (index result : UInt64) :
    escrow_complete_at p t index result =
      if permitted p t index then (true,commit p t index result) else (false,p) := by
  unfold escrow_complete_at permitted
  by_cases hP : t.pool=p.id <;> by_cases hI : index<p.max_tickets <;>
    simp [hP,hI, show p.max_tickets ≤ index ↔ ¬ index < p.max_tickets by rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; omega, remaining_exact, Vesper.«$block_escrow_complete_at_8»]
  · by_cases hC : (cell_state p t.cell).generation = t.generation <;>
      by_cases hCount : index < t.operations <;>
      by_cases hSet : (terminal_at p t.cell index).set = false <;>
      by_cases hR : (cell_state p t.cell).remaining = 0 <;>
      simp [hC,hCount,hSet,hR,commit,slot,set_cell_state,Vesper.«$block_escrow_complete_at_8»]

theorem refusal_unchanged (p : EscrowPool) (t : ReapToken) (index result : UInt64)
    (h : ¬permitted p t index) :
    escrow_complete_at p t index result = (false,p) := by rw [completion_exact,ite_eq_right h]

theorem success_exact (p : EscrowPool) (t : ReapToken) (index result : UInt64)
    (h : permitted p t index) :
    escrow_complete_at p t index result = (true,commit p t index result) := by rw [completion_exact,ite_eq_left h]

theorem accepted_iff (p : EscrowPool) (t : ReapToken) (index result : UInt64) :
    (escrow_complete_at p t index result).1 = true ↔ permitted p t index := by
  rw [completion_exact]
  split <;> simp_all

def validSlab (p : EscrowPool) : Prop :=
  p.terminal.size = p.cells.size*p.max_tickets.toNat ∧ p.terminal.size < 2^64

theorem slab_slot (p : EscrowPool) (t : ReapToken) (index : UInt64)
    (hv : validSlab p) (hc : t.cell.toNat < p.cells.size) (hi : index < p.max_tickets) :
    slot p t index = t.cell.toNat*p.max_tickets.toNat+index.toNat ∧
      slot p t index < p.terminal.size := by
  have hi' : index.toNat < p.max_tickets.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h1 : (t.cell.toNat+1)*p.max_tickets.toNat ≤ p.cells.size*p.max_tickets.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : t.cell.toNat*p.max_tickets.toNat+index.toNat < p.terminal.size := by
    rw [hv.1]
    omega
  have hn : t.cell.toNat*p.max_tickets.toNat+index.toNat < 2^64 := Nat.lt_trans h2 hv.2
  have hprod : t.cell.toNat*p.max_tickets.toNat < 2^64 := by omega
  unfold slot
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hn]
  exact ⟨rfl,h2⟩

theorem committed_terminal (p : EscrowPool) (t : ReapToken) (index result : UInt64)
    (hvalid : slot p t index < p.terminal.size) :
    terminal_at (commit p t index result) t.cell index = ⟨true,result⟩ := by
  rw [terminal_read]
  simp only [commit,slot,Array.getElem?_setIfInBounds,ite_true]
  exact by simp [slot] at hvalid; simp [hvalid]

theorem committed_cell (p : EscrowPool) (t : ReapToken) (index result : UInt64)
    (hvalid : t.cell.toNat < p.cells.size) :
    cell_state (commit p t index result) t.cell =
      ⟨(cell_state p t.cell).generation,(cell_state p t.cell).remaining-1,(cell_state p t.cell).step⟩ := by
  rw [cell_read]
  simp [commit,Array.getElem?_setIfInBounds,hvalid]

theorem repeated_refusal (p : EscrowPool) (t : ReapToken) (index result other : UInt64)
    (h : permitted p t index) (hv : validSlab p) (hc : t.cell.toNat < p.cells.size) :
    let first := (escrow_complete_at p t index result).2
    escrow_complete_at first t index other = (false,first) := by
  simp only [success_exact _ _ _ _ h,Prod.snd]
  apply refusal_unchanged
  intro hx
  have ht := committed_terminal p t index result (slab_slot p t index hv hc h.2.1).2
  have hset : (terminal_at (commit p t index result) t.cell index).set = false := hx.2.2.2.2.1
  rw [ht] at hset
  contradiction

theorem other_terminal_preserved (p : EscrowPool) (t : ReapToken) (index result : UInt64) (j : Nat)
    (hne : j ≠ slot p t index) :
    (commit p t index result).terminal[j]? = p.terminal[j]? := by
  simp [commit,Array.getElem?_setIfInBounds,Ne.symm hne]

theorem other_cell_preserved (p : EscrowPool) (t : ReapToken) (index result : UInt64) (j : Nat)
    (hne : j ≠ t.cell.toNat) :
    (commit p t index result).cells[j]? = p.cells[j]? := by
  simp [commit,Array.getElem?_setIfInBounds,Ne.symm hne]

theorem remaining_decreases (p : EscrowPool) (t : ReapToken) (index result : UInt64)
    (h : permitted p t index) (hc : t.cell.toNat < p.cells.size) :
    (cell_state (commit p t index result) t.cell).remaining.toNat+1 =
      (cell_state p t.cell).remaining.toNat := by
  rw [committed_cell _ _ _ _ hc]
  have hn : (cell_state p t.cell).remaining.toNat ≠ 0 := by
    intro he
    have heq : (cell_state p t.cell).remaining = 0 := by
      apply UInt64.toNat_inj.mp
      simpa using he
    exact h.2.2.2.2.2 heq
  have hb := (cell_state p t.cell).remaining.toNat_lt
  rw [UInt64.toNat_sub]
  simp only [show (1:UInt64).toNat = 1 by decide]
  rw [show 2^64 - 1 + (cell_state p t.cell).remaining.toNat =
    2^64 + ((cell_state p t.cell).remaining.toNat-1) by omega]
  simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (cell_state p t.cell).remaining.toNat-1 < 2^64)]
  omega

theorem wrapper_exact (p : EscrowPool) (t : ReapToken) (result : UInt64) :
    escrow_complete p t result =
      if t.operations=1 then escrow_complete_at p t 0 result else (false,p) := by
  by_cases h : t.operations=1 <;> simp [escrow_complete,h]

theorem different_ticket_slot (p : EscrowPool) (t : ReapToken) (i j : UInt64)
    (hv : validSlab p) (hc : t.cell.toNat < p.cells.size)
    (hi : i < p.max_tickets) (hj : j < p.max_tickets) (hne : i ≠ j) :
    slot p t i ≠ slot p t j := by
  rw [(slab_slot p t i hv hc hi).1,(slab_slot p t j hv hc hj).1]
  intro he
  apply hne
  apply UInt64.toNat_inj.mp
  omega

theorem delivered_preserved (p : EscrowPool) (t : ReapToken) (i j result : UInt64)
    (hv : validSlab p) (hc : t.cell.toNat < p.cells.size) (h : permitted p t i)
    (hj : j < p.max_tickets) (hne : i ≠ j) :
    terminal_at (escrow_complete_at p t i result).2 t.cell j = terminal_at p t.cell j := by
  rw [success_exact _ _ _ _ h]
  rw [terminal_read,terminal_read]
  have he := different_ticket_slot p t i j hv hc h.2.1 hj hne
  change (commit p t i result).terminal[slot p t j]?.getD _ = _
  rw [other_terminal_preserved p t i result _ (Ne.symm he)]
  rfl

#print axioms cell_read
#print axioms terminal_read
#print axioms remaining_exact
#print axioms completion_exact
#print axioms refusal_unchanged
#print axioms success_exact
#print axioms accepted_iff
#print axioms slab_slot
#print axioms committed_terminal
#print axioms committed_cell
#print axioms repeated_refusal
#print axioms other_terminal_preserved
#print axioms other_cell_preserved
#print axioms remaining_decreases
#print axioms wrapper_exact
#print axioms different_ticket_slot
#print axioms delivered_preserved
end EscrowTransition

open Vesper
namespace EscrowTransitionControls

def initial : EscrowPool :=
  ⟨3,64,64,2,#[0],#[⟨7,2,11⟩,⟨8,1,12⟩],
    #[⟨false,0⟩,⟨false,0⟩,⟨false,0⟩,⟨false,0⟩],#[1],#[0,0],0,0⟩
def token : ReapToken := ⟨3,0,7,2⟩
def stale : ReapToken := ⟨3,0,6,2⟩
def wrongPool : ReapToken := ⟨4,0,7,2⟩
def exhausted : EscrowPool := { initial with cells := #[⟨7,0,11⟩,⟨8,1,12⟩] }
def one : ReapToken := ⟨3,0,7,1⟩
def first := escrow_complete_at initial token 1 42
def duplicate := escrow_complete_at first.2 token 1 99
def observe (r : Bool × EscrowPool) : Bool × UInt64 × Bool × UInt64 :=
  let st := cell_state r.2 0
  let word := terminal_at r.2 0 1
  (r.1,st.remaining,word.set,word.value)

theorem accepted : observe first = (true,1,true,42) := by decide
theorem repeated : observe duplicate = (false,1,true,42) := by decide
theorem stale_rejected : observe (escrow_complete_at initial stale 1 42) = (false,2,false,0) := by decide
theorem pool_rejected : observe (escrow_complete_at initial wrongPool 1 42) = (false,2,false,0) := by decide
theorem index_rejected : observe (escrow_complete_at initial token 2 42) = (false,2,false,0) := by decide
theorem count_rejected : observe (escrow_complete_at initial one 1 42) = (false,2,false,0) := by decide
theorem exhausted_rejected : observe (escrow_complete_at exhausted token 1 42) = (false,0,false,0) := by decide
theorem other_slot : ((terminal_at first.2 0 0).set,(terminal_at first.2 1 0).set,(cell_state first.2 1).remaining) = (false,false,1) := by decide
theorem other_ticket : observe (escrow_complete_at first.2 token 0 77) = (true,0,true,42) := by decide
theorem wrapper_multi : observe (escrow_complete initial token 42) = (false,2,false,0) := by decide
theorem wrapper_single : (escrow_complete initial one 42).1 = true := by decide
theorem identity_state : ((cell_state first.2 0).generation,(cell_state first.2 0).step,first.2.ring_len) = (7,11,0) := by decide
#print axioms accepted
#print axioms repeated
#print axioms stale_rejected
#print axioms pool_rejected
#print axioms index_rejected
#print axioms count_rejected
#print axioms exhausted_rejected
#print axioms other_slot
#print axioms other_ticket
#print axioms wrapper_multi
#print axioms wrapper_single
#print axioms identity_state
end EscrowTransitionControls

