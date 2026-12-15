import ArenaExtracted
import HandlerGrades

namespace Vesper.ArenaCorrespondence
open HandlerGrades

-- Compare the actual generated instance, including its sequencing operator,
-- with the model at every state, answer and base monad.
theorem emitted_instance (S O : Type) (m : Type → Type) [Monad m] :
    (Vesper.instMonadHandlerCPS : Monad (Vesper.HandlerCPS S O m)) =
      (EffectPlaces.instMonadHandlerCPS : Monad (EffectPlaces.HandlerCPS S O m)) := rfl

-- Both aliases unfold to the same function type. Explicitly select the
-- generated dictionary for the proofs below, regardless of import order.
attribute [local instance high] Vesper.instMonadHandlerCPS

theorem emitted_lift {S O A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (action : m A) (next : A → m B) :
    (liftAction (action >>= next) : Vesper.HandlerCPS S O m B) =
      (liftAction action >>= fun a => liftAction (next a)) := by
  funext k s
  change ((action >>= next) >>= fun b => k b s) =
    (action >>= fun a => next a >>= fun b => k b s)
  exact bind_assoc action next _

-- Interpret body costs via the emitted lift and compose with the emitted
-- bind. Operation dispatch still has the semantics of HandlerGrades.
def viaPrelude (h : Handler) : Program → Vesper.HandlerCPS Nat (Outcome × Nat) Cost Nat
  | .ret n => pure n
  | .spend work body =>
    liftAction (⟨(), work⟩ : Cost Unit) >>= fun _ => viaPrelude h body
  | .request arg next => do
    let value ← (operation h arg : Vesper.HandlerCPS Nat (Outcome × Nat) Cost Nat)
    viaPrelude h (next value)
  | .abort => fun _ state => ⟨(.aborted, state), 0⟩

theorem emitted_cps (h : Handler) (p : Program) :
    viaPrelude h p = extract h p := by
  induction p with
  | ret n => rfl
  | abort => rfl
  | spend work body ih =>
    rw [viaPrelude, ih]
    rfl
  | request arg next ih =>
    rw [viaPrelude, funext ih]
    rfl

theorem emitted_evaluator (h : Handler) (p : Program) (s : Nat) :
    run h p s = viaPrelude h p (finish h) s := by
  rw [emitted_cps, evaluator_matches_cps]

def padding (cursor alignment : Nat) : Nat :=
  if cursor % alignment = 0 then 0 else alignment - cursor % alignment

private theorem checks (r : ArenaRequest) (b : ArenaBump) :
    check_arena_bump r b = true ↔ r.alignment ≠ 0 ∧ b.handler = r.handler ∧
      b.token = r.token ∧ b.address = (arena_candidate r).address ∧
      b.next = (arena_candidate r).next ∧ b.work = (arena_candidate r).work ∧
      r.cursor ≤ b.address ∧
      b.address ≤ b.next ∧ b.next ≤ r.limit := by
  simp [check_arena_bump, Id.run, pure]
  repeat' split
  all_goals simp_all <;> grind

private theorem candidate (r : ArenaRequest) (ha : r.alignment ≠ 0) :
    ∃ p : UInt64, p.toNat = padding r.cursor.toNat r.alignment.toNat ∧
      arena_candidate r = ⟨r.handler, r.token, r.cursor + p, r.cursor + p + r.bytes, p + r.bytes⟩ := by
  have pos : 0 < r.alignment.toNat := Nat.pos_of_ne_zero (fun h => ha (UInt64.toNat_inj.mp h))
  have lt := Nat.mod_lt r.cursor.toNat pos
  by_cases h : r.cursor % r.alignment = 0
  · exact ⟨0, by simp [padding, ← UInt64.toNat_mod, h], by simp [arena_candidate, ha, h]⟩
  · refine ⟨r.alignment - r.cursor % r.alignment, ?_, by simp [arena_candidate, ha, h]⟩
    have le : r.cursor % r.alignment ≤ r.alignment := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
      omega
    rw [UInt64.toNat_sub_of_le _ _ le]
    have ne : (r.cursor % r.alignment).toNat ≠ 0 := fun eq => h (UInt64.toNat_inj.mp eq)
    simp [padding, ← UInt64.toNat_mod, ne]

private theorem exact_add (x y : UInt64) (h : x ≤ x + y) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at h
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  rw [UInt64.toNat_add]
  by_cases small : x.toNat + y.toNat < 2 ^ 64
  · exact Nat.mod_eq_of_lt small
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt small), Nat.mod_eq_of_lt (by omega)] at h
  omega


def Valid (r : ArenaRequest) (b : ArenaBump) : Prop :=
  r.alignment ≠ 0 ∧ b.handler = r.handler ∧ b.token = r.token ∧
  b.address.toNat = r.cursor.toNat + padding r.cursor.toNat r.alignment.toNat ∧
  b.next.toNat = b.address.toNat + r.bytes.toNat ∧
  b.work.toNat = b.next.toNat - r.cursor.toNat ∧ b.next.toNat ≤ r.limit.toNat

theorem check_exact (r : ArenaRequest) (b : ArenaBump) :
    check_arena_bump r b = true ↔ Valid r b := by
  rw [checks]
  constructor
  · rintro ⟨ha, hh, ht, had, hn, hw, lo, mid, hi⟩
    obtain ⟨p, hp, eq⟩ := candidate r ha
    rw [eq] at had hn hw
    change b.address = r.cursor + p at had
    change b.next = r.cursor + p + r.bytes at hn
    rw [← had] at hn
    change b.work = p + r.bytes at hw
    have address := exact_add r.cursor p (had ▸ lo)
    have next := exact_add b.address r.bytes (hn ▸ mid)
    refine ⟨ha, hh, ht, ?_, ?_, ?_, UInt64.le_iff_toNat_le.mp hi⟩
    · rw [had, ← hp, exact_add _ _ (had ▸ lo)]
    · rw [hn, next]
    · rw [hw, UInt64.toNat_add, hn, next, had, address]
      have lt := b.next.toNat_lt
      rw [hn, next, had, address] at lt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ⟨ha, hh, ht, had, hn, hw, hi⟩
    obtain ⟨p, hp, eq⟩ := candidate r ha
    rw [eq]
    rw [← hp] at had
    have addr : b.address = r.cursor + p := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, ← had, Nat.mod_eq_of_lt b.address.toNat_lt]
    refine ⟨ha, hh, ht, addr, ?_, ?_, UInt64.le_iff_toNat_le.mpr (by omega),
      UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr hi⟩
    · change b.next = r.cursor + p + r.bytes
      apply UInt64.toNat_inj.mp
      rw [← addr, UInt64.toNat_add, ← hn, Nat.mod_eq_of_lt b.next.toNat_lt]
    · change b.work = p + r.bytes
      apply UInt64.toNat_inj.mp
      have eq : b.work.toNat = p.toNat + r.bytes.toNat := by omega
      rw [UInt64.toNat_add, ← eq, Nat.mod_eq_of_lt b.work.toNat_lt]

-- The optimizer's own proposal succeeds exactly for requests that fit,
-- even when the addresses or the charged amount would wrap in UInt64.
theorem candidate_exact (r : ArenaRequest) :
    check_arena_bump r (arena_candidate r) = true ↔
      r.alignment ≠ 0 ∧ r.cursor.toNat + padding r.cursor.toNat r.alignment.toNat +
        r.bytes.toNat ≤ r.limit.toNat := by
  rw [check_exact]
  constructor
  · rintro ⟨ha, _, _, haddr, hnext, _, hi⟩
    exact ⟨ha, by rw [← haddr, ← hnext]; exact hi⟩
  · rintro ⟨ha, fits⟩
    obtain ⟨p, hp, eq⟩ := candidate r ha
    rw [← hp] at fits
    have bound := r.limit.toNat_lt
    have add : (r.cursor + p).toNat = r.cursor.toNat + p.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have final : (r.cursor + p + r.bytes).toNat =
        r.cursor.toNat + p.toNat + r.bytes.toNat := by
      rw [UInt64.toNat_add, add, Nat.mod_eq_of_lt (by omega)]
    have work : (p + r.bytes).toNat = p.toNat + r.bytes.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [eq]
    unfold Valid
    simp only [← hp, add, final, work]
    exact ⟨ha, trivial, trivial, trivial, trivial, by omega, fits⟩

theorem aligned (r : ArenaRequest) (b : ArenaBump) (ok : check_arena_bump r b = true) :
    b.address.toNat % r.alignment.toNat = 0 ∧
    b.address.toNat < r.cursor.toNat + r.alignment.toNat := by
  obtain ⟨ha, _, _, had, _, _⟩ := (check_exact r b).mp ok
  have pos : 0 < r.alignment.toNat := Nat.pos_of_ne_zero (fun h => ha (UInt64.toNat_inj.mp h))
  have lt := Nat.mod_lt r.cursor.toNat pos
  rw [had, padding]
  split
  · simp_all
  · constructor
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (show r.alignment.toNat -
          r.cursor.toNat % r.alignment.toNat < r.alignment.toNat by omega),
          Nat.add_sub_of_le (Nat.le_of_lt lt), Nat.mod_self]
    · omega


-- The arena charges every reserved byte, including the alignment gap.
-- The operation supplies the aligned address to the body. It tail-resumes
-- with the advanced cursor. The continuation may abort or do arbitrary work.
def dispatch (r : ArenaRequest) (k : Nat → Program) : Program :=
  let gap := padding r.cursor.toNat r.alignment.toNat
  .request (gap + r.bytes.toNat) (fun start => k (start + gap))

def execute (r : ArenaRequest) (b : ArenaBump) (k : Nat → Program) : Result :=
  charge b.work.toNat
    (extract (arena r.limit.toNat) (k b.address.toNat) (finish (arena r.limit.toNat)) b.next.toNat)

theorem emitted_fusion (r : ArenaRequest) (b : ArenaBump)
    (ok : check_arena_bump r b = true) (k : Nat → Program) :
    extract (arena r.limit.toNat) (dispatch r k) (finish (arena r.limit.toNat)) r.cursor.toNat =
      execute r b k := by
  obtain ⟨_, _, _, had, hn, hw, hi⟩ := (check_exact r b).mp ok
  let gap := padding r.cursor.toNat r.alignment.toNat
  have next : r.cursor.toNat + (gap + r.bytes.toNat) = b.next.toNat := by
    rw [hn, had, Nat.add_assoc]
  have action : (arena r.limit.toNat).operation (gap + r.bytes.toNat) r.cursor.toNat =
      .resume r.cursor.toNat b.next.toNat (gap + r.bytes.toNat) 0 := by
    simp [arena, next, hi]
  have cost : b.work.toNat = gap + r.bytes.toNat := by omega
  unfold execute dispatch
  rw [← evaluator_matches_cps, run, action, cost, ← evaluator_matches_cps]
  simp only [← had]
  cases run (arena r.limit.toNat) (k b.address.toNat) b.next.toNat with
  | mk pair work =>
    rcases pair with ⟨outcome, state⟩
    cases outcome <;> simp [resumed, charge]

theorem prelude_fusion (r : ArenaRequest) (b : ArenaBump)
    (ok : check_arena_bump r b = true) (k : Nat → Program) :
    let h := arena r.limit.toNat
    viaPrelude h (dispatch r k) (finish h) r.cursor.toNat =
      charge b.work.toNat (viaPrelude h (k b.address.toNat) (finish h) b.next.toNat) := by
  dsimp only
  rw [emitted_cps, emitted_cps]
  exact emitted_fusion r b ok k

theorem rejected_exhaustion (r : ArenaRequest) (ha : r.alignment ≠ 0)
    (reject : check_arena_bump r (arena_candidate r) = false) (k : Nat → Program) :
    extract (arena r.limit.toNat) (dispatch r k) (finish (arena r.limit.toNat)) r.cursor.toNat =
      ⟨(.value r.limit.toNat, r.cursor.toNat), 0⟩ := by
  have exhausted : ¬ (r.cursor.toNat +
      (padding r.cursor.toNat r.alignment.toNat + r.bytes.toNat) ≤ r.limit.toNat) := by
    intro fits
    have ok := (candidate_exact r).mpr ⟨ha, by rwa [Nat.add_assoc]⟩
    simp [reject] at ok
  rw [← evaluator_matches_cps, dispatch, run]
  simp [arena, exhausted]

-- For the byte-aligned source clause, account for the actual wrapping
-- addition and the observed guard. No hypothesis is needed on either
-- branch's answer, including an effectful answer represented by a function.
theorem selected_clause {Answer : Type} (r : ArenaRequest) (b : ArenaBump)
    (byte : r.alignment = 1) (ok : check_arena_bump r b = true)
    (resume : UInt64 → UInt64 → Answer) (otherwise : Answer) :
    (if r.cursor + r.bytes ≤ r.limit then resume r.cursor (r.cursor + r.bytes)
      else otherwise) = resume b.address b.next ∧ b.work = r.bytes := by
  obtain ⟨_, _, _, had, hn, hw, hi⟩ := (check_exact r b).mp ok
  have address : b.address = r.cursor := by
    apply UInt64.toNat_inj.mp
    simp [had, byte, padding, Nat.mod_one]
  rw [address] at hn
  have next : b.next = r.cursor + r.bytes := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, ← hn, Nat.mod_eq_of_lt b.next.toNat_lt]
  have fits : r.cursor + r.bytes ≤ r.limit := next ▸ UInt64.le_iff_toNat_le.mpr hi
  rw [ite_eq_left fits, address, next]
  exact ⟨rfl, UInt64.toNat_inj.mp (by omega)⟩

#print axioms selected_clause
#print axioms check_exact
#print axioms candidate_exact
#print axioms rejected_exhaustion
#print axioms aligned
#print axioms emitted_fusion

end Vesper.ArenaCorrespondence
