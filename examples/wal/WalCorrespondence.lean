import WalExtracted
import WalSafety

namespace Vesper.WalSafety.SingleSlot

private theorem widen (v : UInt8) : UInt64.ofInt (.ofNat v.toNat) = v.toUInt64 := by
  have table : ∀ i : Fin 256, UInt64.ofInt (.ofNat i.val) = (UInt8.ofNat i.val).toUInt64 := by
    decide +kernel
  simpa using table ⟨v.toNat, v.toNat_lt⟩

private theorem check (p tag : UInt8) :
    validate_crc ⟨p, tag⟩ = (crc p == tag) := by
  have step : crc_step = wideStep := by
    funext v
    simp [crc_step, wideStep]
    split <;> rfl
  change (crc_nibble (crc_nibble (UInt64.ofInt (.ofNat p.toNat))) ==
    UInt64.ofInt (.ofNat tag.toNat)) = _
  rw [widen, widen]
  have nibble (x : UInt64) :
      crc_nibble x = crc_step (crc_step (crc_step (crc_step x))) := by rfl
  have byte (f : UInt64 → UInt64) (v : UInt64) :
      f (f (f (f (f (f (f (f v))))))) = Nat.repeat f 8 v := rfl
  rw [nibble, nibble, step, byte wideStep]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, crc_correspondence]

private def brokerOf (s : State) : Vesper.Broker := ⟨s.index, s.metrics, s.config⟩

private def storageOf (s : State) (fail : Bool) : Vesper.Storage :=
  ⟨⟨s.active, s.slot, s.releasedPage, s.pinned⟩,
   s.recycledPayload, s.flushed, s.recycled, fail⟩

private def resultOf : Outcome → Except Vesper.IoError UInt64
  | .badCrc => .error .BadCrc
  | .overflow => .error .Overflow
  | .flush => .error .Flush
  | .ok slot => .ok slot

theorem emitted_append (s : State) (p tag : UInt8) (fail : Bool) :
    append_batch (brokerOf s) s.config
      (storageOf s fail) ⟨p, tag⟩ =
    (resultOf (append s p tag fail).2, brokerOf (append s p tag fail).1,
      storageOf (append s p tag fail).1 fail) := by
  have maximum : max_count = (18446744073709551615 : UInt64) := by rfl
  have cast : UInt64.ofInt ↑p.toNat = p.toUInt64 := widen p
  by_cases hc : crc p = tag <;> by_cases hm : s.metrics = 18446744073709551615 <;> cases fail <;>
    simp [append_batch, check, append, commit, brokerOf, storageOf, hc, hm, «WriteTxn::abort», «WriteTxn::commit»,
      release_slice, begin_txn, recycle_batch, resultOf, recycle, release, maximum, cast]

private abbrev Frame := Vesper.Broker × Vesper.Storage
private abbrev Answer := Except Vesper.IoError UInt64 × Frame
private abbrev Handler := HandlerCPS (Unit × Frame) Answer Option

-- Observe the frame synchronized before a raise, even when the return
-- continuation is discarded. This handler records both success and failure.
private def handleFrame (b : Vesper.Broker) (store : Vesper.Storage)
    (p tag : UInt8) : Option Answer :=
  letI : Effect_Fail Vesper.IoError Handler :=
    ⟨fun e _ st => some (.error e, st.2)⟩
  append_or_fail (m := Handler)
    b store ⟨p, tag⟩
    (fun frame k st => k () (st.1, frame))
    (fun result _ => some (.ok result.1, result.2))
    ((), b, store)

def handled (s : State) (p tag : UInt8) (fail : Bool) : Option Answer :=
  handleFrame (brokerOf s) (storageOf s fail) p tag

private theorem preserved_config (s : State) (p tag : UInt8) (fail : Bool) :
    (append s p tag fail).1.config = s.config := by
  unfold append
  split
  · rfl
  split
  · rfl
  cases fail <;> rfl

/-- The extracted effectful function in any lawful monad. The frame
synchronization runs first, even when the checksum fails. What an
interpreter does with that frame or a raised error is left open. -/
theorem emitted_monadic {M : Type → Type} [Monad M] [LawfulMonad M]
    [Effect_Fail Vesper.IoError M] (s : State) (p tag : UInt8) (fail : Bool)
    (sync : Frame → M Unit) :
    append_or_fail (m := M) (brokerOf s) (storageOf s fail) ⟨p, tag⟩ sync =
      (do
        let (t, outcome) := append s p tag fail
        let frame := (brokerOf t, storageOf t fail)
        sync frame
        match resultOf outcome with
        | .ok slot => pure (slot, frame)
        | .error e => (Effect_Fail.raise e : M Empty) >>= fun impossible => impossible.elim) := by
  have eq := emitted_append s p tag fail
  simp only [append_or_fail]
  simp only [show (brokerOf s).config = s.config by rfl, eq]
  have contract := preserved_config s p tag fail
  generalize append s p tag fail = pair at contract ⊢
  rcases pair with ⟨t, outcome⟩
  have config : t.config = s.config := contract
  have abort (save : M Unit) (err : M Empty) (f g : Empty → M (UInt64 × Frame)) :
      (save >>= fun _ => err >>= f) = (save >>= fun _ => err >>= g) := by
    rw [show f = g from funext fun e => nomatch e]
  cases outcome <;> simp only [brokerOf, storageOf, config, resultOf, pure_bind] <;>
    apply abort

private theorem lawful_frame {S O : Type} {M : Type → Type} [Monad M] :
    LawfulMonad (HandlerCPS S O M) :=
  LawfulMonad.mk' _ (by intros; rfl) (by intros; rfl) (by intros; rfl)

/-- Observe the extracted function with any captured state and any two
exit actions. Both receive the synchronized frame. The failure action
requires no value from the discarded return continuation. -/
theorem emitted_client {S O : Type} {M : Type → Type} [Monad M]
    (s : State) (p tag : UInt8) (fail : Bool)
    (captured : S) (update : S → Frame → S)
    (success : UInt64 × Frame → S × Frame → M O)
    (failure : Vesper.IoError → S × Frame → M O) :
    letI : Effect_Fail Vesper.IoError (HandlerCPS (S × Frame) O M) :=
      ⟨fun e _ st => failure e st⟩
    append_or_fail (m := HandlerCPS (S × Frame) O M)
      (brokerOf s) (storageOf s fail) ⟨p, tag⟩
      (fun frame k st => k () (update st.1 frame, frame))
      success
      (captured, brokerOf s, storageOf s fail) =
    let (t, outcome) := append s p tag fail
    let frame := (brokerOf t, storageOf t fail)
    let after := (update captured frame, frame)
    match resultOf outcome with
    | .ok slot => success (slot, frame) after
    | .error e => failure e after := by
  letI : LawfulMonad (HandlerCPS (S × Frame) O M) := lawful_frame
  letI : Effect_Fail Vesper.IoError (HandlerCPS (S × Frame) O M) :=
    ⟨fun e _ st => failure e st⟩
  dsimp only
  rw [emitted_monadic]
  generalize append s p tag fail = pair
  rcases pair with ⟨t, outcome⟩
  cases outcome <;> rfl

theorem emitted_handler (s : State) (p tag : UInt8) (fail : Bool) :
    handled s p tag fail =
    some (resultOf (append s p tag fail).2, brokerOf (append s p tag fail).1,
      storageOf (append s p tag fail).1 fail) := by
  have eq := emitted_client (M := Option) (O := Answer) s p tag fail () (fun u _ => u)
    (fun result _ => some (.ok result.1, result.2)) (fun e st => some (.error e, st.2))
  unfold handled handleFrame
  rw [eq]
  generalize append s p tag fail = pair
  obtain ⟨t, outcome⟩ := pair
  cases outcome <;> rfl

-- The handler written in Vesper makes exactly the same observations as
-- the explicit continuation client, including on the abandoned path.
theorem emitted_caught (s : State) (p tag : UInt8) (fail : Bool) :
    append_caught (brokerOf s) (storageOf s fail) ⟨p, tag⟩ =
      (resultOf (append s p tag fail).2, brokerOf (append s p tag fail).1,
        storageOf (append s p tag fail).1 fail) := by
  apply Option.some.inj
  rw [← emitted_handler]
  simp only [handled, handleFrame, append_caught, append_or_fail]
  generalize append_batch (brokerOf s) (brokerOf s).config (storageOf s fail) ⟨p, tag⟩ = out
  obtain ⟨reply, frame⟩ := out
  cases reply <;> rfl

-- This client reuses the frame returned by the extracted handler.
-- Only the injected failure flag is an input to the next operation.
def handleRequests (b : Vesper.Broker) (store : Vesper.Storage) :
    List Request → List (Except Vesper.IoError UInt64) × Frame
  | [] => ([], b, store)
  | a :: rest =>
    let (answer, next, nextStore) :=
      append_caught b { store with fail_flush := a.failFlush } ⟨a.payload, a.tag⟩
    let (answers, finalFrame) := handleRequests next nextStore rest
    (answer :: answers, finalFrame)

theorem emitted_history (s : State) (initialFlag : Bool) (requests : List Request) :
    let (t, replies) := history s requests
    let finalFlag := requests.foldl (fun _ a => a.failFlush) initialFlag
    handleRequests (brokerOf s) (storageOf s initialFlag) requests =
      (replies.map resultOf, brokerOf t, storageOf t finalFlag) := by
  induction requests generalizing s initialFlag with
  | nil => rfl
  | cons a rest ih =>
    simp only [handleRequests, history, List.foldl_cons]
    rw [show { storageOf s initialFlag with fail_flush := a.failFlush } =
      storageOf s a.failFlush from rfl, emitted_caught]
    simp only [ih, List.map_cons]

private def wrote : Except Vesper.IoError UInt64 → Bool
  | .ok _ => true
  | .error _ => false

/-- Pair requests with replies in order. No storage flag is needed to
identify which payloads the caller may observe in the index. -/
def written (requests : List Request) (results : List (Except Vesper.IoError UInt64)) :
    List UInt64 :=
  (requests.zip results).filterMap fun (a, result) =>
    if wrote result then some a.payload.toUInt64 else none

private theorem written_published (requests : List Request) (replies : List Outcome) :
    written requests (replies.map resultOf) = published requests replies := by
  induction requests generalizing replies with
  | nil => simp [written, published]
  | cons a rest ih =>
    cases replies with
    | nil => simp [written, published]
    | cons reply replies =>
      cases reply <;> simpa [written, published, resultOf, wrote] using ih replies

/-- Observable client contract on the extracted function itself. Even
when a later call fails, it cannot charge again for a previous success. -/
theorem emitted_accounting (s : State) (initialFlag : Bool) (requests : List Request)
    (idle : s.active = false ∧ s.pinned = false) :
    let (results, b, store) := handleRequests (brokerOf s) (storageOf s initialFlag) requests
    let payloads := written requests results
    results.length = requests.length ∧ b.config = s.config ∧
    b.metrics.toNat = s.metrics.toNat + payloads.length ∧
    b.index = payloads.foldl (fun _ v => v) s.index ∧
    store.binding.active = false ∧ store.binding.pinned = false ∧
    store.flushed = (s.flushed || results.any wrote) ∧
    store.recycled = (s.recycled || results.any (fun r => !wrote r)) ∧
    (requests ≠ [] → store.binding.released_page = s.config) := by
  obtain ⟨len, _, config, closed, free, count, index⟩ := history_accounting s requests idle
  obtain ⟨flushed, recycled, page⟩ := history_observations s requests
  have success (reply : Outcome) : wrote (resultOf reply) = reply.succeeded := by
    cases reply <;> rfl
  rw [emitted_history]
  simp only [written_published, brokerOf, storageOf, List.length_map, List.any_map,
    Function.comp_def, success]
  exact ⟨len, config, count, index, closed, free, flushed, recycled, page⟩

/-- The initial count and request list suffice to predict the contents of
the published prefix. The computation uses no replies or storage flags. -/
theorem emitted_capacity (s : State) (initialFlag : Bool) (requests : List Request)
    (idle : s.active = false ∧ s.pinned = false) :
    let (results, b, _) := handleRequests (brokerOf s) (storageOf s initialFlag) requests
    let payloads := requests.filterMap candidate
    let expected := payloads.take (room s)
    written requests results = expected ∧
    b.metrics.toNat = min (s.metrics.toNat + payloads.length) (UInt64.size - 1) ∧
    b.index = expected.foldl (fun _ v => v) s.index := by
  obtain ⟨_, _, _, _, _, count, index⟩ := history_accounting s requests idle
  have planned := history_capacity s requests
  rw [emitted_history]
  simp only [brokerOf, written_published, count, index, planned, List.length_take,
    true_and, and_true]
  unfold room
  have bound : s.metrics.toNat < UInt64.size := s.metrics.toNat_lt
  omega

section
attribute [local irreducible] append append_caught history handleRequests

/-- A caller can drop a rejected attempt when reasoning about the broker
and subsequent replies. Extra cleanup can change the storage record. -/
theorem emitted_retry (s : State) (initialFlag : Bool) (a : Request) (rest : List Request)
    (err : Vesper.IoError)
    (failed : (append_caught (brokerOf s) (storageOf s a.failFlush)
      ⟨a.payload, a.tag⟩).1 = .error err) :
    let (results, b, _) := handleRequests (brokerOf s) (storageOf s initialFlag) (a :: rest)
    let (later, expected, _) := handleRequests (brokerOf s) (storageOf s initialFlag) rest
    results = .error err :: later ∧ b = expected := by
  have code : resultOf (append s a.payload a.tag a.failFlush).2 = .error err :=
    (congrArg Prod.fst (emitted_caught s a.payload a.tag a.failFlush)).symm.trans failed
  have rejected (r : Outcome) (error : resultOf r = .error err) : r.succeeded = false := by
    cases r <;> simp [resultOf, Outcome.succeeded] at error ⊢
  obtain ⟨same, replies⟩ := history_after_failure s a rest (rejected _ code)
  simp only [brokerView, Prod.mk.injEq] at same
  rw [emitted_history, emitted_history]
  simp only [replies, List.map_cons, code, brokerOf, same.1, same.2.1, same.2.2,
    and_self]

end

theorem emitted_examples : Vesper.main = 0 := by decide +kernel

#print axioms emitted_examples
#print axioms emitted_append
#print axioms emitted_monadic
#print axioms emitted_client
#print axioms emitted_handler
#print axioms emitted_caught
#print axioms emitted_history
#print axioms emitted_accounting
#print axioms emitted_capacity
#print axioms emitted_retry

end Vesper.WalSafety.SingleSlot
