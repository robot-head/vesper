import IocpExtract

namespace Vesper.IocpProof

set_option linter.unusedSimpArgs false

def routeSkipFuel : Nat := 9
def matchFuel : Nat := 16
def routeBudget (d : IocpDispatcher) : Nat := matchFuel + routeSkipFuel*d.routes.size+2
def KeyMatches (r : IocpRoute) (key token : UInt64) : Prop := r.key = key ∧ r.token = token

theorem word_eq (n : Nat) (h : n < 2^64) : n.toUInt64.toNat = n := Nat.mod_eq_of_lt h
theorem word_step (i : Nat) (h : i+1 < 2^64) :
    i.toUInt64 + 1 = (i+1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, word_eq i (by omega), word_eq (i+1) h]
  change (i+1) % (2^64) = i+1
  exact Nat.mod_eq_of_lt h

theorem lookup_hit (f : Nat) (d : IocpDispatcher) (i n key token : UInt64)
    (r : IocpRoute) (more : i < n) (row : d.routes[i.toNat]? = some r) (same : KeyMatches r key token) :
    «$block_iocp_route_index_1$fuel» (m := Option) (f+matchFuel) i n d key token =
      some (some i) := by
  unfold matchFuel
  rw [«$block_iocp_route_index_1$fuel»]
  obtain ⟨k,t⟩ := same
  simp [more,row,k,t, «$block_iocp_route_index_2$fuel», «$block_iocp_route_index_5$fuel»,
    «$block_iocp_route_index_7$fuel», «$block_iocp_route_index_9$fuel»]

theorem lookup_skip (f : Nat) (d : IocpDispatcher) (i n key token : UInt64)
    (r : IocpRoute) (more : i < n) (row : d.routes[i.toNat]? = some r) (miss : ¬ KeyMatches r key token) :
    «$block_iocp_route_index_1$fuel» (m := Option) (f+routeSkipFuel) i n d key token =
      «$block_iocp_route_index_1$fuel» (m := Option) f (i+1) n d key token := by
  unfold routeSkipFuel
  rw [«$block_iocp_route_index_1$fuel»]
  by_cases k : r.key = key <;> by_cases t : r.token = token <;> simp [KeyMatches,k,t] at miss <;>
    simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_iocp_route_index_2$fuel», row,
      «$block_iocp_route_index_5$fuel», beq_iff_eq, k,t, «$block_iocp_route_index_7$fuel»,
      «$block_iocp_route_index_8$fuel», «$block_iocp_route_index_9$fuel», «$block_iocp_route_index_11$fuel»,
      «$block_iocp_route_index_12$fuel», «$block_iocp_route_index_4$fuel», «$block_iocp_route_index_14$fuel»]
  all_goals rfl

theorem lookup_stop (f : Nat) (d : IocpDispatcher) (n key token : UInt64) :
    «$block_iocp_route_index_1$fuel» (m := Option) (f+matchFuel) n n d key token =
      some .none := by
  unfold matchFuel
  rw [«$block_iocp_route_index_1$fuel»]
  simp

theorem lookup_prefix (d : IocpDispatcher) (n key token : UInt64)
    (i k f : Nat) (fits : i+k ≤ n.toNat)
    (rows : ∀ j, j < k → ∃ r, d.routes[i+j]? = some r ∧ ¬ KeyMatches r key token) :
    «$block_iocp_route_index_1$fuel» (m := Option) (f+routeSkipFuel*k) i.toUInt64 n d key token =
      «$block_iocp_route_index_1$fuel» (m := Option) f (i+k).toUInt64 n d key token := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,row,other⟩ := rows 0 (by omega)
    simp at row
    have bound := n.toNat_lt
    have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
    have get : d.routes[i.toUInt64.toNat]? = some r := by rw [word_eq i (by omega)]; exact row
    rw [show f+routeSkipFuel*(k+1) = (f+routeSkipFuel*k)+routeSkipFuel by simp [Nat.mul_succ, Nat.add_assoc],
      lookup_skip _ _ _ _ _ _ _ more get other, word_step i (by omega)]
    rw [ih (i+1) (by omega) (by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rows (j+1) (by omega))]
    rw [show i + 1 + k = i + (k + 1) by omega]

def Lookup (d : IocpDispatcher) (key token : UInt64) (index : Option UInt64) : Prop :=
  ∀ f, «iocp_route_index$fuel» (m := Option) (f+routeBudget d) d key token = some index

theorem lookup_first (d : IocpDispatcher) (key token : UInt64) (k : Nat)
    (r : IocpRoute) (fits : d.routes.size < 2^64) (within : k < d.routes.size)
    (found : d.routes[k]? = some r) (same : KeyMatches r key token)
    (earlier : ∀ j, j < k → ∃ x, d.routes[j]? = some x ∧ ¬ KeyMatches x key token) :
    Lookup d key token (some k.toUInt64) := by
  intro f
  unfold routeBudget
  rw [show f+(matchFuel+routeSkipFuel*d.routes.size+2) =
    (f+routeSkipFuel*(d.routes.size-k))+matchFuel+routeSkipFuel*k+2 by
      simp only [routeSkipFuel]; omega]
  simp only [«iocp_route_index$fuel», «$block_iocp_route_index_0$fuel»]
  have h := word_eq d.routes.size fits
  change «$block_iocp_route_index_1$fuel» (m := Option)
    ((f+routeSkipFuel*(d.routes.size-k))+matchFuel+routeSkipFuel*k) (Nat.toUInt64 0) _ _ _ _ = _
  rw [lookup_prefix d d.routes.size.toUInt64 key token 0 k _ (by rw [h]; omega)
    (by simpa using earlier)]
  simp only [Nat.zero_add]
  apply lookup_hit
  · exact UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq k (by omega),h]; exact within)
  · rw [word_eq k (by omega)]; exact found
  · exact same

theorem lookup_missing (d : IocpDispatcher) (key token : UInt64)
    (fits : d.routes.size < 2^64)
    (noneMatch : ∀ j, j < d.routes.size → ∃ x, d.routes[j]? = some x ∧ ¬ KeyMatches x key token) :
    Lookup d key token .none := by
  intro f
  unfold routeBudget
  rw [show f+(matchFuel+routeSkipFuel*d.routes.size+2) = f+matchFuel+routeSkipFuel*d.routes.size+2 by omega]
  simp only [«iocp_route_index$fuel», «$block_iocp_route_index_0$fuel»]
  change «$block_iocp_route_index_1$fuel» (m := Option) (f+matchFuel+routeSkipFuel*d.routes.size) (Nat.toUInt64 0) _ _ _ _ = _
  rw [lookup_prefix d d.routes.size.toUInt64 key token 0 d.routes.size (f+matchFuel)
    (by rw [word_eq _ fits]; omega) (by simpa using noneMatch)]
  simpa only [Nat.zero_add] using lookup_stop f d d.routes.size.toUInt64 key token

def removed (d : IocpDispatcher) (i : UInt64) : IocpDispatcher :=
  {d with routes := (match d.routes[(d.routes.size.toUInt64-1).toNat]? with
    | some row => d.routes.setIfInBounds i.toNat row
    | .none => d.routes).pop}

theorem remove_exact (d : IocpDispatcher) (i : UInt64) :
    (iocp_remove_route d i).2 = removed d i := by
  cases row : d.routes[(d.routes.size.toUInt64-1).toNat]? <;> simp [iocp_remove_route, removed, row, Nat.toUInt64, Id.run, pure] <;> rfl

theorem register_exact (d : IocpDispatcher) (key token : UInt64) (f : Nat) (index : Option UInt64)
    (h : Lookup d key token index) :
    «iocp_dispatch_register$fuel» (m := Option) (f+routeBudget d+matchFuel) d key token =
      some (match index with
      | some _ => (.error .DuplicateRoute,d)
      | .none => if d.routes.size.toUInt64 ≥ d.capacity then (.error .DispatchFull,d)
        else (.ok (),{d with routes := d.routes.push ⟨key,token,.none⟩})) := by
  unfold matchFuel
  simp only [«iocp_dispatch_register$fuel», «$block_iocp_dispatch_register_0$fuel»]
  have h' := h (f+14)
  rw [show (f+14)+routeBudget d = f+routeBudget d+14 by omega] at h'
  rw [h']
  cases index <;> simp
  split <;> rfl

theorem forget_exact (d : IocpDispatcher) (key token : UInt64) (f : Nat) (index : Option UInt64)
    (h : Lookup d key token index) :
    «iocp_dispatch_forget$fuel» (m := Option) (f+routeBudget d+matchFuel) d key token =
      some (match index with
      | .none => (false,d)
      | some i => ((d.routes[i.toNat]?.bind (fun r => r.packet)).isSome, removed d i)) := by
  unfold matchFuel
  simp only [«iocp_dispatch_forget$fuel», «$block_iocp_dispatch_forget_0$fuel»]
  have h' := h (f+14)
  rw [show (f+14)+routeBudget d = f+routeBudget d+14 by omega] at h'
  rw [h']
  cases index with
  | none => rfl
  | some i =>
    simp
    cases row : d.routes[i.toNat]? with
    | none => simp [row, remove_exact, removed]
    | some r => cases rp : r.packet <;> simp_all [remove_exact, removed]


abbrev PollAnswer := Except IocpDispatchError (Option IocpPollResult) × IocpDispatcher
def buffered (d : IocpDispatcher) (i : UInt64) : Option IocpPollResult :=
  d.routes[i.toNat]?.bind (fun r => r.packet)
def arrived (d : IocpDispatcher) (wanted : UInt64) (p : IocpPollResult)
    (target : Option UInt64) : PollAnswer :=
  if !p.fired then (if p.ok then .ok .none else .error (.PortFailure p.win32_err),d)
  else match target with
    | .none => (.error .UnexpectedPacket,d)
    | some i =>
      if i = wanted then (.ok (some p),removed d wanted)
      else match d.routes[i.toNat]? with
        | .none => (.error .UnexpectedPacket,d)
        | some r => if r.packet.isSome then (.error .UnexpectedPacket,d)
                    else (.ok .none,{d with routes := d.routes.setIfInBounds i.toNat ⟨p.key,p.overlapped,some p⟩})
def pollModel (d : IocpDispatcher) (wanted target : Option UInt64) : PollAnswer :=
  match wanted with
  | .none => (.error .UnknownRoute,d)
  | some w => match buffered d w with
    | some p => (.ok (some p),removed d w)
    | .none => arrived d w d.port.observation target

def pollFuel : Nat := 32

theorem poll_exact (d : IocpDispatcher) (key token : UInt64) (timeout : UInt32) (f : Nat)
    (wanted target : Option UInt64) (lookup : Lookup d key token wanted)
    (targetLookup : Lookup d d.port.observation.key d.port.observation.overlapped target) :
    «iocp_dispatch_poll$fuel» (m := Option) (f+routeBudget d+pollFuel) d key token timeout =
      some (pollModel d wanted target) := by
  unfold pollFuel
  simp only [«iocp_dispatch_poll$fuel», «$block_iocp_dispatch_poll_0$fuel»]
  have hw := lookup (f+30)
  rw [show f+30+routeBudget d = f+routeBudget d+30 by omega] at hw
  rw [hw]
  have ht24 := targetLookup (f+24)
  rw [show f+24+routeBudget d = f+routeBudget d+24 by omega] at ht24
  have ht22 := targetLookup (f+22)
  rw [show f+22+routeBudget d = f+routeBudget d+22 by omega] at ht22
  cases wanted with
  | none => rfl
  | some i =>
    simp only [Option.bind_some, «$block_iocp_dispatch_poll_2$fuel», «$block_iocp_dispatch_poll_1$fuel»]
    cases row : d.routes[i.toNat]? with
    | none =>
      simp only [row, «$block_iocp_dispatch_poll_7$fuel», «$block_iocp_dispatch_poll_5$fuel»,
        iocp_poll_one, «$block_iocp_poll_one_0»]
      simp [pollModel, buffered, row, arrived, Id.run,pure, remove_exact, removed, ht24, ht22] <;>
        by_cases hf : d.port.observation.fired = true <;> by_cases ho : d.port.observation.ok = true <;>
        cases target <;> simp_all <;> (rename_i j; by_cases eq : j = i <;> simp_all; cases rr : d.routes[j.toNat]? <;> simp_all; rename_i q; cases qp : q.packet <;> simp_all)
    | some r =>
      cases rp : r.packet with
      | some packet => simp [row,rp,pollModel,buffered,Id.run,pure,remove_exact,removed]
      | none =>
        simp only [row, «$block_iocp_dispatch_poll_6$fuel»,rp, «$block_iocp_dispatch_poll_10$fuel»,
          «$block_iocp_dispatch_poll_8$fuel»,«$block_iocp_dispatch_poll_5$fuel»,
          iocp_poll_one, «$block_iocp_poll_one_0»]
        simp [pollModel, buffered, row, rp, arrived, Id.run,pure, remove_exact, removed, ht24, ht22] <;>
          by_cases hf : d.port.observation.fired = true <;> by_cases ho : d.port.observation.ok = true <;>
          cases target <;> simp_all <;> (rename_i j; by_cases eq : j = i <;> simp_all; cases rr : d.routes[j.toNat]? <;> simp_all; rename_i q; cases qp : q.packet <;> simp_all)


theorem removed_slots (d : IocpDispatcher) (i : UInt64) (fits : d.routes.size < 2^64) (valid : i.toNat < d.routes.size) :
    ∃ last, d.routes[d.routes.size-1]? = some last ∧
      (removed d i).routes = (d.routes.setIfInBounds i.toNat last).pop := by
  have n := word_eq d.routes.size fits
  have sub : (d.routes.size.toUInt64-1).toNat = d.routes.size-1 := by
    rw [UInt64.toNat_sub,n]
    change ((2^64-1)+d.routes.size) % (2^64) = d.routes.size-1
    have eq : (2^64-1)+d.routes.size = 2^64+(d.routes.size-1) := by omega
    rw [eq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have bound : d.routes.size-1 < d.routes.size := by omega
  refine ⟨d.routes[d.routes.size-1],by simp [bound],?_⟩
  simp [removed,sub,bound]

theorem removed_size (d : IocpDispatcher) (i : UInt64) (fits : d.routes.size < 2^64) (valid : i.toNat < d.routes.size) :
    (removed d i).routes.size = d.routes.size-1 := by
  obtain ⟨last,_,eq⟩ := removed_slots d i fits valid
  rw [eq]
  simp

theorem removed_other (d : IocpDispatcher) (i : UInt64) (j : Nat)
    (fits : d.routes.size < 2^64) (valid : i.toNat < d.routes.size)
    (keep : j < d.routes.size-1) (other : j ≠ i.toNat) :
    (removed d i).routes[j]? = d.routes[j]? := by
  obtain ⟨last,_,eq⟩ := removed_slots d i fits valid
  rw [eq]
  have less : j < d.routes.size := by omega
  simp [keep, less, Array.getElem_setIfInBounds, other, Ne.symm other,valid]

theorem removed_replaced (d : IocpDispatcher) (i : UInt64)
    (fits : d.routes.size < 2^64) (valid : i.toNat < d.routes.size-1) :
    (removed d i).routes[i.toNat]? = d.routes[d.routes.size-1]? := by
  obtain ⟨last,row,eq⟩ := removed_slots d i fits (by omega)
  rw [eq,row]
  simp [Array.getElem?_pop, Array.getElem?_setIfInBounds, valid]

def wake (s : SchedulerState) (fiber : UInt64) (p : IocpPollResult) : SchedulerState :=
  {s with in_flight := (if 0 < s.in_flight then s.in_flight-1 else s.in_flight), ready :=
    s.ready.push ⟨fiber, if p.ok then .IoOk (UInt64.ofInt p.bytes.toNat) else .IoErr p.win32_err⟩}

theorem wake_exact (s : SchedulerState) (fiber : UInt64) (p : IocpPollResult) :
    (scheduler_enqueue_io s fiber p.ok (UInt64.ofInt p.bytes.toNat) p.win32_err).2 = wake s fiber p := by
  simp only [scheduler_enqueue_io, «$block_scheduler_enqueue_io_0», decide_eq_true_eq]
  split <;> cases hp : p.ok <;> simp [wake, hp, *]

theorem cancel_exact (s : SchedulerState) (fiber : UInt64) :
    (scheduler_cancel_io_wait s fiber).2 =
      {s with in_flight := (if 0 < s.in_flight then s.in_flight-1 else s.in_flight), ready := s.ready.push ⟨fiber,.Cancelled⟩} := by
  simp [scheduler_cancel_io_wait]
  split <;> rfl

def schedulerResult (s : SchedulerState) (fiber : UInt64) (out : PollAnswer) :
    Except IocpDispatchError Bool × SchedulerState × IocpDispatcher :=
  match out.1 with
  | .error err => (.error err,s,out.2)
  | .ok .none => (.ok false,s,out.2)
  | .ok (some p) => (.ok true,wake s fiber p,out.2)

theorem scheduler_poll_exact (s : SchedulerState) (d : IocpDispatcher) (key token fiber : UInt64)
    (timeout : UInt32) (f : Nat) (wanted target : Option UInt64)
    (lookup : Lookup d key token wanted)
    (targetLookup : Lookup d d.port.observation.key d.port.observation.overlapped target) :
    «scheduler_poll_iocp$fuel» (m := Option) (f+routeBudget d+pollFuel+2) s d key token fiber timeout =
      some (schedulerResult s fiber (pollModel d wanted target)) := by
  simp only [«scheduler_poll_iocp$fuel», «$block_scheduler_poll_iocp_0$fuel»]
  rw [poll_exact d key token timeout f wanted target lookup targetLookup]
  cases h : pollModel d wanted target with
  | mk result next =>
    cases result with
    | error e => simp [schedulerResult, pollFuel]
    | ok res =>
      cases res with
      | none => simp [schedulerResult,pollFuel]
      | some packet =>
        simp [schedulerResult,pollFuel,wake_exact,wake]


def nextSkipFuel : Nat := 7
theorem next_skip (f : Nat) (d : IocpDispatcher) (i n : UInt64) (timeout : UInt32)
    (r : IocpRoute) (more : i < n) (row : d.routes[i.toNat]? = some r) (empty : r.packet = .none) :
    «$block_iocp_dispatch_poll_next_1$fuel» (m := Option) (f+nextSkipFuel) i n d timeout =
      «$block_iocp_dispatch_poll_next_1$fuel» (m := Option) f (i+1) n d timeout := by
  unfold nextSkipFuel
  rw [«$block_iocp_dispatch_poll_next_1$fuel»]
  simp only [decide_eq_true_eq,more,↓reduceIte,«$block_iocp_dispatch_poll_next_2$fuel»,row,
    «$block_iocp_dispatch_poll_next_5$fuel»,empty,«$block_iocp_dispatch_poll_next_9$fuel»,
    «$block_iocp_dispatch_poll_next_7$fuel»,«$block_iocp_dispatch_poll_next_4$fuel»,
    «$block_iocp_dispatch_poll_next_11$fuel»]

theorem next_prefix (d : IocpDispatcher) (n : UInt64) (timeout : UInt32)
    (i k f : Nat) (fits : i+k ≤ n.toNat)
    (rows : ∀ j, j < k → ∃ r, d.routes[i+j]? = some r ∧ r.packet = .none) :
    «$block_iocp_dispatch_poll_next_1$fuel» (m := Option) (f+nextSkipFuel*k) i.toUInt64 n d timeout =
      «$block_iocp_dispatch_poll_next_1$fuel» (m := Option) f (i+k).toUInt64 n d timeout := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,row,other⟩ := rows 0 (by omega)
    simp at row
    have bound := n.toNat_lt
    have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
    have get : d.routes[i.toUInt64.toNat]? = some r := by rw [word_eq i (by omega)]; exact row
    rw [show f+nextSkipFuel*(k+1) = (f+nextSkipFuel*k)+nextSkipFuel by simp [Nat.mul_succ, Nat.add_assoc],
      next_skip _ _ _ _ _ _ more get other, word_step i (by omega)]
    rw [ih (i+1) (by omega) (by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rows (j+1) (by omega))]
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem next_buffered (d : IocpDispatcher) (timeout : UInt32) (k f : Nat)
    (r : IocpRoute) (packet : IocpPollResult) (fits : d.routes.size < 2^64) (within : k < d.routes.size)
    (row : d.routes[k]? = some r) (buffer : r.packet = some packet)
    (earlier : ∀ j, j < k → ∃ x, d.routes[j]? = some x ∧ x.packet = .none) :
    «iocp_dispatch_poll_next$fuel» (m := Option) (f+matchFuel+nextSkipFuel*k+2) d timeout =
      some (.ok (some packet),removed d k.toUInt64) := by
  simp only [«iocp_dispatch_poll_next$fuel», «$block_iocp_dispatch_poll_next_0$fuel»]
  change «$block_iocp_dispatch_poll_next_1$fuel» (m := Option) (f+matchFuel+nextSkipFuel*k) (Nat.toUInt64 0) _ _ _ = _
  rw [next_prefix d d.routes.size.toUInt64 timeout 0 k _ (by rw [word_eq _ fits]; omega) (by simpa using earlier)]
  simp only [Nat.zero_add]
  unfold matchFuel
  rw [«$block_iocp_dispatch_poll_next_1$fuel»]
  have more : k.toUInt64 < d.routes.size.toUInt64 :=
    UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq k (by omega),word_eq _ fits]; exact within)
  simp [more, «$block_iocp_dispatch_poll_next_2$fuel»,word_eq k (by omega),row,
    «$block_iocp_dispatch_poll_next_5$fuel»,buffer,remove_exact,removed]

def nextArrival (d : IocpDispatcher) (target : Option UInt64) : PollAnswer :=
  let p := d.port.observation
  if !p.fired then (if p.ok then .ok .none else .error (.PortFailure p.win32_err),d)
  else match target with
    | .none => (.error .UnexpectedPacket,d)
    | some i => (.ok (some p),removed d i)

theorem next_unbuffered (d : IocpDispatcher) (timeout : UInt32) (f : Nat) (target : Option UInt64)
    (fits : d.routes.size < 2^64)
    (empty : ∀ j, j < d.routes.size → ∃ x, d.routes[j]? = some x ∧ x.packet = .none)
    (targetLookup : Lookup d d.port.observation.key d.port.observation.overlapped target) :
    «iocp_dispatch_poll_next$fuel» (m := Option) (f+routeBudget d+pollFuel+nextSkipFuel*d.routes.size+2) d timeout =
      some (nextArrival d target) := by
  simp only [«iocp_dispatch_poll_next$fuel»,«$block_iocp_dispatch_poll_next_0$fuel»]
  change «$block_iocp_dispatch_poll_next_1$fuel» (m := Option) _ (Nat.toUInt64 0) _ _ _ = _
  rw [next_prefix d d.routes.size.toUInt64 timeout 0 d.routes.size (f+routeBudget d+pollFuel)
    (by rw [word_eq _ fits]; omega) (by simpa using empty)]
  simp only [Nat.zero_add,pollFuel]
  rw [«$block_iocp_dispatch_poll_next_1$fuel»]
  have ht := targetLookup (f+28)
  rw [show f+28+routeBudget d = f+routeBudget d+28 by omega] at ht
  simp [«$block_iocp_dispatch_poll_next_3$fuel»,iocp_poll_one,Id.run,pure,nextArrival,ht,remove_exact,removed]
  by_cases hf : d.port.observation.fired = true <;> by_cases ho : d.port.observation.ok = true <;>
    cases target <;> simp_all


def Resolved (d : IocpDispatcher) (key token : UInt64) : Option UInt64 → Prop
  | .none => ∀ j, j < d.routes.size → ∃ r, d.routes[j]? = some r ∧ ¬ KeyMatches r key token
  | some i => ∃ r, d.routes[i.toNat]? = some r ∧ KeyMatches r key token ∧
      i.toNat < d.routes.size ∧ ∀ j, j < i.toNat → ∃ x, d.routes[j]? = some x ∧ ¬ KeyMatches x key token

theorem resolved_lookup (d : IocpDispatcher) (key token : UInt64) (position : Option UInt64)
    (fits : d.routes.size < 2^64) (h : Resolved d key token position) : Lookup d key token position := by
  cases position with
  | none => exact lookup_missing d key token fits h
  | some i =>
    obtain ⟨r,row,same,within,earlier⟩ := h
    simpa using lookup_first d key token i.toNat r fits within row same earlier

def Coherent (d : IocpDispatcher) : Prop :=
  ∀ (i : Nat) (r : IocpRoute) (p : IocpPollResult), d.routes[i]? = some r → r.packet = some p → r.key = p.key ∧ r.token = p.overlapped

theorem returned_matches (d : IocpDispatcher) (key token : UInt64) (wanted target : Option UInt64)
    (w : Resolved d key token wanted)
    (t : Resolved d d.port.observation.key d.port.observation.overlapped target)
    (coherent : Coherent d) (p : IocpPollResult)
    (ok : (pollModel d wanted target).1 = .ok (some p)) :
    p.key = key ∧ p.overlapped = token := by
  cases wanted with
  | none => simp [pollModel] at ok
  | some i =>
    obtain ⟨r,row,same,_,_⟩ := w
    cases rp : r.packet with
    | some q =>
      simp [pollModel,buffered,row,rp] at ok
      subst p
      unfold Coherent at coherent
      obtain ⟨a,b⟩ := coherent i.toNat r q row rp
      exact ⟨a.symm.trans same.1,b.symm.trans same.2⟩
    | none =>
      simp [pollModel,buffered,row,rp,arrived] at ok
      by_cases hf : d.port.observation.fired = true
      · simp [hf] at ok
        cases target with
        | none => simp at ok
        | some j =>
          by_cases eq : j = i
          · subst j
            simp at ok
            subst p
            obtain ⟨q,qr,qt,_,_⟩ := t
            rw [row] at qr
            cases qr
            exact ⟨qt.1.symm.trans same.1,qt.2.symm.trans same.2⟩
          · simp [eq] at ok
            cases hyr : d.routes[j.toNat]? with
            | none => simp [hyr] at ok
            | some rr => cases hr : rr.packet <;> simp [hyr,hr] at ok
      · by_cases ho : d.port.observation.ok = true <;> simp [hf,ho] at ok

theorem emitted_return_matches (d : IocpDispatcher) (key token : UInt64) (timeout : UInt32) (f : Nat)
    (wanted target : Option UInt64)
    (fits : d.routes.size < 2^64) (w : Resolved d key token wanted)
    (t : Resolved d d.port.observation.key d.port.observation.overlapped target)
    (coherent : Coherent d) (p : IocpPollResult) (next : IocpDispatcher)
    (ok : «iocp_dispatch_poll$fuel» (m := Option) (f+routeBudget d+pollFuel) d key token timeout =
      some (.ok (some p),next)) :
    p.key = key ∧ p.overlapped = token := by
  rw [poll_exact d key token timeout f wanted target (resolved_lookup d key token wanted fits w)
    (resolved_lookup d _ _ target fits t)] at ok
  exact returned_matches d key token wanted target w t coherent p
    (congrArg Prod.fst (Option.some.inj ok))


def replayFuel : Nat := 400
def packet (ok fired : Bool) (key token : UInt64) (bytes err : UInt32) : IocpPollResult :=
  ⟨ok,fired,bytes,key,token,err⟩
def timeoutPacket := packet true false 0 0 0 0
def init := iocp_dispatcher_new ⟨1,timeoutPacket⟩ 3
def setPacket (d : IocpDispatcher) (p : IocpPollResult) : IocpDispatcher := {d with port := {d.port with observation := p}}
def register (d : IocpDispatcher) (key token : UInt64) :=
  «iocp_dispatch_register$fuel» (m := Option) replayFuel d key token
def registerState (d : IocpDispatcher) (key token : UInt64) : Option IocpDispatcher :=
  Prod.snd <$> register d key token
def poll (d : IocpDispatcher) (key token : UInt64) :=
  «iocp_dispatch_poll$fuel» (m := Option) replayFuel d key token 0
def pollNext (d : IocpDispatcher) := «iocp_dispatch_poll_next$fuel» (m := Option) replayFuel d 0
def forget (d : IocpDispatcher) (key token : UInt64) :=
  «iocp_dispatch_forget$fuel» (m := Option) replayFuel d key token
def lookup (d : IocpDispatcher) (key token : UInt64) :=
  «iocp_route_index$fuel» (m := Option) replayFuel d key token
def keys (d : IocpDispatcher) : List (UInt64 × UInt64 × Bool) :=
  d.routes.toList.map (fun r => (r.key,r.token,r.packet.isSome))
def regCode (r : Except IocpDispatchError Unit) : UInt64 :=
  match r with
  | .ok _ => 0
  | .error .DuplicateRoute => 1
  | .error .DispatchFull => 2
  | _ => 3
def pollCode (r : Except IocpDispatchError (Option IocpPollResult)) : UInt64 :=
  match r with
  | .ok (some _) => 1
  | .ok .none => 0
  | .error .UnknownRoute => 2
  | .error .UnexpectedPacket => 3
  | .error (.PortFailure e) => 1000 + UInt64.ofInt e.toNat
  | _ => 4
def readyRow (s : SchedulerState) : List (UInt64 × UInt64 × UInt64) :=
  s.ready.toList.map fun r =>
    match r.event with
    | .IoOk n => (r.fiber_id,1,n)
    | .IoErr e => (r.fiber_id,2,UInt64.ofInt e.toNat)
    | .Cancelled => (r.fiber_id,3,0)
    | _ => (r.fiber_id,0,0)
def d1 := registerState init 5 11
def d2 := d1 >>= fun d => registerState d 5 12
def d3 := d2 >>= fun d => registerState d 6 11
def duplicate := d3 >>= fun d => register d 5 11
def full := d3 >>= fun d => register d 6 13
def unknown := d3 >>= fun d => poll d 5 13
def timed := d3 >>= fun d => poll d 5 11
def failed := d3 >>= fun d => poll (setPacket d (packet false false 0 0 0 87)) 5 11
def stale := d3 >>= fun d => poll (setPacket d (packet true true 5 13 1 0)) 5 11
def foreignPacket := packet false true 5 12 0 99
def bufferedOther := d3 >>= fun d => poll (setPacket d foreignPacket) 5 11
def repeatedOther := bufferedOther >>= fun t => poll t.2 5 11
def pending := (scheduler_apply_step (scheduler_apply_step scheduler_new (.Io 11)).2 (.Io 12)).2
def wokeFirst := bufferedOther >>= fun t => «scheduler_poll_iocp$fuel» (m := Option) replayFuel pending
  (setPacket t.2 (packet true true 5 11 23 0)) 5 12 27 0
def wokeSecond := wokeFirst >>= fun t => «scheduler_poll_iocp$fuel» (m := Option) replayFuel t.2.1 t.2.2 5 11 28 0
def staleAfter := wokeSecond >>= fun t => poll t.2.2 5 11
def forgot := wokeSecond >>= fun t => forget t.2.2 6 11
def newRoutes := forgot >>= fun t => registerState t.2 5 14 >>= fun d => registerState d 5 15
def bufferedZero := newRoutes >>= fun d => poll (setPacket d (packet true true 5 15 0 0)) 5 14
def nextFirst := bufferedZero >>= fun t => pollNext (setPacket t.2 (packet true true 5 14 42 0))
def nextSecond := nextFirst >>= fun t => pollNext t.2
def nextTokens (r : Except IocpDispatchError (Option IocpPollResult)) : Option (UInt64 × UInt32) :=
  match r with
  | .ok (some p) => some (p.overlapped,p.bytes)
  | _ => .none
def cancelBuffer := newRoutes >>= fun d => poll (setPacket d (packet false true 5 15 0 88)) 5 14
def forgetBuffer := cancelBuffer >>= fun t => forget t.2 5 15
def cancelled := wokeSecond.map fun t => (scheduler_cancel_io_wait t.2.1 99).2

theorem first_control : d1.map keys = some [(5,11,false)] := by decide +kernel
theorem second_control : d2.map keys = some [(5,11,false),(5,12,false)] := by decide +kernel
theorem third_control : d3.map keys = some [(5,11,false),(5,12,false),(6,11,false)] := by decide +kernel
theorem register_duplicate : duplicate.map (fun t => regCode t.1) = some 1 := by decide +kernel
theorem register_full : full.map (fun t => regCode t.1) = some 2 := by decide +kernel
theorem exact_key : (d3 >>= fun d => lookup d 6 11) = some (some 2) := by decide +kernel
theorem exact_token : (d3 >>= fun d => lookup d 5 12) = some (some 1) := by decide +kernel
theorem unknown_control : unknown.map (fun t => pollCode t.1) = some 2 := by decide +kernel
theorem timeout_control : timed.map (fun t => pollCode t.1) = some 0 := by decide +kernel
theorem failure_control : failed.map (fun t => pollCode t.1) = some 1087 := by decide +kernel
theorem stale_control : stale.map (fun t => pollCode t.1) = some 3 := by decide +kernel
theorem foreign_control : bufferedOther.map (fun t => pollCode t.1) = some 0 ∧
    bufferedOther.map (fun t => keys t.2) = some [(5,11,false),(5,12,true),(6,11,false)] := by decide +kernel
theorem repeat_control : repeatedOther.map (fun t => pollCode t.1) = some 3 := by decide +kernel
theorem first_wake : wokeFirst.map (fun t => t.2.1.in_flight) = some 1 ∧
    wokeFirst.map (fun t => readyRow t.2.1) = some [(27,2,99)] := by decide +kernel
theorem swapped : wokeFirst.map (fun t => keys t.2.2) = some [(5,11,false),(6,11,false)] := by decide +kernel
theorem second_wake : wokeSecond.map (fun t => t.2.1.in_flight) = some 0 ∧
    wokeSecond.map (fun t => readyRow t.2.1) = some [(27,2,99),(28,1,23)] := by decide +kernel
theorem stale_after_control : staleAfter.map (fun t => pollCode t.1) = some 2 := by decide +kernel
theorem forget_unbuffered : forgot.map (fun t => t.1) = some false ∧
    forgot.map (fun t => keys t.2) = some [] := by decide +kernel
theorem next_first : (nextFirst >>= fun t => nextTokens t.1) = some (15,0) := by decide +kernel
theorem next_second : (nextSecond >>= fun t => nextTokens t.1) = some (14,42) := by decide +kernel
theorem drained : nextSecond.map (fun t => keys t.2) = some [] := by decide +kernel
theorem forget_buffered : forgetBuffer.map (fun t => t.1) = some true ∧
    forgetBuffer.map (fun t => keys t.2) = some [(5,14,false)] := by decide +kernel
theorem cancel_control : cancelled.map (fun s => s.in_flight) = some 0 ∧
    cancelled.map readyRow = some [(27,2,99),(28,1,23),(99,3,0)] := by decide +kernel

end Vesper.IocpProof


#print axioms Vesper.IocpProof.word_eq
#print axioms Vesper.IocpProof.word_step
#print axioms Vesper.IocpProof.lookup_hit
#print axioms Vesper.IocpProof.lookup_skip
#print axioms Vesper.IocpProof.lookup_stop
#print axioms Vesper.IocpProof.lookup_prefix
#print axioms Vesper.IocpProof.lookup_first
#print axioms Vesper.IocpProof.lookup_missing
#print axioms Vesper.IocpProof.remove_exact
#print axioms Vesper.IocpProof.register_exact
#print axioms Vesper.IocpProof.forget_exact
#print axioms Vesper.IocpProof.poll_exact
#print axioms Vesper.IocpProof.removed_slots
#print axioms Vesper.IocpProof.removed_size
#print axioms Vesper.IocpProof.removed_other
#print axioms Vesper.IocpProof.removed_replaced
#print axioms Vesper.IocpProof.wake_exact
#print axioms Vesper.IocpProof.cancel_exact
#print axioms Vesper.IocpProof.scheduler_poll_exact
#print axioms Vesper.IocpProof.next_skip
#print axioms Vesper.IocpProof.next_prefix
#print axioms Vesper.IocpProof.next_buffered
#print axioms Vesper.IocpProof.next_unbuffered
#print axioms Vesper.IocpProof.resolved_lookup
#print axioms Vesper.IocpProof.returned_matches
#print axioms Vesper.IocpProof.emitted_return_matches
#print axioms Vesper.IocpProof.first_control
#print axioms Vesper.IocpProof.second_control
#print axioms Vesper.IocpProof.third_control
#print axioms Vesper.IocpProof.register_duplicate
#print axioms Vesper.IocpProof.register_full
#print axioms Vesper.IocpProof.exact_key
#print axioms Vesper.IocpProof.exact_token
#print axioms Vesper.IocpProof.unknown_control
#print axioms Vesper.IocpProof.timeout_control
#print axioms Vesper.IocpProof.failure_control
#print axioms Vesper.IocpProof.stale_control
#print axioms Vesper.IocpProof.foreign_control
#print axioms Vesper.IocpProof.repeat_control
#print axioms Vesper.IocpProof.first_wake
#print axioms Vesper.IocpProof.swapped
#print axioms Vesper.IocpProof.second_wake
#print axioms Vesper.IocpProof.stale_after_control
#print axioms Vesper.IocpProof.forget_unbuffered
#print axioms Vesper.IocpProof.next_first
#print axioms Vesper.IocpProof.next_second
#print axioms Vesper.IocpProof.drained
#print axioms Vesper.IocpProof.forget_buffered
#print axioms Vesper.IocpProof.cancel_control
