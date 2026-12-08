import FastBFT.LowerBound.Protocol

/-!
# An operational model of timed executions

`FastBFT.LowerBound.Protocol` treats executions as opaque, with the
steps of the replicas (`Protocol.step`) as primitive.
`Protocol.Realizable` then assumes that the paper's five worlds exist.
This file provides what is needed to *build* those worlds instead:

* `Automaton`: a deterministic protocol, as one state machine per
  replica. A step takes the time, the current state, and what was
  delivered at that time (messages on authenticated channels, and
  client requests). It returns the next state, the messages sent and the
  commands executed.
* `Run`: the choices of the adversary. They are the Byzantine set, GST,
  client submissions and request deliveries, delays of correct replicas'
  messages, and the messages of Byzantine replicas.
* `state`/`inbox`: the states and deliveries this produces, by
  recursion on time.
* `Admissible`: what the adversary may do. At most `f` replicas are
  Byzantine. The system is partially synchronous, with bound `Δ`.
  Requests cannot be forged. A Byzantine replica only *simulates* a
  correct replica on messages it really received (`ByzSimulates`).
* `trace`: the observables of a run, as a `FastBFT.Trace`.

## Time

Time is discrete, in *ticks*, and `Δ` is any positive number of ticks
(`Automaton.Δ`). Every replica takes a step at every tick: it processes
what is delivered at that tick, and may send messages and execute
commands. A message sent at tick `j` is delivered at a tick `> j`.

Since a replica acts at every tick, it may react to any delivery and set
timers to any number of ticks: with `Δ` ticks per `Δ`, a protocol can
use timeouts of any fraction `m/Δ` of `Δ`, and the
model covers every protocol whose timing is on such a grid, for some
choice of `Δ`. What it does not express is a timer whose ratio to `Δ` is
irrational, nor local clocks that drift: the adversary considered here
keeps clocks synchronized. That only restricts the adversary, which
makes the theorem stronger.

## Byzantine replicas

Restricting Byzantine replicas to simulation makes the adversary
*weaker* than an arbitrary Byzantine one. The theorem then assumes the
specification on fewer executions, so it is *stronger*. Simulation also
respects the paper's PKI assumption. A Byzantine replica only relays
content it received, so it never forges another party's signature. It
may equivocate, using one simulated history toward some replicas and
another toward the others, and it may stay silent.
-/

namespace FastBFT.LowerBound.Exec

/-- A deterministic protocol, as a state machine per replica. `trans`,
`send` and `exec` take the replica, the time `k`, its state before time
`k`, the messages delivered at `k` (per sender) and the requests
delivered at `k`. -/
structure Automaton extends System where
  /-- Local states. -/
  State : Type
  /-- Messages between replicas. -/
  Msg : Type
  /-- Initial state of each replica. -/
  init : Replica → State
  /-- Next state. -/
  trans : Replica → ℕ → State → (Replica → List Msg) → List (Id × Payload) → State
  /-- Messages sent, per destination. -/
  send : Replica → ℕ → State → (Replica → List Msg) → List (Id × Payload) →
    Replica → List Msg
  /-- Commands executed, in order. -/
  exec : Replica → ℕ → State → (Replica → List Msg) → List (Id × Payload) →
    List (Id × Payload)
  /-- The bound on message delays after GST, in ticks. -/
  Δ : ℕ
  Δ_pos : 0 < Δ
  /-- The classical `n ≥ 3f+1` bound, cited as in
  `FastBFT.LowerBound.Protocol.hn3f1`. -/
  hn3f1 : 3 * f + 1 ≤ toSystem.n

variable {M : Automaton}

/-- The adversary's choices for one execution. -/
structure Run (M : Automaton) where
  /-- The Byzantine replicas. -/
  byz : Finset M.Replica
  /-- Global stabilization time. -/
  gst : ℕ
  /-- Some client submits `c` at time `t`. -/
  submittedAt : M.Cmd → ℕ → Prop
  /-- The client submitting `c` is correct. -/
  correctClient : M.Cmd → Prop
  /-- Requests delivered to `r` at time `k`. -/
  reqAt : M.Replica → ℕ → List M.Cmd
  /-- `delay s r j`: when the messages a correct `s` sends to `r` at
  time `j` are delivered. They are lost if this is `≤ j`, which
  `Admissible` excludes between correct replicas. -/
  delay : M.Replica → M.Replica → ℕ → ℕ
  /-- `byzOut q r k`: messages Byzantine `q` delivers to `r` at time `k`. -/
  byzOut : M.Replica → M.Replica → ℕ → List M.Msg

namespace Run

variable (σ : Run M)

/-- Messages delivered to `r` at time `k` from `s`, given the states and
inboxes of earlier times (`prev j`): what a correct `s` sent at an
earlier time `j` with delay `k`, or what a Byzantine `s` delivers. -/
def deliver (r : M.Replica) (k : ℕ)
    (prev : (j : ℕ) → j < k → M.Replica → M.State × (M.Replica → List M.Msg))
    (s : M.Replica) : List M.Msg :=
  if s ∈ σ.byz then σ.byzOut s r k
  else (List.range k).attach.flatMap fun j =>
    if σ.delay s r j.1 = k then
      M.send s j.1 (prev j.1 (List.mem_range.mp j.2) s).1
        (prev j.1 (List.mem_range.mp j.2) s).2 (σ.reqAt s j.1) r
    else []

/-- `snap k r`: the state of `r` before time `k`, and its deliveries at
`k`. Byzantine replicas get a state as well, that of a correct replica
receiving what they receive. Nothing depends on it. -/
def snap : ℕ → M.Replica → M.State × (M.Replica → List M.Msg)
  | 0, r => (M.init r, σ.deliver r 0 fun j h _ => absurd h (Nat.not_lt_zero j))
  | n + 1, r =>
    (M.trans r n (snap n r).1 (snap n r).2 (σ.reqAt r n),
      σ.deliver r (n + 1) fun j _ s => snap j s)
termination_by k => k

/-- State of `r` before time `k`. -/
def state (r : M.Replica) (k : ℕ) : M.State := (σ.snap k r).1

/-- Messages delivered to `r` at time `k`, per sender. -/
def inbox (r : M.Replica) (k : ℕ) : M.Replica → List M.Msg := (σ.snap k r).2

/-- Messages `s` sends to `r` at time `j`, as a correct replica. -/
def out (s r : M.Replica) (j : ℕ) : List M.Msg :=
  M.send s j (σ.state s j) (σ.inbox s j) (σ.reqAt s j) r

/-- Commands `r` executes at time `k`, in order. -/
def execList (r : M.Replica) (k : ℕ) : List M.Cmd :=
  M.exec r k (σ.state r k) (σ.inbox r k) (σ.reqAt r k)

theorem state_zero (r : M.Replica) : σ.state r 0 = M.init r := by
  simp [state, snap]

theorem state_succ (r : M.Replica) (k : ℕ) :
    σ.state r (k + 1) = M.trans r k (σ.state r k) (σ.inbox r k) (σ.reqAt r k) := by
  simp [state, inbox, snap]

/-- **Deliveries.** From a Byzantine `s`, what it chooses; from a correct
`s`, what it sent earlier with delay `k`. -/
theorem inbox_eq (r : M.Replica) (k : ℕ) (s : M.Replica) :
    σ.inbox r k s = if s ∈ σ.byz then σ.byzOut s r k
      else (List.range k).flatMap fun j =>
        if σ.delay s r j = k then σ.out s r j else [] := by
  have key : σ.inbox r k = σ.deliver r k fun j _ s => σ.snap j s := by
    cases k with
    | zero =>
      simp only [inbox, snap]
      funext s; simp [deliver]
    | succ n => simp [inbox, snap]
  rw [key, deliver]
  split_ifs
  · rfl
  · rw [List.flatMap_subtype
      (g := fun j => if σ.delay s r j = k then σ.out s r j else []) (fun _ _ => rfl),
      List.unattach_attach]

end Run

/-! ## Simulated histories -/

/-- A local history that a Byzantine replica may claim to have: what it
received at each time, per sender, and the requests. -/
structure SimHist (M : Automaton) where
  msgs : ℕ → M.Replica → List M.Msg
  reqs : ℕ → List M.Cmd

namespace SimHist

/-- State of a correct `q` that received `H`, before time `k`. -/
def state (q : M.Replica) (H : SimHist M) : ℕ → M.State
  | 0 => M.init q
  | k + 1 => M.trans q k (state q H k) (H.msgs k) (H.reqs k)

/-- What a correct `q` that received `H` sends to `r` at time `j`. -/
def send (q : M.Replica) (H : SimHist M) (j : ℕ) (r : M.Replica) : List M.Msg :=
  M.send q j (H.state q j) (H.msgs j) (H.reqs j) r

end SimHist

namespace Run

variable (σ : Run M)

/-- The actual history of `q` in `σ`, as a `SimHist`. -/
def hist (q : M.Replica) : SimHist M := ⟨σ.inbox q, σ.reqAt q⟩

theorem hist_state (q : M.Replica) (k : ℕ) : (σ.hist q).state q k = σ.state q k := by
  induction k with
  | zero => rw [σ.state_zero]; rfl
  | succ k ih => rw [SimHist.state, ih, σ.state_succ]; rfl

theorem hist_send (q r : M.Replica) (j : ℕ) : (σ.hist q).send q j r = σ.out q r j := by
  simp only [SimHist.send, out]
  rw [hist_state]
  rfl

/-- `q` really received in `σ`, through time `j`, everything `H` claims:
each item `H` has at time `i ≤ j` was delivered to `q` at some time
`≤ i`. -/
def Possesses (q : M.Replica) (H : SimHist M) (j : ℕ) : Prop :=
  (∀ i ≤ j, ∀ s, ∀ m ∈ H.msgs i s, ∃ i' ≤ i, m ∈ σ.inbox q i' s) ∧
  (∀ i ≤ j, ∀ c ∈ H.reqs i, ∃ i' ≤ i, c ∈ σ.reqAt q i')

/-- A replica possesses its own history. -/
theorem possesses_hist (q : M.Replica) (j : ℕ) : σ.Possesses q (σ.hist q) j :=
  ⟨fun i _ _ _ hm => ⟨i, le_rfl, hm⟩, fun i _ _ hc => ⟨i, le_rfl, hc⟩⟩

/-- **Byzantine replicas simulate.** What a Byzantine `q` delivers to
`r` at time `k` is part of what a correct `q` would have sent to `r` at
an earlier time `j`, on a history `q` really received through `j`. -/
def ByzSimulates : Prop :=
  ∀ q ∈ σ.byz, ∀ r k, σ.byzOut q r k ≠ [] →
    ∃ j < k, ∃ H : SimHist M, σ.Possesses q H j ∧ (σ.byzOut q r k).Sublist (H.send q j r)

end Run

/-- **What the adversary may do.** -/
structure Admissible (σ : Run M) : Prop where
  /-- At most `f` Byzantine replicas. -/
  byz_card : σ.byz.card ≤ M.f
  /-- Between correct replicas, a message sent at `j` is delivered after
  `j`, and by `max j gst + Δ`. -/
  sync : ∀ s r j, s ∉ σ.byz → r ∉ σ.byz →
    j < σ.delay s r j ∧ σ.delay s r j ≤ max j σ.gst + M.Δ
  /-- Requests cannot be forged: a delivered request was submitted earlier. -/
  req_valid : ∀ r k c, c ∈ σ.reqAt r k → ∃ t < k, σ.submittedAt c t
  /-- A correct client's request reaches every correct replica after its
  submission, and by `max t gst + Δ`. -/
  req_sync : ∀ c t, σ.correctClient c → σ.submittedAt c t → ∀ r, r ∉ σ.byz →
    ∃ k, t < k ∧ k ≤ max t σ.gst + M.Δ ∧ c ∈ σ.reqAt r k
  /-- Byzantine replicas only simulate (`Run.ByzSimulates`). -/
  byz_sim : σ.ByzSimulates

/-! ## Observables -/

/-- Position of the first occurrence of `c` in `l`. -/
noncomputable def pos (l : List M.Cmd) (c : M.Cmd) : ℕ :=
  @List.idxOf _ (@instBEqOfDecidableEq _ (Classical.decEq _)) c l

/-- Distinct members of a list have distinct positions. -/
theorem pos_inj {l : List M.Cmd} {c d : M.Cmd} (hc : c ∈ l) (h : pos l c = pos l d) : c = d := by
  let : DecidableEq M.Cmd := Classical.decEq _
  exact (List.idxOf_inj hc).mp h

namespace Run

variable (σ : Run M)

/-- `r` executes `c` for the first time at `k`. Only first executions are
observed. This is the event "`r` executes `c`" of `FastBFT.Trace`, and it
needs no at-most-once assumption on the protocol. Byzantine replicas
execute nothing. -/
def executesAt (r : M.Replica) (c : M.Cmd) (k : ℕ) : Prop :=
  r ∉ σ.byz ∧ c ∈ σ.execList r k ∧ ∀ j < k, c ∉ σ.execList r j

/-- `c <_r d`: `r` executes `c` first at `k`, and `d` later or never.
At the same time, the position in `execList` decides. -/
def execBefore (r : M.Replica) (c d : M.Cmd) : Prop :=
  ∃ k, σ.executesAt r c k ∧ ∀ k', σ.executesAt r d k' →
    k < k' ∨ (k = k' ∧ pos (σ.execList r k) c ≤ pos (σ.execList r k) d)

/-- The observables of `σ`. -/
def trace : Trace M.toSystem where
  correct r := r ∉ σ.byz
  correctClient := σ.correctClient
  submittedAt := σ.submittedAt
  executesAt := σ.executesAt
  execBefore := σ.execBefore

/-- A command is executed first at one time only. -/
theorem executesAt_unique {r c k k'} (h : σ.executesAt r c k) (h' : σ.executesAt r c k') :
    k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd h.2.1 (h'.2.2 k hlt)
  · exact heq
  · exact absurd h'.2.1 (h.2.2 k' hgt)

theorem sequential : σ.trace.Sequential where
  executed := by
    rintro r c d ⟨k, hk, -⟩
    exact ⟨k, hk⟩
  of_never := by
    intro r c d τ hc hd
    exact ⟨τ, hc, fun k' hk' => (hd k' hk').elim⟩
  of_lt := by
    intro r c d τ₁ τ₂ hc hd hlt
    refine ⟨τ₁, hc, fun k' hk' => ?_⟩
    rw [σ.executesAt_unique hk' hd]
    exact Or.inl hlt
  le := by
    rintro r c d τ₁ τ₂ ⟨k, hk, hall⟩ hc hd
    rw [← σ.executesAt_unique hk hc]
    rcases hall τ₂ hd with h | ⟨h, -⟩ <;> omega
  total := by
    intro r c d τ₁ τ₂ _ hc hd _
    rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
    · left
      exact ⟨τ₁, hc, fun k' hk' => by rw [σ.executesAt_unique hk' hd]; exact Or.inl hlt⟩
    · rcases le_total (pos (σ.execList r τ₁) c) (pos (σ.execList r τ₁) d) with hle | hle
      · left
        exact ⟨τ₁, hc, fun k' hk' => by
          rw [σ.executesAt_unique hk' hd]; exact Or.inr ⟨rfl, hle⟩⟩
      · right
        exact ⟨τ₁, hd, fun k' hk' => by
          rw [σ.executesAt_unique hk' hc]; exact Or.inr ⟨rfl, hle⟩⟩
    · right
      exact ⟨τ₂, hd, fun k' hk' => by rw [σ.executesAt_unique hk' hc]; exact Or.inl hgt⟩

end Run

end FastBFT.LowerBound.Exec
