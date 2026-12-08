import FastBFT.Model

/-!
# Lower bound for Fast BFT SMR: the unknown protocol

This formalizes the setting of `5f+1-lower-bound.tex`: **any**
deterministic Fast BFT SMR protocol (not a *specific* pseudocode,
unlike `FastBFT`/`FastBFT.SevenF`) needs `n ≥ 5f+1` replicas. A
`Protocol` is such an unknown protocol over a `System` (`FastBFT.Model`),
given by its set of executions: every execution has a trace
(`FastBFT.Trace`) satisfying the specification `WeakFastBFTSMR`
of `FastBFT.Model`, and the protocol is deterministic. This is exactly
what the paper's own proof uses: it is not tied to any pseudocode either.

`Execution` is an opaque type: a term of it stands for a legitimate
member of the (unknown, but fixed) protocol's execution set `𝓔`. Like
the replicas, identifiers and payloads of the `System`, it is opaque: we
are not told, and do not need, what an execution *is*, only what the
protocol's properties let us say about it.

## Time

Time is discrete (`ℕ`), counted in *ticks*, and the delay bound `Δ` is
an arbitrary number of ticks (`Protocol.Δ`). Ticks can be as fine as
needed: a protocol whose timers are fractions of `Δ` is described with
`Δ` ticks per `Δ`-interval. The paper's "by time `2Δ`" is "at some tick
`≤ 2 * Δ`".

## Rounds and steps

As in the paper's Preliminaries, round `K` (`K ≥ 1`) is the times
`[(K-1)Δ, KΔ)` (`InRound`). A replica takes one *step* per tick
(`step σ r k`). The paper's `K^R_σ`, "the steps taken by `R` in the
`K`-th round of `σ`", is `steps σ R K`. A replica cannot distinguish two
executions through round `K` when it is correct in both and takes the
same steps in rounds `1, …, K` (`SameSteps`); through a time `k`, when
it takes the same steps at every tick `≤ k` (`Agree`). The two agree
(`sameSteps_iff`): through round `K` is through time `KΔ - 1`.

`R` (resp. `S`) is the first *round* in which `b` (resp. `c`) executes
`x` or `y` (`FirstExec`). Replica `a`'s indistinguishability is through
the *time* `2Δ`, as in the paper: `a` executes `x` "by time `2Δ`",
possibly at `2Δ` itself, the first tick of round 3.

## What is assumed, and what is not

Every execution's trace satisfies `Trace.WeakFastBFTSMR`
(`FastBFT.Model`): the paper's Fast BFT SMR (Definition 4,
`Trace.FastBFTSMR`) with Safety weakened to `Trace.PairwiseSafety`
(only for two correct replicas that both execute the two conflicting
commands), without at most once, and with optimal execution latency only
for a command submitted solo. The proof needs nothing more, and Definition 4 implies it (`FastBFTSMR.weak`), so
the theorem applies to every protocol meeting Definition 4, and to
more.

Submission-liveness is over payloads (`Trace.LivenessSubmit`). Stating it
over commands would be stronger than what the paper's own `5f+1`
protocol provides (an instance may commit `noop` when two conflicting
commands are concurrent, which is exactly the situation of worlds 2–4),
and the lower bound would then not apply to it.
-/

namespace FastBFT.LowerBound

/-- An unknown deterministic Fast BFT SMR protocol, with `n`
replicas tolerating `f` Byzantine ones. The fields come in five
groups, each introduced by a banner comment:

1. the system: replicas, `f`, commands and conflicts (`System`);
2. executions and their traces;
3. resilience;
4. the specification (`FastBFT.Model`), in every execution;
5. determinism (the protocol is deterministic).

Groups 1–3 describe *what an execution is*; group 4 is *what the
protocol guarantees*; group 5 is *what kind of protocol* it is (the
basis of every indistinguishability argument). -/
structure Protocol extends System where
  --------------------------------------------------------------------
  -- 1. The system, inherited from `System` (`FastBFT.Model`):
  -- `Replica`, `f`, `Id`, `Payload`, `pconflicts`. Commands are pairs
  -- `(id, payload)` (`System.Cmd`), and two commands conflict when they
  -- are distinct and their payloads conflict (`System.conflicts`).
  --
  -- 2. Executions and their traces. An execution is opaque; the proof
  -- only looks at its Byzantine set, its GST and its trace.
  --------------------------------------------------------------------
  /-- The executions of the protocol (the set `𝓔`). -/
  Execution : Type
  /-- `Byz σ`: the Byzantine replicas of `σ` (it differs between
  executions). -/
  Byz : Execution → Finset Replica
  /-- `gst σ`: the time at which `σ` stabilizes. -/
  gst : Execution → ℕ
  /-- The bound `Δ` on message delays after GST, in ticks. -/
  Δ : ℕ
  Δ_pos : 0 < Δ
  /-- The observables of `σ` (submissions, executions, execution order),
  in units of `Δ`. -/
  trace : Execution → Trace toSystem
  /-- The correct replicas of the trace are the non-Byzantine ones. -/
  trace_correct : ∀ σ r, (trace σ).correct r ↔ r ∉ Byz σ
  /-- Replicas execute commands sequentially (`Trace.Sequential`). -/
  sequential : ∀ σ, (trace σ).Sequential
  --------------------------------------------------------------------
  -- 3. Resilience. `f` (in `System`) bounds the failures. Every
  -- execution of the paper's `𝓔` has at most `f` Byzantine replicas;
  -- this is not an axiom here, since the proof only uses executions
  -- whose Byzantine set is one of the parts `A`–`E`, each of size `≤ f`
  -- (`Setup`, `Realizable`). (`n ≤ 5f` is not a field either: it is
  -- what `fast_lower_bound` refutes.)
  --------------------------------------------------------------------
  /-- The classical BFT lower bound `n ≥ 3f+1` (Byzantine Generals /
  Lamport-Shostak-Pease), cited rather than reproved here — it is what
  the paper's proof invokes when it writes "Since `3f+1 ≤ n ≤ 5f`,
  partition the replicas…", and guarantees `A`, `B`, `C` below are
  nonempty. -/
  hn3f1 : 3 * f + 1 ≤ toSystem.n
  --------------------------------------------------------------------
  -- 4. The specification (`FastBFT.Model`), in every execution.
  --------------------------------------------------------------------
  /-- Every execution satisfies Fast BFT SMR, weakened to what the
  proof needs (`Trace.WeakFastBFTSMR`; implied by the paper's
  Definition 4, `Trace.FastBFTSMR.weak`). -/
  smr : ∀ σ, (trace σ).WeakFastBFTSMR Δ (gst σ)
  --------------------------------------------------------------------
  -- 5. Determinism. The protocol is deterministic: a replica's behavior
  -- is a function of its timed local history. This is not one of the
  -- SMR properties but a restriction on the protocols the theorem
  -- covers, and the principle behind every indistinguishability step
  -- ("`r` cannot tell `σ` from `σ'` through time `k`").
  --------------------------------------------------------------------
  /-- The steps of a replica, one per tick. Opaque: a step is identified
  by what the replica receives at that tick; what it then does follows
  by determinism. -/
  Step : Type
  /-- `step σ r k`: the step `r` takes at time `k` in `σ`. Its timed
  local history is the sequence of its steps. -/
  step : Execution → Replica → ℕ → Step
  /-- A correct replica that takes the same steps through time `k` in
  two executions executes the same commands through time `k` — "since
  the protocol is deterministic, identical timed local histories imply
  identical behavior." -/
  determinism_steps :
    ∀ {σ σ' r k}, r ∉ Byz σ → r ∉ Byz σ' → (∀ j ≤ k, step σ r j = step σ' r j) →
      ∀ {x k'}, k' ≤ k → ((trace σ).executesAt r x k' ↔ (trace σ').executesAt r x k')
  /-- … and orders them in the same way. -/
  determinism_order_steps :
    ∀ {σ σ' r k}, r ∉ Byz σ → r ∉ Byz σ' → (∀ j ≤ k, step σ r j = step σ' r j) →
      ∀ {c d k1 k2}, k1 ≤ k → k2 ≤ k →
        (trace σ).executesAt r c k1 → (trace σ).executesAt r d k2 →
        ((trace σ).execBefore r c d ↔ (trace σ').execBefore r c d)

namespace Protocol

variable (M : Protocol)

/-! ## Rounds, steps and indistinguishability -/

/-- Time `k` is in round `K`: `(K-1)Δ ≤ k < KΔ` (paper, Preliminaries:
"events that happen during `[0, Δ)` form the first round, …"). -/
def InRound (k K : ℕ) : Prop := (K - 1) * M.Δ ≤ k ∧ k < K * M.Δ

/-- **The paper's `K^R_σ`**: the steps taken by the replicas of `R` in
round `K` of `σ`, indexed by the replica and the tick within the
round. -/
def steps (σ : M.Execution) (R : Finset M.Replica) (K : ℕ) : R → Fin M.Δ → M.Step :=
  fun r i => M.step σ r ((K - 1) * M.Δ + i)

/-- `r` cannot distinguish `σ` from `σ'` through time `k`: it is correct
in both and takes the same steps at every time `≤ k`. -/
def Agree (σ σ' : M.Execution) (r : M.Replica) (k : ℕ) : Prop :=
  r ∉ M.Byz σ ∧ r ∉ M.Byz σ' ∧ ∀ j ≤ k, M.step σ r j = M.step σ' r j

/-- `r` cannot distinguish `σ` from `σ'` through round `K`: it is
correct in both and takes the same steps in rounds `1, …, K`:
`K'^{r}_σ = K'^{r}_{σ'}` for `K' ≤ K`. -/
def SameSteps (σ σ' : M.Execution) (r : M.Replica) (K : ℕ) : Prop :=
  r ∉ M.Byz σ ∧ r ∉ M.Byz σ' ∧ ∀ K', 1 ≤ K' → K' ≤ K → M.steps σ {r} K' = M.steps σ' {r} K'

/-- Rounds `1, …, K` are the times `< KΔ`. -/
theorem lt_of_inRound {k K' K : ℕ} (h : M.InRound k K') (hK : K' ≤ K) : k < K * M.Δ :=
  lt_of_lt_of_le h.2 (Nat.mul_le_mul_right _ hK)

/-- Every time is in a round: time `k` is in round `k / Δ + 1`. -/
theorem inRound_div (k : ℕ) : M.InRound k (k / M.Δ + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self k M.Δ
  · rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ k M.Δ_pos

/-- **Through round `K` is through all times `< KΔ`.** -/
theorem sameSteps_iff {σ σ' r K} :
    M.SameSteps σ σ' r K ↔
      r ∉ M.Byz σ ∧ r ∉ M.Byz σ' ∧ ∀ j < K * M.Δ, M.step σ r j = M.step σ' r j := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h j hj => ?_, fun h K' h1 hK => ?_⟩
  · -- `j` is step `j % Δ` of round `j / Δ + 1`.
    have hR := M.inRound_div j
    have hK : j / M.Δ + 1 ≤ K := by
      by_contra hc
      have : K * M.Δ ≤ (j / M.Δ + 1 - 1) * M.Δ := Nat.mul_le_mul_right _ (by omega)
      have := hR.1
      omega
    have := congrFun (congrFun (h (j / M.Δ + 1) (Nat.le_add_left 1 _) hK) ⟨r, Finset.mem_singleton_self r⟩)
      ⟨j % M.Δ, Nat.mod_lt j M.Δ_pos⟩
    simp only [steps, Nat.add_sub_cancel] at this
    rwa [Nat.div_add_mod' j M.Δ] at this
  · funext ⟨r', hr'⟩ i
    obtain rfl := Finset.mem_singleton.mp hr'
    apply h
    obtain ⟨m, rfl⟩ : ∃ m, K' = m + 1 := ⟨K' - 1, by omega⟩
    have h2 : (m + 1) * M.Δ ≤ K * M.Δ := Nat.mul_le_mul_right _ hK
    have h3 : (m + 1) * M.Δ = m * M.Δ + M.Δ := Nat.succ_mul m M.Δ
    simp only [Nat.add_sub_cancel]
    have := i.2
    omega

/-- Through round `K` (`K ≥ 1`) is through time `KΔ - 1`. -/
theorem sameSteps_iff_agree {σ σ' r K} (hK : 1 ≤ K) :
    M.SameSteps σ σ' r K ↔ M.Agree σ σ' r (K * M.Δ - 1) := by
  have : 1 ≤ K * M.Δ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) M.Δ_pos.ne')
  rw [sameSteps_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

variable {M} in
/-- Indistinguishability through round `K` gives it through any time
`< KΔ`. -/
theorem SameSteps.agree {σ σ' r K} (h : M.SameSteps σ σ' r K) {k} (hk : k < K * M.Δ) :
    M.Agree σ σ' r k := by
  obtain ⟨h1, h2, h3⟩ := (M.sameSteps_iff).mp h
  exact ⟨h1, h2, fun j hj => h3 j (by omega)⟩

variable {M} in
/-- Indistinguishability through time `k` gives it through every round
that ends by `k`. -/
theorem Agree.sameSteps {σ σ' r k} (h : M.Agree σ σ' r k) {K} (hK : K * M.Δ ≤ k + 1) :
    M.SameSteps σ σ' r K :=
  (M.sameSteps_iff).mpr ⟨h.1, h.2.1, fun j hj => h.2.2 j (by omega)⟩

/-- **Determinism.** Identical histories through time `k` give identical
executions through time `k`. -/
theorem determinism {σ σ' r k} (h : M.Agree σ σ' r k) {x k'} (hk : k' ≤ k) :
    (M.trace σ).executesAt r x k' ↔ (M.trace σ').executesAt r x k' :=
  M.determinism_steps h.1 h.2.1 h.2.2 hk

/-- **Determinism**, for the execution order. -/
theorem determinism_order {σ σ' r k} (h : M.Agree σ σ' r k) {c d k1 k2}
    (hk1 : k1 ≤ k) (hk2 : k2 ≤ k)
    (hc : (M.trace σ).executesAt r c k1) (hd : (M.trace σ).executesAt r d k2) :
    (M.trace σ).execBefore r c d ↔ (M.trace σ').execBefore r c d :=
  M.determinism_order_steps h.1 h.2.1 h.2.2 hk1 hk2 hc hd

/-! ## Commands (`System.Cmd`) -/

/-- The payload of a command. -/
abbrev payload (c : M.Cmd) : M.Payload := c.payload

/-! ## Shorthands for the observables -/

/-- `executesAt σ r x k`: `r` executes `x` at time `k` in `σ`. -/
abbrev executesAt (σ : M.Execution) := (M.trace σ).executesAt
/-- `submittedAt σ x t`: some client submits `x` at time `t` in `σ`. -/
abbrev submittedAt (σ : M.Execution) := (M.trace σ).submittedAt
/-- `correctClient σ x`: the client submitting `x` in `σ` is correct. -/
abbrev correctClient (σ : M.Execution) := (M.trace σ).correctClient
/-- `execBefore σ r c d`: `c <_{r,σ} d`. -/
abbrev execBefore (σ : M.Execution) := (M.trace σ).execBefore
/-- Finitely many commands are submitted in `σ`. -/
abbrev FinitelySubmitted (σ : M.Execution) := (M.trace σ).FinitelySubmitted

/-- `x` is submitted by a correct client in `σ` (the premise of
submission-Liveness). -/
def submitted (σ : M.Execution) (x : M.Cmd) : Prop :=
  M.correctClient σ x ∧ ∃ t, M.submittedAt σ x t

/-! ## The specification, with correctness as `∉ Byz`

The fields of `Trace.WeakFastBFTSMR`, restated for the replicas
outside `Byz σ`. -/

/-- **Pairwise Safety** (implied by Safety): two correct replicas that both execute two
conflicting commands do not order them in opposite ways. -/
theorem order_agree {σ r r' x y kx ky kx' ky'} (hr : r ∉ M.Byz σ) (hr' : r' ∉ M.Byz σ)
    (hxy : M.conflicts x y)
    (hx : M.executesAt σ r x kx) (hy : M.executesAt σ r y ky)
    (hx' : M.executesAt σ r' x kx') (hy' : M.executesAt σ r' y ky')
    (h : M.execBefore σ r x y) (h' : M.execBefore σ r' y x) : False :=
  (M.smr σ).safety r r' x y ((M.trace_correct σ r).mpr hr) ((M.trace_correct σ r').mpr hr')
    hxy ⟨_, hx⟩ ⟨_, hy⟩ ⟨_, hx'⟩ ⟨_, hy'⟩ h h'

/-- Liveness (relay). -/
theorem relay {σ r x k} (hfin : M.FinitelySubmitted σ) (hr : r ∉ M.Byz σ)
    (h : M.executesAt σ r x k) {r'} (hr' : r' ∉ M.Byz σ) : ∃ k', M.executesAt σ r' x k' :=
  (M.smr σ).liveness_relay hfin r x k ((M.trace_correct σ r).mpr hr) h r'
    ((M.trace_correct σ r').mpr hr')

/-- Liveness (submission). -/
theorem submit {σ x} (hfin : M.FinitelySubmitted σ) (hx : M.submitted σ x)
    {r} (hr : r ∉ M.Byz σ) : ∃ x' k, M.payload x' = M.payload x ∧ M.executesAt σ r x' k := by
  obtain ⟨hc, t, ht⟩ := hx
  exact (M.smr σ).liveness_submit hfin x t hc ht r ((M.trace_correct σ r).mpr hr)

/-- External validity, first half (no creation). -/
theorem validity {σ r x k} (hr : r ∉ M.Byz σ) (h : M.executesAt σ r x k) :
    ∃ t, M.submittedAt σ x t :=
  (M.smr σ).no_creation r x k ((M.trace_correct σ r).mpr hr) h

/-- Optimal solo execution latency. -/
theorem solo_latency {σ x t} (hg : M.gst σ ≤ t) (hc : M.correctClient σ x)
    (hs : M.submittedAt σ x t) (hsolo : ∀ z t', M.submittedAt σ z t' → z = x)
    {r} (hr : r ∉ M.Byz σ) : ∃ k ≤ t + 2 * M.Δ, M.executesAt σ r x k :=
  (M.smr σ).opt_solo_latency x t hg hc hs hsolo r ((M.trace_correct σ r).mpr hr)

/-! ## Sequential execution (`Trace.Sequential`) -/

theorem execBefore_executed {σ r c d} (h : M.execBefore σ r c d) :
    ∃ k, M.executesAt σ r c k :=
  (M.sequential σ).executed h

theorem execBefore_of_never {σ r c d k} (hc : M.executesAt σ r c k)
    (hd : ∀ k', ¬ M.executesAt σ r d k') : M.execBefore σ r c d :=
  (M.sequential σ).of_never hc hd

theorem execBefore_of_lt {σ r c d k1 k2} (hc : M.executesAt σ r c k1)
    (hd : M.executesAt σ r d k2) (hlt : k1 < k2) : M.execBefore σ r c d :=
  (M.sequential σ).of_lt hc hd hlt

theorem execBefore_le {σ r c d k1 k2} (h : M.execBefore σ r c d)
    (hc : M.executesAt σ r c k1) (hd : M.executesAt σ r d k2) : k1 ≤ k2 :=
  (M.sequential σ).le h hc hd

theorem execBefore_total {σ r c d k1 k2} (hr : r ∉ M.Byz σ) (hc : M.executesAt σ r c k1)
    (hd : M.executesAt σ r d k2) (hne : c ≠ d) : M.execBefore σ r c d ∨ M.execBefore σ r d c :=
  (M.sequential σ).total ((M.trace_correct σ r).mpr hr) hc hd hne

/-! ## Payload-level observables

The worlds reason about payloads ("`b` executes `y`" means some command
with payload `y`, to allow resubmissions). -/

/-- `r` executes, at time `k`, some command whose payload is `p`. -/
def execsPayload (σ : M.Execution) (r : M.Replica) (p : M.Payload) (k : ℕ) : Prop :=
  ∃ x, M.payload x = p ∧ M.executesAt σ r x k

/-- Determinism, for `execsPayload`. -/
theorem execsPayload_iff {σ σ' r k} (hag : M.Agree σ σ' r k) {p k'}
    (hk' : k' ≤ k) : M.execsPayload σ r p k' ↔ M.execsPayload σ' r p k' := by
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (M.determinism hag hk').mp h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (M.determinism hag hk').mpr h⟩

/-- `R` is the first round in which `r` executes either the command
`own` or some command with payload `other` (the paper's "the first round
at which replica `b` executes a command, either `x` or `y`", with `y`
read up to resubmission): it does so at some time of round `R`, and at
no time before round `R`. -/
def FirstExec (σ : M.Execution) (r : M.Replica) (own : M.Cmd)
    (other : M.Payload) (R : ℕ) : Prop :=
  (∃ k, M.InRound k R ∧ (M.executesAt σ r own k ∨ M.execsPayload σ r other k)) ∧
    ∀ k < (R - 1) * M.Δ, ¬ M.executesAt σ r own k ∧ ¬ M.execsPayload σ r other k

/-- `FirstExec` is determined by `r`'s steps through round `R`. -/
theorem firstExec_transfer {σ σ' r R} (hag : M.SameSteps σ σ' r R)
    {own other} (h : M.FirstExec σ' r own other R) : M.FirstExec σ r own other R := by
  obtain ⟨⟨k, hkR, h1⟩, h2⟩ := h
  have hk := M.lt_of_inRound hkR le_rfl
  refine ⟨⟨k, hkR, ?_⟩, fun j hj => ?_⟩
  · rcases h1 with h | h
    · exact Or.inl ((M.determinism (hag.agree hk) le_rfl).mpr h)
    · exact Or.inr ((M.execsPayload_iff (hag.agree hk) le_rfl).mpr h)
  · have hj' : j < R * M.Δ := lt_of_lt_of_le hj (Nat.mul_le_mul_right _ (Nat.sub_le R 1))
    obtain ⟨h3, h4⟩ := h2 j hj
    exact ⟨fun h => h3 ((M.determinism (hag.agree hj') le_rfl).mp h),
      fun h => h4 ((M.execsPayload_iff (hag.agree hj') le_rfl).mp h)⟩

end Protocol

end FastBFT.LowerBound
