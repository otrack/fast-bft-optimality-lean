import FastBFT.Model

/-!
# The fast path, timed: Optimal Execution Latency

This file proves **Theorem `optimistic-execution-latency`**
(`5f+1-upper-bound-proofs.tex`, §Optimal Execution Latency) — and, since
the `n ≥ 7f+1` protocol has the same fast path ("Optimal execution
latency follows the same proof", `7f+1-upper-bound-proofs.tex`), its
`7f+1` counterpart too — against Definition 3 as stated in
`FastBFT.Model`.

## Why a separate, timed layer

`FastBFT.Protocol` and `FastBFT.SevenF.Protocol` record *which* messages
were sent, never *when*; that suffices for safety and for the
"eventually" of liveness, but latency is a statement about time. So we
add, on top of the untimed observables (`Base`), a `Timing` layer:
timestamps for the events of the fast path, the partial-synchrony
network assumption, and the behaviour of the fast-path handlers of
Algorithm 1 (`5f+1-upper-bound.tex`, lines `p1-record-req`–
`p1-enter-view1`) and of Algorithm `execute-committed`
(`background.tex`). Each `Timing` field is a local fact about one
handler, one link, or the clients — none mentions execution latency.
The theorem `Timing.optLatency` then derives Definition 3, following the
paper's proof step by step.

The fast path is identical in the two protocols, so the layer is stated
once, over `Base`, and instantiated in `FastBFT.OptimalLatency` and
`FastBFT.SevenF.OptimalLatency`.

## Commands are pairs `(id, payload)`

Definitions 2–3 are stated over *commands*, and a command is a pair
`(id, x)` of an identifier and a payload (`model.tex`: "commands are
unique and have unique … identifiers"). A resubmission (§Resubmission,
`5f+1-upper-bound.tex`) sends the same payload under a fresh identifier,
so it is a *new* command. Hence `trace` ranges over the commands
`B.Cmd = B.Id × B.Payload` (`System.Cmd`, with instance identifiers as
`Id`), and two commands conflict when they are distinct and their
payloads conflict (`System.conflicts`). In particular a command never conflicts
with itself, while a payload may (e.g. two writes to the same key).

(Liveness, by contrast, is about payloads: a correct client's payload is
eventually executed *in some instance*, Lemma `bounded-retries`. It is
not used here.)

## A line added to Algorithm 1 (marked ⚠)

The DISC version's proof argued "Pick `y ∈ D_i` … `y` is already executed at
replica `j` at the time `x` is submitted. Thus `y ∈ D_j`." That needs
replica `j` to have `⟨Req,id',y⟩` in its `known` set. Algorithm 1 adds a
request to `known` only on *receiving* it (line `p1-record-req`), while a
replica can commit, and so execute, `id'` from `n - f` fast votes or a
forwarded commit certificate (line `p1-fast-commit-forward`) before the
request reaches it. Then `j` fast-votes `x` without `id'`, the other
correct replicas with `id'`, and the fast path for `x` may fail (e.g.
`f = 1`, `n = 6`: four matching votes out of the required five).

The fix: on committing `(id,(y,D))` with `y ≠ noop`, a replica adds
`⟨Req,id,y⟩` to `known` (`VerifyId(id,y)` makes the pair a valid
request). The field `known_of_commit` states this handler, which is line
`p1-commit-known` of Algorithm 1 in the current version of the paper; it
is missing from the DISC version.
-/

namespace FastBFT.FastPath

/-- The untimed observables of one execution that the fast-path latency
argument uses: the shared `System`, the `noop` payload, the correct
replicas, and the fast-path messages. Both `FastBFT.Protocol` and
`FastBFT.SevenF.Protocol` provide them (`Protocol.toBase`). -/
structure Base extends System where
  noop : Payload
  noop_not_conflicts : ∀ c, ¬ pconflicts noop c
  correct : Finset Replica
  hcorrect : toSystem.n - f ≤ correct.card
  /-- The client that issued request `⟨Req,id,c⟩`, i.e. that submitted
  command `(id, c)`, is correct. -/
  correctClient : Id × Payload → Prop
  fastVoteSent : Replica → Id → Payload × Set Id → Prop
  reqReceived : Replica → Id → Payload → Prop
  committedLocally : Replica → Id → Payload × Set Id → Prop
  executes : Replica → Id → Payload × Set Id → Prop
  /-- `execBefore r id id'` : `r` executed instance `id` strictly before
  instance `id'`. Not used by the latency argument; it only provides
  the execution order of the trace. -/
  execBefore : Replica → Id → Id → Prop

/-- The timed fast path of one execution of the protocol described by
`B`. Times are natural numbers; `Δ` is the post-GST message-delay bound.

Predicates whose name ends in `At … τ` and that describe *state* (what a
replica has received, committed, or whether it has entered recovery) are
cumulative: they hold at `τ` if the event happened at or before `τ`.
`fastVoteAt` and `executeAt` are *events*, at time exactly `τ`. -/
structure Timing (B : Base) where
  Δ : ℕ
  gst : ℕ
  /-- `⟨Req,id,c⟩` is first issued, by its client, at time `s`. -/
  reqSentAt : B.Id → B.Payload → ℕ → Prop
  /-- `r` has received `⟨Req,id,c⟩` by time `τ` (the request is in `r`'s
  `known` set, line `p1-record-req`). -/
  knownAt : B.Replica → B.Id → B.Payload → ℕ → Prop
  /-- `r` sends `⟨FastVote,id,v⟩` at time `τ` (line `p1-send-fastvote`). -/
  fastVoteAt : B.Replica → B.Id → B.Payload × Set B.Id → ℕ → Prop
  /-- `r` has received `s`'s `⟨FastVote,id,v⟩` by time `τ`. -/
  fvRecvAt : B.Replica → B.Replica → B.Id → B.Payload × Set B.Id → ℕ → Prop
  /-- `r` has entered some view `≥ 1` for `id` by time `τ`. -/
  inRecoveryAt : B.Replica → B.Id → ℕ → Prop
  /-- `r` has committed `(id,v)` by time `τ`. -/
  commitAt : B.Replica → B.Id → B.Payload × Set B.Id → ℕ → Prop
  /-- `r` executes the command committed as `v` for `id` at time `τ`
  (Algorithm `execute-committed`). -/
  executeAt : B.Replica → B.Id → B.Payload × Set B.Id → ℕ → Prop
  ------------------------------------------------------------------
  -- The timed events are events of the same execution as `B`.
  ------------------------------------------------------------------
  knownAt_received : ∀ {r id c τ}, knownAt r id c τ → B.reqReceived r id c
  executeAt_executes : ∀ {r id v τ}, executeAt r id v τ → B.executes r id v
  /-- A correct replica's executions happen at some time. -/
  executes_timed : ∀ {r id v}, r ∈ B.correct → B.executes r id v → ∃ τ, executeAt r id v τ
  ------------------------------------------------------------------
  -- Requests (model.tex: `VerifyId` binds an identifier to a unique
  -- payload, and identifiers cannot be crafted by replicas).
  ------------------------------------------------------------------
  /-- An identifier has one payload and one issuing time. -/
  reqSent_unique :
    ∀ {id c c' s s'}, reqSentAt id c s → reqSentAt id c' s' → c = c' ∧ s = s'
  /-- A request is received strictly after its client issued it: nobody
  can produce `⟨Req,id,·⟩` before the client does, and delivery takes
  time. -/
  known_after_sent : ∀ {r id c τ}, knownAt r id c τ → ∃ s < τ, reqSentAt id c s
  known_mono : ∀ {r id c τ τ'}, knownAt r id c τ → τ ≤ τ' → knownAt r id c τ'
  /-- A request received is received at some time. -/
  received_known : ∀ {r id c}, B.reqReceived r id c → ∃ τ, knownAt r id c τ
  /-- Clients never submit `noop` (model.tex). -/
  req_ne_noop : ∀ {id s}, ¬ reqSentAt id B.noop s
  ------------------------------------------------------------------
  -- Partial synchrony (model.tex, §2.1): after GST, messages between
  -- correct parties arrive within `Δ`.
  ------------------------------------------------------------------
  /-- Requests of correct clients reach every correct replica, within
  `Δ` after GST (eventual reliable delivery before). -/
  client_delivery :
    ∀ {c id s r}, B.correctClient (id, c) → reqSentAt id c s → r ∈ B.correct →
      knownAt r id c (max s gst + Δ)
  fastVote_delivery :
    ∀ {s id v τ r τ'}, s ∈ B.correct → fastVoteAt s id v τ → gst ≤ τ → r ∈ B.correct →
      τ + Δ ≤ τ' → fvRecvAt r s id v τ'
  ------------------------------------------------------------------
  -- Fast-path handlers of Algorithm 1.
  ------------------------------------------------------------------
  /-- Handler "receiving `⟨Req,id,x⟩`" (lines `p1-record-req`–
  `p1-send-fastvote`): a correct replica that has received the request
  and is still in view `0` has sent its fast vote for it. (If
  `fastvotes[id] ≠ ⊥` it already voted, for the same payload by
  `VerifyId`.) -/
  fastVote_of_known :
    ∀ {r id c τ}, r ∈ B.correct → knownAt r id c τ → ¬ inRecoveryAt r id τ →
      ∃ τ' ≤ τ, ∃ D, fastVoteAt r id (c, D) τ'
  /-- Line `p1-compute-deps`: a correct replica fast-votes for a request
  it has recorded, and its dependency set is exactly the instances of the
  conflicting requests it knows at that time. -/
  fastVote_deps :
    ∀ {r id c D τ}, r ∈ B.correct → fastVoteAt r id (c, D) τ →
      knownAt r id c τ ∧ ∀ id', id' ∈ D ↔ ∃ y, knownAt r id' y τ ∧ B.pconflicts y c
  /-- Lines `p1-wait-fast-path`–`p1-enter-view1`: a replica enters view
  `1` for `id` only `Δ` after receiving `n - f` fast votes for `id`, at
  least one of them from a correct replica; any later view is entered
  only after some correct replica entered view `1`. -/
  recovery_late :
    ∀ {r id τ}, r ∈ B.correct → inRecoveryAt r id τ →
      ∃ s ∈ B.correct, ∃ v τ', fastVoteAt s id v τ' ∧ τ' + Δ ≤ τ
  /-- Handler "receiving `n - f` matching `⟨FastVote,id,v⟩`" (line
  `p1-fast-commit`, enabled in every view). -/
  fast_commit :
    ∀ {r id v τ}, r ∈ B.correct →
      (∃ S : Finset B.Replica, B.n - B.f ≤ S.card ∧ ∀ s ∈ S, fvRecvAt r s id v τ) →
      commitAt r id v τ
  /-- ⚠ **Line `p1-commit-known`** (see the module doc comment): a
  correct replica that has committed a non-`noop` command for `id` has its request in
  `known`. -/
  known_of_commit :
    ∀ {r id c D τ}, r ∈ B.correct → commitAt r id (c, D) τ → c ≠ B.noop → knownAt r id c τ
  ------------------------------------------------------------------
  -- Algorithm `execute-committed`.
  ------------------------------------------------------------------
  /-- A committed instance whose dependencies, other than itself, have
  all been executed is executed right away. (Line `p1-compute-deps`
  puts `id` in its own dependency set when its payload conflicts with
  itself; such a self-loop is a one-element strongly connected component
  and does not delay execution.) -/
  execute_ready :
    ∀ {r id v τ}, r ∈ B.correct → commitAt r id v τ →
      (∀ id' ∈ v.2, id' ≠ id → ∃ τ' ≤ τ, ∃ v', executeAt r id' v' τ') →
      ∃ τ' ≤ τ, executeAt r id v τ'
  /-- Only committed instances are executed. -/
  executed_committed :
    ∀ {r id v τ}, executeAt r id v τ → commitAt r id v τ
  /-- An instance is executed at most once by a correct replica: the
  guard `id ∉ executed` of Algorithm `execute-committed`. -/
  execute_once :
    ∀ {r id v v' τ τ'}, r ∈ B.correct → executeAt r id v τ → executeAt r id v' τ' → τ = τ'

namespace Timing

variable {B : Base} (T : Timing B)

/-- The observables of the timed execution, as a `FastBFT.Trace`. A
command `(id, c)` is submitted at `t` if its request is issued at `t`;
it is executed when instance `id` is executed with payload `c`, unless
`c` is `noop` (executing `noop` does nothing, and no client submits it).
`r` executes `c` before `d` if it executes `c` and, in case it also
executes `d`, executes instance `c.1` strictly before instance `d.1`. -/
def trace : Trace B.toSystem where
  correct r := r ∈ B.correct
  correctClient := B.correctClient
  submittedAt c t := T.reqSentAt c.1 c.2 t
  executesAt r c τ := c.2 ≠ B.noop ∧ ∃ D, T.executeAt r c.1 (c.2, D) τ
  execBefore r c d := (c.2 ≠ B.noop ∧ ∃ τ D, T.executeAt r c.1 (c.2, D) τ) ∧
    ((d.2 ≠ B.noop ∧ ∃ τ D, T.executeAt r d.1 (d.2, D) τ) → B.execBefore r c.1 d.1)

/-- Every fast vote of a correct replica for `id` is sent strictly after
the request for `id` is issued. -/
theorem fastVote_after {id x t} (hreq : T.reqSentAt id x t)
    {s v τ} (hs : s ∈ B.correct) (hfv : T.fastVoteAt s id v τ) : t < τ := by
  obtain ⟨c, D⟩ := v
  obtain ⟨hk, -⟩ := T.fastVote_deps hs hfv
  obtain ⟨s0, hs0, hreq'⟩ := T.known_after_sent hk
  obtain ⟨-, rfl⟩ := T.reqSent_unique hreq hreq'
  exact hs0

/-- First step of the paper's proof: after GST, every correct replica
sends its fast vote for a correctly submitted request in `(t, t + Δ]`.
It cannot have entered recovery by then, as that takes `Δ` after a
correct fast vote, itself after `t`. -/
theorem early_fastVote {id x t} (hgst : T.gst ≤ t) (hcc : B.correctClient (id, x))
    (hreq : T.reqSentAt id x t) {i} (hi : i ∈ B.correct) :
    ∃ τ D, t < τ ∧ τ ≤ t + T.Δ ∧ T.fastVoteAt i id (x, D) τ := by
  have hk := T.client_delivery hcc hreq hi
  rw [max_eq_left hgst] at hk
  have hnr : ¬ T.inRecoveryAt i id (t + T.Δ) := by
    intro hrec
    obtain ⟨s, hs, v, τ', hfv, hle⟩ := T.recovery_late hi hrec
    have := T.fastVote_after hreq hs hfv
    omega
  obtain ⟨τ, hτ, D, hfv⟩ := T.fastVote_of_known hi hk hnr
  exact ⟨τ, D, T.fastVote_after hreq hi hfv, hτ, hfv⟩

/-- Second step of the paper's proof: if every other conflicting request
known early enough precedes `x`, all correct replicas fast-vote the same
dependency set for `x`. A dependency `id'` of `i` is either `x`'s own
instance (when `x`'s payload conflicts with itself), which `j` knows as
well, or a command executed at `j` before `x` was submitted, which `j`
then knows by `known_of_commit`. -/
theorem deps_subset {id x t} (hx : T.reqSentAt id x t)
    (hB : ∀ i ∈ B.correct, ∀ τ ≤ t + T.Δ, ∀ id' y,
      T.knownAt i id' y τ → id' ≠ id → B.pconflicts y x → T.trace.Precedes (id', y) (id, x))
    {i j τi τj Di Dj} (hi : i ∈ B.correct) (hj : j ∈ B.correct)
    (hτi : τi ≤ t + T.Δ) (hτj : t < τj)
    (hfi : T.fastVoteAt i id (x, Di) τi) (hfj : T.fastVoteAt j id (x, Dj) τj) :
    Di ⊆ Dj := by
  intro id' hid'
  obtain ⟨-, hDi⟩ := T.fastVote_deps hi hfi
  obtain ⟨hkx, hDj⟩ := T.fastVote_deps hj hfj
  obtain ⟨y, hky, hyx⟩ := (hDi id').mp hid'
  by_cases hne : id' = id
  · subst hne
    obtain ⟨s, -, hreqy⟩ := T.known_after_sent hky
    obtain ⟨rfl, -⟩ := T.reqSent_unique hx hreqy
    exact (hDj id').mpr ⟨x, hkx, hyx⟩
  · obtain ⟨τ'', hτ'', -, D'', hex⟩ := hB i hi τi hτi id' y hky hne hyx t hx j hj
    have hyne : y ≠ B.noop := fun h => B.noop_not_conflicts x (h ▸ hyx)
    have hkj : T.knownAt j id' y τj :=
      T.known_mono (T.known_of_commit hj (T.executed_committed hex) hyne) (by omega)
    exact (hDj id').mpr ⟨y, hkj, hyx⟩

/-- **Integrity (at most once).** A correct replica executes each
command `(id, x)` at most once. -/
theorem atMostOnce : T.trace.AtMostOnce := by
  rintro r ⟨id, x⟩ τ τ' hr ⟨-, D, h⟩ ⟨-, D', h'⟩
  exact T.execute_once hr h h'

/-- **Theorem (Optimal Execution Latency).** Every execution of the fast
path satisfies Definition 3. -/
theorem optLatency : T.trace.OptLatency T.Δ T.gst := by
  rintro ⟨id, x⟩ t hgst hcc hreq hcf r hr
  change T.reqSentAt id x t at hreq
  change r ∈ B.correct at hr
  by_cases hA : ∃ i ∈ B.correct, ∃ τ ≤ t + T.Δ, ∃ id' y,
      T.knownAt i id' y τ ∧ id' ≠ id ∧ B.pconflicts y x ∧ ¬ T.trace.Precedes (id', y) (id, x)
  · -- Some correct replica knows, by `t + Δ`, another conflicting
    -- command `(id', y)` that does not precede `(id, x)`. By
    -- conflict-freedom `(id, x)` precedes it, so every correct replica
    -- executed `(id, x)` before `(id', y)` was issued, before `t + Δ`.
    obtain ⟨i, -, τ, hτ, id', y, hk, hne, hyx, hnp⟩ := hA
    obtain ⟨s, hs, hreqy⟩ := T.known_after_sent hk
    have hxy : T.trace.Precedes (id, x) (id', y) := by
      by_contra hnxy
      exact hcf (id', y) s hreqy ⟨hnxy, hnp⟩ ⟨fun h => hne (congrArg Prod.fst h).symm, B.pconflicts_symm hyx⟩
    obtain ⟨τ'', hτ'', hex⟩ := hxy s hreqy r hr
    exact ⟨τ'', by omega, hex⟩
  · -- Otherwise every such command precedes `(id, x)`: all correct
    -- replicas vote the same `(x, D)` by `t + Δ`, `r` receives these
    -- `n - f` votes by `t + 2Δ` and commits, and `D` (but `id` itself)
    -- is already executed at `r`.
    push Not at hA
    obtain ⟨τr, Dr, hτr0, hτr1, hfr⟩ := T.early_fastVote hgst hcc hreq hr
    have hrecv : ∀ s ∈ B.correct, T.fvRecvAt r s id (x, Dr) (t + 2 * T.Δ) := by
      intro s hs
      obtain ⟨τs, Ds, hτs0, hτs1, hfs⟩ := T.early_fastVote hgst hcc hreq hs
      have hD : Ds = Dr := Set.Subset.antisymm
        (T.deps_subset hreq hA hs hr hτs1 hτr0 hfs hfr)
        (T.deps_subset hreq hA hr hs hτr1 hτs0 hfr hfs)
      subst hD
      exact T.fastVote_delivery hs hfs (by omega) hr (by omega)
    have hcommit : T.commitAt r id (x, Dr) (t + 2 * T.Δ) :=
      T.fast_commit hr ⟨B.correct, B.hcorrect, hrecv⟩
    have hdeps : ∀ id' ∈ (x, Dr).2, id' ≠ id →
        ∃ τ' ≤ t + 2 * T.Δ, ∃ v', T.executeAt r id' v' τ' := by
      intro id' hid' hne
      obtain ⟨-, hDr⟩ := T.fastVote_deps hr hfr
      obtain ⟨y, hky, hyx⟩ := (hDr id').mp hid'
      obtain ⟨τ'', hτ'', -, D'', hex⟩ := hA r hr τr hτr1 id' y hky hne hyx t hreq r hr
      exact ⟨τ'', by omega, _, hex⟩
    obtain ⟨τ', hτ', hex⟩ := T.execute_ready hr hcommit hdeps
    exact ⟨τ', hτ', fun h => T.req_ne_noop (show T.reqSentAt id B.noop t from (show x = B.noop from h) ▸ hreq), Dr, hex⟩

end Timing

end FastBFT.FastPath
