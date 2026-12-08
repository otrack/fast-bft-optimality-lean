import FastBFT.FastPath

/-!
# From protocol guarantees to Definition 4 (`FastBFTSMR`)

`FastPath.Timing.trace` turns one timed execution into a
`FastBFT.Trace`. This file shows that this trace satisfies
**Definition 4** of `FastBFT.Model` (`Trace.FastBFTSMR`): Safety,
both halves of Liveness, External Validity (both halves), and Optimal
Execution Latency.

The argument is the same for both protocols, so it is stated once, over
`Guarantees`: the facts about instances that the protocol-specific
theorems establish (`FastBFT.Specification`, `FastBFT.SevenF.Specification`):

* `exec_agree` — Invariant 1 (agreement on an instance's value);
* `order_agree` — the two-replica argument of the proof of Theorem
  `safety` (two correct replicas agree on the execution order of
  conflicting instances they both execute);
* `order_trans`, `order_irrefl` — a replica executes in a sequence;
* `relay`, `submit` — Theorem `liveness` (`submit` for requests of
  correct clients);
* `requested` — a committed non-`noop` payload was requested, for that
  instance, from a correct replica.

**Safety** (acyclicity of the union of the correct replicas' orders on
conflicting commands, the paper's Safety) follows from this two-replica
agreement and liveness: every
command on a cycle is executed by a correct replica, hence (`relay`) by
every correct replica, so `order_agree` moves every edge of the cycle to
a single correct replica, whose order is a strict order.
-/

namespace FastBFT.FastPath

/-- What the instance-level theorems of a protocol give (see the module
doc comment). -/
structure Guarantees (B : Base) : Prop where
  exec_agree :
    ∀ {r r' id v v'}, B.executes r id v → B.executes r' id v' → v = v'
  order_agree :
    ∀ {id id' x y D D' r1 r2}, id ≠ id' → B.pconflicts x y →
      r1 ∈ B.correct → r2 ∈ B.correct →
      B.executes r1 id (x, D) → B.executes r1 id' (y, D') →
      B.executes r2 id (x, D) → B.executes r2 id' (y, D') →
      (B.execBefore r1 id id' ↔ B.execBefore r2 id id')
  order_trans :
    ∀ {r i j k}, r ∈ B.correct → B.execBefore r i j → B.execBefore r j k → B.execBefore r i k
  order_irrefl : ∀ {r i}, ¬ B.execBefore r i i
  relay :
    ∀ {r id x D}, x ≠ B.noop → B.executes r id (x, D) →
      ∀ {r'}, r' ∈ B.correct → B.executes r' id (x, D)
  submit :
    ∀ {r id c}, B.correctClient (id, c) → r ∈ B.correct → B.reqReceived r id c → c ≠ B.noop →
      ∃ id' D, ∀ {r'}, r' ∈ B.correct → B.executes r' id' (c, D)
  requested :
    ∀ {r id x D}, r ∈ B.correct → B.executes r id (x, D) → x ≠ B.noop →
      ∃ r', r' ∈ B.correct ∧ B.reqReceived r' id x

namespace Timing

variable {B : Base} (T : Timing B) (G : Guarantees B)
include G

/-- A command on the trace executed by a correct replica is executed, with
the same dependencies, by every correct replica. -/
theorem relay_trace {r : B.Replica} {c : B.Cmd} {τ : ℕ} (hc : T.trace.executesAt r c τ) :
    ∃ D, ∀ {r'}, r' ∈ B.correct → B.executes r' c.1 (c.2, D) := by
  obtain ⟨hne, D, h⟩ := hc
  exact ⟨D, G.relay hne (T.executeAt_executes h)⟩

omit G in
/-- The source of an `Order` edge is executed by a correct replica. -/
theorem order_source {a b : B.Cmd} (h : T.trace.Order a b) :
    ∃ r τ, r ∈ B.correct ∧ T.trace.executesAt r a τ := by
  obtain ⟨r, hr, ⟨⟨hne, τ, D, hex⟩, -⟩, -⟩ := h
  exact ⟨r, τ, hr, hne, D, hex⟩

/-- Every chain of `Order` edges ending at an executed command is a chain
of `r₀`'s execution order, for any correct `r₀`. -/
theorem order_chain {r₀ : B.Replica} (hr₀ : r₀ ∈ B.correct) {a b : B.Cmd}
    (h : Relation.TransGen T.trace.Order a b)
    (hb : ∃ r τ, r ∈ B.correct ∧ T.trace.executesAt r b τ) :
    Relation.TransGen (B.execBefore r₀) a.1 b.1 := by
  -- One edge `a → b` with both ends executed.
  have edge : ∀ {a b}, T.trace.Order a b → (∃ r τ, r ∈ B.correct ∧ T.trace.executesAt r b τ) →
      B.execBefore r₀ a.1 b.1 := by
    intro a b hab hb
    obtain ⟨r, hr, ⟨⟨hane, τa, Da, hexa⟩, hb_imp⟩, hconf⟩ := hab
    obtain ⟨r', τb, hr', hbex⟩ := hb
    obtain ⟨Db, hDb⟩ := relay_trace T G hbex
    have hDa : ∀ {r'}, r' ∈ B.correct → B.executes r' a.1 (a.2, Da) :=
      fun h => G.relay hane (T.executeAt_executes hexa) h
    -- `r` executes `b`, so it orders `a` before `b`.
    obtain ⟨τb', hτb'⟩ := T.executes_timed hr (hDb hr)
    have hrab : B.execBefore r a.1 b.1 := hb_imp ⟨hbex.1, τb', Db, hτb'⟩
    -- `a` and `b` are distinct instances.
    have hid : a.1 ≠ b.1 := by
      intro heq
      have hv := G.exec_agree (hDa hr) (heq ▸ hDb hr)
      apply hconf.1
      exact Prod.ext heq (Prod.mk.inj hv).1
    exact (G.order_agree hid hconf.2 hr hr₀ (hDa hr) (hDb hr) (hDa hr₀) (hDb hr₀)).mp hrab
  induction h using Relation.TransGen.head_induction_on with
  | single hab => exact .single (edge hab hb)
  | head hab hrest ih =>
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp hrest
    obtain ⟨r, τ, hr, hex⟩ := order_source T hc
    exact .head (edge hab ⟨r, τ, hr, hex⟩) ih

/-- **Safety.** -/
theorem safety : T.trace.Safety := by
  intro c hc
  obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.mp hc
  obtain ⟨r₀, τ, hr₀, hex⟩ := order_source T hd
  have hcyc := order_chain T G hr₀ hc ⟨r₀, τ, hr₀, hex⟩
  have htrans : ∀ {i j}, Relation.TransGen (B.execBefore r₀) i j → B.execBefore r₀ i j := by
    intro i j h
    induction h with
    | single h => exact h
    | tail _ h ih => exact G.order_trans hr₀ ih h
  exact G.order_irrefl (htrans hcyc)

/-- **Liveness (relay).** -/
theorem livenessRelay : T.trace.LivenessRelay := by
  intro _ r c τ _ hc r' hr'
  obtain ⟨D, hD⟩ := relay_trace T G hc
  obtain ⟨τ', h'⟩ := T.executes_timed hr' (hD hr')
  exact ⟨τ', hc.1, D, h'⟩

/-- **Liveness (submission).** -/
theorem livenessSubmit : T.trace.LivenessSubmit := by
  rintro _ ⟨id, c⟩ t hcc hsub r hr
  have hne : c ≠ B.noop := fun h => T.req_ne_noop (h ▸ hsub : T.reqSentAt id B.noop t)
  have hrecv := T.knownAt_received (T.client_delivery hcc hsub hr)
  obtain ⟨id', D, hall⟩ := G.submit hcc hr hrecv hne
  obtain ⟨τ, hτ⟩ := T.executes_timed hr (hall hr)
  exact ⟨(id', c), τ, rfl, hne, D, hτ⟩

/-- External validity, first half (no creation). -/
theorem noCreation : T.trace.NoCreation := by
  rintro r ⟨id, x⟩ τ hr ⟨hne, D, hex⟩
  obtain ⟨r', hr', hreq⟩ := G.requested hr (T.executeAt_executes hex) hne
  obtain ⟨τ', hk⟩ := T.received_known hreq
  obtain ⟨s, -, hs⟩ := T.known_after_sent hk
  exact ⟨s, hs⟩

/-- **External validity** (Theorem `external-validity`): no creation,
and at most once (`Timing.atMostOnce`). -/
theorem extValidity : T.trace.ExtValidity :=
  ⟨noCreation T G, T.atMostOnce⟩

/-- **Definition 4 (Fast BFT SMR)** for the timed trace. -/
theorem fastBFTSMR : T.trace.FastBFTSMR T.Δ T.gst where
  safety := safety T G
  liveness_relay := livenessRelay T G
  liveness_submit := livenessSubmit T G
  ext_validity := extValidity T G
  opt_latency := T.optLatency

end Timing

end FastBFT.FastPath
