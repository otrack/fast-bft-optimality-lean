import Mathlib

/-!
# Model and definitions (`model.tex`)

This file states, *once*, the model and definitions of `model.tex`
shared by all three results:

1. the **system** (`System`): replicas, the failure bound `f`, and the
   state machine's commands and their conflicts;
2. the **trace** of an execution (`Trace`) and its well-formedness
   (`Trace.Sequential`);
3. the **properties**, each a predicate on a trace: Definition 1 (BFT
   SMR: Safety, Liveness, External Validity) and Definitions 2–3
   (conflict-freedom, optimal execution latency);
4. the **specifications**, bundles of properties: `BFTSMR`
   (Definition 1), `FastBFTSMR` (Definition 4), and
   `WeakFastBFTSMR`, the weakening of Definition 4 that the lower
   bound assumes.

The same definitions are

* **proved** by the upper-bound protocols (`FastBFT.fast_bft_smr`
  and its `SevenF` counterpart), and
* **assumed** by the lower bound (`FastBFT.LowerBound.Protocol`), where
  every execution of the unknown protocol satisfies
  `WeakFastBFTSMR`.

## The system

A `System` fixes what every protocol of the paper shares (`model.tex`,
§2): the replicas, the failure bound `f`, and the state machine's
commands. A *command* is a pair `(id, payload)` (`System.Cmd`;
`model.tex`: "commands are unique and have unique … identifiers"). A
client that resubmits a payload after its instance committed `noop`
issues a *new* command with the same payload. Hence Safety, External
Validity, at most once and latency are stated over commands, while the
submission half of Liveness is over payloads.

The state machine gives a conflict relation `pconflicts` on *payloads*
(symmetric, not necessarily irreflexive: two writes to the same key
conflict). Two *commands* conflict when they are distinct and their
payloads conflict (`System.conflicts`), so a command never conflicts
with itself.

Every protocol model extends `System`: the upper-bound protocols
(`FastBFT.Protocol`, `FastBFT.SevenF.Protocol`, and their fast path
`FastBFT.FastPath.Base`), with instance identifiers as `Id`, and the
lower bound's unknown protocol (`FastBFT.LowerBound.Protocol`), with
`Id` and `Payload` abstract.

## Time

Time is `ℕ`, in ticks. `Δ` and `gst` are parameters, measured in ticks:
both the upper bounds and the lower bound hold for every `Δ`.
-/

namespace FastBFT

/-! ## 1. The system: replicas, commands and conflicts -/

/-- A **command**: a pair `(id, payload)` of an identifier and a
payload. -/
abbrev Command (Id Payload : Type) := Id × Payload

/-- The identifier of a command. -/
abbrev Command.id {Id Payload : Type} (c : Command Id Payload) : Id := c.1

/-- The payload of a command. -/
abbrev Command.payload {Id Payload : Type} (c : Command Id Payload) : Payload := c.2

/-- The system shared by every protocol of the paper (`model.tex`, §2):
replicas, the failure bound, and the state machine's commands. -/
structure System where
  /-- The replicas; `n = Fintype.card Replica` (`System.n`). -/
  Replica : Type
  [replicaFintype : Fintype Replica]
  [replicaDecEq : DecidableEq Replica]
  /-- The maximal number of Byzantine replicas. -/
  f : ℕ
  /-- Command identifiers. -/
  Id : Type
  /-- Command payloads: what a client asks the state machine to do. -/
  Payload : Type
  /-- Conflicts between payloads (`x ⋈ y` in `model.tex`). Not assumed
  irreflexive: two writes to the same key conflict. -/
  pconflicts : Payload → Payload → Prop
  pconflicts_symm : ∀ {p q}, pconflicts p q → pconflicts q p

attribute [instance] System.replicaFintype System.replicaDecEq

namespace System

variable (S : System)

/-- The number of replicas. -/
abbrev n : ℕ := Fintype.card S.Replica

/-- The commands: pairs `(id, payload)`. -/
abbrev Cmd : Type := Command S.Id S.Payload

/-- **Conflicts between commands**: two distinct commands conflict when
their payloads conflict. -/
def conflicts (c d : S.Cmd) : Prop :=
  c ≠ d ∧ S.pconflicts c.payload d.payload

variable {S}

theorem conflicts_symm {c d : S.Cmd} (h : S.conflicts c d) : S.conflicts d c :=
  ⟨Ne.symm h.1, S.pconflicts_symm h.2⟩

/-- A command never conflicts with itself (its payload may). -/
theorem conflicts_irrefl (c : S.Cmd) : ¬ S.conflicts c c :=
  fun h => h.1 rfl

end System

/-! ## 2. Traces -/

/-- The observables of one execution of a system `S`.

* `correct r` : replica `r` is correct;
* `correctClient c` : the client submitting `c` is correct;
* `submittedAt c t` : some client (correct or not) submits `c` at time
  `t`;
* `executesAt r c τ` : replica `r` executes `c` at time `τ`;
* `execBefore r c d` (`c <_r d`) : the event "`r` executes `c`" occurs,
  and no event "`r` executes `d`" precedes it — `r` executes `d` later,
  or never. A primitive rather than a comparison of times: a replica
  executes commands one at a time, but several of them may share a time
  (`Sequential` relates the two). -/
structure Trace (S : System) where
  correct : S.Replica → Prop
  correctClient : S.Cmd → Prop
  submittedAt : S.Cmd → ℕ → Prop
  executesAt : S.Replica → S.Cmd → ℕ → Prop
  execBefore : S.Replica → S.Cmd → S.Cmd → Prop

namespace Trace

variable {S : System} (T : Trace S)

/-- **Sequential execution.** A replica executes commands one at a
time: `execBefore` is that sequence, extended to never-executed
commands, and times are a coarse clock on it. These are facts about what
a trace is, not guarantees of a protocol. -/
structure Sequential : Prop where
  /-- `r` executes `c` before `d` only if it executes `c`. -/
  executed : ∀ {r c d}, T.execBefore r c d → ∃ τ, T.executesAt r c τ
  /-- A command executed is executed before any command never executed. -/
  of_never : ∀ {r c d τ}, T.executesAt r c τ → (∀ τ', ¬ T.executesAt r d τ') →
    T.execBefore r c d
  /-- Commands executed earlier are executed before. -/
  of_lt : ∀ {r c d τ₁ τ₂}, T.executesAt r c τ₁ → T.executesAt r d τ₂ → τ₁ < τ₂ →
    T.execBefore r c d
  /-- A command executed before another is not executed later. -/
  le : ∀ {r c d τ₁ τ₂}, T.execBefore r c d → T.executesAt r c τ₁ → T.executesAt r d τ₂ →
    τ₁ ≤ τ₂
  /-- A correct replica orders any two distinct commands it executes. -/
  total : ∀ {r c d τ₁ τ₂}, T.correct r → T.executesAt r c τ₁ → T.executesAt r d τ₂ →
    c ≠ d → T.execBefore r c d ∨ T.execBefore r d c

/-! ## 3. Properties: Definition 1 (BFT SMR) -/

/-- The execution order of the correct replicas, restricted to
conflicting commands: `⋃_{r correct} <_r` on conflicting pairs. -/
def Order (c d : S.Cmd) : Prop :=
  ∃ r, T.correct r ∧ T.execBefore r c d ∧ S.conflicts c d

/-- **Safety.** "Correct replicas execute conflicting commands in the
same order": the union over correct replicas of their execution orders
on conflicting commands is acyclic, i.e. there is one order on
conflicting commands that every correct replica follows. This is the
paper's Safety.

Since `c <_r d` also holds when `r` never executes `d`, it rules out one
correct replica executing only `c` and another only `d`, and cycles
`c₁ <_{r₁} c₂ <_{r₂} c₃ <_{r₃} c₁` in which no replica executes all
three. -/
def Safety : Prop :=
  ∀ c, ¬ Relation.TransGen T.Order c c

/-- Safety, two-replica case: two correct replicas do not order two
conflicting commands in opposite ways. -/
theorem Safety.not_opposite {T : Trace S} (h : T.Safety)
    {r r' c d} (hr : T.correct r) (hr' : T.correct r') (hcd : S.conflicts c d)
    (h1 : T.execBefore r c d) (h2 : T.execBefore r' d c) : False :=
  h c (Relation.TransGen.tail (Relation.TransGen.single ⟨r, hr, h1, hcd⟩)
    ⟨r', hr', h2, System.conflicts_symm hcd⟩)

/-- **Pairwise Safety**: two correct replicas that both execute two
conflicting commands do not order them in opposite ways. This is not
the paper's Safety but a strictly weaker property, implied by it
(`Safety.pairwise`). It is all the lower-bound proof uses, so the lower
bound assumes only this and thereby covers more protocols. -/
def PairwiseSafety : Prop :=
  ∀ r r' c d, T.correct r → T.correct r' → S.conflicts c d →
    (∃ τ, T.executesAt r c τ) → (∃ τ, T.executesAt r d τ) →
    (∃ τ, T.executesAt r' c τ) → (∃ τ, T.executesAt r' d τ) →
    T.execBefore r c d → ¬ T.execBefore r' d c

/-- Safety implies Pairwise Safety. -/
theorem Safety.pairwise {T : Trace S} (h : T.Safety) : T.PairwiseSafety :=
  fun _ _ _ _ hr hr' hcd _ _ _ _ h1 h2 => h.not_opposite hr hr' hcd h1 h2

/-- Finitely many commands are submitted: the premise of Liveness
(`model.tex`: "In an execution with a finite number of submitted
commands, …"). -/
def FinitelySubmitted : Prop :=
  {c | ∃ t, T.submittedAt c t}.Finite

/-- **Liveness (relay).** In an execution with finitely many submitted
commands, a command executed by a correct replica is eventually executed
by every correct replica. -/
def LivenessRelay : Prop :=
  T.FinitelySubmitted → ∀ r c τ, T.correct r → T.executesAt r c τ →
    ∀ r', T.correct r' → ∃ τ', T.executesAt r' c τ'

/-- **Liveness (submission).** In an execution with finitely many
submitted commands, if a correct client submits a command, every correct
replica eventually executes *some* command with the same payload: the
submitted command or a resubmission of its payload. This is the paper's
statement: there a command is its payload, and a correct client whose
instance commits `noop` submits the same command under a new identifier
(`5f+1-upper-bound-proofs.tex`, proof of Lemma `bounded-retries`); here
a command is a pair `(id, payload)`, one per submission. -/
def LivenessSubmit : Prop :=
  T.FinitelySubmitted → ∀ c t, T.correctClient c → T.submittedAt c t →
    ∀ r, T.correct r → ∃ c' τ, c'.payload = c.payload ∧ T.executesAt r c' τ

/-- External validity, first half (*no creation*): every command
executed by a correct replica was submitted by some client. -/
def NoCreation : Prop :=
  ∀ r c τ, T.correct r → T.executesAt r c τ → ∃ t, T.submittedAt c t

/-- External validity, second half (*at most once*): a correct replica
executes each command at most once. -/
def AtMostOnce : Prop :=
  ∀ r c τ τ', T.correct r → T.executesAt r c τ → T.executesAt r c τ' → τ = τ'

/-- **External validity.** "Every command executed by a correct replica
was submitted by some client, and is executed at most once by that
replica." The pair is what the broadcast literature calls *Integrity*. -/
def ExtValidity : Prop :=
  T.NoCreation ∧ T.AtMostOnce

/-! ## 3. Properties: Definitions 2–3 (conflict-freedom, optimal execution latency)

> **Definition 2 (Conflict-freedom).** A command `c` *precedes* a command
> `c'` in an execution if, at the time `c'` is submitted by a client, all
> correct replicas have already executed `c`. Commands `c` and `c'` are
> *concurrent* if neither precedes the other. A command `c` is
> *conflict-free* if it does not conflict with any concurrent command.
>
> **Definition 3 (Optimal execution latency).** After GST, if a correct
> client submits a valid conflict-free command `x` at time `t`, then every
> correct replica executes `x` by time `t + 2Δ`.

*Validity* of a command (the "valid" in Definition 3) is not modelled:
`submittedAt` ranges over the valid commands only. -/

/-- Definition 2: `c` precedes `d` if, whenever `d` is submitted, every
correct replica has already (strictly earlier) executed `c`. -/
def Precedes (c d : S.Cmd) : Prop :=
  ∀ t', T.submittedAt d t' → ∀ r, T.correct r → ∃ τ < t', T.executesAt r c τ

/-- Definition 2: neither command precedes the other. -/
def Concurrent (c d : S.Cmd) : Prop :=
  ¬ T.Precedes c d ∧ ¬ T.Precedes d c

/-- Definition 2: `c` conflicts with no concurrent submitted command. -/
def ConflictFree (c : S.Cmd) : Prop :=
  ∀ d t', T.submittedAt d t' → T.Concurrent c d → ¬ S.conflicts c d

/-- **Definition 3 (Optimal execution latency).** -/
def OptLatency (Δ gst : ℕ) : Prop :=
  ∀ x t, gst ≤ t → T.correctClient x → T.submittedAt x t → T.ConflictFree x →
    ∀ r, T.correct r → ∃ τ ≤ t + 2 * Δ, T.executesAt r x τ

/-- `x` is submitted *solo*: it is the only command submitted in the
execution (by any client). -/
def Solo (x : S.Cmd) : Prop :=
  ∀ y t', T.submittedAt y t' → y = x

/-- **Optimal solo execution latency.** Definition 3 restricted to a
contention-free execution, where `x` is the only submitted command. This
is the only instance of Definition 3 the lower bound uses (worlds `σ₁`
and `σ₅`: "submits `x` at time `0` and no other command is
submitted"). -/
def OptSoloLatency (Δ gst : ℕ) : Prop :=
  ∀ x t, gst ≤ t → T.correctClient x → T.submittedAt x t → T.Solo x →
    ∀ r, T.correct r → ∃ τ ≤ t + 2 * Δ, T.executesAt r x τ

/-- A solo command is conflict-free: the only submitted command it could
be concurrent with is itself, and a command does not conflict with
itself. -/
theorem conflictFree_of_solo {x : S.Cmd} (h : T.Solo x) :
    T.ConflictFree x := by
  intro d t' hsub _ hconf
  obtain rfl := h d t' hsub
  exact System.conflicts_irrefl _ hconf

/-- Definition 3 implies its solo special case. So any protocol meeting
Definition 3 meets `OptSoloLatency`, the latency the lower bound
assumes. -/
theorem optSoloLatency_of_optLatency {Δ gst : ℕ}
    (h : T.OptLatency Δ gst) : T.OptSoloLatency Δ gst :=
  fun x t hg hc hs hsolo r hr =>
    h x t hg hc hs (T.conflictFree_of_solo hsolo) r hr

/-! ## 4. Specifications

The paper's two definitions of a protocol, as bundles of the properties
above (Definition 4 is `model.tex`'s "Fast BFT SMR"), and the
weakening of the second that the lower bound assumes. -/

/-- **Definition 1 (BFT SMR)** (`def:generalized-leaderless-smr`):
Safety, Liveness (both halves) and External Validity. -/
structure BFTSMR : Prop where
  safety : T.Safety
  liveness_relay : T.LivenessRelay
  liveness_submit : T.LivenessSubmit
  ext_validity : T.ExtValidity

/-- **Definition 4 (Fast BFT SMR)**: BFT SMR with optimal execution
latency. -/
structure FastBFTSMR (Δ gst : ℕ) : Prop extends T.BFTSMR where
  opt_latency : T.OptLatency Δ gst

/-- **What the lower bound assumes**: Fast BFT SMR weakened in the
three places its proof does not need, so that the lower bound covers
more protocols: instead of Safety, the weaker `PairwiseSafety` (only
for pairs of correct replicas that execute both commands); External
Validity without its at-most-once half (`NoCreation`); and optimal
execution latency only for a command submitted solo (`OptSoloLatency`). Implied by
`FastBFTSMR` (`FastBFTSMR.weak`). -/
structure WeakFastBFTSMR (Δ gst : ℕ) : Prop where
  safety : T.PairwiseSafety
  liveness_relay : T.LivenessRelay
  liveness_submit : T.LivenessSubmit
  no_creation : T.NoCreation
  opt_solo_latency : T.OptSoloLatency Δ gst

/-- Fast BFT SMR implies what the lower bound assumes: the lower
bound applies to every protocol meeting Definition 4. -/
theorem FastBFTSMR.weak {T : Trace S} {Δ gst : ℕ} (h : T.FastBFTSMR Δ gst) :
    T.WeakFastBFTSMR Δ gst :=
  ⟨h.safety.pairwise, h.liveness_relay, h.liveness_submit, h.ext_validity.1,
    T.optSoloLatency_of_optLatency h.opt_latency⟩

end Trace

end FastBFT
