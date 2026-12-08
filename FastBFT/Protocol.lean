import FastBFT.QuorumBasics
import FastBFT.Model

/-!
# The `n ≥ 5f+1` protocol: axiomatic model

This file sets up an *axiomatic* model of the Fast BFT SMR
protocol of Algorithm 1–2 (`5f+1-upper-bound.tex`), at the level of
abstraction used by the paper's own safety proofs
(`5f+1-upper-bound-proofs.tex`, §Safety). Rather than modelling the
full operational semantics (local replica state machines, a global
message soup, an explicit step relation), we take as *hypotheses* the
structural facts about sent messages that the paper's proof text
establishes informally from the pseudocode (e.g. "a correct replica
sends at most one `FastVote` per instance", "a valid `Status` message
contains at most one `FastVote` entry", "a correct replica's `Status`
truthfully reports its own prior fast vote"). This mirrors exactly how
the paper's own Lemma/Theorem proofs proceed: they never re-derive
these facts from the pseudocode, they simply use them.

Every field below is annotated with a pointer to the paragraph(s) of
`5f+1-upper-bound-proofs.tex` (§Safety, before Lemma 25) it formalizes.

We fix a single execution and reason about a *global* view of "which
messages were sent"; `sent... ` predicates are simply `Prop`-valued
relations recording that some (correct or Byzantine) replica produced
a message of the given shape at some point in the execution. Byzantine
replicas are unconstrained except by these predicates being whatever
they are; all axioms below apply either unconditionally (message
*format* validity, enforced by every honest receiver regardless of the
sender) or are restricted to `r ∈ correct` (behavioural constraints,
which only bind replicas that follow the protocol).

## The system

`Protocol` extends the shared `System` (`FastBFT.Model`): replicas, the
failure bound `f`, `n = System.n`, identifiers `Id` (here the instance
identifiers, one per command), payloads `Payload` and their conflict
relation `pconflicts`. A command is a pair `(id, payload)`
(`System.Cmd`). `Protocol` adds what is specific to this protocol: the
rank order on instances, the `noop` payload, the resilience bound
`n ≥ 5f+1`, the correct replicas of the execution, and the message
relations.
-/

namespace FastBFT

/-- The value carried by a `FastVote`, `Vote`, or `Propose` message for
a given instance: a command payload together with a dependency set
(a set of *other* instance identifiers). We use `Set Id` rather
than `Finset Id` for dependency sets since finiteness of `D` plays
no role in any safety argument (only liveness, where it is handled
separately). -/
abbrev Val (Payload Id : Type) := Payload × Set Id

namespace Val

variable {Payload Id : Type}

/-- Command payload component. -/
def cmd (v : Val Payload Id) : Payload := v.1

/-- Dependency-set component. -/
def deps (v : Val Payload Id) : Set Id := v.2

end Val

/-- An axiomatic model of one execution of the `n ≥ 5f+1` protocol,
restricted to the facts used in the safety proofs. -/
structure Protocol extends System where
  --------------------------------------------------------------------
  -- The system (`FastBFT.System`, `Model.lean`): `Replica`, `f`, `Id`
  -- (here: instance identifiers), `Payload` (command payloads) and the
  -- conflict relation `pconflicts` on payloads; `n` is `System.n`.
  --------------------------------------------------------------------
  /-- Instance identifiers (`Id`) carry the fixed
  total "rank" order on instances used by the recovery path to decide
  which lower-ranked instances a coordinator may wait for
  (protocol-overview.tex, "Key idea"). -/
  [instIdLT : LinearOrder Id]
  /-- The distinguished `noop` payload, conflicting with nothing
  (model.tex, "the `noop` command is a special command that does not
  conflict with any other command"). -/
  noop : Payload
  noop_not_conflicts : ∀ c, ¬ pconflicts noop c
  hnf : 5 * f + 1 ≤ toSystem.n
  /-- The set of correct (non-Byzantine) replicas. -/
  correct : Finset Replica
  hcorrect : toSystem.n - f ≤ correct.card
  --------------------------------------------------------------------
  -- Raw message relations. All are indexed by the instance `id` they
  -- concern; a single execution may run many instances concurrently,
  -- but each fact below only ever relates messages of the *same*
  -- instance (cross-instance facts, needed for Invariant 2 /
  -- Visibility, are stated where they occur).
  --------------------------------------------------------------------
  /-- `fastVoteSent r id x D` : replica `r` sent
  `⟨FastVote, id, (x,D)⟩` (line `p1-send-fastvote`). -/
  fastVoteSent : Replica → Id → Val Payload Id → Prop
  /-- `voteSent r id v val` : replica `r` sent `⟨Vote, id, v, val⟩`
  (line `p2-send-vote`). -/
  voteSent : Replica → Id → ℕ → Val Payload Id → Prop
  /-- `sentStatus r id v` : replica `r` sent a (syntactically valid)
  `⟨Status, id, v, ·, ·⟩` message upon entering view `v` for instance
  `id` (line `p1-send-status`). This only records *membership* in a
  status quorum; its *content* is described by `statusFV`/`statusVote`
  below. -/
  sentStatus : Replica → Id → ℕ → Prop
  /-- `statusFV r id v x D` : the `⟨Status, id, v, ·, ·⟩` message sent
  by `r` reports a prior fast vote for `(x,D)` in its `fastvotes[id]`
  field. -/
  statusFV : Replica → Id → ℕ → Val Payload Id → Prop
  /-- `statusVote r id v vv val` : the `⟨Status, id, v, ·, ·⟩` message
  sent by `r` reports a prior vote `val` cast in view `vv < v` in its
  `votes[id]` field. -/
  statusVote : Replica → Id → ℕ → ℕ → Val Payload Id → Prop
  /-- `validateOkSent r id v x D` : replica `r` sent
  `⟨ValidateOk, id, v, (x,D), ·, ·⟩` to the coordinator of view `v`
  (line `p2-send-validateok`). -/
  validateOkSent : Replica → Id → ℕ → Val Payload Id → Prop
  /-- `waitEntry r id v x D id' y` : the `⟨ValidateOk, id, v, (x,D),
  ·, wait⟩` message sent by `r` has `⟨Req, id', y⟩ ∈ wait`
  (line `p2-add-wait`). -/
  waitEntry : Replica → Id → ℕ → Val Payload Id → Id → Payload → Prop
  /-- `executes r id val` : replica `r` executed the command committed
  as `val` for instance `id`, via Algorithm `execute-committed`
  (`background.tex`). -/
  executes : Replica → Id → Val Payload Id → Prop
  /-- `execBefore r id id'` : replica `r` executed the (committed)
  command at instance `id` strictly before the one at instance `id'`. -/
  execBefore : Replica → Id → Id → Prop
  /-- `reqReceived r id x` : replica `r` received `⟨Req, id, x⟩`, from
  the client or forwarded by another replica
  (line `p1-record-req`). -/
  reqReceived : Replica → Id → Payload → Prop
  /-- `correctClient (id, x)` : the client that issued `⟨Req, id, x⟩`
  (i.e. submitted command `(id, x)`) is correct. Only used by Liveness:
  correct clients resubmit after `noop` (`ResubmissionAxioms`). -/
  correctClient : Id × Payload → Prop
  /-- `committedLocally r id val` : replica `r` itself took the commit
  action for instance `id` with value `val` (line `p1-fast-commit` or
  `p2-recovery-commit`) — a *local* fact about `r`'s own execution,
  distinct from `Commit` (`Propose.lean`), which only asserts that
  *some* matching quorum of messages exists, regardless of which
  replica (if any) has personally observed it. -/
  committedLocally : Replica → Id → Val Payload Id → Prop
  --------------------------------------------------------------------
  -- model.tex: `VerifyId(id,x)` is a public predicate binding an
  -- instance identifier to a *unique* command payload ("if `id` is
  -- valid for command payloads `c` and `d`, then `d=c`"), and clients
  -- never submit `noop` (a protocol-internal marker, never itself the
  -- payload of a `Req` message). Together these give: a `FastVote`
  -- never carries `noop`, and whatever payload it *does* carry must
  -- match any `Req` message actually received for the same instance
  -- (used by Lemma `commit-noop-progress`, §Liveness).
  --------------------------------------------------------------------
  fastVoteSent_ne_noop :
    ∀ {r id D}, ¬ fastVoteSent r id (noop, D)
  fastvote_cmd_unique :
    ∀ {r id x D}, fastVoteSent r id (x, D) → ∀ {r' y}, reqReceived r' id y → x = y
  /-- A correct replica fast-votes only for a request it received (line
  `p1-record-req` precedes line `p1-send-fastvote`). -/
  fastvote_requested :
    ∀ {r id x D}, r ∈ correct → fastVoteSent r id (x, D) → reqReceived r id x
  --------------------------------------------------------------------
  -- §Safety, paragraph 1 ("Correct replicas send at most one
  -- `FastVote{id,·}` per instance and at most one `Vote{id,v,·}` per
  -- instance and view.")
  --------------------------------------------------------------------
  fastvote_unique_per_replica :
    ∀ {r id x x'}, r ∈ correct → fastVoteSent r id x → fastVoteSent r id x' → x = x'
  vote_unique_per_replica :
    ∀ {r id v x x'}, r ∈ correct → voteSent r id v x → voteSent r id v x' → x = x'
  --------------------------------------------------------------------
  -- §Safety, paragraph 1: the base fact underlying Lemma
  -- `fast-vote-dependency`: a single correct replica
  -- that fast-votes for two conflicting commands `x`, `y` (in distinct
  -- instances `id ≠ id'`) must record whichever it fast-voted for
  -- first in the dependency set of the other ("whichever instance $r$
  -- recorded first should have appeared in the dependency set of the
  -- instance for which $r$ voted second").
  --------------------------------------------------------------------
  fastvote_conflict_dep :
    ∀ {r id id' x D y D'}, r ∈ correct → id ≠ id' → pconflicts x y →
      fastVoteSent r id (x, D) → fastVoteSent r id' (y, D') →
      id ∈ D' ∨ id' ∈ D
  --------------------------------------------------------------------
  -- §Safety, paragraph 2: "For each instance $id$, every valid
  -- \textsc{Status} message contains at most one \msg{FastVote}{id,·}
  -- and at most one \msg{Vote}{id,·,·}" — a *syntactic* validity
  -- constraint, enforced on every (correct or Byzantine) sender by
  -- honest receivers, underlying Lemmas `status-fastvote-unique` and
  -- `status-vote-unique`.
  --------------------------------------------------------------------
  statusFV_unique_content :
    ∀ {r id v x x'}, statusFV r id v x → statusFV r id v x' → x = x'
  statusVote_unique_content :
    ∀ {r id v vv vv' x x'}, statusVote r id v vv x → statusVote r id v vv' x' →
      vv = vv' ∧ x = x'
  --------------------------------------------------------------------
  -- §Safety, paragraph 2: "a correct replica's \textsc{Status}
  -- truthfully reports its own prior fast vote, if any, and its own
  -- highest-view prior vote below the current view, if any."
  --------------------------------------------------------------------
  statusFV_truthful :
    ∀ {r id v x}, r ∈ correct → sentStatus r id v → fastVoteSent r id x → statusFV r id v x
  -- (Phrased for the *value*, not the exact view: if `r` voted `x` at
  -- `vv < v` and every later vote it may have cast before entering `v`
  -- is *also* for `x` (`votes[id]` only ever changes value, it does
  -- not need to change view every time), then its `Status` at `v`
  -- reports voting `x` at some view `≥ vv` and `< v`.)
  statusVote_truthful :
    ∀ {r id v vv x}, r ∈ correct → sentStatus r id v → voteSent r id vv x → vv < v →
      (∀ {vv' x'}, vv < vv' → vv' < v → voteSent r id vv' x' → x' = x) →
      ∃ vv2, statusVote r id v vv2 x
  --------------------------------------------------------------------
  -- Converse direction of the above, for correct senders: a correct
  -- replica constructs its `Status` message's `fastvotes[id]`/
  -- `votes[id]` fields directly from its own local state, so whatever
  -- it reports is something it actually did (it cannot lie about its
  -- own state). Together with `_truthful` above this makes a correct
  -- replica's `Status` content an exact mirror of its own history.
  --------------------------------------------------------------------
  statusFV_sound :
    ∀ {r id v x}, r ∈ correct → statusFV r id v x → fastVoteSent r id x
  statusVote_sound :
    ∀ {r id v vv x}, r ∈ correct → statusVote r id v vv x → voteSent r id vv x
  --------------------------------------------------------------------
  -- Message-format validity: a replica can only ever report, in a
  -- `Status` message sent upon entering view `v`, a previously cast
  -- vote from a strictly earlier view (checkable syntactically by any
  -- receiver, independently of the sender's honesty).
  --------------------------------------------------------------------
  statusVote_view_lt :
    ∀ {r id v vv x}, statusVote r id v vv x → vv < v
  --------------------------------------------------------------------
  -- §Safety, opening paragraphs of `5f+1-upper-bound-proofs.tex`: "A
  -- correct replica sends \msg{ValidateOk}{id,v,(x,D),·} only after
  -- adding $x$ to $known$. Moreover, if before sending this message it
  -- had already sent \msg{FastVote}{id',(y,D')} for some $id'<id$, where
  -- $x$ and $y$ conflict, $id\notin D'$, and $id'\notin D$, then its
  -- $wait$ set in the \textsc{ValidateOk} message contains $(id',y)$."
  --
  -- This is only half the story, needed by Lemma `vote-conflict-propose`
  -- (in its proof): the *other* temporal order (`r` validates `id`
  -- with `x` *before* fast-voting `id'` with `y`) instead forces `r`'s
  -- *later* fast vote to record `id` as a dependency ("Before sending
  -- ValidateOk, replica $r$ must have recorded $y$ in its local
  -- $known$ set. Since $x$ conflicts with $y$, when $r$ later sent
  -- FastVote$(id,(x,D_i))$, it should have included $id'$ in $D_i$.").
  -- Exactly as `fastvote_conflict_dep` collapses "whichever happened
  -- first" into one disjunctive fact independent of an explicit notion
  -- of time, we do the same here: either the wait mechanism catches
  -- the conflict (`waitEntry`), or the later fast vote's own
  -- dependency set does (`id ∈ D'`).
  --------------------------------------------------------------------
  waitEntry_or_dep_conflict :
    ∀ {r id v x D id' y D'}, r ∈ correct → validateOkSent r id v (x, D) →
      id' < id → pconflicts x y → id' ∉ D →
      fastVoteSent r id' (y, D') →
      waitEntry r id v (x, D) id' y ∨ id ∈ D'

/-- Notational convenience: the arithmetic hypothesis `n ≥ 5f+1` in a
form `omega` can use directly together with any derived cardinality
facts. -/
theorem Protocol.five_f (P : Protocol) : 5 * P.f + 1 ≤ P.n := P.hnf

-- Register the bundled `Fintype`/`DecidableEq` fields as instances, so
-- that given any `P : Protocol` in context, typeclass search finds
-- `Fintype P.Replica` and `DecidableEq P.Replica` (needed for `Finset`
-- operations such as `∩` on `Finset P.Replica`) automatically.
attribute [instance] Protocol.instIdLT

/-- `n` is the number of replicas (`System.n`). -/
theorem Protocol.hn (P : Protocol) : Fintype.card P.Replica = P.n := rfl

end FastBFT
