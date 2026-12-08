import FastBFT.QuorumBasics
import FastBFT.Model

/-!
# The `n ≥ 7f+1` protocol: axiomatic model

This mirrors `FastBFT.Protocol` (the `n ≥ 5f+1` model) exactly in style
and modeling approach — see that file's module doc comment for the
rationale (axiomatic, not operational; every field pointed at the
paper sentence it formalizes). The `n ≥ 7f+1` protocol
(`7f+1-upper-bound.tex`) is a *genuinely different, simpler* protocol,
not merely the `5f+1` one run with more replicas: "the larger
replication factor makes the validation phase unnecessary" (any two
`n-3f` quorums already share a correct replica, so the coordinator can
repropose a fast-vote-threshold value directly, with no
`Validate`/`ValidateOk` round-trip). Consequently this `Protocol`
structure has **no `validateOkSent`, `waitEntry`, or
`waitEntry_or_dep_conflict`** — those messages are simply never sent by
this protocol — and the bound is `n ≥ 7f+1`.

Like `FastBFT.Protocol`, it extends the shared `System`
(`FastBFT.Model`) with the rank order on instances, the `noop` payload,
the resilience bound, the correct replicas and the message relations.
-/

namespace FastBFT.SevenF

/-- The value carried by a `FastVote`, `Vote`, or `Propose` message —
see `FastBFT.Val`. -/
abbrev Val (Payload Id : Type) := Payload × Set Id

/-- An axiomatic model of one execution of the `n ≥ 7f+1` protocol
(Algorithm `alg:replica-sevenf-plusone`, restricted to the facts used
in the safety/liveness proofs). -/
structure Protocol extends System where
  --------------------------------------------------------------------
  -- The system (`FastBFT.System`, `Model.lean`): `Replica`, `f`, `Id`
  -- (here: instance identifiers), `Payload` (command payloads) and the
  -- conflict relation `pconflicts` on payloads; `n` is `System.n`.
  --------------------------------------------------------------------
  /-- Instance identifiers (`Id`) carry the fixed total rank
  order (used only for the execution algorithm's SCC tie-break here —
  recovery no longer needs it, since there is no "wait for lower-ranked
  instances" validation phase). -/
  [instIdLT : LinearOrder Id]
  /-- The distinguished `noop` payload, conflicting with nothing
  (model.tex, "the `noop` command is a special command that does not
  conflict with any other command"). -/
  noop : Payload
  noop_not_conflicts : ∀ c, ¬ pconflicts noop c
  hnf : 7 * f + 1 ≤ toSystem.n
  /-- The set of correct (non-Byzantine) replicas. -/
  correct : Finset Replica
  hcorrect : toSystem.n - f ≤ correct.card
  --------------------------------------------------------------------
  -- Raw message relations, fixed to a single instance `id` at a time
  -- (as in `FastBFT.Protocol`).
  --------------------------------------------------------------------
  fastVoteSent : Replica → Id → Val Payload Id → Prop
  voteSent : Replica → Id → ℕ → Val Payload Id → Prop
  sentStatus : Replica → Id → ℕ → Prop
  statusFV : Replica → Id → ℕ → Val Payload Id → Prop
  statusVote : Replica → Id → ℕ → ℕ → Val Payload Id → Prop
  /-- `executes r id val` : replica `r` executed the command committed
  as `val` for instance `id`, via Algorithm `execute-committed`. -/
  executes : Replica → Id → Val Payload Id → Prop
  /-- `execBefore r id id'` : replica `r` executed `id` strictly before
  `id'`. -/
  execBefore : Replica → Id → Id → Prop
  /-- `reqReceived r id x` : replica `r` received `⟨Req, id, x⟩`. -/
  reqReceived : Replica → Id → Payload → Prop
  /-- `correctClient (id, x)` : the client that issued `⟨Req, id, x⟩` is
  correct. Not used by the `7f+1` proofs, which never commit `noop`; it
  only defines the trace (`FastPath.Base`). -/
  correctClient : Id × Payload → Prop
  /-- `committedLocally r id val` : replica `r` itself took the commit
  action for instance `id` with value `val`. -/
  committedLocally : Replica → Id → Val Payload Id → Prop
  --------------------------------------------------------------------
  -- model.tex: `VerifyId` binds an instance identifier to a unique
  -- command payload, and clients never submit `noop` — see
  -- `FastBFT.Protocol.fastVoteSent_ne_noop`/`fastvote_cmd_unique`.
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
  -- The base per-replica fact underlying Lemma `fast-vote-dependency`
  -- (unchanged from the `n ≥ 5f+1` protocol, per the paper: "A correct
  -- replica includes every known conflicting command in the dependency
  -- set of any new command for which it sends a FastVote message.
  -- Hence, whichever command the replica voted for second must include
  -- the first as a dependency.")
  --------------------------------------------------------------------
  fastvote_conflict_dep :
    ∀ {r id id' x D y D'}, r ∈ correct → id ≠ id' → pconflicts x y →
      fastVoteSent r id (x, D) → fastVoteSent r id' (y, D') →
      id ∈ D' ∨ id' ∈ D
  --------------------------------------------------------------------
  -- §Safety, paragraph 2: syntactic `Status`-message validity and
  -- truthfulness/soundness for correct senders (unchanged).
  --------------------------------------------------------------------
  statusFV_unique_content :
    ∀ {r id v x x'}, statusFV r id v x → statusFV r id v x' → x = x'
  statusVote_unique_content :
    ∀ {r id v vv vv' x x'}, statusVote r id v vv x → statusVote r id v vv' x' →
      vv = vv' ∧ x = x'
  statusFV_truthful :
    ∀ {r id v x}, r ∈ correct → sentStatus r id v → fastVoteSent r id x → statusFV r id v x
  statusVote_truthful :
    ∀ {r id v vv x}, r ∈ correct → sentStatus r id v → voteSent r id vv x → vv < v →
      (∀ {vv' x'}, vv < vv' → vv' < v → voteSent r id vv' x' → x' = x) →
      ∃ vv2, statusVote r id v vv2 x
  statusFV_sound :
    ∀ {r id v x}, r ∈ correct → statusFV r id v x → fastVoteSent r id x
  statusVote_sound :
    ∀ {r id v vv x}, r ∈ correct → statusVote r id v vv x → voteSent r id vv x
  statusVote_view_lt :
    ∀ {r id v vv x}, statusVote r id v vv x → vv < v

/-- The arithmetic hypothesis `n ≥ 7f+1` in a form `omega` can use
directly. -/
theorem Protocol.seven_f (P : Protocol) : 7 * P.f + 1 ≤ P.n := P.hnf

attribute [instance] Protocol.instIdLT

/-- `n` is the number of replicas (`System.n`). -/
theorem Protocol.hn (P : Protocol) : Fintype.card P.Replica = P.n := rfl

end FastBFT.SevenF
