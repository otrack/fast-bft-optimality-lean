import FastBFT.Protocol

/-!
# Commit certificates and proposal validity

This file defines, from the raw message relations of `Protocol`, the
derived notions used throughout the safety proofs:

* `Commit P id val` : some `n - f` matching `FastVote` or `Vote`
  messages exist for instance `id`, i.e. `val` *could* be committed for
  `id` (§Safety, "A commit means either a fast or slow commit").
* `Blocked P id v x D V` : the validation-phase conflicting-commit check
  of the `Propose` handler (Algorithm 2, lines `p2-wait-commit`–
  `p2-propose-noop-conflict`), relative to an actual validation quorum
  `V`: some lower-ranked instance `id'` that `V`'s wait sets actually
  report has already committed a value that conflicts with `(x,D)`
  without a mutual dependency.
* `ValidPropose P id v val` : there exists a valid
  `Propose{id,v,val,·,·,·}` message, defined by cases exactly
  following the priority order stated in §Safety, paragraph 5:
  "Vote thresholds take priority over fast-vote thresholds. Fast-vote
  thresholds take priority over a proposal containing the union of
  dependencies."

These definitions make the paper's informal proposal-validity
discussion (the opening paragraphs of §Safety, `5f+1-upper-bound-proofs.tex`) into literal Lean
propositions, so that the Lemmas about `Propose` messages become
theorems *about* `ValidPropose` rather than further hypotheses.
-/

namespace FastBFT

variable (P : Protocol)

/-- A quorum-witnessed relation: `card_ge k rel S` holds when `S` is a
finite set of replicas of size at least `k`, all satisfying `rel`. We
use this shape repeatedly for `n-f` and `n-3f` thresholds. -/
def QuorumOf {α : Type*} (k : ℕ) (rel : α → Prop) (S : Finset α) : Prop :=
  k ≤ S.card ∧ ∀ r ∈ S, rel r

/-- `Commit P id val` : instance `id` has a fast or slow commit
certificate for `val`, i.e. there exist `n - f` matching `FastVote` or
`n - f` matching `Vote` (in some view) messages for `(id, val)`.
(§Safety, paragraph 1: "A fast commit certificate is a set of at least
$n-f$ matching \msg{FastVote}{id,val} messages; a slow commit
certificate is a set of at least $n-f$ matching \msg{Vote}{id,v,val}
messages. A commit means either a fast or slow commit.") -/
def Commit (id : P.Id) (val : Val P.Payload P.Id) : Prop :=
  (∃ S : Finset P.Replica, QuorumOf (P.n - P.f) (fun r => P.fastVoteSent r id val) S) ∨
  (∃ v, ∃ S : Finset P.Replica, QuorumOf (P.n - P.f) (fun r => P.voteSent r id v val) S)

/-- The validation-phase conflicting-commit check, relative to an
*actual* validation quorum `V`: some lower-ranked `id'` that a
member of `V` actually reported waiting for (`waitEntry`, not merely
"has committed somewhere" — the coordinator can only ever act on what
`V`'s `ValidateOk` messages actually surface) has committed a value
conflicting with `(x,D)`, with neither depending on the other. When
this holds, the *only* valid non-`noop` justification collapses and
the coordinator must propose `noop` (line `p2-propose-noop-conflict`).

Note `V` is a parameter here, *not* re-quantified inside `Blocked`:
the validation quorum's existence is unconditional whenever the
fast-vote threshold triggers (Algorithm 2 always runs the validation
phase in that case), independently of whether it happens to reveal a
conflict — see `ValidPropose`, which quantifies `V` once and then
asks whether `Blocked … V` holds for that same `V`. -/
def Blocked (id : P.Id) (v : ℕ) (x : P.Payload) (D : Set P.Id) (V : Finset P.Replica) : Prop :=
  ∃ id' y D', id' < id ∧ P.pconflicts x y ∧ id ∉ D' ∧ id' ∉ D ∧
    (∃ r ∈ V, P.waitEntry r id v (x, D) id' y) ∧ Commit P id' (y, D')

/-- The "otherwise" branch of the status-phase handler (line
`p2-propose-union`): the coordinator's own `fv[id]` — the `n - f`
non-matching `FastVote` messages it originally collected to enter view
`1` for `id` (line `p1-store-nonmatch`) — has command payload `x`, and
`D` is the union of their dependency sets. -/
def UnionThresh (id : P.Id) (x : P.Payload) (D : Set P.Id) : Prop :=
  ∃ (F : Finset P.Replica) (dep : P.Replica → Set P.Id),
    P.n - P.f ≤ F.card ∧
    (∀ r ∈ F, P.fastVoteSent r id (x, dep r)) ∧
    D = ⋃ r ∈ F, dep r

/-- There is a status quorum reporting an `n-3f` matching prior vote
`val` (line `p2-propose-prior-val`'s trigger condition). -/
def VoteThresh (id : P.Id) (v : ℕ) (S : Finset P.Replica) (val : Val P.Payload P.Id) : Prop :=
  ∃ T ⊆ S, P.n - 3 * P.f ≤ T.card ∧ ∀ r ∈ T, ∃ vv, P.statusVote r id v vv val

/-- There is a status quorum reporting an `n-3f` matching fast vote
`val` (line `p2-send-validate`'s trigger condition). -/
def FastThresh (id : P.Id) (v : ℕ) (S : Finset P.Replica) (val : Val P.Payload P.Id) : Prop :=
  ∃ T ⊆ S, P.n - 3 * P.f ≤ T.card ∧ ∀ r ∈ T, P.statusFV r id v val

/-- `ValidPropose P id v val` : there exists a valid
`Propose{id,v,val,·,·,·}` message, defined by cases exactly following
the priority order and validation logic stated in §Safety, paragraphs
4–5, and Algorithm 2 (lines `p2-propose-prior-val`–`p2-propose-original`):

* if some value has an `n-3f` vote threshold in the status quorum,
  `val` must be that value (priority 1, line `p2-propose-prior-val`);
* else if some value `(x,D)` has an `n-3f` fast-vote threshold
  (priority 2, line `p2-send-validate`), the coordinator *always* runs
  the validation phase, collecting an actual `n-f` `ValidateOk`
  quorum `V` (line `p2-all-waits`): if `(x,D)` is not `Blocked` in
  `V`, `val = (x,D)` (line `p2-propose-original`); if it *is*
  `Blocked` in `V`, the only valid value is `(noop, ∅)`
  (line `p2-propose-noop-conflict`) — `noop` is *not* unconditionally
  valid, it must be justified by exactly this check;
* else `val` must be the union-of-dependencies value `UnionThresh`
  (priority 3, "otherwise" branch, line `p2-propose-union`). -/
def ValidPropose (id : P.Id) (v : ℕ) (val : Val P.Payload P.Id) : Prop :=
  ∃ S : Finset P.Replica, S.card = P.n - P.f ∧ (∀ r ∈ S, P.sentStatus r id v) ∧
    ( VoteThresh P id v S val
      ∨ ( (¬ ∃ val', VoteThresh P id v S val') ∧
          ∃ x D, FastThresh P id v S (x, D) ∧
            ∃ V : Finset P.Replica, V.card = P.n - P.f ∧ (∀ r ∈ V, P.validateOkSent r id v (x, D)) ∧
              ( (¬ Blocked P id v x D V ∧ val = (x, D))
                ∨ (Blocked P id v x D V ∧ val = (P.noop, ∅)) ) )
      ∨ ( (¬ ∃ val', VoteThresh P id v S val') ∧
          (¬ ∃ val', FastThresh P id v S val') ∧
          UnionThresh P id val.1 val.2 ) )

/-- A replica `r` provides *evidence* of having fast-voted `val` for
`id`, either because it really did (`fastVoteSent`) or because some
`Status` message it sent reports having done so (`statusFV`). For a
*correct* replica the two coincide (`FVEvidence_of_correct`); for a
Byzantine one, only the first disjunct is trustworthy. This is exactly
the level of evidence produced by Lemma `valid-propose-implies-fast-votes`:
the paper's proof identifies a set of `n-3f`
"FastVote messages" that, read literally off a `Status` quorum, need
not all be genuine — only the (at least one) correct member's evidence
is later exploited, via one further quorum-intersection step, by every
downstream lemma that uses it (`fast-commit-propose-uniqueness`,
`fast-vote-conflict-propose`, `vote-conflict-propose`). -/
def FVEvidence (id : P.Id) (val : Val P.Payload P.Id) (r : P.Replica) : Prop :=
  P.fastVoteSent r id val ∨ ∃ v, P.statusFV r id v val

/-- For a correct replica, `FVEvidence` collapses to genuine
`fastVoteSent`: a correct replica cannot report, in a `Status` message,
a fast vote it did not really cast (`statusFV_sound`). -/
theorem FVEvidence_of_correct {P : Protocol} {id val r} (hr : r ∈ P.correct)
    (h : FVEvidence P id val r) : P.fastVoteSent r id val := by
  rcases h with h | ⟨v, h⟩
  · exact h
  · exact P.statusFV_sound hr h

end FastBFT
