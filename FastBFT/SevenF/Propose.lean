import FastBFT.SevenF.Protocol

/-!
# Commit certificates and proposal validity — `n ≥ 7f+1`

Mirrors `FastBFT.Propose`, with `ValidPropose` simplified to match
Algorithm `alg:replica-sevenf-plusone`'s status-phase handler exactly:
"If the coordinator observes `n-3f` matching prior `Vote` messages, it
reproposes that value. Similarly, if it observes `n-3f` matching
`FastVote` messages, it can directly repropose that value [**no**
`Validate`/`ValidateOk` round-trip, no `Blocked` check]. Otherwise
[...] the coordinator proposes the command with the union of all
reported dependencies." There is no `noop`-producing branch at all in
this protocol — `noop` never appears in any valid, non-degenerate
proposal.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- See `FastBFT.QuorumOf`. -/
def QuorumOf {α : Type*} (k : ℕ) (rel : α → Prop) (S : Finset α) : Prop :=
  k ≤ S.card ∧ ∀ r ∈ S, rel r

/-- See `FastBFT.Commit`. -/
def Commit (id : P.Id) (val : Val P.Payload P.Id) : Prop :=
  (∃ S : Finset P.Replica, QuorumOf (P.n - P.f) (fun r => P.fastVoteSent r id val) S) ∨
  (∃ v, ∃ S : Finset P.Replica, QuorumOf (P.n - P.f) (fun r => P.voteSent r id v val) S)

/-- See `FastBFT.UnionThresh`. -/
def UnionThresh (id : P.Id) (x : P.Payload) (D : Set P.Id) : Prop :=
  ∃ (F : Finset P.Replica) (dep : P.Replica → Set P.Id),
    P.n - P.f ≤ F.card ∧
    (∀ r ∈ F, P.fastVoteSent r id (x, dep r)) ∧
    D = ⋃ r ∈ F, dep r

/-- See `FastBFT.VoteThresh`. -/
def VoteThresh (id : P.Id) (v : ℕ) (S : Finset P.Replica) (val : Val P.Payload P.Id) : Prop :=
  ∃ T ⊆ S, P.n - 3 * P.f ≤ T.card ∧ ∀ r ∈ T, ∃ vv, P.statusVote r id v vv val

/-- See `FastBFT.FastThresh`. -/
def FastThresh (id : P.Id) (v : ℕ) (S : Finset P.Replica) (val : Val P.Payload P.Id) : Prop :=
  ∃ T ⊆ S, P.n - 3 * P.f ≤ T.card ∧ ∀ r ∈ T, P.statusFV r id v val

/-- `ValidPropose P id v val` : there exists a valid
`Propose{id,v,val,·,·,·}` message. Unlike `FastBFT.ValidPropose`, the
`FastThresh` branch proposes its value *directly* — no validation
phase, no `Blocked` check, no `noop`-producing alternative. -/
def ValidPropose (id : P.Id) (v : ℕ) (val : Val P.Payload P.Id) : Prop :=
  ∃ S : Finset P.Replica, S.card = P.n - P.f ∧ (∀ r ∈ S, P.sentStatus r id v) ∧
    ( VoteThresh P id v S val
      ∨ ( (¬ ∃ val', VoteThresh P id v S val') ∧ FastThresh P id v S val )
      ∨ ( (¬ ∃ val', VoteThresh P id v S val') ∧
          (¬ ∃ val', FastThresh P id v S val') ∧
          UnionThresh P id val.1 val.2 ) )

/-- See `FastBFT.FVEvidence`. -/
def FVEvidence (id : P.Id) (val : Val P.Payload P.Id) (r : P.Replica) : Prop :=
  P.fastVoteSent r id val ∨ ∃ v, P.statusFV r id v val

/-- See `FastBFT.FVEvidence_of_correct`. -/
theorem FVEvidence_of_correct {P : Protocol} {id val r} (hr : r ∈ P.correct)
    (h : FVEvidence P id val r) : P.fastVoteSent r id val := by
  rcases h with h | ⟨v, h⟩
  · exact h
  · exact P.statusFV_sound hr h

end FastBFT.SevenF
