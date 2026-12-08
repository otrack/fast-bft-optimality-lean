import FastBFT.Propose

/-!
# The quorum-uniqueness lemmas

This file proves the four "two quorums must agree" lemmas that open
§Safety of `5f+1-upper-bound-proofs.tex`:

* `status_fastvote_unique` — Lemma `status-fastvote-unique`;
* `status_vote_unique` — Lemma `status-vote-unique`;
* `fast_vote_unique` — Lemma `fast-vote-unique`;
* `fast_vote_dependency` — Lemma `fast-vote-dependency`.

None of these four lemmas need induction; each follows from a single
quorum-intersection computation (`QuorumBasics`) plus `omega`, exactly
as in the paper's own one-paragraph proofs.
-/

namespace FastBFT

variable (P : Protocol)

/-- **Lemma `status-fastvote-unique`.** Let `S` be a set of `n - f`
valid `Status` messages for instance `id`. If at least `n - 3f` of them
report `FastVote{id,val}` and at least `n - 3f` report
`FastVote{id,val'}`, then `val = val'`.

Purely syntactic: uses only that a single valid `Status` message
cannot report two different `FastVote` contents
(`statusFV_unique_content`), not any correctness assumption — exactly
as in the paper ("a contradiction that $S$ contains only valid
\textsc{Status} messages"). -/
theorem status_fastvote_unique {id v val val'} {S : Finset P.Replica}
    (hS : S.card = P.n - P.f)
    (hT : FastThresh P id v S val) (hT' : FastThresh P id v S val') :
    val = val' := by
  obtain ⟨T, hTS, hTcard, hTrel⟩ := hT
  obtain ⟨T', hT'S, hT'card, hT'rel⟩ := hT'
  have hcap := card_inter_ge_of_subset S T T' hTS hT'S
  have h5 := P.hnf
  have hpos : 0 < (T ∩ T').card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  have hr' := Finset.mem_inter.mp hr
  exact P.statusFV_unique_content (hTrel r hr'.1) (hT'rel r hr'.2)

/-- **Lemma `status-vote-unique`.** Analogous to
`status_fastvote_unique`, for reported `Vote` content. -/
theorem status_vote_unique {id v val val'} {S : Finset P.Replica}
    (hS : S.card = P.n - P.f)
    (hT : VoteThresh P id v S val) (hT' : VoteThresh P id v S val') :
    val = val' := by
  obtain ⟨T, hTS, hTcard, hTrel⟩ := hT
  obtain ⟨T', hT'S, hT'card, hT'rel⟩ := hT'
  have hcap := card_inter_ge_of_subset S T T' hTS hT'S
  have h5 := P.hnf
  have hpos : 0 < (T ∩ T').card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  have hr' := Finset.mem_inter.mp hr
  obtain ⟨vv, hvv⟩ := hTrel r hr'.1
  obtain ⟨vv', hvv'⟩ := hT'rel r hr'.2
  exact (P.statusVote_unique_content hvv hvv').2

/-- **Lemma `fast-vote-unique`.** If there exist at least `n - f`
`FastVote{id,val}` messages and at least `n - f` `FastVote{id,val'}`
messages, then `val = val'`.

Two `(n-f)`-quorums of the `n`-replica universe intersect in at least
`n - 2f` replicas, of which at least `n - 3f > 0` (using `n ≥ 5f+1`)
are correct; such a replica cannot have sent two different fast votes
for the same instance (`fastvote_unique_per_replica`). -/
theorem fast_vote_unique {id val val'} {Q Q' : Finset P.Replica}
    (hQ : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.fastVoteSent r id val)
    (hQ' : P.n - P.f ≤ Q'.card) (hQ'rel : ∀ r ∈ Q', P.fastVoteSent r id val') :
    val = val' := by
  have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn Q Q' P.correct
  have h5 := P.hnf
  have hc := P.hcorrect
  have hpos : 0 < (Q ∩ Q' ∩ P.correct).card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  simp only [Finset.mem_inter] at hr
  obtain ⟨⟨hrQ, hrQ'⟩, hrC⟩ := hr
  exact P.fastvote_unique_per_replica hrC (hQrel r hrQ) (hQ'rel r hrQ')

/-- **Lemma `fast-vote-dependency`.** If there exist at least `n - f`
`FastVote{id,(x,D)}` messages and at least `n - f`
`FastVote{id',(y,D')}` messages, where `id ≠ id'` and `x`, `y`
conflict, then `id ∈ D'` or `id' ∈ D`.

Same quorum-intersection argument as `fast_vote_unique`, concluding
with `fastvote_conflict_dep` instead of per-replica uniqueness. -/
theorem fast_vote_dependency {id id' x D y D'} {Q Q' : Finset P.Replica}
    (hidne : id ≠ id') (hconf : P.pconflicts x y)
    (hQ : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.fastVoteSent r id (x, D))
    (hQ' : P.n - P.f ≤ Q'.card) (hQ'rel : ∀ r ∈ Q', P.fastVoteSent r id' (y, D')) :
    id ∈ D' ∨ id' ∈ D := by
  have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn Q Q' P.correct
  have h5 := P.hnf
  have hc := P.hcorrect
  have hpos : 0 < (Q ∩ Q' ∩ P.correct).card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  simp only [Finset.mem_inter] at hr
  obtain ⟨⟨hrQ, hrQ'⟩, hrC⟩ := hr
  exact P.fastvote_conflict_dep hrC hidne hconf (hQrel r hrQ) (hQ'rel r hrQ')

end FastBFT
