import FastBFT.FastCommitUniqueness

/-!
# Invariant 1 (Agreement)

This file completes the chain of lemmas from
`5f+1-upper-bound-proofs.tex` (§Safety) leading to **Invariant 1**
(Theorem `invariant-1`): if a correct replica commits `val`
for instance `id` and another correct replica commits `val'` for the
same instance `id`, then `val = val'`.

* `vote_unique` — Lemma `vote-unique`;
* `voted_value_preserved` — Lemma `voted-value-preserved`;
* `commit_cert_match` — Lemma `commit-cert-match`;
* `fast_commit_cert_match` — Lemma `fast-commit-cert-match`;
* `invariant_1` — Theorem `invariant-1`.
-/

namespace FastBFT

variable (P : Protocol)

/-- **Lemma `vote-unique`.** If there exist at least `n - f`
`Vote{id,v,val}` messages and at least `n - f` `Vote{id,v,val'}`
messages (same view `v`), then `val = val'`. -/
theorem vote_unique {id v val val'} {Q Q' : Finset P.Replica}
    (hQ : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.voteSent r id v val)
    (hQ' : P.n - P.f ≤ Q'.card) (hQ'rel : ∀ r ∈ Q', P.voteSent r id v val') :
    val = val' := by
  have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn Q Q' P.correct
  have h5 := P.hnf
  have hc := P.hcorrect
  have hpos : 0 < (Q ∩ Q' ∩ P.correct).card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  obtain ⟨hrQQ', hrC⟩ := Finset.mem_inter.mp hr
  obtain ⟨hrQ, hrQ'⟩ := Finset.mem_inter.mp hrQQ'
  exact P.vote_unique_per_replica hrC (hQrel r hrQ) (hQ'rel r hrQ')

/-- **Lemma `voted-value-preserved`.** If there exist at least `n - f`
`Vote{id,v,val}` messages, then any valid `Propose{id,v',val',·,·,·}`
message with `v' > v` must have `val' = val`. -/
theorem voted_value_preserved (hvrp : VoteRequiresValidPropose P)
    {id v val} {Q : Finset P.Replica}
    (hQ : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.voteSent r id v val) :
    ∀ v', v < v' → ∀ val', ValidPropose P id v' val' → val' = val := by
  intro v'
  induction v' using Nat.strong_induction_on with
  | _ v' ih =>
    intro hv'gt val' hvp'
    obtain ⟨S, hScard, hSstatus, hcase⟩ := hvp'
    -- Shared step, dual to `hft0` in `fast_commit_propose_uniqueness`:
    -- `Q` and `S` always intersect in enough correct replicas to
    -- exhibit a `VoteThresh` witness for `val` inside `S`.
    have hvt0 : VoteThresh P id v' S val := by
      have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn Q S P.correct
      have hf := P.hnf
      have hQc := hQ
      have hSc := hScard
      have hcorr := P.hcorrect
      have hpos : 0 < (Q ∩ S ∩ P.correct).card := by omega
      refine ⟨Q ∩ S ∩ P.correct, ?_, by omega, ?_⟩
      · intro r hr
        exact (Finset.mem_inter.mp (Finset.mem_inter.mp hr).1).2
      · intro r hr
        obtain ⟨hrQS, hrC⟩ := Finset.mem_inter.mp hr
        obtain ⟨hrQ, hrS⟩ := Finset.mem_inter.mp hrQS
        -- Any vote `r` may have cast strictly between `v` and `v'`
        -- must, by the outer induction hypothesis, already be for
        -- `val` (it comes from a valid intervening proposal).
        exact P.statusVote_truthful hrC (hSstatus r hrS) (hQrel r hrQ) hv'gt
          (fun {vv' x'} hvgtvv' hvv'ltv' hvoted' =>
            ih vv' hvv'ltv' hvgtvv' x' (hvrp hrC hvoted'))
    rcases hcase with hvt | ⟨_hnvt, x', D', hft, _hcase2⟩ | ⟨hnvt, _hnft, _hut⟩
    · exact (status_vote_unique P hScard hvt0 hvt).symm
    · exact absurd ⟨val, hvt0⟩ _hnvt
    · exact absurd ⟨val, hvt0⟩ hnvt

/-- **Lemma `commit-cert-match`.** If there exist at least `n - f`
`Vote{id,v,val}` messages and at least `n - f` `Vote{id,v',val'}`
messages with `v' > v`, then `val = val'`. -/
theorem commit_cert_match (hvrp : VoteRequiresValidPropose P)
    {id v v' val val'} {Q Q' : Finset P.Replica}
    (hQ : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.voteSent r id v val)
    (hQ' : P.n - P.f ≤ Q'.card) (hQ'rel : ∀ r ∈ Q', P.voteSent r id v' val')
    (hv'gt : v < v') : val = val' := by
  have hf := P.hnf
  have hc := P.hcorrect
  have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q' P.correct
  have hpos : 0 < (Q' ∩ P.correct).card := by omega
  obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
  obtain ⟨hr'Q', hr'C⟩ := Finset.mem_inter.mp hr'
  have hvoted' : P.voteSent r' id v' val' := hQ'rel r' hr'Q'
  have hvp' : ValidPropose P id v' val' := hvrp hr'C hvoted'
  exact (voted_value_preserved P hvrp hQ hQrel v' hv'gt val' hvp').symm

/-- **Lemma `fast-commit-cert-match`.** If there exist at least `n - f`
`FastVote{id,val}` messages and at least `n - f` `Vote{id,v',val'}`
messages, then `val = val'`. -/
theorem fast_commit_cert_match (hvrp : VoteRequiresValidPropose P)
    {id v' val val'} {Q Q' : Finset P.Replica}
    (hQ : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.fastVoteSent r id val)
    (hQ' : P.n - P.f ≤ Q'.card) (hQ'rel : ∀ r ∈ Q', P.voteSent r id v' val') :
    val = val' := by
  have hf := P.hnf
  have hc := P.hcorrect
  have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q' P.correct
  have hpos : 0 < (Q' ∩ P.correct).card := by omega
  obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
  obtain ⟨hr'Q', hr'C⟩ := Finset.mem_inter.mp hr'
  have hvoted' : P.voteSent r' id v' val' := hQ'rel r' hr'Q'
  have hvp' : ValidPropose P id v' val' := hvrp hr'C hvoted'
  exact (fast_commit_propose_uniqueness P hvrp hQ hQrel v' val' hvp').symm

/-- **Theorem (Invariant 1: Agreement).** If instance `id` has a commit
certificate for `val` and a commit certificate for `val'` (fast or
slow, in any views), then `val = val'`. In particular, if a correct
replica commits `val` for instance `id` and another correct replica
commits `val'` for instance `id`, then `val = val'`, since either
commit directly yields a `Commit` certificate. -/
theorem invariant_1 (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {val val' : Val P.Payload P.Id}
    (h1 : Commit P id val) (h2 : Commit P id val') : val = val' := by
  rcases h1 with ⟨Q, hQ⟩ | ⟨v, Q, hQ⟩ <;> rcases h2 with ⟨Q', hQ'⟩ | ⟨v', Q', hQ'⟩
  · -- both fast commits: Lemma `fast-vote-unique`.
    exact fast_vote_unique P hQ.1 hQ.2 hQ'.1 hQ'.2
  · -- fast then slow: Lemma `fast-commit-cert-match`.
    exact fast_commit_cert_match P hvrp hQ.1 hQ.2 hQ'.1 hQ'.2
  · -- slow then fast: Lemma `fast-commit-cert-match`, roles swapped.
    exact (fast_commit_cert_match P hvrp hQ'.1 hQ'.2 hQ.1 hQ.2).symm
  · -- both slow commits: same view (`vote-unique`) or different views
    -- (`commit-cert-match`).
    rcases lt_trichotomy v v' with hlt | heq | hgt
    · exact commit_cert_match P hvrp hQ.1 hQ.2 hQ'.1 hQ'.2 hlt
    · subst heq; exact vote_unique P hQ.1 hQ.2 hQ'.1 hQ'.2
    · exact (commit_cert_match P hvrp hQ'.1 hQ'.2 hQ.1 hQ.2 hgt).symm

end FastBFT
