import FastBFT.SevenF.Propose

/-!
# The quorum-uniqueness lemmas — `n ≥ 7f+1`

Identical in content and proof to `FastBFT.QuorumLemmas` (these never
involved the validation phase, so nothing changes): Lemmas
`status-fastvote-unique`, `status-vote-unique`, `fast-vote-unique`,
`fast-vote-dependency`.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- **Lemma `status-fastvote-unique`.** -/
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

/-- **Lemma `status-vote-unique`.** -/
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

/-- **Lemma `fast-vote-unique`.** -/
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

/-- **Lemma `fast-vote-dependency`.** -/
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

end FastBFT.SevenF
