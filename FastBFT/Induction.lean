import FastBFT.QuorumLemmas

/-!
# Lemma `valid-propose-implies-fast-votes`

This file proves Lemma `valid-propose-implies-fast-votes`
(`5f+1-upper-bound-proofs.tex`): if there is a valid
`Propose{id,v,(x,D),·,·,·}` message with `x ≠ noop`, then there exist
at least `n-3f` replicas providing `FVEvidence` of a fast vote for
`(x, D_i)` (with possibly-differing `D_i` per replica) such that every
dependency `id' ∉ D` is also absent from every `D_i`.

The proof is by strong induction on the view `v`, exactly mirroring
the paper's three-way case split (proof of Lemma `valid-propose-implies-fast-votes`): a
`VoteThresh` reduces to an earlier view via the "a correct replica
votes only after receiving a valid proposal" fact
(hypothesis `hvrp` below); a `FastThresh` or `UnionThresh` bottoms out
directly. -/

namespace FastBFT

variable (P : Protocol)

/-- The one hypothesis that cannot be stated inside `Protocol` itself
(since it needs `ValidPropose`, which is defined afterwards, in terms
of `Protocol`): "a correct replica votes only after receiving a valid
proposal for the voted value" (§Safety, paragraph 4, and used
throughout, e.g. in the proofs of Lemmas
`valid-propose-implies-fast-votes` and `voted-value-preserved`). -/
def VoteRequiresValidPropose : Prop :=
  ∀ {r id v x}, r ∈ P.correct → P.voteSent r id v x → ValidPropose P id v x

/-- **Lemma `valid-propose-implies-fast-votes`.** -/
theorem valid_propose_implies_fast_votes (hvrp : VoteRequiresValidPropose P) :
    ∀ v, ∀ {id : P.Id} {x : P.Payload} {D : Set P.Id}, x ≠ P.noop →
      ValidPropose P id v (x, D) →
      ∃ (T : Finset P.Replica) (dep : P.Replica → Set P.Id),
        P.n - 3 * P.f ≤ T.card ∧
        (∀ r ∈ T, FVEvidence P id (x, dep r) r) ∧
        (∀ id' ∉ D, ∀ r ∈ T, id' ∉ dep r) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro id x D hx hvp
    obtain ⟨S, _hScard, _hSstatus, hcase⟩ := hvp
    rcases hcase with hvt | ⟨_hnvt, x', D', hft, V, _hVcard, _hVrel, hcase2⟩ | ⟨_hnvt, _hnft, hut⟩
    · -- Case A ("propose-prior-val"): reduces to an earlier valid
      -- proposal, via a correct replica in the reported vote quorum.
      obtain ⟨T, _hTS, hTcard, hTrel⟩ := hvt
      have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
      have hf := P.hnf
      have hc := P.hcorrect
      have hpos : 0 < (T ∩ P.correct).card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
      obtain ⟨vv, hvv⟩ := hTrel r hrT
      have hvvlt : vv < v := P.statusVote_view_lt hvv
      have hvoted : P.voteSent r id vv (x, D) := P.statusVote_sound hrC hvv
      have hvp' : ValidPropose P id vv (x, D) := hvrp hrC hvoted
      exact ih vv hvvlt hx hvp'
    · -- Case B (line `p2-send-validate`): the `Blocked` alternative
      -- would force `val = (noop, ∅)`, contradicting `x ≠ noop`; so
      -- `val = (x', D')` with `(x', D')` the reported `n-3f` fast-vote
      -- threshold, which is already exactly the required evidence.
      obtain ⟨T, _hTS, hTcard, hTrel⟩ := hft
      rcases hcase2 with ⟨_hnb, heq⟩ | ⟨_hb, heq⟩
      · injection heq with hxx' hDD'
        subst hxx'; subst hDD'
        refine ⟨T, fun _ => D, hTcard, fun r hr => Or.inr ⟨v, hTrel r hr⟩, ?_⟩
        intro id' hid' r _hr
        exact hid'
      · injection heq with hxx' _
        exact absurd hxx' hx
    · -- Case C ("propose-union"): `D` is literally the union of the
      -- `n - f ≥ n - 3f` genuine `fv[id]` fast votes.
      obtain ⟨F, dep, hFcard, hFrel, hDeq⟩ := hut
      have hf := P.hnf
      have hDeq' : D = ⋃ r ∈ F, dep r := hDeq
      refine ⟨F, dep, by omega, fun r hr => Or.inl (hFrel r hr), ?_⟩
      intro id' hid' r hr
      rw [hDeq'] at hid'
      simp only [Set.mem_iUnion, not_exists] at hid'
      exact hid' r hr

end FastBFT
