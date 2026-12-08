import FastBFT.SevenF.QuorumLemmas

/-!
# Lemma `valid-propose-implies-fast-votes` — `n ≥ 7f+1`

Same statement and overall strategy as `FastBFT.valid_propose_implies_fast_votes`
(strong induction on the view, three-way case split), but the
`FastThresh` case is now immediate — no `Blocked`/not-`Blocked` split
to resolve first, since this protocol has no validation phase.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- See `FastBFT.VoteRequiresValidPropose`. -/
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
    rcases hcase with hvt | ⟨_hnvt, hft⟩ | ⟨_hnvt, _hnft, hut⟩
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
    · -- Case B (fast-vote threshold, proposed directly — no
      -- validation phase): the `n-3f` reported fast votes are already
      -- exactly the required evidence.
      obtain ⟨T, _hTS, hTcard, hTrel⟩ := hft
      refine ⟨T, fun _ => D, hTcard, fun r hr => Or.inr ⟨v, hTrel r hr⟩, ?_⟩
      intro id' hid' r _hr
      exact hid'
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

end FastBFT.SevenF
