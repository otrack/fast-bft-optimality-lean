import FastBFT.SevenF.Induction

/-!
# Lemma `fast-commit-propose-uniqueness` — `n ≥ 7f+1`

`7f+1-upper-bound-proofs.tex`, `lem:sevenf-fast-commit-propose-uniqueness`.
Same statement as `FastBFT.fast_commit_propose_uniqueness`, and the same
overall strategy (the shared `Qx ∩ S` trick pins the `FastThresh`
witness to `(x,D)`), but with no `Blocked` alternative to refute — the
`FastThresh` branch here proposes directly.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- **Lemma `fast-commit-propose-uniqueness`.** -/
theorem fast_commit_propose_uniqueness (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {x : P.Payload} {D : Set P.Id} {Qx : Finset P.Replica}
    (hQxcard : P.n - P.f ≤ Qx.card) (hQxrel : ∀ r ∈ Qx, P.fastVoteSent r id (x, D)) :
    ∀ v val, ValidPropose P id v val → val = (x, D) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro val hvp
    obtain ⟨S, hScard, hSstatus, hcase⟩ := hvp
    -- Shared step: `Qx` and `S` always intersect in enough correct
    -- replicas to exhibit a `FastThresh` witness for `(x,D)` inside `S`.
    have hft0 : FastThresh P id v S (x, D) := by
      have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn Qx S P.correct
      have hf := P.hnf
      have hQc := hQxcard
      have hSc := hScard
      have hcorr := P.hcorrect
      have hpos : 0 < (Qx ∩ S ∩ P.correct).card := by omega
      refine ⟨Qx ∩ S ∩ P.correct, ?_, by omega, ?_⟩
      · intro r hr
        exact (Finset.mem_inter.mp (Finset.mem_inter.mp hr).1).2
      · intro r hr
        obtain ⟨hrQxS, hrC⟩ := Finset.mem_inter.mp hr
        obtain ⟨hrQx, hrS⟩ := Finset.mem_inter.mp hrQxS
        exact P.statusFV_truthful hrC (hSstatus r hrS) (hQxrel r hrQx)
    rcases hcase with hvt | ⟨_hnvt, hft⟩ | ⟨_hnvt, hnft, _hut⟩
    · -- Case A ("propose-prior-val"): reduces to an earlier valid
      -- proposal via a correct reporter.
      obtain ⟨T, _hTS, hTcard, hTrel⟩ := hvt
      have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
      have hf := P.hnf
      have hc := P.hcorrect
      have hpos : 0 < (T ∩ P.correct).card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
      obtain ⟨vv, hvv⟩ := hTrel r hrT
      have hvvlt : vv < v := P.statusVote_view_lt hvv
      have hvoted : P.voteSent r id vv val := P.statusVote_sound hrC hvv
      have hvp' : ValidPropose P id vv val := hvrp hrC hvoted
      exact ih vv hvvlt val hvp'
    · -- Case B (fast-vote threshold, proposed directly): `hft0`
      -- pins the value to `(x,D)`.
      exact (status_fastvote_unique P hScard hft0 hft).symm
    · -- Case C ("propose-union"): the branch hypothesis
      -- `¬ ∃ val', FastThresh … val'` directly contradicts `hft0`.
      exact absurd ⟨(x, D), hft0⟩ hnft

end FastBFT.SevenF
