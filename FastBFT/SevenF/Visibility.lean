import FastBFT.SevenF.Agreement

/-!
# Invariant 2 (Visibility) — `n ≥ 7f+1`

Lemma `fast-vote-conflict-propose` is entirely unchanged from the
`n ≥ 5f+1` protocol (it never involved the validation phase). Lemma
`sevenf-vote-conflict-propose` (`lem:sevenf-vote-conflict-propose`) is
considerably *simpler* than its `n ≥ 5f+1` counterpart
(`FastBFT.vote_conflict_propose`): with no `Blocked` mechanism to
recurse through, it needs no induction on the view at all — just two
applications of `valid_propose_implies_fast_votes` (one via a correct
voter reducing the given `Vote` quorum to a `ValidPropose`, one on the
given `ValidPropose` directly) and a single three-way quorum
intersection, landing at the paper's own `n - 7f` bound. Also unlike
the `n ≥ 5f+1` version, there is no `id < id'` restriction (no
downward-only recovery order to respect).
-/

namespace FastBFT.SevenF

variable (P : Protocol) (hvrp : VoteRequiresValidPropose P)

/-- A conflicting command can never be `noop`. -/
theorem ne_noop_of_conflicts {P : Protocol} {x y : P.Payload} (h : P.pconflicts x y) :
    y ≠ P.noop := by
  intro hy
  rw [hy] at h
  exact P.noop_not_conflicts x (P.pconflicts_symm h)

/-- Extract a `ValidPropose` witness from a real `Vote` quorum, via a
correct member — see `FastBFT.valid_propose_of_slow_commit`. -/
theorem valid_propose_of_slow_commit (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {v : ℕ} {val : Val P.Payload P.Id} {Q : Finset P.Replica}
    (hQcard : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.voteSent r id v val) :
    ValidPropose P id v val := by
  have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
  have hf := P.hnf
  have hc := P.hcorrect
  have hpos : 0 < (Q ∩ P.correct).card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  obtain ⟨hrQ, hrC⟩ := Finset.mem_inter.mp hr
  exact hvrp hrC (hQrel r hrQ)

/-- **Lemma `fast-vote-conflict-propose`.** -/
theorem fast_vote_conflict_propose (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {x : P.Payload} {D : Set P.Id} {Qx : Finset P.Replica}
    (hQxcard : P.n - P.f ≤ Qx.card) (hQxrel : ∀ r ∈ Qx, P.fastVoteSent r id (x, D))
    {id' : P.Id} {v' : ℕ} {y : P.Payload} {D' : Set P.Id}
    (hidne : id ≠ id') (hconf : P.pconflicts x y) (hvp' : ValidPropose P id' v' (y, D')) :
    id ∈ D' ∨ id' ∈ D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hidnD', hid'nD⟩ := hcon
  have hyne : y ≠ P.noop := ne_noop_of_conflicts hconf
  obtain ⟨T'', dep'', hT''card, hT''rel, hT''excl⟩ :=
    valid_propose_implies_fast_votes P hvrp v' hyne hvp'
  have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn Qx T'' P.correct
  have hf := P.hnf
  have hQc := hQxcard
  have hT''c := hT''card
  have hcorr := P.hcorrect
  have hpos : 0 < (Qx ∩ T'' ∩ P.correct).card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  obtain ⟨hrQxT'', hrC⟩ := Finset.mem_inter.mp hr
  obtain ⟨hrQx, hrT''⟩ := Finset.mem_inter.mp hrQxT''
  have hfx : P.fastVoteSent r id (x, D) := hQxrel r hrQx
  have hfy : P.fastVoteSent r id' (y, dep'' r) := FVEvidence_of_correct hrC (hT''rel r hrT'')
  have hidnotin : id ∉ dep'' r := hT''excl id hidnD' r hrT''
  rcases P.fastvote_conflict_dep hrC hidne hconf hfx hfy with h | h
  · exact hidnotin h
  · exact hid'nD h

/-- **Lemma `sevenf-vote-conflict-propose`.** -/
theorem vote_conflict_propose (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {v : ℕ} {x : P.Payload} {D : Set P.Id} {Q : Finset P.Replica}
    (hQcard : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.voteSent r id v (x, D))
    {id' : P.Id} {v' : ℕ} {y : P.Payload} {D' : Set P.Id}
    (hidne : id ≠ id') (hconf : P.pconflicts x y) (hvp' : ValidPropose P id' v' (y, D')) :
    id ∈ D' ∨ id' ∈ D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hidnD', hid'nD⟩ := hcon
  -- Reduce the given `Vote` quorum at `id` to a `ValidPropose`, via a
  -- correct voter.
  have hcap0 := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
  have hf0 := P.hnf
  have hc0 := P.hcorrect
  have hpos0 : 0 < (Q ∩ P.correct).card := by omega
  obtain ⟨r0, hr0⟩ := nonempty_of_card_pos hpos0
  obtain ⟨hr0Q, hr0C⟩ := Finset.mem_inter.mp hr0
  have hvoted0 : P.voteSent r0 id v (x, D) := hQrel r0 hr0Q
  have hvp0 : ValidPropose P id v (x, D) := hvrp hr0C hvoted0
  have hxne : x ≠ P.noop := ne_noop_of_conflicts (P.pconflicts_symm hconf)
  obtain ⟨T, dep, hTcard, hTrel, hTexcl⟩ := valid_propose_implies_fast_votes P hvrp v hxne hvp0
  -- Extract the same evidence at `id'`, directly from the given
  -- `ValidPropose`.
  have hyne : y ≠ P.noop := ne_noop_of_conflicts hconf
  obtain ⟨T', dep', hT'card, hT'rel, hT'excl⟩ :=
    valid_propose_implies_fast_votes P hvrp v' hyne hvp'
  -- A single three-way intersection lands at `n - 7f`.
  have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn T T' P.correct
  have hf := P.hnf
  have hTc := hTcard
  have hT'c := hT'card
  have hcorr := P.hcorrect
  have hpos : 0 < (T ∩ T' ∩ P.correct).card := by omega
  obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
  obtain ⟨hrTT', hrC⟩ := Finset.mem_inter.mp hr
  obtain ⟨hrT, hrT'⟩ := Finset.mem_inter.mp hrTT'
  have hfx : P.fastVoteSent r id (x, dep r) := FVEvidence_of_correct hrC (hTrel r hrT)
  have hfy : P.fastVoteSent r id' (y, dep' r) := FVEvidence_of_correct hrC (hT'rel r hrT')
  have hidnotin : id ∉ dep' r := hT'excl id hidnD' r hrT'
  have hid'notin : id' ∉ dep r := hTexcl id' hid'nD r hrT
  rcases P.fastvote_conflict_dep hrC hidne hconf hfx hfy with h | h
  · exact hidnotin h
  · exact hid'notin h

/-- **Theorem (Invariant 2: Visibility).** -/
theorem invariant_2 (hvrp : VoteRequiresValidPropose P)
    {id id' : P.Id} {x y : P.Payload} {D D' : Set P.Id}
    (hidne : id ≠ id') (hconf : P.pconflicts x y)
    (h1 : Commit P id (x, D)) (h2 : Commit P id' (y, D')) :
    id ∈ D' ∨ id' ∈ D := by
  rcases h1 with ⟨Q, hQ⟩ | ⟨v, Q, hQ⟩ <;> rcases h2 with ⟨Q', hQ'⟩ | ⟨v', Q', hQ'⟩
  · -- both fast commits: Lemma `fast-vote-dependency`.
    exact fast_vote_dependency P hidne hconf hQ.1 hQ.2 hQ'.1 hQ'.2
  · -- fast at `id`, slow at `id'`: Lemma `fast-vote-conflict-propose`.
    exact fast_vote_conflict_propose P hvrp hQ.1 hQ.2 hidne hconf
      (valid_propose_of_slow_commit P hvrp hQ'.1 hQ'.2)
  · -- slow at `id`, fast at `id'`: roles swapped, flip the conclusion.
    exact (fast_vote_conflict_propose P hvrp hQ'.1 hQ'.2 (Ne.symm hidne) (P.pconflicts_symm hconf)
      (valid_propose_of_slow_commit P hvrp hQ.1 hQ.2)).symm
  · -- both slow commits: Lemma `sevenf-vote-conflict-propose`, no
    -- `id < id'` ordering needed.
    exact vote_conflict_propose P hvrp hQ.1 hQ.2 hidne hconf
      (valid_propose_of_slow_commit P hvrp hQ'.1 hQ'.2)

end FastBFT.SevenF
