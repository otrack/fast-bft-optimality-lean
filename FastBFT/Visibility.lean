import FastBFT.FastCommitUniqueness

/-!
# Invariant 2 (Visibility)

This file proves **Invariant 2** (Theorem `invariant-2`):
if a correct replica commits `(x,D)` for instance `id` and another
correct replica commits `(y,D')` for instance `id'`, where `id ≠ id'`
and `x`, `y` conflict, then `id ∈ D'` or `id' ∈ D`.

* `fast_vote_conflict_propose` — Lemma `fast-vote-conflict-propose`:
  if there exist `n - f` matching `FastVote{id,(x,D)}`
  messages, then any valid `Propose{id',v',(y,D'),·,·,·}` message
  where `x`, `y` conflict must have `id ∈ D'` or `id' ∈ D`.
* `vote_conflict_propose` — Lemma `vote-conflict-propose`:
  the analogous statement starting from an `n - f` `Vote{id,v,(x,D)}`
  quorum instead, restricted to `id < id'` (needed for the `Blocked`
  argument, which only ever looks *downward* in the instance order),
  by strong induction on `v'`.
* `invariant_2` — Theorem `invariant-2`.

The proof of `vote_conflict_propose` is the one place the earlier
correction to `Blocked` (tying it to an *actual* `waitEntry` report
within a validation quorum, rather than to a bare "some conflicting
commit exists somewhere") actually matters: Invariant 2 relates two
*independently chosen* conflicting instances, so nothing here may
assume what the theorem itself is meant to establish. The key new
per-replica fact used is `waitEntry_or_dep_conflict` (`Protocol.lean`),
the "collapsed", order-independent counterpart of the paper's two-case
argument (in the proof of Lemma `vote-conflict-propose`): whichever of `FastVote{id',(y,D')}` or
`ValidateOk{id,v,(x,D)}` a correct replica sent *first*, either its
`ValidateOk` ends up reporting a `waitEntry` for `id`, or its
(necessarily later) `FastVote` ends up recording `id` in `D'`.
-/

namespace FastBFT

variable (P : Protocol) (hvrp : VoteRequiresValidPropose P)

/-- A conflicting command can never be `noop`
(`noop_not_conflicts`/`conflicts_symm`): used throughout to discharge
the `x ≠ noop`/`y ≠ noop` side conditions of
`valid_propose_implies_fast_votes` for free whenever a conflict is in
hand. -/
theorem ne_noop_of_conflicts {x y : P.Payload} (h : P.pconflicts x y) : y ≠ P.noop := by
  intro hy
  rw [hy] at h
  exact P.noop_not_conflicts x (P.pconflicts_symm h)

/-- A correct replica votes for `val` in some view of a slow-committed
instance: extract a `ValidPropose` witness for that same value from a
real `Vote` quorum, via a correct member (used every time a `Commit`
that happens to be a slow commit needs to be fed to
`fast_vote_conflict_propose`/`vote_conflict_propose`, both of which
expect a `ValidPropose` fact rather than a raw vote quorum). -/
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
  have hyne : y ≠ P.noop := ne_noop_of_conflicts P hconf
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

/-- **Lemma `vote-conflict-propose`.** -/
theorem vote_conflict_propose (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {v : ℕ} {x : P.Payload} {D : Set P.Id} {Q : Finset P.Replica}
    (hQcard : P.n - P.f ≤ Q.card) (hQrel : ∀ r ∈ Q, P.voteSent r id v (x, D))
    {id' : P.Id} (hidlt : id < id') {y : P.Payload} {D' : Set P.Id} (hconf : P.pconflicts x y) :
    ∀ v', ValidPropose P id' v' (y, D') → id ∈ D' ∨ id' ∈ D := by
  -- The real fast-vote evidence at `id` (via a correct voter in `Q`,
  -- reduced through a valid propose there) is fixed once, before
  -- inducting on `v'`.
  have hcap0 := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
  have hf0 := P.hnf
  have hc0 := P.hcorrect
  have hpos0 : 0 < (Q ∩ P.correct).card := by omega
  obtain ⟨r0, hr0⟩ := nonempty_of_card_pos hpos0
  obtain ⟨hr0Q, hr0C⟩ := Finset.mem_inter.mp hr0
  have hvoted0 : P.voteSent r0 id v (x, D) := hQrel r0 hr0Q
  have hvp0 : ValidPropose P id v (x, D) := hvrp hr0C hvoted0
  have hxne : x ≠ P.noop := ne_noop_of_conflicts P (P.pconflicts_symm hconf)
  obtain ⟨T, dep, hTcard, hTrel, hTexcl⟩ := valid_propose_implies_fast_votes P hvrp v hxne hvp0
  intro v'
  induction v' using Nat.strong_induction_on with
  | _ v' ih =>
    intro hvp'
    by_contra hcon
    push Not at hcon
    obtain ⟨hidnD', hid'nD⟩ := hcon
    obtain ⟨S, hScard, hSstatus, hcase⟩ := hvp'
    rcases hcase with
      hvt | ⟨_hnvt, y', D'', _hft, V, hVcard, hVrel, hcase2⟩ | ⟨_hnvt, _hnft, hut⟩
    · -- Case A ("propose-prior-val"): reduces to an earlier valid
      -- proposal via a correct reporter, as in `Induction.lean`.
      obtain ⟨T0, _hT0S, hT0card, hT0rel⟩ := hvt
      have hcap := card_inter_ge (α := P.Replica) P.n P.hn T0 P.correct
      have hf := P.hnf
      have hc := P.hcorrect
      have hpos : 0 < (T0 ∩ P.correct).card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      obtain ⟨hrT0, hrC⟩ := Finset.mem_inter.mp hr
      obtain ⟨vv, hvv⟩ := hT0rel r hrT0
      have hvvlt : vv < v' := P.statusVote_view_lt hvv
      have hvoted : P.voteSent r id' vv (y, D') := P.statusVote_sound hrC hvv
      have hvp'' : ValidPropose P id' vv (y, D') := hvrp hrC hvoted
      rcases ih vv hvvlt hvp'' with h | h
      · exact hidnD' h
      · exact hid'nD h
    · -- Case B (line `p2-send-validate`): rule out the `Blocked`
      -- alternative (forced since `y ≠ noop`), pinning
      -- `(y',D'') = (y,D')`; then, using the real evidence `T` at
      -- `id`, either `waitEntry_or_dep_conflict` produces a `waitEntry`
      -- witnessing `Blocked` — contradicting `¬Blocked` — or it
      -- produces `id' ∈ dep r`, contradicting the exclusion property
      -- of `T` at the *same* replica `r`.
      rcases hcase2 with ⟨hnb, heq⟩ | ⟨_hb, heq⟩
      · injection heq with hyeq hD'eq
        subst hyeq; subst hD'eq
        have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn V T P.correct
        have hf := P.hnf
        have hVc := hVcard
        have hTc := hTcard
        have hcorr := P.hcorrect
        have hpos : 0 < (V ∩ T ∩ P.correct).card := by omega
        obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
        obtain ⟨hrVT, hrC⟩ := Finset.mem_inter.mp hr
        obtain ⟨hrV, hrT⟩ := Finset.mem_inter.mp hrVT
        have hvalOk : P.validateOkSent r id' v' (y, D') := hVrel r hrV
        have hfx : P.fastVoteSent r id (x, dep r) := FVEvidence_of_correct hrC (hTrel r hrT)
        rcases P.waitEntry_or_dep_conflict hrC hvalOk hidlt (P.pconflicts_symm hconf) hidnD' hfx
          with hwait | hdep
        · have hCommitxD : Commit P id (x, D) := Or.inr ⟨v, Q, hQcard, hQrel⟩
          exact hnb ⟨id, x, D, hidlt, P.pconflicts_symm hconf, hid'nD, hidnD',
            ⟨r, hrV, hwait⟩, hCommitxD⟩
        · exact (hTexcl id' hid'nD r hrT) hdep
      · exfalso
        injection heq with hyeq _
        exact ne_noop_of_conflicts P hconf hyeq
    · -- Case C ("propose-union"): both the union witness `F` (real)
      -- and `T` (real, via correct members) witness genuine fast
      -- votes; a correct replica common to both directly contradicts
      -- `fastvote_conflict_dep`.
      obtain ⟨F, dep', hFcard, hFrel, hDeq⟩ := hut
      have hDeq' : D' = ⋃ r ∈ F, dep' r := hDeq
      have hcap := card_inter_ge_three (α := P.Replica) P.n P.hn F T P.correct
      have hf := P.hnf
      have hFc := hFcard
      have hTc := hTcard
      have hcorr := P.hcorrect
      have hpos : 0 < (F ∩ T ∩ P.correct).card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      obtain ⟨hrFT, hrC⟩ := Finset.mem_inter.mp hr
      obtain ⟨hrF, hrT⟩ := Finset.mem_inter.mp hrFT
      have hfy : P.fastVoteSent r id' (y, dep' r) := hFrel r hrF
      have hfx : P.fastVoteSent r id (x, dep r) := FVEvidence_of_correct hrC (hTrel r hrT)
      have hidnotin : id ∉ dep' r := by
        rw [hDeq'] at hidnD'
        simp only [Set.mem_iUnion, not_exists] at hidnD'
        exact hidnD' r hrF
      have hid'notin : id' ∉ dep r := hTexcl id' hid'nD r hrT
      rcases P.fastvote_conflict_dep hrC (ne_of_lt hidlt) hconf hfx hfy with h | h
      · exact hidnotin h
      · exact hid'notin h

/-- **Theorem (Invariant 2: Visibility).** If a correct replica commits
`(x,D)` for instance `id` and another correct replica commits
`(y,D')` for instance `id'`, where `id ≠ id'` and `x`, `y` conflict,
then `id ∈ D'` or `id' ∈ D`. (Phrased, as for `invariant_1`, directly
in terms of `Commit` certificates — the identity of which replica
observed them plays no role.) -/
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
  · -- slow at `id`, fast at `id'`: `fast-vote-conflict-propose` with
    -- roles swapped, then flip the resulting disjunction.
    exact (fast_vote_conflict_propose P hvrp hQ'.1 hQ'.2 (Ne.symm hidne) (P.pconflicts_symm hconf)
      (valid_propose_of_slow_commit P hvrp hQ.1 hQ.2)).symm
  · -- both slow commits: `vote-conflict-propose`, oriented by whichever
    -- of `id`, `id'` is smaller (flipping the conclusion if needed).
    rcases lt_or_gt_of_ne hidne with hlt | hgt
    · exact vote_conflict_propose P hvrp hQ.1 hQ.2 hlt hconf v'
        (valid_propose_of_slow_commit P hvrp hQ'.1 hQ'.2)
    · exact (vote_conflict_propose P hvrp hQ'.1 hQ'.2 hgt (P.pconflicts_symm hconf) v
        (valid_propose_of_slow_commit P hvrp hQ.1 hQ.2)).symm

end FastBFT
