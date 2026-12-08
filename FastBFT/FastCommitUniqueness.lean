import FastBFT.Induction

/-!
# Lemma `fast-commit-propose-uniqueness`

This file proves Lemma `fast-commit-propose-uniqueness`
(`5f+1-upper-bound-proofs.tex`): if there exist at least
`n - f` matching `FastVote{id,(x,D)}` messages, then any valid
`Propose{id,v,val,·,·,·}` message must have `val = (x,D)`.

As in `Induction.lean`, the proof is a single strong induction on the
view `v` following the same three-way case split. The key shared step
(proof of Lemma `fast-commit-propose-uniqueness`: "these correct replicas must have included a
FastVote(id,(x,D)) message in the Status message they sent") is that
the given quorum `Qx` and *any* status quorum `S` used to justify a
proposal for `id` in view `v` always intersect in enough correct
replicas to exhibit a *second* `FastThresh` witness for `(x,D)` inside
`S` itself (via `statusFV_truthful`). This one fact:

* together with `status_fastvote_unique`, pins the `FastThresh` branch
  to exactly `(x,D)` (Case B);
* directly contradicts `¬ ∃ val', FastThresh … val'` in the `UnionThresh`
  branch, since that branch's hypotheses assert no such witness exists
  (Case C) — settling both of the paper's "second" and "third" cases,
  which is why the paper's own proof treats them together.

The remaining sub-case, ruling out the `Blocked` alternative
`val = (noop,∅)` in Case B, chases the blocking commit back (via
`valid_propose_implies_fast_votes` when it is a slow commit) to a
correct replica that fast-voted for both `x` and the blocking
conflicting command, contradicting `fastvote_conflict_dep`.
-/

namespace FastBFT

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
    -- replicas to exhibit a second `FastThresh` witness for `(x,D)`
    -- inside `S`.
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
    rcases hcase with hvt | ⟨_hnvt, x', D', hft, V, _hVcard, _hVrel, hcase2⟩ | ⟨_hnvt, hnft, _hut⟩
    · -- Case A ("propose-prior-val"): reduces to an earlier valid
      -- proposal via a correct reporter, exactly as in
      -- `valid_propose_implies_fast_votes`.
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
    · -- Case B (line `p2-send-validate`): pin `(x',D') = (x,D)` using
      -- `hft0`, then rule out the `Blocked` alternative.
      have hxD'eq : (x, D) = (x', D') := status_fastvote_unique P hScard hft0 hft
      rcases hcase2 with ⟨_hnb, heq⟩ | ⟨hb, heq⟩
      · rw [heq, ← hxD'eq]
      · -- `Blocked`: derive `False` by chasing the blocking commit.
        injection hxD'eq with hxeq hDeq
        obtain ⟨id', y, D'', hidlt, hconf, hidnD'', hid'nD, _hwait, hcommit⟩ := hb
        rw [← hxeq] at hconf
        rw [← hDeq] at hid'nD
        exfalso
        have hidne : id ≠ id' := ne_of_gt hidlt
        rcases hcommit with ⟨Qy, hQycard, hQyrel⟩ | ⟨v', Qy, hQycard, hQyrel⟩
        · -- Fast commit for the blocking value: contradicts
          -- `fast_vote_dependency` directly with `Qx`.
          have hdep := fast_vote_dependency P (id := id) (id' := id') (x := x) (D := D)
            (y := y) (D' := D'') (Q := Qx) (Q' := Qy)
            hidne hconf hQxcard hQxrel hQycard hQyrel
          rcases hdep with h | h
          · exact hidnD'' h
          · exact hid'nD h
        · -- Slow commit for the blocking value: find a correct voter,
          -- reduce to a valid earlier proposal at `id'`, apply
          -- `valid_propose_implies_fast_votes` there, and contradict
          -- `fastvote_conflict_dep` with a correct replica common to
          -- both fast-vote quorums.
          have hcap0 := card_inter_ge (α := P.Replica) P.n P.hn Qy P.correct
          have hf0 := P.hnf
          have hc0 := P.hcorrect
          have hQycard0 := hQycard
          have hpos0 : 0 < (Qy ∩ P.correct).card := by omega
          obtain ⟨r0, hr0⟩ := nonempty_of_card_pos hpos0
          obtain ⟨hr0Qy, hr0C⟩ := Finset.mem_inter.mp hr0
          have hvoted0 : P.voteSent r0 id' v' (y, D'') := hQyrel r0 hr0Qy
          have hvp0 : ValidPropose P id' v' (y, D'') := hvrp hr0C hvoted0
          have hyne : y ≠ P.noop := by
            intro hy
            rw [hy] at hconf
            exact P.noop_not_conflicts x (P.pconflicts_symm hconf)
          obtain ⟨T'', dep'', hT''card, hT''rel, hT''excl⟩ :=
            valid_propose_implies_fast_votes P hvrp v' hyne hvp0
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
          have hfy : P.fastVoteSent r id' (y, dep'' r) :=
            FVEvidence_of_correct hrC (hT''rel r hrT'')
          have hidnotin : id ∉ dep'' r := hT''excl id hidnD'' r hrT''
          have hdep := P.fastvote_conflict_dep hrC hidne hconf hfx hfy
          rcases hdep with h | h
          · exact hidnotin h
          · exact hid'nD h
    · -- Case C ("propose-union"): the branch hypothesis
      -- `¬ ∃ val', FastThresh … val'` directly contradicts `hft0`.
      exact absurd ⟨(x, D), hft0⟩ hnft

end FastBFT
