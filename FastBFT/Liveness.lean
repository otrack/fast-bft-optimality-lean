import FastBFT.Safety

/-!
# Liveness — Invariant 3

This file proves **Theorem `invariant3`** (`5f+1-upper-bound-proofs.tex`):
every instance `id` such that at least one correct replica receives
`Req{id,x}` is eventually committed by every correct replica.

## What is assumed, and what is derived

Liveness reasons about time ("eventually", views, GST, timers), which
this development does not model operationally. `LivenessAxioms`
therefore states the paper's *lemmas* about views, each a fact about
one view or one instance, and the theorem is derived from them by the
paper's own argument. The view structure is given by `Views`: which
views of an instance are *good* (after GST, with a correct coordinator,
entered by every correct replica), and on which instance the
coordinator of a view *blocks* (waits for a commit certificate, line
`p2-wait-commit`).

The axioms, with the paper's justification:

* `commit_propagates` — Lemma `liveness-commit-propagation`;
* `advance` — Lemmas `liveness-enter-view-one` and
  `liveness-keep-advancing`, with the standing assumption that correct
  coordinators occur in infinitely many views: an instance that is
  never committed has good views beyond any view;
* `view_progress` — Lemma `liveness-view-progress`: a good view in
  which the coordinator is not blocked commits the instance;
* `blocks_lower` — the coordinator only waits for lower-ranked instances;
* `blocks_requested` — before waiting for `j`, the coordinator
  disseminates its request (line `p2-forward-waited-req`);
* `finite_committed` — Lemma `finite-committed-instances`;
* `unblock` — once `j` is committed, every correct replica eventually
  has its certificate, so later waits on `j` are immediately satisfied.

None of these is the conclusion. `invariant3` is then the paper's proof:
take the minimum-ranked counterexample `id*`; every instance blocking it
is lower-ranked and requested, hence committed by minimality; these are
finitely many, so beyond some view none of them blocks `id*`; a good
view beyond that commits `id*`.
-/

namespace FastBFT

variable (P : Protocol)

/-- Some correct replica has received a client request for instance
`id` (§Liveness, the antecedent shared by every lemma in this
section). -/
def CorrectlyRequested (id : P.Id) : Prop :=
  ∃ r x, r ∈ P.correct ∧ P.reqReceived r id x

/-- No correct replica ever locally commits any value for instance `id`. -/
def NeverCommitted (id : P.Id) : Prop :=
  ∀ val r, r ∈ P.correct → ¬ P.committedLocally r id val

/-- The view structure of the liveness argument, per instance. -/
structure Views (P : Protocol) where
  /-- View `v` of `id` is good: with a correct coordinator, and first
  entered by a correct replica after the time `t₀ > GST` of Lemma
  `liveness-view-progress` (by which every correct replica holds the
  request and the forwarded fast votes, so the coordinator has
  `fv[id]`). -/
  good : P.Id → ℕ → Prop
  /-- In view `v` of `id`, the coordinator waits for a commit
  certificate of `j` (line `p2-wait-commit`). -/
  blocks : P.Id → ℕ → P.Id → Prop

/-- The paper's liveness lemmas, for a view structure `V` (see the
module doc comment). -/
structure LivenessAxioms (P : Protocol) (V : Views P) : Prop where
  /-- `committedLocally` is grounded in a real commit certificate. -/
  committedLocally_commit :
    ∀ {r id val}, P.committedLocally r id val → Commit P id val
  /-- **Lemma `liveness-commit-propagation`.** -/
  commit_propagates :
    ∀ {r id val}, r ∈ P.correct → P.committedLocally r id val →
      ∀ {r'}, r' ∈ P.correct → P.committedLocally r' id val
  /-- **Lemmas `liveness-enter-view-one`, `liveness-keep-advancing`**,
  and correct coordinators in infinitely many views. -/
  advance :
    ∀ {id}, CorrectlyRequested P id → NeverCommitted P id → ∀ v₀, ∃ v ≥ v₀, V.good id v
  /-- **Lemma `liveness-view-progress`.** -/
  view_progress :
    ∀ {id v}, V.good id v → CorrectlyRequested P id → (∀ j, ¬ V.blocks id v j) →
      ¬ NeverCommitted P id
  /-- A coordinator only waits for lower-ranked instances. -/
  blocks_lower : ∀ {id v j}, V.blocks id v j → j < id
  /-- Line `p2-forward-waited-req`. -/
  blocks_requested : ∀ {id v j}, V.blocks id v j → CorrectlyRequested P j
  /-- **Lemma `finite-committed-instances`**, in the form used here: the
  paper shows that finitely many instances have a valid request, hence
  finitely many are committed. -/
  finite_committed : {j | ¬ NeverCommitted P j}.Finite
  /-- Once `j` is committed, waits on `j` are eventually satisfied at once. -/
  unblock : ∀ {id j}, ¬ NeverCommitted P j → ∃ v₀, ∀ v ≥ v₀, ¬ V.blocks id v j

variable {P} {V : Views P}

/-- Some correct replica commits every correctly-requested instance: the
paper's proof of Theorem `invariant3`. -/
theorem someone_commits [WellFoundedLT P.Id] (hlive : LivenessAxioms P V)
    {id : P.Id} (hCR : CorrectlyRequested P id) : ¬ NeverCommitted P id := by
  classical
  intro hNC
  -- The minimum-ranked counterexample `m`.
  obtain ⟨m, ⟨hCRm, hNCm⟩, hmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun i => CorrectlyRequested P i ∧ NeverCommitted P i)
      ⟨id, hCR, hNC⟩
  -- Every instance blocking `m` is committed, by minimality.
  have hI : ∀ {v j}, V.blocks m v j → ¬ NeverCommitted P j := by
    intro v j hb hNCj
    have hlt := hlive.blocks_lower hb
    exact absurd (hmin ⟨hlive.blocks_requested hb, hNCj⟩ hlt.le) (not_le.mpr hlt)
  -- Beyond some view `B`, no committed instance blocks `m`.
  let w : P.Id → ℕ := fun j =>
    if h : ¬ NeverCommitted P j then Classical.choose (hlive.unblock (id := m) h) else 0
  obtain ⟨B, hB⟩ := (hlive.finite_committed.image w).bddAbove
  -- A good view beyond `B` is not blocked, so it commits `m`.
  obtain ⟨v, hv, hgood⟩ := hlive.advance hCRm hNCm B
  refine hlive.view_progress hgood hCRm (fun j hb => ?_) hNCm
  have hj := hI hb
  have hwj : w j ≤ B := hB ⟨j, hj, rfl⟩
  have hspec := Classical.choose_spec (hlive.unblock (id := m) hj)
  simp only [w, dif_pos hj] at hwj
  exact hspec v (le_trans hwj hv) hb

variable (P)

/-- **Theorem `invariant3`.** Every instance requested by a correct
replica is eventually committed, locally, by every correct replica. -/
theorem invariant3 [WellFoundedLT P.Id] (hlive : LivenessAxioms P V)
    {id : P.Id} (hCR : CorrectlyRequested P id) :
    ∀ {r'}, r' ∈ P.correct → ∃ val, P.committedLocally r' id val := by
  intro r' hr'
  have h := someone_commits hlive hCR
  simp only [NeverCommitted, not_forall, not_not] at h
  obtain ⟨val, r, hr, hc⟩ := h
  exact ⟨val, hlive.commit_propagates hr hc hr'⟩

/-- **Lemma `commit-dep`.** If a correct replica commits `(x,D)` with
`x ≠ noop` for instance `id`, then every correct replica eventually
commits every instance in `D`. -/
theorem commit_dep [WellFoundedLT P.Id] (hlive : LivenessAxioms P V)
    (hforward : ∀ {r id x D}, r ∈ P.correct → P.committedLocally r id (x, D) → x ≠ P.noop →
      ∀ id' ∈ D, CorrectlyRequested P id')
    {r id x D} (hr : r ∈ P.correct) (hc : P.committedLocally r id (x, D)) (hx : x ≠ P.noop)
    {id' : P.Id} (hid' : id' ∈ D) :
    ∀ {r'}, r' ∈ P.correct → ∃ val, P.committedLocally r' id' val :=
  invariant3 P hlive (hforward hr hc hx id' hid')

end FastBFT
