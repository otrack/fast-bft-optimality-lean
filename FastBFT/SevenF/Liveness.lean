import FastBFT.SevenF.Safety

/-!
# Liveness — `n ≥ 7f+1`

Lemma `sevenf-liveness-finite-blocking` (`7f+1-upper-bound-proofs.tex`)
plays the role of `FastBFT.invariant3`. With no validation phase, a
coordinator never waits for another instance, so a good view (after GST,
correct coordinator, entered by every correct replica) always commits.
As in `FastBFT.Liveness`, the assumptions are the paper's per-view
lemmas (`advance`, `view_progress`, `commit_propagates`), not the
conclusion; `invariant3` is derived from them.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- See `FastBFT.CorrectlyRequested`. -/
def CorrectlyRequested (id : P.Id) : Prop :=
  ∃ r x, r ∈ P.correct ∧ P.reqReceived r id x

/-- See `FastBFT.NeverCommitted`. -/
def NeverCommitted (id : P.Id) : Prop :=
  ∀ val r, r ∈ P.correct → ¬ P.committedLocally r id val

/-- The paper's liveness lemmas, for a predicate `good id v` ("view `v`
of `id` is after GST, has a correct coordinator, and every correct
replica enters it"). -/
structure LivenessAxioms (P : Protocol) (good : P.Id → ℕ → Prop) : Prop where
  committedLocally_commit :
    ∀ {r id val}, P.committedLocally r id val → Commit P id val
  /-- **Lemma `liveness-commit-propagation`** (unchanged from `n ≥ 5f+1`). -/
  commit_propagates :
    ∀ {r id val}, r ∈ P.correct → P.committedLocally r id val →
      ∀ {r'}, r' ∈ P.correct → P.committedLocally r' id val
  /-- Views keep advancing while the instance is uncommitted, and correct
  coordinators occur in infinitely many views. -/
  advance :
    ∀ {id}, CorrectlyRequested P id → NeverCommitted P id → ∀ v₀, ∃ v ≥ v₀, good id v
  /-- A good view commits (no validation phase, so nothing to wait for). -/
  view_progress :
    ∀ {id v}, good id v → CorrectlyRequested P id → ¬ NeverCommitted P id

variable {P} {good : P.Id → ℕ → Prop}

/-- **Lemma `sevenf-liveness-finite-blocking`** / **Theorem `invariant3`**. -/
theorem invariant3 (hlive : LivenessAxioms P good)
    {id : P.Id} (hCR : CorrectlyRequested P id) :
    ∀ {r'}, r' ∈ P.correct → ∃ val, P.committedLocally r' id val := by
  intro r' hr'
  have h : ¬ NeverCommitted P id := fun hNC => by
    obtain ⟨v, -, hg⟩ := hlive.advance hCR hNC 0
    exact hlive.view_progress hg hCR hNC
  simp only [NeverCommitted, not_forall, not_not] at h
  obtain ⟨val, r, hr, hc⟩ := h
  exact ⟨val, hlive.commit_propagates hr hc hr'⟩

/-- **Lemma `commit-dep`** (unchanged from `n ≥ 5f+1`). -/
theorem commit_dep (hlive : LivenessAxioms P good)
    (hforward : ∀ {r id x D}, r ∈ P.correct → P.committedLocally r id (x, D) →
      ∀ id' ∈ D, CorrectlyRequested P id')
    {r id x D} (hr : r ∈ P.correct) (hc : P.committedLocally r id (x, D))
    {id' : P.Id} (hid' : id' ∈ D) :
    ∀ {r'}, r' ∈ P.correct → ∃ val, P.committedLocally r' id' val :=
  invariant3 hlive (hforward hr hc id' hid')

end FastBFT.SevenF
